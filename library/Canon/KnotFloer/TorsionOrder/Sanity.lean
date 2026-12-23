/-
Tests for the torsion order and the torsion distance.
-/
import Canon.KnotFloer.TorsionOrder
import Canon.Grid.Link.Sanity
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.Torsion.Module
import Canon.Lemmas.Grid.Torsion.TrefoilFiveBound
import Canon.Lemmas.Grid.MarkedMinusHomology
import Canon.Lemmas.Grid.MinusHatInvariant
import Canon.Lemmas.Grid.TwoGridSign
import Canon.Lemmas.KnotFloer.TorsionDistanceUnknot
import Canon.Lemmas.KnotFloer.TorsionPower
import Canon.Lemmas.Grid.TrefoilFiveTorsion
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for the torsion order and the torsion distance

* Modules over `F₂[v]`: the free module has torsion order `0`, `F₂[v] / v ^ k` has torsion order
  `k`, a free summand does not change it, and `F₂[v] / (v + 1)` has torsion order `⊤`.  The
  distance of a module from itself is `0`, from `F₂[v]` to `F₂[v] / v ^ k` it is `⊤`, from
  `F₂[v] ⊕ F₂[v] / v ^ k` to `F₂[v]` it is `k`.
* Knots: the value does not depend on the diagram or on the column, it is finite,
  the unknot has torsion order `0`, the left-handed trefoil has torsion order
  exactly `1`, and the two are at torsion distance exactly `1`.  The distance of any knot from the
  unknot is its torsion order, two knots of different torsion orders are at least as far apart as
  the larger, and the distance is a finite ultrametric.
-/

namespace KnotFloer.TorsionOrderSanity

open scoped Manifold
open MvPolynomial

/-- The polynomial ring `F₂[v]`. -/
abbrev P : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- The variable `v` of `F₂[v]`. -/
noncomputable abbrev v : P := MvPolynomial.X 0

section Module

variable {R : Type*} [CommRing R] {w : R} {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Property. The torsion order is at most `k` exactly when `w ^ k` kills the torsion. -/
theorem powTorsionOrder_le_iff (k : ℕ) :
    Module.powTorsionOrder w M ≤ k ↔ ∀ x ∈ Submodule.torsion R M, w ^ k • x = 0 := by
  constructor
  · intro h
    have hne : ((((↑) : ℕ → ℕ∞) '' {k : ℕ | ∀ x ∈ Submodule.torsion R M, w ^ k • x = 0})).Nonempty := by
      by_contra he
      rw [Set.not_nonempty_iff_eq_empty] at he
      unfold Module.powTorsionOrder at h
      rw [he, sInf_empty] at h
      exact absurd h (not_le.2 (ENat.natCast_lt_top k))
    obtain ⟨m, hm, hmeq⟩ := csInf_mem hne
    have hmk : m ≤ k := by
      unfold Module.powTorsionOrder at h
      rw [← hmeq] at h
      exact_mod_cast h
    intro x hx
    rw [← Nat.sub_add_cancel hmk, pow_add, mul_smul, hm x hx, smul_zero]
  · exact fun h => sInf_le ⟨k, h, rfl⟩

/-- Property. The torsion order is zero exactly when the module has no torsion. -/
theorem powTorsionOrder_eq_zero_iff :
    Module.powTorsionOrder w M = 0 ↔ Submodule.torsion R M = ⊥ := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, powTorsionOrder_le_iff]
  simp [Submodule.eq_bot_iff]

/-- Property. Isomorphic modules have the same torsion order. -/
theorem powTorsionOrder_congr (e : M ≃ₗ[R] N) :
    Module.powTorsionOrder w M = Module.powTorsionOrder w N := by
  have key : ∀ x, x ∈ Submodule.torsion R M ↔ e x ∈ Submodule.torsion R N := fun x => by
    simp only [Submodule.mem_torsion_iff, Submonoid.smul_def]
    refine exists_congr fun a => ?_
    rw [← map_smul, map_eq_zero_iff e e.injective]
  unfold Module.powTorsionOrder
  congr 2
  ext k
  refine ⟨fun h y hy => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [← map_smul, h x ((key x).2 hy), map_zero]
  · rw [← map_eq_zero_iff e e.injective, map_smul]
    exact h _ ((key x).1 hx)

/-- The isomorphism between the multiples of `w ^ d` in two isomorphic modules. -/
noncomputable def rangeEquiv (e : M ≃ₗ[R] N) (d : ℕ) :
    LinearMap.range (LinearMap.lsmul R M (w ^ d)) ≃ₗ[R]
      LinearMap.range (LinearMap.lsmul R N (w ^ d)) :=
  e.ofSubmodules _ _ (by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by simp⟩
    · rintro ⟨x, rfl⟩
      exact ⟨w ^ d • e.symm x, ⟨e.symm x, rfl⟩, by simp⟩)

/-- Property. A module is at distance `0` from any isomorphic one. -/
theorem powRangeDistance_eq_zero (e : M ≃ₗ[R] N) : Module.powRangeDistance w M N = 0 :=
  nonpos_iff_eq_zero.1 (sInf_le ⟨0, ⟨rangeEquiv e 0⟩, rfl⟩)

/-- Property. The distance is symmetric. -/
theorem powRangeDistance_comm :
    Module.powRangeDistance w M N = Module.powRangeDistance w N M := by
  unfold Module.powRangeDistance
  congr 2
  ext d
  exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩

/-- Property. The distance depends on the modules up to isomorphism only. -/
theorem powRangeDistance_congr {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N']
    [Module R N'] (e : M ≃ₗ[R] M') (f : N ≃ₗ[R] N') :
    Module.powRangeDistance w M N = Module.powRangeDistance w M' N' := by
  unfold Module.powRangeDistance
  congr 2
  ext d
  exact ⟨fun ⟨g⟩ => ⟨((rangeEquiv e d).symm.trans g).trans (rangeEquiv f d)⟩,
    fun ⟨g⟩ => ⟨((rangeEquiv e d).trans g).trans (rangeEquiv f d).symm⟩⟩

/-- Property. If multiplication by `w` is injective on `N` and a non-zero element of `M` is
killed by `w`, the two modules are not at distance `0`. -/
theorem powRangeDistance_ne_zero (hN : ∀ y : N, w • y = 0 → y = 0) {x : M} (hx : x ≠ 0)
    (hwx : w • x = 0) : Module.powRangeDistance w M N ≠ 0 := by
  intro h
  have hne : (((↑) : ℕ → ℕ∞) '' {d : ℕ | Nonempty (LinearMap.range (LinearMap.lsmul R M (w ^ d))
      ≃ₗ[R] LinearMap.range (LinearMap.lsmul R N (w ^ d)))}).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    unfold Module.powRangeDistance at h
    rw [he, sInf_empty] at h
    exact ENat.top_ne_zero h
  obtain ⟨d, ⟨e⟩, hd⟩ := csInf_mem hne
  unfold Module.powRangeDistance at h
  rw [h, Nat.cast_eq_zero] at hd
  subst hd
  let x' : LinearMap.range (LinearMap.lsmul R M (w ^ 0)) := ⟨x, x, by simp⟩
  have h1 : w • x' = 0 := Subtype.ext hwx
  have h2 : w • (e x' : N) = 0 := by rw [← Submodule.coe_smul, ← map_smul, h1, map_zero]; rfl
  have h3 : e x' = 0 := Subtype.ext (hN _ h2)
  rw [map_eq_zero_iff e e.injective] at h3
  exact hx (congrArg Subtype.val h3)

end Module

/-- A scalar acts on a residue class through the product. -/
theorem smul_mk (I : Ideal P) (a y : P) :
    a • Ideal.Quotient.mk I y = Ideal.Quotient.mk I (a * y) := rfl

/-- A scalar sends the residue class of `1` to its own. -/
theorem smul_one_mk (I : Ideal P) (a : P) : a • (1 : P ⧸ I) = Ideal.Quotient.mk I a :=
  (smul_mk I a 1).trans (by rw [mul_one])

/-- The monomial `v ^ k` kills exactly the multiples of `v ^ j`, `k ≥ j`, modulo `v ^ j`. -/
theorem pow_smul_one_eq_zero_iff (j k : ℕ) :
    v ^ k • (1 : P ⧸ Ideal.span {v ^ j}) = 0 ↔ j ≤ k := by
  rw [smul_one_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow_iff (MvPolynomial.X_ne_zero 0) (fun h => by
    have := h.map (MvPolynomial.eval fun _ => (0 : ZMod 2))
    simp at this)

/-- Every element of `P ⧸ (p)` is torsion, for `p ≠ 0`. -/
theorem mem_torsion_quotient {p : P} (hp : p ≠ 0) (x : P ⧸ Ideal.span {p}) :
    x ∈ Submodule.torsion P (P ⧸ Ideal.span {p}) := by
  refine (Submodule.mem_torsion_iff x).2 ⟨⟨p, mem_nonZeroDivisors_of_ne_zero hp⟩, ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Submonoid.smul_def, smul_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self p)

/-- Value. The free module `F₂[v]` has torsion order `0`. -/
theorem powTorsionOrder_free : Module.powTorsionOrder v P = 0 := by
  refine powTorsionOrder_eq_zero_iff.2 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
  obtain ⟨⟨a, ha⟩, h⟩ := (Submodule.mem_torsion_iff x).1 hx
  exact (mul_eq_zero.1 h).resolve_left (nonZeroDivisors.ne_zero ha)

/-- Example. The module `F₂[v] / v ^ k` has torsion order `k`. -/
theorem powTorsionOrder_quotient (k : ℕ) :
    Module.powTorsionOrder v (P ⧸ Ideal.span {v ^ k}) = k := by
  refine le_antisymm ((powTorsionOrder_le_iff k).2 fun x _ => ?_) (ENat.forall_natCast_le_iff_le.1 ?_)
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [smul_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · intro m hm
    induction hh : Module.powTorsionOrder v (P ⧸ Ideal.span {v ^ k}) using ENat.recTopCoe with
    | top => exact le_top
    | coe d =>
      have := (powTorsionOrder_le_iff d).1 hh.le 1
        (mem_torsion_quotient (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)) 1)
      exact le_trans hm (Nat.cast_le.2 ((pow_smul_one_eq_zero_iff k d).1 this))

/-- Value. A free summand does not count: `F₂[v] ⊕ F₂[v] / v ^ 2` has torsion order `2`. -/
theorem powTorsionOrder_prod :
    Module.powTorsionOrder v (P × (P ⧸ Ideal.span {v ^ 2})) = 2 := by
  refine le_antisymm ((powTorsionOrder_le_iff 2).2 fun x hx => ?_) ?_
  · obtain ⟨⟨a, ha⟩, h⟩ := (Submodule.mem_torsion_iff x).1 hx
    have h1 : a * x.1 = 0 := congrArg Prod.fst h
    refine Prod.ext ?_ ?_
    · simp [(mul_eq_zero.1 h1).resolve_left (nonZeroDivisors.ne_zero ha)]
    · exact (powTorsionOrder_le_iff 2).1 (powTorsionOrder_quotient 2).le x.2
        (mem_torsion_quotient (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)) _)
  · by_contra hlt
    rw [not_le] at hlt
    have hle : Module.powTorsionOrder v (P × (P ⧸ Ideal.span {v ^ 2})) ≤ ((1 : ℕ) : ℕ∞) :=
      (ENat.lt_natCast_add_one_iff).1 (by simpa [one_add_one_eq_two] using hlt)
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).1
      (mem_torsion_quotient (p := v ^ 2) (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)) 1)
    have h := (powTorsionOrder_le_iff 1).1 hle (0, 1)
      ((Submodule.mem_torsion_iff _).2 ⟨a, Prod.ext (smul_zero _) ha⟩)
    exact absurd ((pow_smul_one_eq_zero_iff 2 1).1 (congrArg Prod.snd h)) (by omega)

/-- Non-example. The torsion of `F₂[v] / (v + 1)` is killed by no power of `v`. -/
theorem powTorsionOrder_top : Module.powTorsionOrder v (P ⧸ Ideal.span {v + 1}) = ⊤ := by
  induction hh : Module.powTorsionOrder v (P ⧸ Ideal.span {v + 1}) using ENat.recTopCoe with
  | top => rfl
  | coe d =>
    exfalso
    have hne : v + 1 ≠ 0 := fun h => by
      have := congrArg (MvPolynomial.eval fun _ => (0 : ZMod 2)) h
      simp at this
    have h := (powTorsionOrder_le_iff d).1 hh.le 1 (mem_torsion_quotient hne 1)
    rw [smul_one_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    have := map_dvd (MvPolynomial.eval fun _ => (1 : ZMod 2)) h
    simp [show (1 : ZMod 2) + 1 = 0 from rfl] at this

/-- Non-example. No power of `v` makes `F₂[v]` isomorphic to `F₂[v] / v ^ k`. -/
theorem powRangeDistance_free_quotient (k : ℕ) :
    Module.powRangeDistance v P (P ⧸ Ideal.span {v ^ k}) = ⊤ := by
  unfold Module.powRangeDistance
  refine sInf_eq_top.2 ?_
  rintro _ ⟨d, ⟨e⟩, rfl⟩
  exfalso
  let x : LinearMap.range (LinearMap.lsmul P P (v ^ d)) := ⟨v ^ d, 1, by simp⟩
  obtain ⟨y, hy⟩ := (e x).2
  have h0 : v ^ k • x = 0 := e.injective (Subtype.ext (by
    rw [map_smul, map_zero, Submodule.coe_smul, ← hy, LinearMap.lsmul_apply, ZeroMemClass.coe_zero,
      smul_comm]
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [smul_mk (Ideal.span {v ^ k}) (v ^ k) z,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)),
      smul_zero]))
  have h1 : v ^ k * v ^ d = 0 := congrArg Subtype.val h0
  exact mul_ne_zero (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
    (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)) h1

/-- Value. The module `F₂[v] / v ^ k` is at distance exactly `k` from the zero module. -/
theorem powRangeDistance_quotient_zero (k : ℕ) :
    Module.powRangeDistance v (P ⧸ Ideal.span {v ^ k}) (P ⧸ Ideal.span {v ^ 0}) = k := by
  have hzero : ∀ x : P ⧸ Ideal.span {v ^ 0}, x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.span_singleton_one]
    exact Submodule.mem_top
  refine le_antisymm (sInf_le ⟨k, ?_, rfl⟩) (le_sInf ?_)
  · have hk : ∀ x : P ⧸ Ideal.span {v ^ k}, v ^ k • x = 0 := fun x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [smul_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    refine ⟨{ toFun := fun _ => 0, invFun := fun _ => 0, map_add' := fun _ _ => (add_zero 0).symm,
              map_smul' := fun _ _ => (smul_zero _).symm,
              left_inv := fun y => ?_, right_inv := fun y => ?_ }⟩
    · obtain ⟨_, x, rfl⟩ := y
      exact Subtype.ext (hk x).symm
    · exact Subtype.ext ((hzero _).trans (hzero _).symm)
  · rintro _ ⟨d, ⟨e⟩, rfl⟩
    refine Nat.cast_le.2 ((pow_smul_one_eq_zero_iff k d).1 ?_)
    let x : LinearMap.range (LinearMap.lsmul P (P ⧸ Ideal.span {v ^ k}) (v ^ d)) :=
      ⟨v ^ d • 1, 1, rfl⟩
    have he : e x = 0 := Subtype.ext (hzero _)
    rw [map_eq_zero_iff e e.injective] at he
    exact congrArg Subtype.val he

section Knot

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {n n' : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram n'} {c : Fin n} {c' : Fin n'}

/-- Property. The module of a knot does not depend on the diagram or on the column. -/
theorem nonempty_linearEquiv (h : G.PresentsAt ![c] K) (h' : G'.PresentsAt ![c'] K) :
    Nonempty (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c] ≃ₗ[P]
      G'.markedMinusHomology (ZMod 2) (fun _ => 1) ![c']) := by
  have aux : ∀ {m : ℕ} (D : Grid.Diagram m) (a : Fin m), D.PresentsAt ![a] K →
      ∃ e : D.Component ≃ Fin 1, ∀ i, e (D.comp (![a] i)) = i := by
    intro m D a hD
    obtain ⟨L, ⟨hb, _⟩, _⟩ := hD
    exact ⟨(Equiv.ofBijective _ hb).symm, fun i => Subsingleton.elim _ _⟩
  obtain ⟨e, he⟩ := aux G c h
  obtain ⟨e', he'⟩ := aux G' c' h'
  have hmove := Grid.Diagram.lMoveEquiv_of_presentsAt K G G' ![c] ![c'] h h'
    (fun a => e (G.comp a)) (fun a => e' (G'.comp a))
    (fun a => Subsingleton.elim _ _) he (fun a => Subsingleton.elim _ _) he'
  obtain ⟨⟨Φ, hΦ, -⟩, -⟩ :=
    (Grid.Diagram.isMoveInvariant_minusHatEquiv (ZMod 2)).of_lMoveEquiv hmove e (fun _ => rfl) e'
      (fun _ => rfl) ![c] he ![c'] he'
      (Grid.isSignFunction_of_two_eq_zero (by decide) (fun _ => 1))
      (Grid.isSignFunction_of_two_eq_zero (by decide) (fun _ => 1))
  exact ⟨Grid.Diagram.markedLinearEquiv Φ hΦ⟩

/-- Property. The torsion order of a knot is that of the module of any of its diagrams. -/
theorem torsionOrder_eq (h : G.PresentsAt ![c] K) :
    torsionOrder K =
      Module.powTorsionOrder v (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c]) := by
  unfold torsionOrder
  refine le_antisymm (iInf_le_of_le n (iInf_le_of_le G (iInf_le_of_le c (iInf_le _ h)))) ?_
  refine le_iInf fun m => le_iInf fun D => le_iInf fun a => le_iInf fun hD => ?_
  obtain ⟨ε⟩ := nonempty_linearEquiv h hD
  exact (powTorsionOrder_congr ε).le

/-- Property. The torsion distance of two knots is that of the modules of any of their
diagrams. -/
theorem torsionDistance_eq
    {K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : G.PresentsAt ![c] K) (h' : G'.PresentsAt ![c'] K') :
    torsionDistance K K' =
      Module.powRangeDistance v (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c])
        (G'.markedMinusHomology (ZMod 2) (fun _ => 1) ![c']) := by
  unfold torsionDistance
  refine le_antisymm (iInf_le_of_le n (iInf_le_of_le G (iInf_le_of_le c (iInf_le_of_le h
    (iInf_le_of_le n' (iInf_le_of_le G' (iInf_le_of_le c' (iInf_le _ h')))))))) ?_
  refine le_iInf fun m => le_iInf fun D => le_iInf fun a => le_iInf fun hD =>
    le_iInf fun m' => le_iInf fun D' => le_iInf fun a' => le_iInf fun hD' => ?_
  obtain ⟨ε⟩ := nonempty_linearEquiv h hD
  obtain ⟨ε'⟩ := nonempty_linearEquiv h' hD'
  exact (powRangeDistance_congr ε ε').le

/-- Property. A knot that has a diagram is at torsion distance `0` from itself. -/
theorem torsionDistance_self (h : G.PresentsAt ![c] K) : torsionDistance K K = 0 :=
  (torsionDistance_eq h h).trans (powRangeDistance_eq_zero (LinearEquiv.refl _ _))

/-- Property. Isotopic knots have the same torsion order. -/
theorem torsionOrder_isotopic
    {K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hiso : K.IsotopicB K') (h : G.PresentsAt ![c] K) : torsionOrder K' = torsionOrder K :=
  (torsionOrder_eq (h.of_isotopic hiso)).trans (torsionOrder_eq h).symm

end Knot

/-- The unknot has free homology of rank one. -/
theorem nonempty_unknot_linearEquiv :
    Nonempty (Grid.Diagram.unknotTwo.markedMinusHomology (ZMod 2) (fun _ => 1) ![0] ≃ₗ[P] P) := by
  obtain ⟨e⟩ := Grid.Diagram.unknotTwo_nonempty_markedMinusHomology_linearEquiv (k := ZMod 2)
    Grid.TwoGrid.lowerRowSign 0
  have heq : Grid.Diagram.unknotTwo.markedMinusHomology (ZMod 2) (fun _ => 1) ![0] =
      Grid.Diagram.unknotTwo.markedMinusHomology (ZMod 2) Grid.TwoGrid.lowerRowSign.sign ![0] := by
    unfold Grid.Diagram.markedMinusHomology
    rw [Grid.Diagram.unknotTwo.minusHomology_eq_of_two_eq_zero (k := ZMod 2) (by decide)
      (fun _ => 1) Grid.TwoGrid.lowerRowSign.sign]
  rw [heq]
  exact ⟨e⟩

/-- Value. The torsion order of the unknot is `0`. -/
theorem torsionOrder_unknot : torsionOrder Knot.unknot.toSphere = 0 := by
  obtain ⟨e⟩ := nonempty_unknot_linearEquiv
  exact ((torsionOrder_eq (Grid.LinkSanity.presentsAt_unknot)).trans
    (powTorsionOrder_congr e)).trans powTorsionOrder_free

/-- Value. The minus homology of the left-handed trefoil has a class killed by `v`. -/
theorem exists_trefoil_torsion :
    ∃ x : Grid.Diagram.trefoilFive.markedMinusHomology (ZMod 2) (fun _ => 1) ![0],
      x ≠ 0 ∧ v • x = 0 := by
  obtain ⟨ξ, hne, hξ⟩ := Grid.Diagram.trefoilFive_exists_ne_zero_X_smul_eq_zero (fun _ => 1)
  exact ⟨ξ, hne, (Grid.Diagram.markedMinusHomology_X_smul (k := ZMod 2) _ _ ![0] 0 ξ).trans hξ⟩

/-- Value. The torsion order of the left-handed trefoil is at least `1`. -/
theorem one_le_torsionOrder_leftTrefoil : 1 ≤ torsionOrder Knot.leftTrefoil.toSphere := by
  rw [torsionOrder_eq Grid.LinkSanity.presentsAt_leftTrefoil, Order.one_le_iff_pos,
    pos_iff_ne_zero]
  intro h
  obtain ⟨x, hne, hx⟩ := exists_trefoil_torsion
  exact hne ((Submodule.eq_bot_iff _).1 (powTorsionOrder_eq_zero_iff.1 h) x
    ((Submodule.mem_torsion_iff x).2
      ⟨⟨v, mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)⟩, hx⟩))

/-- Value. The left-handed trefoil and the unknot are at positive torsion distance, in either
order. -/
theorem torsionDistance_leftTrefoil_unknot :
    torsionDistance Knot.leftTrefoil.toSphere Knot.unknot.toSphere ≠ 0 ∧
      torsionDistance Knot.unknot.toSphere Knot.leftTrefoil.toSphere ≠ 0 := by
  obtain ⟨e⟩ := nonempty_unknot_linearEquiv
  obtain ⟨x, hne, hx⟩ := exists_trefoil_torsion
  have h : Module.powRangeDistance v
      (Grid.Diagram.trefoilFive.markedMinusHomology (ZMod 2) (fun _ => 1) ![0])
      (Grid.Diagram.unknotTwo.markedMinusHomology (ZMod 2) (fun _ => 1) ![0]) ≠ 0 := by
    refine powRangeDistance_ne_zero (fun y hy => ?_) hne hx
    rw [← map_eq_zero_iff e e.injective]
    have := congrArg e hy
    rw [map_smul, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (MvPolynomial.X_ne_zero 0)
  rw [torsionDistance_eq Grid.LinkSanity.presentsAt_leftTrefoil Grid.LinkSanity.presentsAt_unknot,
    torsionDistance_eq Grid.LinkSanity.presentsAt_unknot Grid.LinkSanity.presentsAt_leftTrefoil]
  exact ⟨h, fun h' => h (powRangeDistance_comm.trans h')⟩

/-- Value. The shape of the module of a knot: `F₂[v] ⊕ F₂[v] / v ^ k` is at distance exactly `k`
from `F₂[v]`. -/
theorem powRangeDistance_prod_free (k : ℕ) :
    Module.powRangeDistance v (P × (P ⧸ Ideal.span {v ^ k})) P = k := by
  have hk : ∀ x : P ⧸ Ideal.span {v ^ k}, v ^ k • x = 0 := fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [smul_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  refine le_antisymm (Module.powRangeDistance_le_of_maps (LinearMap.fst P P _)
    (LinearMap.inl P P _) (fun x => Prod.ext (by simp) ?_) fun y => by simp) ?_
  · exact hk _
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    have hle : ((k : ℕ) : ℕ∞) ≤ Module.powTorsionOrder v (P × (P ⧸ Ideal.span {v ^ k})) :=
      (powTorsionOrder_quotient k).symm.le.trans
        (Module.powTorsionOrder_le_of_injective (LinearMap.inr P P _) LinearMap.inr_injective)
    have hne : Module.powTorsionOrder v (P × (P ⧸ Ideal.span {v ^ k})) ≠
        Module.powTorsionOrder v P := fun h => by
      rw [h, powTorsionOrder_free] at hle
      exact hk0 (by simpa using hle)
    exact hle.trans ((le_max_left _ _).trans (Module.max_powTorsionOrder_le_powRangeDistance
      (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)) hne))

/-- Value. The torsion distance of every knot from the unknot is its torsion order; for the
left-handed trefoil it is at least `1`. -/
theorem torsionDistance_unknot :
    (∀ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      torsionDistance K Knot.unknot.toSphere = torsionOrder K) ∧
      1 ≤ torsionDistance Knot.leftTrefoil.toSphere Knot.unknot.toSphere :=
  ⟨torsionDistance_unknot_eq_torsionOrder, one_le_torsionOrder_leftTrefoil.trans
    (torsionDistance_unknot_eq_torsionOrder _).ge⟩

/-- Property. Knots of different torsion orders are at least as far apart as the larger one. -/
theorem max_torsionOrder_le
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : torsionOrder K ≠ torsionOrder K') :
    max (torsionOrder K) (torsionOrder K') ≤ torsionDistance K K' :=
  max_torsionOrder_le_torsionDistance h

/-- Property. The torsion order of every knot is finite. -/
theorem torsionOrder_ne_top
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    torsionOrder K ≠ ⊤ := by
  obtain ⟨n, G, c, h⟩ := exists_presentsAt K
  obtain ⟨m, hm⟩ := G.exists_pow_smul_eq_zero_of_torsion_marked (F := ZMod 2) (fun _ => 1) ![c]
  rw [torsionOrder_eq h]
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top m) ((powTorsionOrder_le_iff m).2 hm)

/-- Value. The torsion order of the trefoil `T(2, 3)`, here left-handed, is `min 2 3 - 1 = 1`. -/
theorem torsionOrder_leftTrefoil : torsionOrder Knot.leftTrefoil.toSphere = 1 := by
  refine le_antisymm ?_ one_le_torsionOrder_leftTrefoil
  rw [torsionOrder_eq Grid.LinkSanity.presentsAt_leftTrefoil]
  refine (powTorsionOrder_le_iff 1).2 fun x hx => ?_
  rw [pow_one]
  exact Grid.Diagram.trefoilFive_X_smul_eq_zero_of_torsion x hx

/-- Value. The left-handed trefoil and the unknot are at torsion distance exactly `1`. -/
theorem torsionDistance_leftTrefoil_unknot_eq_one :
    torsionDistance Knot.leftTrefoil.toSphere Knot.unknot.toSphere = 1 ∧
      torsionDistance Knot.unknot.toSphere Knot.leftTrefoil.toSphere = 1 := by
  have h := (torsionDistance_unknot_eq_torsionOrder Knot.leftTrefoil.toSphere).trans
    torsionOrder_leftTrefoil
  exact ⟨h, (torsionDistance_comm _ _).trans h⟩

/-- Property. The torsion distance is an ultrametric: symmetric, and no longer than the longer of
two steps; so it is at most the larger of the two torsion orders, and finite. -/
theorem torsionDistance_ultrametric
    (K K' K'' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    torsionDistance K K' = torsionDistance K' K ∧
      torsionDistance K K'' ≤ max (torsionDistance K K') (torsionDistance K' K'') ∧
      torsionDistance K K' ≤ max (torsionOrder K) (torsionOrder K') ∧
      torsionDistance K K' ≠ ⊤ := by
  have hle : torsionDistance K K' ≤ max (torsionOrder K) (torsionOrder K') := by
    refine (torsionDistance_triangle K Knot.unknot.toSphere K').trans (le_of_eq ?_)
    rw [torsionDistance_comm Knot.unknot.toSphere, torsionDistance_unknot_eq_torsionOrder,
      torsionDistance_unknot_eq_torsionOrder]
  exact ⟨torsionDistance_comm K K', torsionDistance_triangle K K' K'', hle,
    ne_top_of_le_ne_top (max_ne_top (torsionOrder_ne_top K) (torsionOrder_ne_top K')) hle⟩

end KnotFloer.TorsionOrderSanity

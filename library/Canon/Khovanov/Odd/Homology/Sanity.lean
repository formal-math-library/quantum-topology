/-
Tests for the odd Khovanov complex and its homology.
-/
import Canon.Khovanov.Odd.Homology
import Canon.Khovanov.Odd.SignAssignment
import Canon.Khovanov.Odd.EdgeMap.Sanity
import Canon.Lemmas.Khovanov.Odd.DifferentialSquare
import Canon.Lemmas.Khovanov.Odd.EdgeDegree
import Canon.Lemmas.Khovanov.Odd.FaceTypes
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Khovanov.Odd.TypeAssignments
import Canon.Lemmas.Khovanov.Odd.AnticommutingHomology
import Canon.Lemmas.Khovanov.Odd.PointIndependence
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Tests for the odd Khovanov complex

The values are those of the unknot without crossings and of the kink with a negative crossing,
which is a diagram of the same knot: its homology lives in the bidegrees `(0, 1)` and `(0, -1)`,
after the shift by the negative crossing.
-/

noncomputable section

namespace OddKhovanov

namespace HomologySanity

open Diagram EdgeMapSanity

/-- The chain with the value `x` at the state `s` and zero at the other states. -/
abbrev single {R : Type} [CommRing R] {D : PD} (s : D.State) (x : CircleExterior R D s) :
    (ChainGroup R D) :=
  Pi.single s x

/-- A chain of the diagram is given by its components: the chains at different vertices are
independent. -/
theorem single_apply {R : Type} [CommRing R] {D : PD} (s t : D.State) (x : CircleExterior R D s) :
    single s x s = x ∧ (t ≠ s → single s x t = 0) :=
  ⟨Pi.single_eq_same s x, fun h => Pi.single_eq_of_ne h x⟩

/-- Property. The differential of a chain at one vertex is the sum, over the edges that start
there, of the signed edge maps. -/
theorem differential_single {R : Type} [CommRing R] {D : PD} (a : Arrows D) (ε : Edge D → ℤˣ)
    (s : D.State) (x : CircleExterior R D s) :
    differential R a ε (single s x) =
      ∑ e : Edge D, ((ε e : ℤ) : R) •
        single e.target (edgeMap R a e (single s x e.source)) := by
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

/-- The kink with one negative crossing has one edge. -/
theorem edge_kinkNeg (e : Edge Example.kinkNeg) : e = kinkEdge₀ := by
  revert e
  decide +kernel

/-- Its differential is the signed edge map. -/
theorem differential_kinkNeg {R : Type} [CommRing R] (a : Arrows Example.kinkNeg)
    (ε : Edge Example.kinkNeg → ℤˣ) (x : (ChainGroup R Example.kinkNeg)) :
    differential R a ε x = ((ε kinkEdge₀ : ℤ) : R) •
      single kinkEdge₀.target (edgeMap R a kinkEdge₀ (x kinkEdge₀.source)) := by
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single kinkEdge₀ (fun e _ h => absurd (edge_kinkNeg e) h)
    (fun h => absurd (Finset.mem_univ _) h)]
  rfl

/-- Value. On the negative kink, with the tail of the arrow through the dart `0`, the differential
of the chain `1` at the first vertex is the sign of the edge times the difference of the two
circles at the second vertex. -/
theorem differential_kinkNeg_one (ε : Edge Example.kinkNeg → ℤˣ) :
    differential ℤ (fun _ => false : Arrows Example.kinkNeg) ε (single kinkEdge₀.source 1) =
      (ε kinkEdge₀ : ℤ) • single kinkEdge₀.target
        (circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 1) -
          circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 3)) := by
  rw [differential_kinkNeg, (single_apply kinkEdge₀.source kinkEdge₀.source _).1, edgeMap_kinkNeg.1]
  rfl

/-- Property. A diagram without crossings has zero differential. -/
theorem differential_unlink {R : Type} [CommRing R] (k : ℕ) (a : Arrows (Example.unlink k))
    (ε : Edge (Example.unlink k) → ℤˣ) : differential R a ε = 0 :=
  Finset.sum_eq_zero fun e _ => e.1.2.elim0

/-- The augmentation kills the positive exterior powers. -/
theorem algebraMapInv_eq_zero {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {k : ℕ} (hk : k ≠ 0) {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^k M) :
    ExteriorAlgebra.algebraMapInv x = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [ExteriorAlgebra.exteriorPower, pow_succ] at hx
  refine Submodule.mul_induction_on hx (fun m _ n hn => ?_) fun x y hx hy => ?_
  · obtain ⟨v, rfl⟩ := hn
    simp [ExteriorAlgebra.algebraMapInv]
  · rw [map_add, hx, hy, add_zero]

/-- Membership in a chain piece, vertex by vertex. -/
theorem mem_chainPiece_iff {R : Type} [CommRing R] {D : PD} (o : D.Orientation) (i j : ℤ)
    (x : ChainGroup R D) : x ∈ chainPiece R D o i j ↔ ∀ s, x s ∈ (⨆ (k : ℕ) (_ :
      ((Finset.univ.filter fun c => s c = true).card : ℤ) -
          (Finset.univ.filter fun c => D.sign o c = -1).card = i ∧
        (Fintype.card (D.Circle s) : ℤ) - 2 * k + (Finset.univ.filter fun c => s c = true).card +
            (Finset.univ.filter fun c => D.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j),
      ⋀[R]^k (D.Circle s →₀ R) : Submodule R (CircleExterior R D s)) := by
  simp [chainPiece, Submodule.mem_pi]

/-- A member of a sum over the indices with a property lies in every submodule that contains all
the terms. -/
theorem mem_of_mem_biSup {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {p : ℕ → Prop}
    {S : ℕ → Submodule R M} {T : Submodule R M} {x : M} (h : x ∈ ⨆ (k : ℕ) (_ : p k), S k)
    (hS : ∀ k, p k → S k ≤ T) : x ∈ T :=
  (iSup₂_le hS : (⨆ (k : ℕ) (_ : p k), S k) ≤ T) h

/-- A wedge of `k` circles at the vertex `s` has the bidegree of the source. -/
theorem single_mem_chainPiece {R : Type} [CommRing R] {D : PD} (o : D.Orientation) (i j : ℤ)
    (s : D.State) (k : ℕ)
    (hi : ((Finset.univ.filter fun c => s c = true).card : ℤ) -
      (Finset.univ.filter fun c => D.sign o c = -1).card = i)
    (hj : (Fintype.card (D.Circle s) : ℤ) - 2 * k + (Finset.univ.filter fun c => s c = true).card +
      (Finset.univ.filter fun c => D.sign o c = 1).card -
      2 * (Finset.univ.filter fun c => D.sign o c = -1).card = j)
    {x : CircleExterior R D s} (hx : x ∈ ⋀[R]^k (D.Circle s →₀ R)) :
    single s x ∈ chainPiece R D o i j := by
  rw [mem_chainPiece_iff]
  intro t
  rcases eq_or_ne t s with rfl | ht
  · rw [(single_apply t t x).1]
    exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem ⟨hi, hj⟩ hx)
  · rw [(single_apply s t x).2 ht]
    exact zero_mem _

/-- One circle has exterior degree one. -/
theorem circleGen_mem {R : Type} [CommRing R] {D : PD} (s : D.State) (d : D.Dart) :
    circleGen R D s d ∈ ⋀[R]^1 (D.Circle s →₀ R) := by
  rw [ExteriorAlgebra.exteriorPower, pow_one]
  exact LinearMap.mem_range_self _ _

/-- The unit has exterior degree zero. -/
theorem one_mem_exterior {R : Type} [CommRing R] {D : PD} (s : D.State) :
    (1 : CircleExterior R D s) ∈ ⋀[R]^0 (D.Circle s →₀ R) := by
  rw [ExteriorAlgebra.exteriorPower, pow_zero]
  exact Submodule.one_le.1 le_rfl

/-- Value. On the unknot without crossings the unit has bidegree `(0, 1)` and the circle
bidegree `(0, -1)`. -/
theorem chainPiece_unknot (o : Example.unknot.Orientation) :
    single (fun c => c.elim0) 1 ∈ chainPiece ℤ Example.unknot o 0 1 ∧
      single (fun c => c.elim0)
          (ExteriorAlgebra.ι ℤ (Finsupp.single (Example.unknot.loopCircle _ (0 : Fin 1)) 1)) ∈
        chainPiece ℤ Example.unknot o 0 (-1) := by
  have hc : Fintype.card (Example.unknot.Circle fun c => c.elim0) = 1 := by decide +kernel
  refine ⟨single_mem_chainPiece o 0 1 _ 0 rfl (by rw [hc]; rfl) (one_mem_exterior _),
    single_mem_chainPiece o 0 (-1) _ 1 rfl (by rw [hc]; rfl) ?_⟩
  rw [ExteriorAlgebra.exteriorPower, pow_one]
  exact LinearMap.mem_range_self _ _

/-- Value. On the negative kink the chain `1` at the first vertex has bidegree `(-1, -1)`; at
the second vertex `1` has bidegree `(0, 1)` and a circle has bidegree `(0, -1)`. -/
theorem chainPiece_kinkNeg :
    single kinkEdge₀.source 1 ∈ chainPiece ℤ Example.kinkNeg Example.kinkNegOrientation (-1) (-1) ∧
    single kinkEdge₀.target 1 ∈ chainPiece ℤ Example.kinkNeg Example.kinkNegOrientation 0 1 ∧
    ∀ d, single kinkEdge₀.target (circleGen ℤ Example.kinkNeg kinkEdge₀.target d) ∈
      chainPiece ℤ Example.kinkNeg Example.kinkNegOrientation 0 (-1) :=
  ⟨single_mem_chainPiece _ _ _ _ 0 (by decide +kernel) (by decide +kernel) (one_mem_exterior _),
    single_mem_chainPiece _ _ _ _ 0 (by decide +kernel) (by decide +kernel) (one_mem_exterior _),
    fun d => single_mem_chainPiece _ _ _ _ 1 (by decide +kernel) (by decide +kernel)
      (circleGen_mem _ d)⟩

/-- Value. On the positive kink the chain `1` at the first vertex has bidegree `(0, 3)` and at
the second vertex bidegree `(1, 3)`. -/
theorem chainPiece_kink :
    single kinkEdge₁.source 1 ∈ chainPiece ℤ Example.kink Example.kinkOrientation 0 3 ∧
    single kinkEdge₁.target 1 ∈ chainPiece ℤ Example.kink Example.kinkOrientation 1 3 :=
  ⟨single_mem_chainPiece _ _ _ _ 0 (by decide +kernel) (by decide +kernel) (one_mem_exterior _),
    single_mem_chainPiece _ _ _ _ 0 (by decide +kernel) (by decide +kernel) (one_mem_exterior _)⟩

/-- Non-example. On the negative kink the unit at the second vertex has bidegree neither
`(0, -1)` nor `(1, 2)`. -/
theorem not_mem_chainPiece_kinkNeg :
    single kinkEdge₀.target 1 ∉ chainPiece ℤ Example.kinkNeg Example.kinkNegOrientation 0 (-1) ∧
      single kinkEdge₀.target 1 ∉ chainPiece ℤ Example.kinkNeg Example.kinkNegOrientation 1 2 := by
  have hI : ((Finset.univ.filter fun c => kinkEdge₀.target c = true).card : ℤ) -
      (Finset.univ.filter fun c => Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card =
      0 := by decide +kernel
  have hJ : (Fintype.card (Example.kinkNeg.Circle kinkEdge₀.target) : ℤ) +
      (Finset.univ.filter fun c => kinkEdge₀.target c = true).card +
      (Finset.univ.filter fun c => Example.kinkNeg.sign Example.kinkNegOrientation c = 1).card -
      2 * (Finset.univ.filter fun c =>
        Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card = 1 := by decide +kernel
  constructor <;> intro h <;> have h := (mem_chainPiece_iff _ _ _ _).1 h kinkEdge₀.target <;>
    rw [(single_apply kinkEdge₀.target kinkEdge₀.target _).1] at h
  · have h0 : (1 : CircleExterior ℤ Example.kinkNeg kinkEdge₀.target) ∈
        LinearMap.ker (ExteriorAlgebra.algebraMapInv.toLinearMap) := by
      refine mem_of_mem_biSup h fun k hk x hx => ?_
      exact algebraMapInv_eq_zero (by rintro rfl; omega) hx
    simp at h0
  · have h0 : (1 : CircleExterior ℤ Example.kinkNeg kinkEdge₀.target) ∈
        (⊥ : Submodule ℤ _) := by
      exact mem_of_mem_biSup h fun k hk => absurd hk.1 (by omega)
    exact one_ne_zero ((Submodule.mem_bot ℤ).1 h0)

/-- A chain of the piece is zero at a vertex of another height. -/
theorem apply_eq_zero_of_height {R : Type} [CommRing R] {D : PD} {o : D.Orientation} {i j : ℤ}
    {x : ChainGroup R D} (hx : x ∈ chainPiece R D o i j) (s : D.State)
    (hs : ((Finset.univ.filter fun c => s c = true).card : ℤ) -
      (Finset.univ.filter fun c => D.sign o c = -1).card ≠ i) : x s = 0 :=
  (Submodule.mem_bot R).1
    (mem_of_mem_biSup ((mem_chainPiece_iff o i j x).1 hx s) fun _ hk => absurd hk.1 hs)

/-- The vertices of the kink. -/
theorem state_kinkNeg (s : Example.kinkNeg.State) : s = kinkEdge₀.source ∨ s = kinkEdge₀.target := by
  revert s
  decide +kernel

/-- Value. On the negative kink `Kh'` vanishes in bidegree `(-1, -1)`: the only chains there are
the multiples of `1` at the first vertex, and none but zero is a cycle. -/
theorem subsingleton_homology_kinkNeg (ε : Edge Example.kinkNeg → ℤˣ) :
    Subsingleton (homology ℤ Example.kinkNeg Example.kinkNegOrientation
      (fun _ => false : Arrows Example.kinkNeg) ε (-1) (-1)) := by
  refine Submodule.Quotient.subsingleton_iff.2 (Submodule.eq_top_iff'.2 fun ⟨x, hx⟩ => ?_)
  rw [Submodule.mem_comap]
  suffices x = 0 by simp [this]
  have hI : ((Finset.univ.filter fun c => kinkEdge₀.target c = true).card : ℤ) -
      (Finset.univ.filter fun c => Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card ≠
      -1 := by decide +kernel
  have hJ : (Fintype.card (Example.kinkNeg.Circle kinkEdge₀.source) : ℤ) +
      (Finset.univ.filter fun c => kinkEdge₀.source c = true).card +
      (Finset.univ.filter fun c => Example.kinkNeg.sign Example.kinkNegOrientation c = 1).card -
      2 * (Finset.univ.filter fun c =>
        Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card = -1 := by decide +kernel
  have ht : x kinkEdge₀.target = 0 := apply_eq_zero_of_height hx.2 _ hI
  obtain ⟨r, hr⟩ : ∃ r : ℤ, x kinkEdge₀.source = algebraMap ℤ _ r := by
    have h := (mem_chainPiece_iff _ _ _ _).1 hx.2 kinkEdge₀.source
    have h0 : x kinkEdge₀.source ∈ (1 : Submodule ℤ (CircleExterior ℤ _ _)) := by
      refine mem_of_mem_biSup h fun k hk => ?_
      have : k = 0 := by omega
      subst this
      rw [ExteriorAlgebra.exteriorPower, pow_zero]
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 h0
    exact ⟨r, hr.symm⟩
  have hd : (ε kinkEdge₀ : ℤ) •
      edgeMap ℤ (fun _ => false : Arrows Example.kinkNeg) kinkEdge₀ (x kinkEdge₀.source) = 0 := by
    have h := congrFun ((differential_kinkNeg _ ε x).symm.trans hx.1) kinkEdge₀.target
    simpa [Pi.single_eq_same] using h
  have hr0 : r = 0 := by
    rw [hr, Algebra.algebraMap_eq_smul_one, map_zsmul, edgeMap_kinkNeg.1] at hd
    by_contra hne
    rw [circleGen, circleGen, ← map_sub, ← map_zsmul, ← map_zsmul,
      ExteriorAlgebra.ι_eq_zero_iff] at hd
    have h1 := DFunLike.congr_fun hd
      (Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 1))
    have hne' : Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 3) ≠
        Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 1) := by decide +kernel
    simp [Finsupp.single_eq_of_ne hne'.symm, Units.ne_zero, hne] at h1
  funext s
  rcases state_kinkNeg s with rfl | rfl
  · rw [hr, hr0, map_zero]; rfl
  · exact ht

/-- A chain at the last vertex of a kink is a cycle. -/
theorem single_target_mem_ker (a : Arrows Example.kinkNeg) (ε : Edge Example.kinkNeg → ℤˣ)
    (x : CircleExterior ℤ Example.kinkNeg kinkEdge₀.target) :
    differential ℤ a ε (single kinkEdge₀.target x) = 0 := by
  rw [differential_kinkNeg,
    (single_apply kinkEdge₀.target kinkEdge₀.source x).2 (by decide +kernel), map_zero]
  simp [single]

/-- Value. On the negative kink, a diagram of the unknot, `Kh'` is not zero in bidegree
`(0, 1)`. -/
theorem nontrivial_homology_kinkNeg (ε : Edge Example.kinkNeg → ℤˣ) :
    Nontrivial (homology ℤ Example.kinkNeg Example.kinkNegOrientation
      (fun _ => false : Arrows Example.kinkNeg) ε 0 1) := by
  refine Submodule.Quotient.nontrivial_iff.2 fun htop => ?_
  have hx : (⟨single kinkEdge₀.target 1, single_target_mem_ker _ ε _, chainPiece_kinkNeg.2.1⟩ :
      ↥(LinearMap.ker (differential ℤ (fun _ => false : Arrows Example.kinkNeg) ε) ⊓
        chainPiece ℤ Example.kinkNeg Example.kinkNegOrientation 0 1)) ∈ (⊤ : Submodule ℤ _) :=
    trivial
  rw [← htop] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have hs : y kinkEdge₀.source = 0 := by
    have hI : ((Finset.univ.filter fun c => kinkEdge₀.source c = true).card : ℤ) -
        (Finset.univ.filter fun c => Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card =
        -1 := by decide +kernel
    have hJ : (Fintype.card (Example.kinkNeg.Circle kinkEdge₀.source) : ℤ) +
        (Finset.univ.filter fun c => kinkEdge₀.source c = true).card +
        (Finset.univ.filter fun c => Example.kinkNeg.sign Example.kinkNegOrientation c = 1).card -
        2 * (Finset.univ.filter fun c =>
          Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card = -1 := by decide +kernel
    exact (Submodule.mem_bot ℤ).1 (mem_of_mem_biSup
      ((mem_chainPiece_iff _ _ _ _).1 hy kinkEdge₀.source) fun k hk => absurd hk.2 (by omega))
  have h := congrFun hyx kinkEdge₀.target
  rw [Submodule.subtype_apply, differential_kinkNeg, hs, map_zero] at h
  simp [single] at h

/-- Value. Boundaries are zero in homology: on the negative kink the class of the difference of
the two circles at the second vertex vanishes. -/
theorem class_eq_zero_kinkNeg (ε : Edge Example.kinkNeg → ℤˣ)
    (h : (ε kinkEdge₀ : ℤ) • single kinkEdge₀.target
        (circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 1) -
          circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 3)) ∈
      LinearMap.ker (differential ℤ (fun _ => false : Arrows Example.kinkNeg) ε) ⊓
        chainPiece ℤ Example.kinkNeg Example.kinkNegOrientation 0 (-1)) :
    (Submodule.Quotient.mk ⟨_, h⟩ : homology ℤ Example.kinkNeg Example.kinkNegOrientation
      (fun _ => false : Arrows Example.kinkNeg) ε 0 (-1)) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2
    ⟨single kinkEdge₀.source 1, chainPiece_kinkNeg.1, differential_kinkNeg_one ε⟩

/-- The hypothesis of the last test holds. -/
theorem boundary_mem_kinkNeg (ε : Edge Example.kinkNeg → ℤˣ) :
    (ε kinkEdge₀ : ℤ) • single kinkEdge₀.target
        (circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 1) -
          circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 3)) ∈
      LinearMap.ker (differential ℤ (fun _ => false : Arrows Example.kinkNeg) ε) ⊓
        chainPiece ℤ Example.kinkNeg Example.kinkNegOrientation 0 (-1) := by
  refine Submodule.smul_mem _ _ ⟨single_target_mem_ker _ ε _, ?_⟩
  rw [show single kinkEdge₀.target _ = _ from Pi.single_sub _ _ _]
  exact sub_mem (chainPiece_kinkNeg.2.2 _) (chainPiece_kinkNeg.2.2 _)

/-- Value. On the negative kink `Kh'` is cyclic in bidegree `(0, -1)`: the two circles at the
second vertex differ by a boundary. -/
theorem cyclic_homology_kinkNeg :
    ∃ y : homology ℤ Example.kinkNeg Example.kinkNegOrientation
      (fun _ => false : Arrows Example.kinkNeg) (fun _ => 1) 0 (-1),
      ∀ x, ∃ r : ℤ, x = r • y := by
  set a : Arrows Example.kinkNeg := fun _ => false
  set g₁ := circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 1) with hg₁
  set g₃ := circleGen ℤ Example.kinkNeg kinkEdge₀.target ((0 : Fin 1), 3) with hg₃
  have hmem : ∀ x, x ∈ ⋀[ℤ]^1 (Example.kinkNeg.Circle kinkEdge₀.target →₀ ℤ) →
      single kinkEdge₀.target x ∈ LinearMap.ker (differential ℤ a fun _ => 1) ⊓
        chainPiece ℤ Example.kinkNeg Example.kinkNegOrientation 0 (-1) := fun x hx =>
    ⟨single_target_mem_ker _ _ _,
      single_mem_chainPiece _ _ _ _ 1 (by decide +kernel) (by decide +kernel) hx⟩
  refine ⟨Submodule.Quotient.mk ⟨_, hmem (g₃) (circleGen_mem _ _)⟩, fun x => ?_⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hs : z kinkEdge₀.source = 0 :=
    apply_eq_zero_of_height hz.2 _ (by decide +kernel)
  obtain ⟨α, β, hαβ⟩ : ∃ α β : ℤ, z kinkEdge₀.target = α • g₁ + β • g₃ := by
    have h1 : z kinkEdge₀.target ∈ ⋀[ℤ]^1 (Example.kinkNeg.Circle kinkEdge₀.target →₀ ℤ) :=
      mem_of_mem_biSup ((mem_chainPiece_iff _ _ _ _).1 hz.2 kinkEdge₀.target) fun k hk => by
        have hJ : (Fintype.card (Example.kinkNeg.Circle kinkEdge₀.target) : ℤ) +
            (Finset.univ.filter fun c => kinkEdge₀.target c = true).card +
            (Finset.univ.filter fun c =>
              Example.kinkNeg.sign Example.kinkNegOrientation c = 1).card -
            2 * (Finset.univ.filter fun c =>
              Example.kinkNeg.sign Example.kinkNegOrientation c = -1).card = 1 := by decide +kernel
        rw [show k = 1 by omega]
    rw [ExteriorAlgebra.exteriorPower, pow_one] at h1
    obtain ⟨v, hv⟩ := h1
    rw [← hv]
    clear hv
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add v w hv hw =>
      obtain ⟨α, β, h⟩ := hv
      obtain ⟨α', β', h'⟩ := hw
      exact ⟨α + α', β + β', by rw [map_add, h, h', add_smul, add_smul]; abel⟩
    | single C n =>
      have hC : ∀ C : Example.kinkNeg.Circle kinkEdge₀.target,
          C = Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 1) ∨
            C = Example.kinkNeg.dartCircle kinkEdge₀.target ((0 : Fin 1), 3) := by decide +kernel
      rcases hC C with rfl | rfl
      · exact ⟨n, 0, by
          rw [zero_smul, add_zero, hg₁, circleGen, ← map_zsmul, Finsupp.smul_single_one]⟩
      · exact ⟨0, n, by
          rw [zero_smul, zero_add, hg₃, circleGen, ← map_zsmul, Finsupp.smul_single_one]⟩
  refine ⟨α + β, ?_⟩
  refine ((Submodule.Quotient.eq _).2 ?_).trans (Submodule.Quotient.mk_smul _ _ _)
  rw [Submodule.mem_comap]
  refine ⟨α • single kinkEdge₀.source 1, Submodule.smul_mem _ _ chainPiece_kinkNeg.1, ?_⟩
  rw [map_zsmul, differential_kinkNeg_one]
  funext s
  rcases state_kinkNeg s with rfl | rfl
  · simp [single, hs, Pi.single_eq_of_ne
      (show kinkEdge₀.source ≠ kinkEdge₀.target by decide +kernel)]
  · simp only [Submodule.subtype_apply, SetLike.val_smul, Submodule.coe_sub, Pi.sub_apply,
      Pi.smul_apply, single, Pi.single_eq_same, hαβ, ← hg₁, ← hg₃, Units.val_one, one_smul]
    simp only [smul_sub, add_smul]
    abel

/-- The kink with one positive crossing has one edge. -/
theorem edge_kink (e : Edge Example.kink) : e = kinkEdge₁ := by
  revert e
  decide +kernel

/-- Value. On the positive kink, a diagram of the unknot, `Kh'` vanishes in bidegree `(1, 3)`: the
unit at the second vertex, which spans the chains there, is the boundary of the unit at the
first. -/
theorem subsingleton_homology_kink (a : Arrows Example.kink) (ε : Edge Example.kink → ℤˣ) :
    Subsingleton (homology ℤ Example.kink Example.kinkOrientation a ε 1 3) := by
  refine Submodule.Quotient.subsingleton_iff.2 (Submodule.eq_top_iff'.2 fun ⟨x, hx⟩ => ?_)
  rw [Submodule.mem_comap]
  have hI : ((Finset.univ.filter fun c => kinkEdge₁.source c = true).card : ℤ) -
      (Finset.univ.filter fun c => Example.kink.sign Example.kinkOrientation c = -1).card ≠ 1 := by
    decide +kernel
  have hJ : (Fintype.card (Example.kink.Circle kinkEdge₁.target) : ℤ) +
      (Finset.univ.filter fun c => kinkEdge₁.target c = true).card +
      (Finset.univ.filter fun c => Example.kink.sign Example.kinkOrientation c = 1).card -
      2 * (Finset.univ.filter fun c =>
        Example.kink.sign Example.kinkOrientation c = -1).card = 3 := by decide +kernel
  have hs : x kinkEdge₁.source = 0 := apply_eq_zero_of_height hx.2 _ hI
  obtain ⟨r, hr⟩ : ∃ r : ℤ, x kinkEdge₁.target = r • 1 := by
    have h0 : x kinkEdge₁.target ∈ (1 : Submodule ℤ (CircleExterior ℤ _ _)) := by
      refine mem_of_mem_biSup ((mem_chainPiece_iff _ _ _ _).1 hx.2 kinkEdge₁.target)
        fun k hk => ?_
      have : k = 0 := by omega
      subst this
      rw [ExteriorAlgebra.exteriorPower, pow_zero]
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 h0
    exact ⟨r, by rw [← hr, Algebra.algebraMap_eq_smul_one]⟩
  have hm : ((ε kinkEdge₁ : ℤ) * r) • single kinkEdge₁.source (1 : CircleExterior ℤ Example.kink kinkEdge₁.source) ∈
      chainPiece ℤ Example.kink Example.kinkOrientation (1 - 1) 3 :=
    Submodule.smul_mem _ _ chainPiece_kink.1
  refine ⟨_, hm, ?_⟩
  have hd : differential ℤ a ε (single kinkEdge₁.source 1) =
      (ε kinkEdge₁ : ℤ) • single kinkEdge₁.target 1 := by
    simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_eq_single kinkEdge₁ (fun e _ h => absurd (edge_kink e) h)
      (fun h => absurd (Finset.mem_univ _) h)]
    have he : edgeHom ℤ a kinkEdge₁ (single kinkEdge₁.source 1) = single kinkEdge₁.target 1 := by
      show single kinkEdge₁.target (edgeMap ℤ a kinkEdge₁
        (single kinkEdge₁.source 1 kinkEdge₁.source)) = _
      rw [(single_apply kinkEdge₁.source kinkEdge₁.source _).1, edgeMap_kink]
    rw [he, Int.cast_id]
  rw [map_zsmul, hd, smul_smul, Submodule.subtype_apply]
  have hu : (ε kinkEdge₁ : ℤ) * r * (ε kinkEdge₁ : ℤ) = r := by
    rcases Int.units_eq_one_or (ε kinkEdge₁) with h | h <;> simp [h]
  rw [hu]
  funext s
  have hs' : s = kinkEdge₁.source ∨ s = kinkEdge₁.target := by
    revert s
    decide +kernel
  rcases hs' with rfl | rfl
  · show r • single kinkEdge₁.target 1 kinkEdge₁.source = x kinkEdge₁.source
    rw [(single_apply kinkEdge₁.target kinkEdge₁.source _).2 (by decide +kernel), smul_zero, hs]
  · show r • single kinkEdge₁.target 1 kinkEdge₁.target = x kinkEdge₁.target
    rw [(single_apply kinkEdge₁.target kinkEdge₁.target _).1, hr]

/-- Property. The differential has bidegree `(1, 0)`. -/
theorem map_differential_le {R : Type} [CommRing R] {D : PD} (o : D.Orientation) (a : Arrows D)
    (ε : Edge D → ℤˣ) (i j : ℤ) :
    (chainPiece R D o i j).map (differential R a ε) ≤ chainPiece R D o (i + 1) j :=
  KhovanovOdd.map_differential_chainPiece_le o a ε i j

/-- Property. For signs that make every square face anticommute the differential squares to zero. -/
theorem differential_comp_self {D : PD} {a : Arrows D} {ε : Edge D → ℤˣ}
    (h : IsAnticommuting a ε) : differential ℤ a ε ∘ₗ differential ℤ a ε = 0 :=
  KhovanovOdd.differential_comp_differential h

/-- Property. For every diagram and all arrows, some signs make the differential square to
zero. -/
theorem exists_differential_comp_self {D : PD} (a : Arrows D) :
    ∃ ε : Edge D → ℤˣ, differential ℤ a ε ∘ₗ differential ℤ a ε = 0 := by
  obtain ⟨ε, h⟩ := exists_isTypeXAssignment a
  exact ⟨ε, differential_comp_self
    (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment (Or.inl h))⟩

/-- Property. The two signed composites around a face are the component of the square of the
differential from the first corner to the last one, so the differential squares to zero exactly
when the signs make every face anticommute. -/
theorem differential_comp_self_iff {D : PD} (a : Arrows D) (ε : Edge D → ℤˣ) :
    differential ℤ a ε ∘ₗ differential ℤ a ε = 0 ↔ IsAnticommuting a ε := by
  classical
  refine ⟨fun h f => ?_, differential_comp_self⟩
  refine LinearMap.ext fun x => ?_
  set t := f.edge₂.target with ht
  have t₄ : f.edge₄.target = t :=
    show Function.update (Function.update f.source f.snd true) f.fst true =
        Function.update (Function.update f.source f.fst true) f.snd true from
      Function.update_comm f.fst_ne_snd.symm _ _ _
  have h0 := congrFun (LinearMap.congr_fun h (single f.source (x f.source))) t
  have hexp : (differential ℤ a ε ∘ₗ differential ℤ a ε) (single f.source (x f.source)) t =
      ∑ p : Edge D × Edge D, ((ε p.1 : ℤ) * (ε p.2 : ℤ)) •
        (edgeHom ℤ a p.2 (edgeHom ℤ a p.1 (single f.source (x f.source)))) t := by
    rw [Fintype.sum_prod_type]
    simp only [differential, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Int.cast_id, Finset.smul_sum, smul_smul]
  have hp : ∀ p : Edge D × Edge D,
      (edgeHom ℤ a p.2 (edgeHom ℤ a p.1 (single f.source (x f.source)))) t ≠ 0 →
        p = (f.edge₁, f.edge₂) ∨ p = (f.edge₃, f.edge₄) := by
    rintro ⟨e, e'⟩ hne
    have hs : e.source = f.source := by
      by_contra hs
      refine hne ?_
      have : edgeHom ℤ a e (single f.source (x f.source)) = 0 := by
        simp [edgeHom, single, Pi.single_eq_of_ne hs]
      simp [this]
    have hm : e.target = e'.source := by
      by_contra hm
      exact hne (congrFun (LinearMap.congr_fun (KhovanovOdd.edgeHom_comp_of_ne a hm) _) t)
    have hT : e'.target = t := by
      by_contra hT
      exact hne (by simp [edgeHom, Pi.single_eq_of_ne (Ne.symm hT)])
    have hc : e.crossing = f.fst ∨ e.crossing = f.snd := by
      by_contra hcon
      rw [not_or] at hcon
      have h1 : t e.crossing = true := by
        rw [← hT, Edge.target]
        rcases eq_or_ne e'.crossing e.crossing with he | he
        · rw [← he, Function.update_self]
        · rw [Function.update_of_ne he.symm]
          exact (congrFun hm e.crossing).symm.trans (Function.update_self ..)
      have h2 : t e.crossing = false := by
        simp only [ht, Face.edge₂, Edge.target]
        rw [Function.update_of_ne hcon.2, Function.update_of_ne hcon.1, ← hs]
        exact e.2
      exact Bool.noConfusion (h1.symm.trans h2)
    -- the second edge starts at the middle vertex and changes the other crossing
    have snd_edge : ∀ d d' : Edge D, e = d → d.target = d'.source → d'.target = t → e' = d' := by
      intro d d' he hd hd'
      subst he
      have hc' : e'.crossing = d'.crossing := by
        by_contra hne'
        have h1 := congrFun (hT.trans hd'.symm) e'.crossing
        rw [Edge.target, Function.update_self, Edge.target, Function.update_of_ne hne'] at h1
        exact Bool.noConfusion (h1.trans ((congrFun (hd.symm.trans hm) e'.crossing).trans e'.2))
      exact Subtype.ext (Prod.ext (hm.symm.trans hd) hc')
    rcases hc with hc | hc
    · have he : e = f.edge₁ := Subtype.ext (Prod.ext hs hc)
      exact Or.inl (Prod.ext he (snd_edge _ f.edge₂ he rfl rfl))
    · have he : e = f.edge₃ := Subtype.ext (Prod.ext hs hc)
      exact Or.inr (Prod.ext he (snd_edge _ f.edge₄ he rfl t₄))
  rw [hexp, Fintype.sum_eq_add (f.edge₁, f.edge₂) (f.edge₃, f.edge₄)
    (fun h => f.fst_ne_snd (congrArg (fun p : Edge D × Edge D => p.1.crossing) h))
    (fun p hpp => by
      by_contra hne
      exact hpp.1 ((hp p fun h => hne (by rw [h, smul_zero])).resolve_right hpp.2))] at h0
  -- the composites live at the last corner and see only the first
  funext v
  rcases eq_or_ne v t with rfl | hv
  · have v₁ : single f.source (x f.source) f.edge₁.source = x f.edge₁.source :=
      Pi.single_eq_same _ _
    have v₃ : single f.source (x f.source) f.edge₃.source = x f.edge₃.source :=
      Pi.single_eq_same _ _
    simp only [edgeHom, LinearMap.comp_apply, LinearMap.coe_proj, Function.eval,
      LinearMap.coe_single, v₁, v₃] at h0
    simpa [Face.path, Face.path', edgeHom, Units.val_mul, smul_smul, mul_assoc] using h0
  · simp [Face.path, Face.path', edgeHom, Pi.single_eq_of_ne (t₄ ▸ hv),
      Pi.single_eq_of_ne (show v ≠ f.edge₂.target from hv)]

/-- Property. The signs of the source are among those allowed: assignments of type X and of type Y
exist for every diagram and all arrows, each makes every face anticommute and so gives a
differential of square zero. -/
theorem typeX_typeY_differential {D : PD} (a : Arrows D) :
    (∃ ε, IsTypeXAssignment a ε) ∧ (∃ ε, IsTypeYAssignment a ε) ∧
      ∀ ε, IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε →
        IsAnticommuting a ε ∧ differential ℤ a ε ∘ₗ differential ℤ a ε = 0 :=
  ⟨exists_isTypeXAssignment a, exists_isTypeYAssignment a, fun _ h =>
    ⟨isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment h,
      differential_comp_self (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment h)⟩⟩

/-- Property. The homology of the differential depends neither on the arrows nor on the signs, as
long as these make every face anticommute; in particular it is the same for assignments of type X
and of type Y. -/
theorem nonempty_homology_equiv_of_anticommuting {R : Type} [CommRing R] {D : PD}
    (o : D.Orientation) {a a' : Arrows D} {ε ε' : Edge D → ℤˣ} (h : IsAnticommuting a ε)
    (h' : IsAnticommuting a' ε') (i j : ℤ) :
    Nonempty (homology R D o a ε i j ≃ₗ[R] homology R D o a' ε' i j) := by
  obtain ⟨k, η, u, hk, e⟩ := exists_pointHomology_of_isAnticommuting R o a ε h
  obtain ⟨k', η', u', hk', e'⟩ := exists_pointHomology_of_isAnticommuting R o a' ε' h'
  obtain ⟨e⟩ := e i j
  obtain ⟨e'⟩ := e' i j
  obtain ⟨m⟩ := KhovanovOdd.nonempty_pointHomology_equiv R hk hk' u u' _ _
  exact ⟨(e.trans m).trans e'.symm⟩

/-- Property. For any two arrows and any assignments of either type on them the homology is the
same. -/
theorem nonempty_homology_equiv_typeX_typeY {D : PD} (o : D.Orientation) (a a' : Arrows D)
    (ε ε' : Edge D → ℤˣ) (h : IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε)
    (h' : IsTypeXAssignment a' ε' ∨ IsTypeYAssignment a' ε') (i j : ℤ) :
    Nonempty (homology ℤ D o a ε i j ≃ₗ[ℤ] homology ℤ D o a' ε' i j) :=
  nonempty_homology_equiv_of_anticommuting o
    (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment h)
    (isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment h') i j

/-- Value. Where two edges start, the differential is the sum of both: on the Hopf diagram the
unit at the first vertex goes to the two units at the vertices of height one, each with the sign
of its edge. -/
theorem differential_hopf_one (a : Arrows Example.hopf) (ε : Edge Example.hopf → ℤˣ) :
    let e₁ : Edge Example.hopf := ⟨(fun _ => false, (0 : Fin 2)), rfl⟩
    let e₂ : Edge Example.hopf := ⟨(fun _ => false, (1 : Fin 2)), rfl⟩
    differential ℤ a ε (single (fun _ => false) 1) =
      (ε e₁ : ℤ) • single e₁.target 1 + (ε e₂ : ℤ) • single e₂.target 1 := by
  intro e₁ e₂
  rw [differential_single]
  rw [Finset.sum_eq_add e₁ e₂ (by decide +kernel) (fun e _ he => ?_)
    (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
  · have h1 : (single (fun _ => false) 1 : (ChainGroup ℤ Example.hopf)) e₁.source = 1 :=
      Pi.single_eq_same _ _
    rw [h1, (edgeMap_merge a e₁ (by decide +kernel)).2.1,
      (edgeMap_merge a e₂ (by decide +kernel)).2.1, Int.cast_id, Int.cast_id]
  · have hs : e.source ≠ fun _ => false := by
      revert e
      decide +kernel
    rw [(single_apply _ e.source (1 : CircleExterior ℤ Example.hopf fun _ => false)).2 hs]
    simp [single]

section Circle

variable (R : Type) [CommRing R] (dir : Fin 1 → Bool)

/-- The orientation of the circle. -/
abbrev circleOrientation : Example.unknot.Orientation := Example.unlinkOrientation 1 dir

/-- The only state of the circle. -/
abbrev emptyState : Example.unknot.State := fun c => c.elim0

/-- Without crossings the differential is zero. -/
theorem differential_circle (a : Arrows Example.unknot) (ε : Edge Example.unknot → ℤˣ) :
    differential R a ε = 0 :=
  Finset.sum_eq_zero fun e _ => e.1.2.elim0

/-- The circle has one circle. -/
theorem card_circle (s : Example.unknot.State) : Fintype.card (Example.unknot.Circle s) = 1 := by
  revert s
  decide +kernel

/-- The exterior powers on one circle: one copy of `R` in the degrees `0` and `1`, zero above. -/
theorem nonempty_exteriorPower_circle_equiv (s : Example.unknot.State) (k : ℕ) :
    Nonempty (⋀[R]^k (Example.unknot.Circle s →₀ R) ≃ₗ[R] (Fin (Nat.choose 1 k) → R)) := by
  classical
  let b : Module.Basis (Fin 1) R (Example.unknot.Circle s →₀ R) :=
    (Finsupp.basisSingleOne).reindex (Fintype.equivFinOfCardEq (card_circle s))
  have e : Fintype.card (Set.powersetCard (Fin 1) k) = Nat.choose 1 k := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
  exact ⟨((b.exteriorPower (n := k)).reindex (Fintype.equivFinOfCardEq e)).equivFun⟩

/-- A chain of the circle has bidegree `(i, j)` exactly when its value is a wedge of `k` circles
with `i = 0` and `j = 1 - 2 k`. -/
theorem chainPiece_circle (i j : ℤ) :
    chainPiece R Example.unknot (circleOrientation dir) i j =
      Submodule.pi Set.univ fun s =>
        ⨆ (k : ℕ) (_ : i = 0 ∧ j = 1 - 2 * k), ⋀[R]^k (Example.unknot.Circle s →₀ R) := by
  have hF : ∀ q : Example.unknot.Crossing → Prop, [DecidablePred q] → Finset.univ.filter q = ∅ :=
    fun q _ => Finset.eq_empty_of_forall_notMem fun c => c.elim0
  unfold chainPiece
  simp only [hF, Finset.card_empty, Nat.cast_zero, sub_zero, mul_zero, add_zero, card_circle]
  refine congrArg _ (funext fun s => iSup_congr fun k => iSup_congr_Prop ?_ fun _ => rfl)
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁.symm, h₂.symm⟩

/-- Value. Every bidegree other than `(0, 1)` and `(0, -1)` is zero. -/
theorem subsingleton_homology_circle (a : Arrows Example.unknot) (ε : Edge Example.unknot → ℤˣ)
    {i j : ℤ} (h : ¬ (i = 0 ∧ (j = 1 ∨ j = -1))) :
    Subsingleton (homology R Example.unknot (circleOrientation dir) a ε i j) := by
  have hz : chainPiece R Example.unknot (circleOrientation dir) i j = ⊥ := by
    rw [chainPiece_circle, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    funext s
    have hb : (⨆ (k : ℕ) (_ : i = 0 ∧ j = 1 - 2 * (k : ℤ)),
        ⋀[R]^k (Example.unknot.Circle s →₀ R)) ≤ ⊥ := by
      refine iSup₂_le fun k hk => ?_
      obtain rfl | rfl | hk' := show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega
      · exact absurd ⟨hk.1, Or.inl (by simpa using hk.2)⟩ h
      · exact absurd ⟨hk.1, Or.inr (by simpa using hk.2)⟩ h
      · obtain ⟨e⟩ := nonempty_exteriorPower_circle_equiv R s k
        have : IsEmpty (Fin (Nat.choose 1 k)) := by
          rw [Nat.choose_eq_zero_of_lt (by omega)]
          infer_instance
        intro x hx
        rw [Submodule.mem_bot]
        exact congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨x, hx⟩) (e 0)))
    exact (Submodule.mem_bot R).1 (hb (hx s (Set.mem_univ s)))
  have : Subsingleton ↥(LinearMap.ker (differential R a ε) ⊓
      chainPiece R Example.unknot (circleOrientation dir) i j) := by
    rw [hz, inf_bot_eq]
    infer_instance
  unfold homology
  infer_instance

/-- Value. In the bidegrees `(0, 1)` and `(0, -1)` the homology of the circle is `R`. -/
theorem nonempty_homology_circle_equiv (a : Arrows Example.unknot)
    (ε : Edge Example.unknot → ℤˣ) (k : Fin 2) :
    Nonempty (homology R Example.unknot (circleOrientation dir) a ε 0 (1 - 2 * (k : ℤ)) ≃ₗ[R]
      R) := by
  classical
  obtain ⟨e⟩ := nonempty_exteriorPower_circle_equiv R emptyState k
  have hP : chainPiece R Example.unknot (circleOrientation dir) 0 (1 - 2 * (k : ℤ)) =
      (⋀[R]^(k : ℕ) (Example.unknot.Circle emptyState →₀ R)).comap (LinearMap.proj emptyState) := by
    rw [chainPiece_circle]
    ext x
    have key : (⨆ (l : ℕ) (_ : (0 : ℤ) = 0 ∧ 1 - 2 * ((k : ℕ) : ℤ) = 1 - 2 * (l : ℤ)),
        ⋀[R]^l (Example.unknot.Circle emptyState →₀ R)) = ⋀[R]^(k : ℕ) _ :=
      le_antisymm (iSup₂_le fun l hl => by rw [show l = (k : ℕ) by omega])
        (le_iSup₂_of_le (k : ℕ) ⟨rfl, rfl⟩ le_rfl)
    refine ⟨fun h => key.le (h emptyState (Set.mem_univ _)), fun h s _ => ?_⟩
    obtain rfl : emptyState = s := funext fun c => c.elim0
    exact key.ge h
  let P := chainPiece R Example.unknot (circleOrientation dir) 0 (1 - 2 * (k : ℤ))
  have hZ : LinearMap.ker (differential R a ε) ⊓ P = P := by
    rw [differential_circle, LinearMap.ker_zero, top_inf_eq]
  have hB : ((chainPiece R Example.unknot (circleOrientation dir) (0 - 1)
      (1 - 2 * (k : ℤ))).map (differential R a ε)).comap
        (LinearMap.ker (differential R a ε) ⊓ P).subtype = ⊥ := by
    rw [differential_circle, Submodule.map_zero, Submodule.comap_bot, Submodule.ker_subtype]
  let proj : P ≃ₗ[R] ⋀[R]^(k : ℕ) (Example.unknot.Circle emptyState →₀ R) :=
    LinearEquiv.ofLinearMap
      ((LinearMap.proj emptyState ∘ₗ P.subtype).codRestrict _ fun x => hP.le x.2)
      ((LinearMap.single R (CircleExterior R Example.unknot) emptyState ∘ₗ
        Submodule.subtype _).codRestrict P fun x => hP.ge (by simp))
      (LinearMap.ext fun x => Subtype.ext (Pi.single_eq_same (M := fun t => CircleExterior R Example.unknot t) emptyState x.1))
      (LinearMap.ext fun x => Subtype.ext (funext fun s => by
        obtain rfl : emptyState = s := funext fun c => c.elim0
        exact Pi.single_eq_same emptyState _))
  refine ⟨Submodule.quotEquivOfEqBot _ hB ≪≫ₗ LinearEquiv.ofEq _ _ hZ ≪≫ₗ proj ≪≫ₗ e ≪≫ₗ
    ?_⟩
  rw [show Nat.choose 1 (k : ℕ) = 1 by fin_cases k <;> rfl]
  exact LinearEquiv.funUnique (Fin 1) R R

end Circle

/-- The diagram with two curls that both merge. -/
abbrev mergePair : PD := (Example.twoCrossingUnknot.crossingChange (0 : Fin 2)).mirror

/-- The square of the two merging curls. -/
def mergeFace : Face mergePair :=
  ⟨fun _ => false, (0 : Fin 2), (1 : Fin 2), show (0 : Fin 2) < 1 by decide, rfl, rfl⟩

/-- Value. With all signs `1`, the two merging curls have a differential whose square is twice
the composite of the two merges, and so is not zero. -/
theorem differential_sq_mergePair_ne (a : Arrows mergePair) :
    differential ℤ a (fun _ => 1) ∘ₗ differential ℤ a (fun _ => 1) ≠ 0 := by
  have hsum : differential ℤ a (fun _ => 1) ∘ₗ differential ℤ a (fun _ => 1) =
      mergeFace.path ℤ a + mergeFace.path' ℤ a := by
    have hu : (Finset.univ : Finset (Edge mergePair)) =
        {mergeFace.edge₁, mergeFace.edge₂, mergeFace.edge₃, mergeFace.edge₄} := by
      decide +kernel
    have hne : ∀ e e' : Edge mergePair, e.target ≠ e'.source →
        edgeHom ℤ a e' ∘ₗ edgeHom ℤ a e = 0 := fun e e' =>
      KhovanovOdd.edgeHom_comp_of_ne a
    simp only [differential, Units.val_one, Int.cast_one, one_smul, hu]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair]
    · simp only [LinearMap.add_comp, LinearMap.comp_add, Face.path, Face.path']
      simp (disch := decide +kernel) only [hne, add_zero, zero_add]
    all_goals decide +kernel
  have h := face_merge_merge (R := ℤ) (a := a) (f := mergeFace) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro h0
  have h2 : (2 : ℤ) • mergeFace.path ℤ a = 0 := by
    rw [two_smul]
    nth_rw 2 [h.2]
    rw [one_smul, ← hsum, h0]
  exact absurd (h.1 2 h2) two_ne_zero

end HomologySanity

end OddKhovanov

end

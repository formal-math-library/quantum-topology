/-
Lemmas only: the homology of a sum of scalars times square-zero operators with partners.
-/
import Canon.Lemmas.Dowlin.PairFactorisation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Koszul differentials with partners in characteristic two

Over a ring in which `2 = 0` let commuting operators `A e` of square zero have partners `w e`, so
that `A e w f + w f A e` is `1` for `e = f` and `0` otherwise, and let the scalars `c e` be
regular one after the other.  Then the homology of `∑ e, c e • A e` is free over the quotient by
the ideal of the `c e`, on a basis of the common kernel of the `A e`
(`FarFloer.KhovanovRank.hasFreeHomology_sum_smul`).  For constant matrices over a field this
common kernel is free (`FarFloer.KhovanovRank.exists_basis_common_kernel`).

## Main declarations

* `FarFloer.KhovanovRank.HasFreeHomology`: cycles form a basis of the homology over `R ⧸ P`.
* `FarFloer.KhovanovRank.HasFreeHomology.of_homotopyEquivalence`: its invariance.
-/

open Finset
open scoped Matrix

namespace FarFloer.KhovanovRank

variable {R : Type*} [CommRing R] {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {ι : Type*} [Fintype ι]

/-- The cycles `g` in the submodule `N` form a basis over `R ⧸ P` of the homology of `d` on
`N`. -/
structure HasFreeHomologyOn (d : M →ₗ[R] M) (N : Submodule R M) (P : Ideal R) (g : ι → M) :
    Prop where
  /-- The vectors lie in the submodule. -/
  mem : ∀ i, g i ∈ N
  /-- They are cycles. -/
  cycle : ∀ i, d (g i) = 0
  /-- They generate the homology. -/
  gen : ∀ v ∈ N, d v = 0 → ∃ r : ι → R, ∃ u ∈ N, v = ∑ i, r i • g i + d u
  /-- Exactly the combinations with coefficients in `P` are boundaries. -/
  boundary_iff : ∀ r : ι → R, (∃ u ∈ N, ∑ i, r i • g i = d u) ↔ ∀ i, r i ∈ P

/-- The cycles `g` form a basis over `R ⧸ P` of the homology of `d`. -/
structure HasFreeHomology (d : M →ₗ[R] M) (P : Ideal R) (g : ι → M) : Prop where
  /-- They are cycles. -/
  cycle : ∀ i, d (g i) = 0
  /-- They generate the homology. -/
  gen : ∀ v, d v = 0 → ∃ r : ι → R, v - ∑ i, r i • g i ∈ LinearMap.range d
  /-- Exactly the combinations with coefficients in `P` are boundaries. -/
  boundary_iff : ∀ r : ι → R, ∑ i, r i • g i ∈ LinearMap.range d ↔ ∀ i, r i ∈ P

/-- Free homology on the whole module. -/
theorem HasFreeHomologyOn.hasFreeHomology {d : M →ₗ[R] M} {P : Ideal R} {g : ι → M}
    (h : HasFreeHomologyOn d ⊤ P g) : HasFreeHomology d P g where
  cycle := h.cycle
  gen v hv := by
    obtain ⟨r, u, -, hu⟩ := h.gen v trivial hv
    exact ⟨r, u, by rw [hu, add_sub_cancel_left]⟩
  boundary_iff r :=
    ⟨fun ⟨u, hu⟩ => (h.boundary_iff r).1 ⟨u, trivial, hu.symm⟩,
      fun hr => ⟨_, ((h.boundary_iff r).2 hr).choose_spec.2.symm⟩⟩

/-- **Free homology passes along homotopy equivalences.** -/
theorem HasFreeHomology.of_homotopyEquivalence {d : M →ₗ[R] M} {d' : M' →ₗ[R] M'} {P : Ideal R}
    {g : ι → M} (h : HasFreeHomology d P g) (e : d.HomotopyEquivalence d') :
    HasFreeHomology d' P fun i => e.toMap (g i) where
  cycle i := by rw [e.toMap_comm, h.cycle, map_zero]
  gen v hv := by
    obtain ⟨r, u, hu⟩ := h.gen (e.invMap v) (by rw [e.invMap_comm, hv, map_zero])
    refine ⟨r, e.toMap u - e.homotopy' v, ?_⟩
    have h1 := e.toMap_invMap v
    rw [hv, map_zero, add_zero] at h1
    have h2 := congrArg e.toMap hu
    rw [← e.toMap_comm, map_sub, map_sum] at h2
    simp only [map_smul] at h2
    rw [map_sub, h2, h1]
    abel
  boundary_iff r := by
    refine ⟨fun ⟨u, hu⟩ => (h.boundary_iff r).1 ?_, fun hr => ?_⟩
    · have hs : d (∑ i, r i • g i) = 0 := by simp [h.cycle]
      have h1 := e.invMap_toMap (∑ i, r i • g i)
      rw [hs, map_zero, add_zero, map_sum] at h1
      simp only [map_smul] at h1
      rw [← hu, ← e.invMap_comm] at h1
      exact ⟨e.invMap u - e.homotopy (∑ i, r i • g i), by rw [map_sub, h1, add_sub_cancel_right]⟩
    · obtain ⟨u, hu⟩ := (h.boundary_iff r).2 hr
      exact ⟨e.toMap u, by rw [e.toMap_comm, hu, map_sum]; simp⟩

section Step

variable (h2 : (2 : R) = 0)

include h2 in
/-- A vector is its own opposite. -/
theorem neg_eq_self_of_two_eq_zero (v : M) : -v = v := by
  rw [neg_eq_iff_add_eq_zero, ← two_smul R, h2, zero_smul]

variable {d : M →ₗ[R] M} {A w : M →ₗ[R] M} {c : R} {P : Ideal R} {g : ι → M} {N : Submodule R M}

include h2 in
/-- **Elimination of one operator.**  If `A` has square zero and the partner `w`, both commute
with `d`, and `c` is regular modulo `P`, free homology of `d` on the kernel of `A` in `N` gives
free homology of `d + c • A` on `N`. -/
theorem HasFreeHomologyOn.add_operator (hAA : ∀ v, A (A v) = 0) (hAw : ∀ v, A (w v) + w (A v) = v)
    (hdA : ∀ v, d (A v) = A (d v)) (hdw : ∀ v, d (w v) = w (d v)) (hNA : ∀ v ∈ N, A v ∈ N)
    (hNw : ∀ v ∈ N, w v ∈ N) (hc : ∀ r, c * r ∈ P → r ∈ P)
    (h : HasFreeHomologyOn d (N ⊓ LinearMap.ker A) P g) :
    HasFreeHomologyOn (d + c • A) N (P ⊔ Ideal.span {c}) g := by
  have hneg := neg_eq_self_of_two_eq_zero (M := M) h2
  have hAwA : ∀ y, A y = 0 → A (w y) = y := fun y hy => by simpa [hy] using hAw y
  -- the two components of a vector
  have hsplit : ∀ x y, A x = 0 → A y = 0 → x + w y = 0 → x = 0 ∧ y = 0 := by
    intro x y hx hy hxy
    have hy0 : y = 0 := by simpa [hx, hAwA y hy] using congrArg A hxy
    exact ⟨by simpa [hy0] using hxy, hy0⟩
  have hD : ∀ x y, A x = 0 → A y = 0 →
      (d + c • A) (x + w y) = (d x + c • y) + w (d y) := by
    intro x y hx hy
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, hx, hAwA y hy, hdw, smul_zero]
    abel
  have hparts : ∀ v ∈ N, ∃ x y, x ∈ N ⊓ LinearMap.ker A ∧ y ∈ N ⊓ LinearMap.ker A ∧
      v = x + w y := fun v hv =>
    ⟨A (w v), A v, ⟨hNA _ (hNw v hv), hAA _⟩, ⟨hNA v hv, hAA _⟩, (hAw v).symm⟩
  have hA0 : ∀ i, A (g i) = 0 := fun i => (h.mem i).2
  have hAs : ∀ r : ι → R, A (∑ i, r i • g i) = 0 := fun r => by simp [hA0]
  refine ⟨fun i => (h.mem i).1, fun i => by simp [h.cycle, hA0], fun v hv hdv => ?_, fun r => ?_⟩
  · obtain ⟨x, y, hx, hy, rfl⟩ := hparts v hv
    rw [hD x y hx.2 hy.2] at hdv
    obtain ⟨h₁, h₂⟩ := hsplit _ _ (by
      rw [map_add, ← hdA, hx.2, map_smul, hy.2, map_zero, smul_zero, add_zero])
      (by rw [← hdA, hy.2, map_zero]) hdv
    obtain ⟨r, z, hz, hyz⟩ := h.gen y hy h₂
    -- the class of `y` is killed by `c`, so it is zero
    have hr : ∀ i, r i ∈ P := by
      refine fun i => hc _ ((h.boundary_iff fun i => c * r i).1
        ⟨x + c • z, add_mem hx (Submodule.smul_mem _ c hz), ?_⟩ i)
      have hx' : d x = c • y := (eq_neg_of_add_eq_zero_left h₁).trans (hneg _)
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, map_add, map_smul, hx', hyz, smul_add, add_assoc, ← two_smul R, h2,
        zero_smul, add_zero]
    obtain ⟨z₀, hz₀, hz₀'⟩ := (h.boundary_iff r).2 hr
    set z' := z₀ + z
    have hz' : z' ∈ N ⊓ LinearMap.ker A := add_mem hz₀ hz
    have hy' : y = d z' := by rw [hyz, hz₀', map_add]
    obtain ⟨s, u, hu, hxs⟩ := h.gen (x + c • z') (add_mem hx (Submodule.smul_mem _ c hz'))
      (by rw [map_add, map_smul, ← hy', h₁])
    refine ⟨s, u + w z', add_mem hu.1 (hNw _ hz'.1), ?_⟩
    rw [hD u z' hu.2 hz'.2, ← hy', ← add_assoc, ← add_assoc, ← hxs, add_assoc x, ← two_smul R, h2,
      zero_smul, add_zero]
  · constructor
    · rintro ⟨u, hu, hru⟩ i
      obtain ⟨x, y, hx, hy, rfl⟩ := hparts u hu
      rw [hD x y hx.2 hy.2] at hru
      obtain ⟨h₁, h₂⟩ := hsplit (d x + c • y - ∑ i, r i • g i) (d y)
        (by rw [map_sub, map_add, ← hdA, hx.2, map_smul, hy.2, map_zero, smul_zero, hAs, add_zero,
          sub_zero])
        (by rw [← hdA, hy.2, map_zero]) (by rw [hru]; abel)
      obtain ⟨s, z, hz, hyz⟩ := h.gen y hy h₂
      have key : ∀ i, r i - c * s i ∈ P := by
        refine (h.boundary_iff _).1 ⟨x + c • z, add_mem hx (Submodule.smul_mem _ c hz), ?_⟩
        simp_rw [sub_smul, mul_smul]
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← sub_eq_zero.1 h₁, hyz, map_add, map_smul,
          smul_add]
        abel
      have := add_mem (Ideal.mem_sup_left (T := Ideal.span {c}) (key i))
        (Ideal.mem_sup_right (S := P) (Ideal.mul_mem_right (s i) _
          (Ideal.mem_span_singleton_self c)))
      rwa [sub_add_cancel] at this
    · intro hr
      simp only [Submodule.mem_sup, Ideal.mem_span_singleton'] at hr
      choose p hp q hq hpq using hr
      choose s hs using hq
      obtain ⟨u, hu, hu'⟩ := (h.boundary_iff p).2 hp
      have hmem : ∑ i, s i • g i ∈ N ⊓ LinearMap.ker A :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h.mem i)
      refine ⟨u + w (∑ i, s i • g i), add_mem hu.1 (hNw _ hmem.1), ?_⟩
      rw [hD u _ hu.2 hmem.2, show d (∑ i, s i • g i) = 0 by simp [h.cycle], map_zero, add_zero,
        ← hu', Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hpq i, ← hs i, add_smul, mul_comm, mul_smul]

end Step

/-- The operators `A e` commute and have square zero, and `w e` is a partner of `A e`. -/
structure HasPartners {r : ℕ} (A w : Fin r → M →ₗ[R] M) : Prop where
  /-- The operators have square zero. -/
  sq : ∀ e v, A e (A e v) = 0
  /-- The operators commute. -/
  comm : ∀ e f v, A e (A f v) = A f (A e v)
  /-- The operator and its partner anticommute to one. -/
  partner : ∀ e v, A e (w e v) + w e (A e v) = v
  /-- An operator and the partner of another commute. -/
  comm_partner : ∀ e f, e ≠ f → ∀ v, A e (w f v) = w f (A e v)

/-- Free homology of a sum of scalars times operators with partners, on an invariant submodule. -/
theorem hasFreeHomologyOn_sum_smul (h2 : (2 : R) = 0) {g : ι → M} :
    ∀ {r : ℕ} {A w : Fin r → M →ₗ[R] M}, HasPartners A w → ∀ (c : Fin r → R),
      (∀ e f, c e * f ∈ Ideal.span (c '' {j | j < e}) → f ∈ Ideal.span (c '' {j | j < e})) →
      ∀ N : Submodule R M, (∀ e, ∀ v ∈ N, A e v ∈ N) → (∀ e, ∀ v ∈ N, w e v ∈ N) →
      (∀ i, g i ∈ N ∧ ∀ e, A e (g i) = 0) →
      (∀ v ∈ N, (∀ e, A e v = 0) → ∃ s : ι → R, v = ∑ i, s i • g i) →
      (∀ s : ι → R, ∑ i, s i • g i = 0 → s = 0) →
      HasFreeHomologyOn (∑ e, c e • A e) N (Ideal.span (Set.range c)) g
  | 0, A, w, _, c, _, N, _, _, hg, hgen, hind => by
    refine ⟨fun i => (hg i).1, fun i => by simp, fun v hv _ => ?_, fun s => ?_⟩
    · obtain ⟨s, hs⟩ := hgen v hv finZeroElim
      exact ⟨s, 0, zero_mem _, by simpa using hs⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_apply, Set.range_eq_empty,
        Ideal.span_empty, Ideal.mem_bot]
      exact ⟨fun ⟨u, _, hu⟩ => congrFun (hind s hu),
        fun hs => ⟨0, zero_mem _, by simp [hs]⟩⟩
  | r + 1, A, w, h, c, hc, N, hNA, hNw, hg, hgen, hind => by
    have hlt : ∀ e : Fin r, e.castSucc ≠ Fin.last r := fun e => (Fin.castSucc_lt_last e).ne
    have hP : c '' {j | j < Fin.last r} = Set.range (c ∘ Fin.castSucc) := by
      rw [Set.range_comp]
      congr 1
      ext j
      exact ⟨fun hj => ⟨j.castPred (Fin.lt_last_iff_ne_last.1 hj), by simp⟩,
        fun ⟨i, hi⟩ => hi ▸ Fin.castSucc_lt_last i⟩
    have hIH := hasFreeHomologyOn_sum_smul h2 (g := g) (A := A ∘ Fin.castSucc)
      (w := w ∘ Fin.castSucc)
      ⟨fun e => h.sq _, fun e f => h.comm _ _, fun e => h.partner _,
        fun e f hef => h.comm_partner _ _ (by simpa using hef)⟩ (c ∘ Fin.castSucc)
      (fun e f hf => by
        have he : (c ∘ Fin.castSucc) '' {j | j < e} = c '' {j | j < e.castSucc} := by
          rw [Set.image_comp]
          congr 1
          ext j
          refine ⟨fun ⟨i, hi, hij⟩ => hij ▸ Fin.castSucc_lt_castSucc_iff.2 hi, fun hj => ?_⟩
          have hj' : j < Fin.last r := lt_trans hj (Fin.castSucc_lt_last e)
          exact ⟨j.castPred hj'.ne, Fin.castSucc_lt_castSucc_iff.1 (by simpa using hj), by simp⟩
        rw [he] at hf ⊢
        exact hc _ f hf)
      (N ⊓ LinearMap.ker (A (Fin.last r)))
      (fun e v hv => ⟨hNA _ v hv.1,
        show A _ (A e.castSucc v) = 0 by rw [h.comm, show A _ v = 0 from hv.2, map_zero]⟩)
      (fun e v hv => ⟨hNw _ v hv.1, show A _ (w e.castSucc v) = 0 by
        rw [h.comm_partner _ _ (hlt e).symm, show A _ v = 0 from hv.2, map_zero]⟩)
      (fun i => ⟨⟨(hg i).1, (hg i).2 _⟩, fun e => (hg i).2 _⟩)
      (fun v hv h' => hgen v hv.1 (Fin.lastCases hv.2 h')) hind
    have key := hIH.add_operator (A := A (Fin.last r)) (w := w (Fin.last r)) (c := c (Fin.last r))
      h2
      (h.sq _) (h.partner _)
      (fun v => by simp [h.comm (Fin.last r)])
      (fun v => by
        simp only [Function.comp_apply, LinearMap.coe_sum, Finset.sum_apply,
          LinearMap.smul_apply, map_sum, map_smul]
        exact Finset.sum_congr rfl fun e _ => by rw [h.comm_partner _ _ (hlt e)])
      (hNA _) (hNw _) (fun f hf => by
        have := hc (Fin.last r) f
        rw [hP] at this
        exact this hf)
    have hrange : Set.range c = Set.range (c ∘ Fin.castSucc) ∪ {c (Fin.last r)} := by
      ext x
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, Function.comp_apply]
      exact ⟨fun ⟨j, hj⟩ => Fin.lastCases (motive := fun j => c j = x → _)
        (fun e => Or.inr e.symm) (fun i e => Or.inl ⟨i, e⟩) j hj,
        fun hx => hx.elim (fun ⟨i, e⟩ => ⟨_, e⟩) fun e => ⟨_, e.symm⟩⟩
    rwa [hrange, Ideal.span_union, Fin.sum_univ_castSucc]

/-- **The homology of a sum of scalars times operators with partners** is free over the quotient
by the scalars, on a basis of the common kernel of the operators. -/
theorem hasFreeHomology_sum_smul (h2 : (2 : R) = 0) {r : ℕ} {A w : Fin r → M →ₗ[R] M}
    (h : HasPartners A w) (c : Fin r → R)
    (hc : ∀ e f, c e * f ∈ Ideal.span (c '' {j | j < e}) → f ∈ Ideal.span (c '' {j | j < e}))
    {g : ι → M} (hg : ∀ i e, A e (g i) = 0)
    (hgen : ∀ v, (∀ e, A e v = 0) → ∃ s : ι → R, v = ∑ i, s i • g i)
    (hind : ∀ s : ι → R, ∑ i, s i • g i = 0 → s = 0) :
    HasFreeHomology (∑ e, c e • A e) (Ideal.span (Set.range c)) g :=
  (hasFreeHomologyOn_sum_smul h2 h c hc ⊤ (fun _ _ _ => trivial) (fun _ _ _ => trivial)
    (fun i => ⟨trivial, hg i⟩) (fun v _ => hgen v) hind).hasFreeHomology

section Constant

variable {K : Type*} [Field K] [Algebra K R] {B : Type*} [Fintype B] [DecidableEq B]

/-- **The common kernel of constant matrices is free**, on vectors with constant entries. -/
theorem exists_basis_common_kernel {E : Type*} [Fintype E] (T : E → Matrix B B K) :
    ∃ (m : ℕ) (g : Fin m → B → R),
      (∀ i e, (T e).map (algebraMap K R) *ᵥ g i = 0) ∧
      (∀ v : B → R, (∀ e, (T e).map (algebraMap K R) *ᵥ v = 0) →
        ∃ s : Fin m → R, v = ∑ i, s i • g i) ∧
      (∀ s : Fin m → R, ∑ i, s i • g i = 0 → s = 0) ∧
      m = Module.finrank K ↥(⨅ e, LinearMap.ker (Matrix.mulVecLin (T e))) := by
  classical
  let W := ⨅ e, LinearMap.ker (Matrix.mulVecLin (T e))
  let b := Module.finBasis K W
  -- coordinates on the kernel that extend to the whole space
  obtain ⟨p, hp⟩ := (W.subtype).exists_leftInverse_of_injective W.ker_subtype
  obtain ⟨G, hG⟩ : ∃ G : Matrix B (E × B) K, ∀ v : B → K,
      (W.subtype ∘ₗ p) v = v + G *ᵥ fun q => (T q.1 *ᵥ v) q.2 := by
    let S : (B → K) →ₗ[K] (E × B → K) := LinearMap.pi fun q =>
      LinearMap.proj q.2 ∘ₗ Matrix.mulVecLin (T q.1)
    let D : (B → K) →ₗ[K] (B → K) := W.subtype ∘ₗ p - LinearMap.id
    have hker : LinearMap.ker S ≤ LinearMap.ker D := fun v hv => by
      have hvW : v ∈ W := (Submodule.mem_iInf _).2 fun e => funext fun x =>
        congrFun (LinearMap.mem_ker.1 hv) (e, x)
      have := congrArg Subtype.val (LinearMap.congr_fun hp ⟨v, hvW⟩)
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_subtype] at this
      simp [D, this]
    obtain ⟨q, hq⟩ := (LinearMap.range S).subtype.exists_leftInverse_of_injective
      (LinearMap.range S).ker_subtype
    let G₀ : (E × B → K) →ₗ[K] (B → K) :=
      (LinearMap.ker S).liftQ D hker ∘ₗ S.quotKerEquivRange.symm.toLinearMap ∘ₗ q
    refine ⟨LinearMap.toMatrix' G₀, fun v => ?_⟩
    have hqv : q (S v) = ⟨S v, LinearMap.mem_range_self S v⟩ :=
      LinearMap.congr_fun hq ⟨S v, LinearMap.mem_range_self S v⟩
    have : G₀ (S v) = D v := by
      simp only [G₀, LinearMap.comp_apply, LinearEquiv.coe_coe, hqv]
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      rfl
    rw [LinearMap.toMatrix'_mulVec, show (fun q : E × B => (T q.1 *ᵥ v) q.2) = S v from rfl, this]
    simp [D]
  let φ := algebraMap K R
  refine ⟨Module.finrank K W, fun i x => φ ((b i).1 x), fun i e => funext fun x => ?_,
    fun v hv => ?_, fun s hs => funext fun j => ?_, rfl⟩
  · have h0 := congrFun (LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 (b i).2 e)) x
    simpa [Matrix.mulVec, dotProduct, ← map_mul, ← map_sum, φ] using congrArg φ h0
  · refine ⟨fun i => ∑ y, φ (b.repr (p (Pi.single y 1)) i) * v y, funext fun x => ?_⟩
    have hrow : ∀ y : B, ∑ i, b.repr (p (Pi.single y (1 : K))) i * (b i).1 x =
        (Pi.single y 1 : B → K) x + ∑ q, G x q * (T q.1 q.2 y) := fun y => by
      have h1 := congrFun (congrArg Subtype.val (b.sum_repr (p (Pi.single y 1)))) x
      have h2 := congrFun (hG (Pi.single y 1)) x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, LinearMap.comp_apply, Submodule.coe_subtype] at h1 h2
      rw [h1, h2]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hzero : ∑ y, ∑ q, φ (G x q) * φ (T q.1 q.2 y) * v y = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun q _ => ?_
      have h0 : ∑ y, φ (T q.1 q.2 y) * v y = 0 := by
        simpa [Matrix.mulVec, dotProduct, φ] using congrFun (hv q.1) q.2
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, h0, mul_zero]
    calc v x = ∑ y, φ ((Pi.single y 1 : B → K) x) * v y +
          ∑ y, ∑ q, φ (G x q) * φ (T q.1 q.2 y) * v y := by
          rw [hzero, add_zero]
          simp [Pi.single_apply, apply_ite φ]
      _ = ∑ y, φ (∑ i, b.repr (p (Pi.single y (1 : K))) i * (b i).1 x) * v y := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hrow, map_add, map_sum, add_mul, Finset.sum_mul]
          simp only [map_mul]
      _ = _ := by
          simp only [map_sum, map_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
          ring
  · -- a dual vector to `b j` with constant entries
    have h := congrFun hs
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have hj : ∑ x, φ (b.repr (p (Pi.single x (1 : K))) j) * ∑ i, s i * φ ((b i).1 x) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [h x, mul_zero]
    have hd : ∀ i, ∑ x, b.repr (p (Pi.single x (1 : K))) j * (b i).1 x =
        if i = j then 1 else 0 := fun i => by
      have hsum : ((b i).1 : B → K) = ∑ x, (b i).1 x • (Pi.single x (1 : K) : B → K) := by
        funext y
        simp [Pi.single_apply]
      have hb : p (b i).1 = b i := LinearMap.congr_fun hp (b i)
      rw [hsum, map_sum] at hb
      have := congrArg (fun u => b.repr u j) hb
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    simp only [Finset.mul_sum] at hj
    rw [Finset.sum_comm] at hj
    have : ∀ i, ∑ x, φ (b.repr (p (Pi.single x (1 : K))) j) * (s i * φ ((b i).1 x)) =
        s i * if i = j then 1 else 0 := fun i => by
      rw [show (if i = j then 1 else 0 : R) = φ (if i = j then 1 else 0) by split_ifs <;> simp,
        ← hd i, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [map_mul]; ring
    simpa [this] using hj

end Constant

end FarFloer.KhovanovRank

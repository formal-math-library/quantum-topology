import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.EffectiveUnique
import Canon.Lemmas.ClassicalLanglands.Picard.NearPrime

/-!
# Sums of points in general position

The vanishing of the first cohomology of a class is open on the base, and some class has no
cohomology at all. If a sum of points has no section after removing any point of the boundary of
the overlap and one point of the overlap, then it is a sum of points of the overlap in one way
only.

## Main definitions

* `ClassicalLanglands.Picard.TwoChartCurve.BundleClass.h1`.

## Main results

* `TwoChartCurve.BundleClass.exists_h1_baseChange_eq_zero_near`: openness.
* `TwoChartCurve.BundleClass.exists_euler_eq_zero_h1_eq_zero`: some class has no cohomology.
* `TwoChartCurve.BundleClass.exists_eq_map_of_h1_eq_zero`: in general position the summands lie
  on the overlap, and are unique up to order.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.BundleClass

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k}

/-- The dimension of the first cohomology of a class. -/
noncomputable def h1 {K : Type u} [Field K] [Algebra k K] : C.BundleClass K → ℕ :=
  Quotient.lift Bundle.h1 fun _ _ ⟨e⟩ ↦ e.isIso_toHom.h1_eq.symm

/-- The first cohomology of the class of a bundle. -/
theorem h1_mk {K : Type u} [Field K] [Algebra k K] (L : C.Bundle K) : (mk L).h1 = L.h1 :=
  rfl

/-- Vanishing of the first cohomology at a field point of the base holds near it. -/
theorem exists_h1_baseChange_eq_zero_near {R : Type u} [CommRing R] [Algebra k R]
    (a : C.BundleClass R) {K : Type u} [Field K] [Algebra k K] [Algebra R K]
    [IsScalarTower k R K] (h : (baseChange K a).h1 = 0) :
    ∃ r, algebraMap R K r ≠ 0 ∧ ∀ (K' : Type u) [Field K'] [Algebra k K'] [Algebra R K']
      [IsScalarTower k R K'], algebraMap R K' r ≠ 0 → (baseChange K' a).h1 = 0 := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [baseChange_mk, h1_mk, Bundle.h1_eq_zero_iff, Bundle.surjective_cech_baseChange_iff] at h
  have := L.finite_coker
  obtain ⟨r, hr, hmem⟩ := exists_ne_zero_smul_mem_range K L.cech h
  refine ⟨r, hr, fun K' _ _ _ _ hr' ↦ ?_⟩
  rw [baseChange_mk, h1_mk, Bundle.h1_eq_zero_iff, Bundle.surjective_cech_baseChange_iff]
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add z z' hz hz' =>
    obtain ⟨w, rfl⟩ := hz
    obtain ⟨w', rfl⟩ := hz'
    exact ⟨w + w', map_add _ _ _⟩
  | tmul s m =>
    obtain ⟨w, hw⟩ := hmem m
    refine ⟨(s / algebraMap R K' r) ⊗ₜ w, ?_⟩
    rw [LinearMap.baseChange_tmul, hw, ← TensorProduct.smul_tmul]
    congr 1
    rw [Algebra.smul_def, mul_div_cancel₀ _ hr']

variable (C) in
/-- Some class over the ground field has no cohomology. -/
theorem exists_euler_eq_zero_h1_eq_zero : ∃ a : C.BundleClass k, a.euler = 0 ∧ a.h1 = 0 := by
  have := C.infinite_point
  suffices H : ∀ (n : ℕ) (L : C.Bundle k), L.h1 = 0 → L.h0 = n →
      ∃ L' : C.Bundle k, L'.h0 = 0 ∧ L'.h1 = 0 by
    obtain ⟨e⟩ : Nonempty (C.A →ₐ[k] k) := inferInstance
    let M := (Bundle.trivial C k).addPoints (List.replicate (2 * (Bundle.trivial C k).h1) e)
    have hM : M.h1 = 0 := Bundle.h1_eq_zero_of_le_euler (by
      rw [Bundle.euler_addPoints, List.length_replicate]
      push_cast
      exact le_rfl)
    obtain ⟨L', h0, h1⟩ := H _ M hM rfl
    exact ⟨mk L', by rw [euler_mk, L'.euler_eq, h0, h1]; simp, h1⟩
  intro n
  induction n with
  | zero => exact fun L h1 h0 ↦ ⟨L, h0, h1⟩
  | succ n ih =>
    intro L h1 h0
    obtain ⟨e, he⟩ := (Bundle.finite_setOf_h0_removePoint (L := L) (by omega)).exists_notMem
    rw [Set.mem_ofPred_eq, not_not] at he
    refine ih (L.removePoint e) ?_ (by omega)
    have := (L.isTwist_removeHom e).euler_eq
    have := L.euler_eq
    have := (L.removePoint e).euler_eq
    omega

omit [IsAlgClosed k] in
/-- A point of the second chart where the coordinate does not vanish is one of the overlap. -/
theorem exists_comp_i₁_eq (C : TwoChartCurve k) {e : C.A₁ →ₐ[k] k} (hs : e C.s ≠ 0) :
    ∃ g : C.A →ₐ[k] k, g.comp C.i₁ = e := by
  let ψ : k ≃ₐ[k] Localization.Away (e C.s) :=
    IsLocalization.atUnit k (Localization.Away (e C.s)) _ (isUnit_iff_ne_zero.2 hs)
  refine ⟨ψ.symm.toAlgHom.comp (C.sectionOverlap e), AlgHom.ext fun a ↦ ψ.injective ?_⟩
  change ψ (ψ.symm _) = ψ (e a)
  rw [ψ.apply_symm_apply]
  exact (C.sectionOverlap_i₁ e a).trans (ψ.commutes (e a)).symm

/-- A point of either chart which is not on the boundary has the class of a point of the
overlap. -/
theorem exists_ofPoint_eq_of_ne_zero (p : (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k))
    (hp : p.elim (fun e ↦ e C.s ≠ 0) (fun e ↦ e C.t ≠ 0)) :
    ∃ g : C.A →ₐ[k] k, ofPoint C p = ofPoint C (.inl (g.comp C.i₁)) ∧
      p.elim (fun e ↦ g.comp C.i₁ = e) (fun e ↦ g.comp C.i₀ = e) := by
  rcases p with e | e
  · obtain ⟨g, rfl⟩ := exists_comp_i₁_eq C hp
    exact ⟨g, rfl, rfl⟩
  · obtain ⟨g, rfl⟩ := exists_comp_i₁_eq C.swap hp
    exact ⟨g, ofPoint_overlap (C := C) g, rfl⟩

/-- A sum of `n` points has degree `n`. -/
theorem euler_prod_map_ofPoint (l : List ((C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k))) :
    ((l.map (ofPoint C)).prod).euler = (1 : C.BundleClass k).euler + l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, mul_comm, euler_mul_ofPoint, ih, List.length_cons]
    push_cast
    ring

/-- A class of a sum of points whose difference with a point has no cohomology does not contain
that point. -/
theorem ofPoint_ne_of_h1_eq_zero {l : List ((C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k))}
    (hl : (l.length : ℤ) = (Bundle.trivial C k).h1) {p q : (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)}
    (h : ((l.map (ofPoint C)).prod / ofPoint C q).h1 = 0) (hp : p ∈ l) :
    ofPoint C p ≠ ofPoint C q := fun hpq ↦ by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hp
  obtain ⟨M, hM⟩ := mk_surjective (((l₁ ++ p :: l₂).map (ofPoint C)).prod / ofPoint C q)
  rw [← hM, h1_mk] at h
  rw [(List.perm_middle.map (ofPoint C)).prod_eq, List.map_cons, List.prod_cons, hpq,
    mul_div_cancel_left] at hM
  have h0 := h0_prod_ofPoint_ne_zero _ hM
  have he := euler_prod_map_ofPoint (C := C) (l₁ ++ l₂)
  rw [← hM, euler_mk, M.euler_eq, euler_one, Bundle.euler_trivial, h] at he
  simp only [List.length_append, List.length_cons] at hl he
  omega

/-- **General position**: if a sum of `h¹(𝒪)` points has no cohomology after removing any of the
points of a set containing the boundary and a point of the overlap, then its summands are on the
overlap and two such families are permutations of one another. -/
theorem exists_eq_map_of_h1_eq_zero {B : Set ((C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k))}
    (hB : ∀ p, ¬ p.elim (fun e ↦ e C.s ≠ 0) (fun e ↦ e C.t ≠ 0) → p ∈ B) {q : C.A →ₐ[k] k}
    (hq : .inl (q.comp C.i₁) ∈ B) {a : C.BundleClass k}
    (ha : ∀ p ∈ B, (a / ofPoint C p).h1 = 0) {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = (Bundle.trivial C k).h1)
    {z z' : ι → (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)}
    (hz : a = ∏ i, ofPoint C (z i)) (hz' : a = ∏ i, ofPoint C (z' i)) :
    ∃ g g' : ι → (C.A →ₐ[k] k),
      (∀ i, (z i).elim (fun e ↦ (g i).comp C.i₁ = e) (fun e ↦ (g i).comp C.i₀ = e)) ∧
      (∀ i, (z' i).elim (fun e ↦ (g' i).comp C.i₁ = e) (fun e ↦ (g' i).comp C.i₀ = e)) ∧
      ∃ σ : Equiv.Perm ι, ∀ i, g' i = g (σ i) := by
  classical
  have hlist : ∀ {w : ι → (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)}, a = ∏ i, ofPoint C (w i) →
      a = ((Finset.univ.toList.map w).map (ofPoint C)).prod := fun {w} hw ↦ by
    rw [hw, List.map_map, Finset.prod_map_toList]
    rfl
  have hsplit : ∀ {w : ι → (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k)}, a = ∏ i, ofPoint C (w i) →
      ∀ i, ∃ g : C.A →ₐ[k] k, ofPoint C (w i) = ofPoint C (.inl (g.comp C.i₁)) ∧
        (w i).elim (fun e ↦ g.comp C.i₁ = e) (fun e ↦ g.comp C.i₀ = e) := fun {w} hw i ↦ by
    refine exists_ofPoint_eq_of_ne_zero (w i) (by_contra fun hb ↦ ?_)
    refine ofPoint_ne_of_h1_eq_zero (l := Finset.univ.toList.map w) (p := w i) (q := w i) ?_ ?_
      (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩) rfl
    · rw [List.length_map, Finset.length_toList, Finset.card_univ, hι]
    · rw [← hlist hw]
      exact ha _ (hB _ hb)
  choose g hg hgz using hsplit hz
  choose g' hg' hgz' using hsplit hz'
  refine ⟨g, g', hgz, hgz', ?_⟩
  obtain ⟨L, hL⟩ := mk_surjective a
  have h1 : ∀ {w : ι → (C.A →ₐ[k] k)}, a = ∏ i, ofPoint C (.inl ((w i).comp C.i₁)) →
      mk L = ((Finset.univ.toList.map w).map fun e ↦ ofPoint C (.inl (e.comp C.i₁))).prod :=
    fun {w} hw ↦ by
      rw [hL, hw, List.map_map, Finset.prod_map_toList]
      rfl
  -- the space of sections is a line
  have h0 : L.h0 = 1 := by
    obtain ⟨M, hM⟩ := mk_surjective (a / ofPoint C (.inl (q.comp C.i₁)))
    have hM1 : M.h1 = 0 := by rw [← h1_mk, hM]; exact ha _ hq
    have he : a.euler = (1 : C.BundleClass k).euler + (Bundle.trivial C k).h1 := by
      rw [hlist hz, euler_prod_map_ofPoint, List.length_map, Finset.length_toList, Finset.card_univ,
        hι]
    have hMe : M.euler + 1 = L.euler := by
      rw [← euler_mk, ← euler_mk, hM, hL, ← euler_mul_ofPoint, div_mul_cancel]
    have hne : L.h0 ≠ 0 := h0_prod_ofPoint_ne_zero _ (hL.trans (hlist hz))
    obtain ⟨i⟩ := mk_eq_mk_iff.1
      (show mk M = mk (L.tensor (Bundle.ofSection C (q.comp C.i₁))) by
        rw [hM, ← hL]
        exact ((mk_tensor _ _).trans (div_inv_eq_mul (mk L) _).symm).symm)
    have hle := (L.isTwist_removeSectionHom q).h0_le_add_one
    rw [i.isIso_toHom.h0_eq] at hle
    rw [← hL, euler_mk, euler_one, Bundle.euler_trivial] at he
    have := M.euler_eq
    omega
  have hperm := perm_of_prod_ofPoint_eq (h1 (hz.trans (Finset.prod_congr rfl fun i _ ↦ hg i)))
    (h1 (hz'.trans (Finset.prod_congr rfl fun i _ ↦ hg' i))) h0
  -- equal fibres give the permutation
  have hcard : ∀ e, Fintype.card {i // g' i = e} = Fintype.card {i // g i = e} := fun e ↦ by
    have h := congrArg (Multiset.count e) (Multiset.coe_eq_coe.2 hperm)
    rw [← Multiset.map_coe, ← Multiset.map_coe, Finset.coe_toList, Multiset.count_map,
      Multiset.count_map] at h
    simpa [Fintype.card_subtype, Finset.card_def, eq_comm] using h.symm
  let σ : Equiv.Perm ι := (Equiv.sigmaFiberEquiv g').symm.trans
    ((Equiv.sigmaCongrRight fun e ↦ Fintype.equivOfCardEq (hcard e)).trans
      (Equiv.sigmaFiberEquiv g))
  exact ⟨σ, fun i ↦ ((Fintype.equivOfCardEq (hcard (g' i))) ⟨i, rfl⟩).2.symm⟩

end ClassicalLanglands.Picard.TwoChartCurve.BundleClass

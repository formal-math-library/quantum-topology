/-
Lemmas only: the value of a function of curves in an open part as a sum over classes.
-/
import Canon.Lemmas.BareCurves.Value.OpenValue

/-!
# Sums over classes in open parts

The value of a function of the curves in an open part is the sum of the values for the classes of
these curves in the whole manifold.

## Main result

* `BareCurves.IsOpenPart.sum_eq`: the sum.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {X' : Type}
  [TopologicalSpace X'] [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type}
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Orientation (𝓡 3) M'} {o : Orientation (𝓡 3) M}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X} {φ : X' → X} {ψ : M' → M}

/-- **The value in an open part** is the sum of the values for the classes in `s`, if for one small
regular perturbation of each size the functions `f A` agree with `f'` at the curves of the class `A`
in the open part and vanish at the others. -/
theorem IsOpenPart.sum_eq (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ) {n : ℤ} {V : Type*}
    [AddCommGroup V] [Module ℚ V]
    {s : Finset (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)}
    {f : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 → BareMap (range i) → V}
    {𝒜' : Set (relativeHomology ℤ (univ : Set X') (range i') (subset_univ _) 2)}
    {f' : BareMap (range i') → V}
    (hΛ : ∀ ε > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall ε ∧ IsRegularFor closes s n Λ ∧
      (∀ A ∈ s, ∀ u ∈ Λ.solutions {A} n (), f A u ≠ 0 → ∀ p, u.toFun p ∈ range φ) ∧
      ∀ u : BareMap (range i'), n ≤ eulerCharacteristic u.carrier →
        (∃ k, (h.push u).IsHolomorphic (Λ.branch () (h.push u) k)) →
          ∀ A, HasClass (range i) (h.push u).toFun A →
            ((∃ A' ∈ 𝒜', HasClass (range i') u.toFun A') ↔ A ∈ s) ∧
            (A ∈ s → f' u = f A (h.push u)))
    {x : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 → V} {x' : V}
    (hx : ∀ A ∈ s, IsValue closes {A} n σ J (f A) (x A))
    (hx' : IsValue closes' 𝒜' n σ' J' f' x') : ∑ A ∈ s, x A = x' := by
  classical
  obtain ⟨δ, ⟨hx, -, hx'⟩, hδ⟩ :=
    ((((Finset.eventually_all s).2 hx).and hx').and self_mem_nhdsWithin).exists
  obtain ⟨Λ, h1, h2, h3, h4⟩ := hΛ δ hδ
  obtain ⟨Λ', hΛ', hu⟩ := h.exists_family Λ
  have hsub (A : s) : Λ.solutions {A.1} n () ⊆ Λ.solutions s n () := fun u hu =>
    ⟨hu.1, hu.2.1, A.1, A.2, hu.2.2.elim fun B hB => hB.1 ▸ hB.2⟩
  have hA (A : s) := (hx A.1 A.2).2 Λ h1 fun u hu => h2 u (hsub A hu)
  choose m u hL using fun A => (hA A).1
  choose w hw using fun A k => (h2 _ (hsub A ((hL A).1 k))).2
  -- the class of a bare map in the open part
  have hcl (v : BareMap (range i')) := existsUnique_hasClass (h.push v).continuous_toFun
    (h.push v).mapsTo_boundary
  have hr : ∀ v ∈ Λ'.solutions 𝒜' n (), h.push v ∈ Λ.solutions s n () := fun v hv => by
    obtain ⟨A, hA, -⟩ := hcl v
    have h5 := (hu v).1.1 hv.1
    exact ⟨h5, hv.2.1, A, (h4 v hv.2.1 h5 A hA).1.1 hv.2.2, hA⟩
  -- the solutions in the open part
  choose v hv using fun q : Σ A : s, {k : Fin (m A) // ∀ p, (u A k).toFun p ∈ range φ} =>
    h.exists_push_eq q.2.2
  have hmem (q) : h.push (v q) ∈ Λ.solutions {q.1.1} n () := hv q ▸ (hL q.1).1 q.2
  have hcls (q) : HasClass (range i) (h.push (v q)).toFun q.1.1 :=
    (hmem q).2.2.elim fun B hB => hB.1 ▸ hB.2
  obtain ⟨N, ⟨e⟩⟩ :=
    Finite.exists_equiv_fin (Σ A : s, {k : Fin (m A) // ∀ p, (u A k).toFun p ∈ range φ})
  have hS : IsListFor (Λ'.solutions 𝒜' n ()) fun j => v (e.symm j) := by
    refine ⟨fun j => ⟨(hu _).1.2 (hmem _).1, (hmem _).2.1,
      (h4 _ (hmem _).2.1 (hmem _).1 _ (hcls _)).1.2 (e.symm j).1.2⟩, fun v' hv' => ?_⟩
    obtain ⟨h5, h6, A, hA, h7⟩ := hr v' hv'
    obtain ⟨k, hk, hk'⟩ := (hL ⟨A, hA⟩).2 (h.push v') ⟨h5, h6, A, rfl, h7⟩
    have h8 : ∀ p, (u ⟨A, hA⟩ k).toFun p ∈ range φ := by
      obtain ⟨d, -, hd⟩ := hk
      exact d.surjective.forall.2 fun p => ⟨v'.toFun p, (congrFun hd p).symm⟩
    refine ⟨e ⟨⟨A, hA⟩, k, h8⟩, ?_, fun j hj => ?_⟩
    · simp only [Equiv.symm_apply_apply]
      rw [← h.isIsomorphic_push_iff, hv]
      exact hk
    · rw [← e.symm_apply_eq]
      beta_reduce at hj
      generalize e.symm j = q at hj ⊢
      have h9 := h.isIsomorphic_push_iff.2 hj
      have h10 : A = q.1.1 := (hcl v').unique h7 <| by
        obtain ⟨d, hd, h11⟩ := h9
        exact h11 ▸ (hasClass_comp_iff hd).2 (hcls q)
      rw [hv] at h9
      obtain ⟨⟨B, hB⟩, l, hl⟩ := q
      obtain rfl : A = B := h10
      obtain rfl : l = k := hk' l h9
      rfl
  have hr' : IsRegularFor closes' 𝒜' n Λ' := fun v' hv' => by
    obtain ⟨h5, w, hw⟩ := h2 _ (hr v' hv')
    exact ⟨h.isClean_of_push h5, w, (hu v').2 w hw⟩
  rw [← (hx' Λ' (hΛ' δ h1) hr').2 N _ (fun j => w (e.symm j).1 (e.symm j).2) hS fun j =>
    (hu _).2 _ (hv (e.symm j) ▸ hw (e.symm j).1 (e.symm j).2),
    Equiv.sum_comp e.symm fun q => w q.1 q.2 • f' (v q), Fintype.sum_sigma,
    ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← (hA A).2 _ _ _ (hL A) (hw A)]
  have h5 (k : {k : Fin (m A) // ∀ p, (u A k).toFun p ∈ range φ}) :
      f' (v ⟨A, k⟩) = f A (u A k) := by
    rw [(h4 _ (hmem _).2.1 (hmem _).1 _ (hcls ⟨A, k⟩)).2 A.2, hv]
  simp only [h5]
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => _) (fun k => Finset.mem_filter_univ k)
    fun k => w A k • f A (u A k)]
  exact (Finset.sum_filter_of_ne fun k _ hk => h3 A A.2 _ ((hL A).1 k)
    (right_ne_zero_of_smul hk)).symm

end BareCurves

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.ExtendedHQFT
import Canon.Lemmas.Bordism.IntersectionFormDiffeomorph
import Canon.Lemmas.Bordism.MaslovSum
import Canon.Lemmas.Manifold.CompactCohomologyOneFinite
import Canon.Lemmas.Manifold.UnionDiffeomorph

/-!
# Carried subspaces and Maslov indices of disjoint unions

Subspaces that are direct sums over a disjoint union are carried piece by piece, and the Maslov
index of three of them is the sum over the pieces.

## Main results

* `ShortProofs.SurgeryHQFT.map_comap_union`: direct sums are carried piece by piece.
* `ShortProofs.SurgeryHQFT.maslovIndexB_union`: the Maslov index of three direct sums.
-/

open Set AlgebraicTopology BordismB
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- The classes of a space made of two pieces are the pairs of classes of the pieces. -/
theorem bijective_prod_map_of_pieces {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] (e : A ⊕ B ≃ₜ Z) (i : C(A, Z)) (j : C(B, Z))
    (hi : ∀ a, e (Sum.inl a) = i a) (hj : ∀ b, e (Sum.inr b) = j b) :
    Function.Bijective
      ((singularCohomologyB.map ℝ ℝ 1 i).prod (singularCohomologyB.map ℝ ℝ 1 j)) := by
  let F : C(A ⊕ B, Z) := ⟨e, e.continuous⟩
  let F' : C(Z, A ⊕ B) := ⟨e.symm, e.symm.continuous⟩
  have hF : ∀ c, singularCohomologyB.map ℝ ℝ 1 F' (singularCohomologyB.map ℝ ℝ 1 F c) = c :=
    fun c => by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show F.comp F' = ContinuousMap.id Z from ContinuousMap.ext e.apply_symm_apply,
        singularCohomologyB.map_id, LinearMap.id_apply]
  obtain rfl : F.comp ContinuousMap.sumInl = i := ContinuousMap.ext hi
  obtain rfl : F.comp ContinuousMap.sumInr = j := ContinuousMap.ext hj
  simp only [singularCohomologyB.map_comp]
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    have hc' := Prod.ext_iff.1 hc
    have := singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero ℝ ℝ 1
      (singularCohomologyB.map ℝ ℝ 1 F c) hc'.1 hc'.2
    rw [← hF c, this, map_zero]
  · rintro ⟨b₁, b₂⟩
    obtain ⟨c, hc₁, hc₂⟩ := singularCohomologyB.exists_map_inl_eq_and_map_inr_eq ℝ ℝ 1 b₁ b₂
    refine ⟨singularCohomologyB.map ℝ ℝ 1 F' c, ?_⟩
    have h : singularCohomologyB.map ℝ ℝ 1 F (singularCohomologyB.map ℝ ℝ 1 F' c) = c := by
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show F'.comp F = ContinuousMap.id (A ⊕ B) from ContinuousMap.ext e.symm_apply_apply,
        singularCohomologyB.map_id, LinearMap.id_apply]
    exact Prod.ext (by simp [h, hc₁]) (by simp [h, hc₂])

/-- **Direct sums are carried piece by piece**: a subspace of the classes of `A` that is a direct
sum over two pieces is carried through `Z` to the direct sum of the carried subspaces. -/
theorem map_comap_union {A₁ A₂ A B₁ B₂ B Z₁ Z₂ Z : Type} [TopologicalSpace A₁]
    [TopologicalSpace A₂] [TopologicalSpace A] [TopologicalSpace B₁] [TopologicalSpace B₂]
    [TopologicalSpace B] [TopologicalSpace Z₁] [TopologicalSpace Z₂] [TopologicalSpace Z]
    (iA : C(A₁, A)) (jA : C(A₂, A)) (iB : C(B₁, B)) (jB : C(B₂, B)) (iZ : C(Z₁, Z))
    (jZ : C(Z₂, Z))
    (hB : Function.Injective
      ((singularCohomologyB.map ℝ ℝ 1 iB).prod (singularCohomologyB.map ℝ ℝ 1 jB)))
    (hZ : Function.Surjective
      ((singularCohomologyB.map ℝ ℝ 1 iZ).prod (singularCohomologyB.map ℝ ℝ 1 jZ)))
    (a₁ : C(A₁, Z₁)) (a₂ : C(A₂, Z₂)) (a : C(A, Z)) (b₁ : C(B₁, Z₁)) (b₂ : C(B₂, Z₂))
    (b : C(B, Z)) (ha₁ : a.comp iA = iZ.comp a₁) (ha₂ : a.comp jA = jZ.comp a₂)
    (hb₁ : b.comp iB = iZ.comp b₁) (hb₂ : b.comp jB = jZ.comp b₂)
    (L₁ : Submodule ℝ (singularCohomologyB ℝ A₁ ℝ 1))
    (L₂ : Submodule ℝ (singularCohomologyB ℝ A₂ ℝ 1)) :
    ((L₁.comap (singularCohomologyB.map ℝ ℝ 1 iA) ⊓
        L₂.comap (singularCohomologyB.map ℝ ℝ 1 jA)).comap (singularCohomologyB.map ℝ ℝ 1 a)).map
        (singularCohomologyB.map ℝ ℝ 1 b) =
      ((L₁.comap (singularCohomologyB.map ℝ ℝ 1 a₁)).map (singularCohomologyB.map ℝ ℝ 1 b₁)).comap
          (singularCohomologyB.map ℝ ℝ 1 iB) ⊓
        ((L₂.comap (singularCohomologyB.map ℝ ℝ 1 a₂)).map
          (singularCohomologyB.map ℝ ℝ 1 b₂)).comap (singularCohomologyB.map ℝ ℝ 1 jB) := by
  have sq : ∀ {P Q R T : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R]
      [TopologicalSpace T] (f : C(P, Q)) (g : C(Q, T)) (f' : C(P, R)) (g' : C(R, T)),
      g.comp f = g'.comp f' → ∀ z, singularCohomologyB.map ℝ ℝ 1 f
        (singularCohomologyB.map ℝ ℝ 1 g z) = singularCohomologyB.map ℝ ℝ 1 f'
          (singularCohomologyB.map ℝ ℝ 1 g' z) := fun f g f' g' h z => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      ← singularCohomologyB.map_comp, h]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hz₁, hz₂⟩ := hz
    refine ⟨⟨singularCohomologyB.map ℝ ℝ 1 iZ z, ?_, (sq iB b b₁ iZ hb₁ z).symm⟩,
      ⟨singularCohomologyB.map ℝ ℝ 1 jZ z, ?_, (sq jB b b₂ jZ hb₂ z).symm⟩⟩
    · show singularCohomologyB.map ℝ ℝ 1 a₁ _ ∈ L₁
      rw [← sq iA a a₁ iZ ha₁ z]
      exact hz₁
    · show singularCohomologyB.map ℝ ℝ 1 a₂ _ ∈ L₂
      rw [← sq jA a a₂ jZ ha₂ z]
      exact hz₂
  · rintro ⟨⟨z₁, hz₁, hy₁⟩, ⟨z₂, hz₂, hy₂⟩⟩
    obtain ⟨z, hz⟩ := hZ (z₁, z₂)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hz
    refine ⟨z, ⟨?_, ?_⟩, hB (Prod.ext ?_ ?_)⟩
    · show singularCohomologyB.map ℝ ℝ 1 iA _ ∈ L₁
      rw [sq iA a a₁ iZ ha₁ z]
      exact hz₁
    · show singularCohomologyB.map ℝ ℝ 1 jA _ ∈ L₂
      rw [sq jA a a₂ jZ ha₂ z]
      exact hz₂
    · exact (sq iB b b₁ iZ hb₁ z).trans hy₁
    · exact (sq jB b b₂ jZ hb₂ z).trans hy₂

/-- **The Maslov index of direct sums over a surface made of two pieces** is the sum of those of
the pieces. -/
theorem maslovIndexB_union {S₁ S₂ S : ClosedOrientedManifold 2} {i : S₁.carrier → S.carrier}
    {j : S₂.carrier → S.carrier} (hi : ContMDiff (𝓡 2) (𝓡 2) ∞ i)
    (hj : ContMDiff (𝓡 2) (𝓡 2) ∞ j) (hii : Function.Injective i) (hji : Function.Injective j)
    (hio : S₁.orientation.Preserves S.orientation i)
    (hjo : S₂.orientation.Preserves S.orientation j)
    (hc : IsCompl (range i) (range j))
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    {β₁ : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S₁.carrier ℝ 1)}
    (hβ₁ : S₁.IsCupPairing (p := 1) (q := 1) ℝ β₁)
    {β₂ : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S₂.carrier ℝ 1)}
    (hβ₂ : S₂.IsCupPairing (p := 1) (q := 1) ℝ β₂)
    (L₁ L₂ L₃ : Submodule ℝ (singularCohomologyB ℝ S₁.carrier ℝ 1))
    (M₁ M₂ M₃ : Submodule ℝ (singularCohomologyB ℝ S₂.carrier ℝ 1)) :
    β.maslovIndexB
        (L₁.comap (singularCohomologyB.map ℝ ℝ 1 ⟨i, hi.continuous⟩) ⊓
          M₁.comap (singularCohomologyB.map ℝ ℝ 1 ⟨j, hj.continuous⟩))
        (L₂.comap (singularCohomologyB.map ℝ ℝ 1 ⟨i, hi.continuous⟩) ⊓
          M₂.comap (singularCohomologyB.map ℝ ℝ 1 ⟨j, hj.continuous⟩))
        (L₃.comap (singularCohomologyB.map ℝ ℝ 1 ⟨i, hi.continuous⟩) ⊓
          M₃.comap (singularCohomologyB.map ℝ ℝ 1 ⟨j, hj.continuous⟩)) =
      β₁.maslovIndexB L₁ L₂ L₃ + β₂.maslovIndexB M₁ M₂ M₃ := by
  obtain ⟨Φ, hΦ, hpres⟩ :=
    Manifold.Orientation.exists_diffeomorph_sum hi hj hii hji hio hjo hc
  have hb := bijective_prod_map_of_pieces Φ.toHomeomorph ⟨i, hi.continuous⟩ ⟨j, hj.continuous⟩
    (fun a => congrFun hΦ (Sum.inl a)) fun b => congrFun hΦ (Sum.inr b)
  have := singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S₁.carrier
  have := singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) S₂.carrier
  have hform : β = β₁.compl₁₂ (singularCohomologyB.map ℝ ℝ 1 ⟨i, hi.continuous⟩)
      (singularCohomologyB.map ℝ ℝ 1 ⟨i, hi.continuous⟩) +
      β₂.compl₁₂ (singularCohomologyB.map ℝ ℝ 1 ⟨j, hj.continuous⟩)
      (singularCohomologyB.map ℝ ℝ 1 ⟨j, hj.continuous⟩) := by
    refine LinearMap.ext₂ fun c d => ?_
    refine ((hβ₁.sum hβ₂).apply_map_map (k := 1) hβ Φ hpres c d).symm.trans ?_
    have e₁ : singularCohomologyB.map ℝ ℝ 1 ⟨i, hi.continuous⟩ =
        singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInl ∘ₗ singularCohomologyB.map ℝ ℝ 1
          (⟨Φ, Φ.continuous⟩ : C(S₁.carrier ⊕ S₂.carrier, S.carrier)) :=
      (congrArg (singularCohomologyB.map ℝ ℝ 1)
        (ContinuousMap.ext fun a => (congrFun hΦ (Sum.inl a)).symm)).trans
        (singularCohomologyB.map_comp ℝ ℝ 1 _ _)
    have e₂ : singularCohomologyB.map ℝ ℝ 1 ⟨j, hj.continuous⟩ =
        singularCohomologyB.map ℝ ℝ 1 ContinuousMap.sumInr ∘ₗ singularCohomologyB.map ℝ ℝ 1
          (⟨Φ, Φ.continuous⟩ : C(S₁.carrier ⊕ S₂.carrier, S.carrier)) :=
      (congrArg (singularCohomologyB.map ℝ ℝ 1)
        (ContinuousMap.ext fun a => (congrFun hΦ (Sum.inr a)).symm)).trans
        (singularCohomologyB.map_comp ℝ ℝ 1 _ _)
    rw [e₁, e₂]
    rfl
  rw [hform]
  exact LinearMap.BilinForm.maslovIndex_add_of_bijective _ _ hb β₁ β₂ L₁ L₂ L₃ M₁ M₂ M₃

end ShortProofs.SurgeryHQFT

end

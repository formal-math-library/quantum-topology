/-
A planar surface: the group of the piece is free on the letters of the pairs.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.SurfaceInBand
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.Extension
import Canon.Lemmas.GroupTheory.StableLetterKernel

/-!
# A planar surface that does not separate

Let the group of the manifold be an HNN extension of the first piece of a split with connected
surface whose capped group is trivial, and let the letters of the pairs go injectively to the
piece, with the spine and both associated subgroups in their image.  A free group has no closed
surface subgroup, so the letters are a basis of the group of the piece, and whatever goes to
them up to conjugation and inverses is a basis up to conjugation.

## Main results

* `CyclicSurgery.not_injective_of_subsingleton`: no surface group in `B * F` with `B` trivial.
* `CyclicSurgery.Split.exists_basis_of_planar`: the basis.
-/

open Set Function Canon
open scoped Manifold ContDiff
open CyclicSurgery.Compress

noncomputable section

namespace CyclicSurgery

/-- A free product of the trivial group with a free group has no closed surface subgroup. -/
theorem not_injective_of_subsingleton {B U : Type} [Group B] [Subsingleton B] {n : ℕ} (hn : 1 ≤ n)
    (κ : PresentedGroup {SurfaceWord.orientableWord n} →* Monoid.Coprod B (FreeGroup U)) :
    ¬ Injective κ := by
  intro hκ
  have hinj := injective_comp_of_injective_inl (1 : Monoid.Coprod B (FreeGroup U) →* Unit)
    (Function.injective_of_subsingleton _) hn κ hκ
  obtain ⟨π, hπ, hker⟩ := exists_presenting_hom
    (MulEquiv.refl (PresentedGroup {SurfaceWord.orientableWord n}))
  have : Subsingleton (PresentedGroup {SurfaceWord.orientableWord n}) := hinj.subsingleton
  exact SurfaceDegree.not_isCyclic π (by omega) hπ hker inferInstance

namespace Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  {A A' : Subgroup (FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))}
  {φ : A ≃* A'} {t : FundamentalGroup M (x₀ : M)}
  {hconj : ∀ a : A, t * S.pieceHomOne x₀ a = S.pieceHomOne x₀ (φ a : _) * t}

/-- **The letters are a basis.**  In the planar case the letters are a basis of the group of the
piece, so elements conjugate to them up to inverses are conjugate to a basis. -/
theorem exists_basis_of_planar (o : ManifoldOrientation (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M) (hbd : range S.torus ⊆ manifoldBoundary 3 M)
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hlift : Bijective (HNNExtension.lift (S.pieceHomOne x₀) t hconj))
    {B U : Type} [Group B] [Subsingleton B]
    (h : Monoid.Coprod B (FreeGroup U) →*
      FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hh : Injective h) (hA : A ≤ h.range) (hA' : A' ≤ h.range)
    (hspine : loopsIn (A := S.tubesOne) (x₀ := (x₀ : M)) (Or.inl x₀.2) ≤
      ((S.pieceHomOne x₀).comp h).range)
    (hP : (S.pieceHomTwo x₀).range ≤ ((S.pieceHomOne x₀).comp h).range ⊔ Subgroup.zpowers t)
    {β : Type} (θ : β ≃ U)
    (x : β → FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀))
    (hx : ∀ j, IsConj (h (.inr (.of (θ j)))) (x j) ∨ IsConj (h (.inr (.of (θ j))))⁻¹ (x j)) :
    ∃ e : FreeGroup β ≃* FundamentalGroup S.pieceOne (Set.inclusion inter_subset_left x₀),
      ∀ j, IsConj (e (.of j)) (x j) := by
  have hsurj : Surjective h := S.surjective_of_stableLetter x₀ o hirr hbd h₁ h₂ hflat hlift h hh
    hA hA' hspine hP fun n hn κ => not_injective_of_subsingleton hn κ
  have hinr : Bijective (h.comp Monoid.Coprod.inr) := by
    refine ⟨hh.comp Monoid.Coprod.inr_injective, fun y => ?_⟩
    obtain ⟨z, rfl⟩ := hsurj y
    refine ⟨Monoid.Coprod.snd z, congrArg h ?_⟩
    exact DFunLike.congr_fun (show Monoid.Coprod.inr.comp Monoid.Coprod.snd = MonoidHom.id _ from
      Monoid.Coprod.hom_ext (MonoidHom.ext fun b => by simp [Subsingleton.elim b 1])
        (MonoidHom.ext fun g => by simp)) z
  exact FreeGroup.exists_equiv_conj_of_signs θ (MulEquiv.ofBijective _ hinr) x hx

end Split

end CyclicSurgery

end

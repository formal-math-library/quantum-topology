import Mathlib.AlgebraicGeometry.Sites.BigZariski
import Mathlib.CategoryTheory.Sites.Over

/-!
# Sheaves on the big Zariski site of a scheme

A presheaf on schemes over `B` is a sheaf for the Zariski topology once it satisfies the sheaf
condition for every family of open immersions covering a scheme over `B`.

## Main results

* `AlgebraicGeometry.isSheaf_over_of_forall_openCover`.
-/

universe w u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry

variable {B : Scheme.{u}}

/-- A presheaf satisfying the sheaf condition for all open covers is a Zariski sheaf. -/
theorem isSheaf_over_of_forall_openCover {P : (Over B)ᵒᵖ ⥤ Type w}
    (h : ∀ {S : Over B} {ι : Type u} {U : ι → Over B} (j : ∀ i, U i ⟶ S)
      [∀ i, IsOpenImmersion (j i).left], ⨆ i, (j i).left.opensRange = ⊤ →
        Presieve.IsSheafFor P (Presieve.ofArrows U j)) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over B) P := by
  intro S R hR
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology
    ((GrothendieckTopology.mem_over_iff _ R).1 hR)
  let U (i : 𝒰.I₀) : Over B := Over.mk (𝒰.f i ≫ S.hom)
  let j (i : 𝒰.I₀) : U i ⟶ S := Over.homMk (𝒰.f i)
  have : ∀ i, IsOpenImmersion (j i).left := fun i ↦ inferInstanceAs (IsOpenImmersion (𝒰.f i))
  have hle : Sieve.generate (Presieve.ofArrows U j) ≤ R := Sieve.generate_le_iff _ _ |>.2 <| by
    rintro _ _ ⟨i⟩
    exact (Sieve.overEquiv_iff R (𝒰.f i)).1 (h𝒰 _ _ ⟨i⟩)
  refine Presieve.isSheafFor_subsieve_aux _ hle
    ((Presieve.isSheafFor_iff_generate _).1 (h j (Scheme.OpenCover.iSup_opensRange 𝒰)))
    fun T f _ ↦ ?_
  let 𝒱 : T.left.OpenCover := 𝒰.pullback₁ f.left
  let V (i : 𝒱.I₀) : Over B := Over.mk (𝒱.f i ≫ T.hom)
  let v (i : 𝒱.I₀) : V i ⟶ T := Over.homMk (𝒱.f i)
  have : ∀ i, IsOpenImmersion (v i).left := fun i ↦ inferInstanceAs (IsOpenImmersion (𝒱.f i))
  have hv := h v (Scheme.OpenCover.iSup_opensRange 𝒱)
  intro e t₁ t₂ h₁ h₂
  refine hv.isSeparatedFor.ext ?_
  rintro _ _ ⟨i⟩
  have hmem : Sieve.pullback f (Sieve.generate (Presieve.ofArrows U j)) (v i) := by
    refine ⟨U i, Over.homMk (pullback.snd f.left (𝒰.f i)) ?_, j i, ⟨i⟩, ?_⟩
    · change pullback.snd _ _ ≫ 𝒰.f i ≫ S.hom = pullback.fst _ _ ≫ T.hom
      rw [← pullback.condition_assoc, Over.w f]
    · exact Over.OverMorphism.ext pullback.condition.symm
  exact (h₁ _ hmem).trans (h₂ _ hmem).symm

end AlgebraicGeometry

end

import Canon.AlgebraicGeometry.Perverse.Semismall.Classical
import Canon.Lemmas.ComplementaryLemmas.ConstructibleSheaf.LocalSystemOn

/-!
# Inverse images of constructible sheaves

The inverse image of a constructible sheaf under a morphism of schemes over `ℂ` is constructible.

## Main results

* `ComplementaryLemmas.isConstructibleSheaf_of_iso`
* `ComplementaryLemmas.isConstructibleSheaf_pullback`
-/

open CategoryTheory TopCat.Sheaf AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace ComplementaryLemmas

variable {k : Type} [Field k] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}

/-- Constructibility does not change under isomorphism of sheaves. -/
theorem isConstructibleSheaf_of_iso
    {F G : (TopCat.of (ComplexPoints X sX)).Sheaf (ModuleCat.{0} k)} (e : F ≅ G)
    (h : IsConstructibleSheaf sX F) : IsConstructibleSheaf sX G := by
  obtain ⟨ι, hι, S, hS, hd, hu, hF⟩ := h
  exact ⟨ι, hι, S, hS, hd, hu, fun i ↦ isLocalSystemOn_of_iso e (hF i)⟩

/-- The inverse image of a constructible sheaf under a morphism of schemes over `ℂ` is
constructible. -/
theorem isConstructibleSheaf_pullback (f : X ⟶ Y) (hf : f ≫ sY = sX)
    {F : (TopCat.of (ComplexPoints Y sY)).Sheaf (ModuleCat.{0} k)}
    (h : IsConstructibleSheaf sY F) :
    IsConstructibleSheaf sX ((pullback (ModuleCat.{0} k) (complexPointsHom f hf)).obj F) := by
  obtain ⟨ι, hι, S, hS, hd, hu, hF⟩ := h
  refine ⟨ι, hι, fun i ↦ f ⁻¹' S i, fun i ↦ (hS i).preimage f.continuous,
    fun i j hij ↦ (hd hij).preimage f, ?_, fun i ↦ isLocalSystemOn_pullback _ ?_ (hF i)⟩
  · rw [← Set.preimage_iUnion, hu, Set.preimage_univ]
  · intro p hp x
    exact hp x

end ComplementaryLemmas

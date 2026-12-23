import Canon.Lemmas.DerivedGeometry.SmoothDescent.CechImage
import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveEdges
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Descent to the image through a section of initial tuples

Let `f : U ⟶ K` be a left fibration over a quasicategory and let a section of its fibre tuples
over an index category with a shift take strongly initial values.  Then coCartesian sections
descend to the image of `f` exactly when they descend along the diagram of that section in `K`.

## Main results

* `DerivedGeometry.descends_image_iff_of_tupleSection`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open InfinityCat.MarkedPair (Descends)

namespace DerivedGeometry

variable {U K : SSet.{u}} [Quasicategory K]
  {I : Type u} [SmallCategory I] {e : I ⥤ SimplexCategory} {D : I ⥤ I} {η : 𝟭 I ⟶ D}
  {i₀ : I} {η₀ : (Functor.const I).obj i₀ ⟶ D} {τ : D ⋙ e ⟶ e ⋙ shiftSimplex}

/-- **Sections through initial tuples.** If a section of the tuples of `f` over the index category
has strongly initial values, sections descend to the image of `f` exactly when they descend along
its image. -/
theorem descends_image_iff_of_tupleSection {f : U ⟶ K} (hf : leftFibrations f) (hi₀ : e.obj i₀ = ⦋0⦌)
    (hη : ∀ i, e.map (η.app i) ≫ τ.app i = shiftSimplexSucc.app (e.obj i))
    (hη₀ : ∀ i a, (e.map (η₀.app i) ≫ τ.app i).toOrderHom a = 0)
    {φ : nerve I ⟶ relativeContravariantNerve (fibreTuples f e)}
    (hφp : φ ≫ relativeContravariantNerve.proj _ = 𝟙 _) {x : ∀ i, (fibrePowerObj f (e.obj i)) _⦋0⦌}
    (hx : ∀ i, IsStronglyInitial (x i))
    (hφ : ∀ i, φ.app (op ⦋0⦌) (nerveEquiv.symm i) =
      (relativeContravariantNerve.inclusion (fibreTuples f e) i).app _ (x i))
    {X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S} (hq : IsCoCartesianFibration q) (v : K ⟶ S) :
    Descends q v (InfinityCat.fullSubcomplex K (imageVertices f)).ι ↔
      Descends q v (φ ≫ relativeContravariantNerve.desc (fibreTuplesImage f e)) := by
  have : Mono φ := mono_of_mono_fac hφp
  have hl' : leftAnodyne φ := IsInitialOver.leftAnodyne_section hφp fun a => by
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective a
    rw [hφ]
    refine relativeContravariantNerve.isInitialOver_proj _ fun {j} h => ?_
    obtain rfl : i = j := h
    refine (congrArg IsStronglyInitial
      (relativeContravariantNerve.firstValue_inclusion (P := fibreTuples f e) i (x i) rfl)).mpr ?_
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    exact hx _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (h.comp (descends_lift_fibreTuples e D η η₀ τ hq hf
      ((InfinityCat.fullSubcomplex K (imageVertices f)).ι ≫ v) hi₀ hη hη₀)).comp
      (MarkedPair.descends_of_leftAnodyne hq hl' _)
  · exact MarkedPair.Descends.of_comp_right (descends_lift_fibreTuples e D η η₀ τ hq hf
      ((InfinityCat.fullSubcomplex K (imageVertices f)).ι ≫ v) hi₀ hη hη₀)
      (MarkedPair.Descends.of_comp_right (MarkedPair.descends_of_leftAnodyne hq hl' _) h)

end DerivedGeometry

import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.CoCartesianFibration
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.InternalHomPresentable
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Presentations
import Canon.Lemmas.InfinityCat.LocalObjects.Presentable

/-!
# The inputs of the tensor product of presentable infinity-categories

For two presented quasicategories the local objects, in the free presentable quasicategory on
the product of the sources, of the images of the two small sets receive the universal map
preserving small colimits in each variable.  So, in every universe above the small one,
presentable quasicategories have universal maps of two variables, and the colimit preserving
functors between two of them form a presentable quasicategory.

See more: Lurie, *Higher topos theory*, Theorem 5.5.1.1, Propositions 5.5.3.8 and 5.5.4.15;
*Higher algebra*, Propositions 4.8.1.15 and 4.8.1.17.

## Main results

* `InfinityCat.hasUniversalBilinearMaps`: universal maps of two variables.
* `InfinityCat.isPresentable_cocontinuousMaps_of_isPresentable`: `Fun^L(C, D)` is presentable.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial SSet
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

/-- **Presentable quasicategories have universal maps of two variables.** -/
theorem hasUniversalBilinearMaps : HasUniversalBilinearMaps.{w, max u (w + 1)} := by
  intro C D
  obtain ⟨J, _, _, hJ, _, i, y, S, hS, h⟩ := C.isPresentable.exists_presentation
  obtain ⟨J', _, _, hJ', _, i', y', S', hS', h'⟩ := D.isPresentable.exists_presentation
  have : Quasicategory (J ⊗ J') := quasicategory_tensor
  have hJJ : ∀ n, Small.{w} ((J ⊗ J').obj n) := small_obj_tensor hJ hJ'
  obtain ⟨P, _, y₂, hP, hy₂, hext₂⟩ := exists_free_presentable.{w, u} (J ⊗ J')
  have hP' : ∀ (K : SSet.{max u (w + 1)}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K P :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hP.1 hK
  choose Φ hΦ using fun d : J' _⦋0⦌ =>
    h.extends_ _ hP' (lift (𝟙 J) (SSet.const d) ≫ y₂)
  choose Ψ hΨ using fun c : J _⦋0⦌ =>
    h'.extends_ _ hP' (lift (SSet.const c) (𝟙 J') ≫ y₂)
  let W : Set (P _⦋1⦌) :=
    Set.range (fun p : J' _⦋0⦌ × S => (Φ p.1).app _ p.2.1) ∪
      Set.range fun p : J _⦋0⦌ × S' => (Ψ p.1).app _ p.2.1
  have hW : Small.{w} W := by
    have := hJ (op ⦋0⦌)
    have := hJ' (op ⦋0⦌)
    infer_instance
  have : Quasicategory (localSubcategory W : SSet.{max u (w + 1)}) :=
    quasicategory_fullSubcomplex _
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_localSubcategory_of_isPresentable hP W
  have hk := isPresentedBy_localSubcategory hP hy₂ hext₂ hL
  have hT := (hP.exists_isPresentable_localSubcategory W).choose_spec
  obtain ⟨b, -, -, hb⟩ := exists_universal_of_presented
    (fun K hK => hT.hasColimitsOfShape hK) h h' hk Φ hΦ Ψ hΨ fun e =>
      ⟨Or.imp (fun ⟨⟨d, s, hs⟩, he⟩ => ⟨d, s, hs, he⟩) fun ⟨⟨c, s, hs⟩, he⟩ => ⟨c, s, hs, he⟩,
        Or.imp (fun ⟨d, s, hs, he⟩ => ⟨⟨d, s, hs⟩, he⟩) fun ⟨c, s, hs, he⟩ => ⟨⟨c, s, hs⟩, he⟩⟩
  exact ⟨⟨(localSubcategory W : SSet.{max u (w + 1)}), inferInstance, hT⟩, b,
    fun E _ hE => hb E hE⟩

/-- **The colimit preserving functors between presentable quasicategories form a presentable
one.** -/
theorem isPresentable_cocontinuousMaps_of_isPresentable {C D : SSet.{max u (w + 1)}}
    [Quasicategory C] [Quasicategory D] (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D) :
    IsPresentable.{w}
      (fullSubcomplex ((ihom C).obj D) (cocontinuousMaps.{w} C D) : SSet.{max u (w + 1)}) := by
  obtain ⟨J, _, _, hJ, _, i, y, S, hS, h⟩ := hC.exists_presentation
  have : Small.{w} {e // e ∈ S} := hS
  exact isPresentable_cocontinuousMaps hJ hD h

end InfinityCat

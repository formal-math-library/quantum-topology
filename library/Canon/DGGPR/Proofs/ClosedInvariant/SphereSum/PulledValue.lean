/-
Values of graphs with red links pulled back along motions of space.
-/
import Canon.Bridge.Proofs.CGP.SphereSum.StagedLinks
import Canon.Bridge.Proofs.SpinModular.Pair.Turn
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue
import Canon.Lyubashenko.Proofs.Bichrome.SurgeryLaws
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationTransfer

/-!
# Values pulled back along motions

A motion of space that carries the curves of one framed link onto those of a second one with the
same framing numbers pulls a graph beside the second back to one beside the first, with the same
value when the links are red.

## Main results

* `DGGPR.SphereSum.exists_graphValue_pullback`
-/

open CategoryTheory MonoidalCategory Limits Set Function
open Canon Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein Canon.Skein.RibbonLevel
open Lyubashenko.Bichrome (IsAdmissibleGraph graphValue)
open scoped Manifold ContDiff

noncomputable section

namespace DGGPR.SphereSum

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {k : Type w} [Field k] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}
  {I : ObjectProperty C} {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

/-- **Pulling back.**  The motion `Φ` carries the curves of `L` onto those of `L'`, component by
component, and the framing numbers agree.  So a graph beside `L'`, pulled back by `Φ`, lies beside
`L` and has the same value with the links red. -/
theorem exists_graphValue_pullback (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    (ρ : C) {G : ClosedGraph C} (hG : IsAdmissibleGraph red I G) {L L' : SpatialFramedLink}
    (hn : L'.numComponents = L.numComponents) (Φ : AmbientIsotopy)
    (hc : ∀ i s, L'.curve i s = Φ.toFun 1 (L.curve (Fin.cast hn i) s))
    (hf : ∀ i, L'.framingNumber i = L.framingNumber (Fin.cast hn i))
    (hd : Disjoint L'.toFramedLink.image G.1.image) :
    ∃ hd₀ : Disjoint L.toFramedLink.image (RibbonValue.moved G Φ.symm).1.image,
      IsAdmissibleGraph red I (RibbonValue.moved G Φ.symm) ∧
      graphValue j α red t (RibbonValue.redLoops ρ (RibbonValue.moved G Φ.symm) L hd₀) =
        graphValue j α red t (RibbonValue.redLoops ρ G L' hd) := by
  have hcast : ∀ i, Fin.cast hn.symm (Fin.cast hn i) = i := fun i => Fin.ext rfl
  have hback : ∀ i s, Φ.symm.toFun 1 (L'.curve i s) = L.curve (Fin.cast hn i) s := fun i s => by
    rw [hc]
    exact Φ.left_inv 1 _
  have hd₀ : Disjoint L.toFramedLink.image (RibbonValue.moved G Φ.symm).1.image := by
    refine disjoint_left.2 fun z hz hm => ?_
    rw [HandleCalculus.image_toFramedLink] at hz
    rw [RibbonValue.image_moved] at hm
    obtain ⟨w, hw, rfl⟩ := hm
    obtain ⟨i, s, hi⟩ := mem_iUnion.1 hz
    refine disjoint_left.1 hd ?_ hw
    rw [HandleCalculus.image_toFramedLink]
    refine mem_iUnion.2 ⟨Fin.cast hn.symm i, s, ?_⟩
    rw [hc, show Fin.cast hn (Fin.cast hn.symm i) = i from Fin.ext rfl, hi]
    exact Φ.right_inv 1 w
  have hiso : (RibbonValue.redLoops ρ G L' hd).IsIsotopic
      (RibbonValue.redLoops ρ (RibbonValue.moved G Φ.symm) L hd₀) := by
    refine RibbonValue.withLoops_isIsotopic_of_motion L' L (finCongr hn) Φ.symm (fun i =>
      ⟨.id, fun s => hback i s, ?_⟩) (RibbonValue.isCarriedBy_moved G Φ.symm) _ hd hd₀
    set W : SpatialFramedLink := L'.stage Φ.symm 1
    have hW : ∀ a, W.curve a = L.curve (Fin.cast hn a) := fun a => funext (hback a)
    have hfr : ∀ a, IsFraming (W.curve a) (L.framing (Fin.cast hn a)) := fun a => by
      rw [hW]; exact L.isFraming _
    have hnum : (⟨W.toLink, fun a => L.framing (Fin.cast hn a), hfr⟩ :
        SpatialFramedLink).framingNumber i = W.framingNumber i := by
      rw [L'.framingNumber_stage Φ.symm i, hf]
      exact SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking
        ⟨W.toLink, fun a => L.framing (Fin.cast hn a), hfr⟩ i (by
          show HasPushOffLinking (W.curve i) (L.framing (Fin.cast hn i)) _
          erw [hW]
          exact SpatialFramedLink.hasPushOffLinking_framingNumber _ _)
    have h := SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq (L := W.toLink)
      W.isFraming hfr i hnum.symm
    show AreFramingsHomotopic (fun s => L.curve (Fin.cast hn i) s) (W.framing i)
      (L.framing (Fin.cast hn i))
    rw [← hW i]
    exact h
  exact ⟨hd₀, hG.of_isIsotopic (RibbonValue.isIsotopic_moved G Φ.symm),
    (Lyubashenko.Bichrome.graphValue_eq_of_isIsotopic hj hI ht (hG.withLoops _ _ hd) hiso).symm⟩

end DGGPR.SphereSum

end

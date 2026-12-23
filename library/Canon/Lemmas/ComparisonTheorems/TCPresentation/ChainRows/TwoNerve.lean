/-
The simplices of the rows of a bicategory are normal pseudofunctors.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.LowSimplices
import Canon.TensorCat.TC.Presentation.ChainRows
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary

/-!
# The rows of a bicategory form its 2-nerve

The simplices of dimension `n` of the Duskin nerve of a bicategory are the strictly unitary
pseudofunctors from the ordinal `[n]`.  So those of the row at `[l]` are the strictly unitary
pseudofunctors from `[n]` to the bicategory of chains of `l` composable 2-cells.

## Main results

* `ComparisonTheorems.TCPresentation.bijective_duskinNerve`
* `ComparisonTheorems.TCPresentation.bijective_rows`
-/

universe v w w'

open CategoryTheory Simplicial SSet Bicategory Opposite Published2.DuskinNerve stdSimplex

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B] {n : ℕ}

/-- Pseudofunctors from a category are equal if they have the same objects, the same 1-cells and the
same 2-cells of composites. -/
theorem strictlyUnitary_ext {C : Type*} [Category* C]
    {F G : StrictlyUnitaryPseudofunctor (LocallyDiscrete C) B} (h₀ : ∀ x, F.obj x = G.obj x)
    (h₁ : ∀ {x y : LocallyDiscrete C} (f : x ⟶ y), F.map f ≍ G.map f)
    (h₂ : ∀ {x y z : LocallyDiscrete C} (f : x ⟶ y) (g : y ⟶ z), F.mapComp f g ≍ G.mapComp f g) :
    F = G := by
  obtain ⟨⟨⟨⟨⟨obj, map⟩, map₂⟩, hid, hcomp⟩, mapId, mapComp, _, _, _, _, _⟩, hF, hF'⟩ := F
  obtain ⟨⟨⟨⟨⟨obj', map'⟩, map₂'⟩, hid', hcomp'⟩, mapId', mapComp', _, _, _, _, _⟩, hG, hG'⟩ := G
  obtain rfl : obj = obj' := funext h₀
  obtain rfl : @map = @map' := funext fun x => funext fun y => funext fun f => eq_of_heq (h₁ f)
  obtain rfl : @map₂ = @map₂' := by
    funext x y f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 f := Subsingleton.elim _ _
    exact (hid f).trans (hid' f).symm
  obtain rfl : mapId = mapId' := funext fun x => (hF' x).trans (hG' x).symm
  obtain rfl : @mapComp = @mapComp' := by
    funext x y z f g
    exact eq_of_heq (h₂ f g)
  rfl

/-- The data of the simplex that a strictly unitary pseudofunctor from an ordinal is. -/
def SimplexData.ofPseudofunctor
    (F : StrictlyUnitaryPseudofunctor (LocallyDiscrete (Fin (n + 1))) B) : SimplexData n B where
  obj i := F.obj ⟨i⟩
  map h := F.map (homOfLE h).toLoc
  comp h h' := (F.mapComp (homOfLE h).toLoc (homOfLE h').toLoc).symm
  map_refl i := F.map_id ⟨i⟩
  comp_refl_left {i j} h := by
    have e := F.map₂_left_unitor (homOfLE h).toLoc
    rw [Subsingleton.elim (λ_ (homOfLE h).toLoc).hom (𝟙 _), F.mapId_eq_eqToIso, eqToIso.hom,
      eqToHom_whiskerRight] at e
    exact (Category.comp_id _).symm.trans ((Iso.inv_comp_eq _).2 ((F.map₂_id _).symm.trans e))
  comp_refl_right {i j} h := by
    have e := F.map₂_right_unitor (homOfLE h).toLoc
    rw [Subsingleton.elim (ρ_ (homOfLE h).toLoc).hom (𝟙 _), F.mapId_eq_eqToIso, eqToIso.hom,
      whiskerLeft_eqToHom] at e
    exact (Category.comp_id _).symm.trans ((Iso.inv_comp_eq _).2 ((F.map₂_id _).symm.trans e))
  assoc h₁ h₂ h₃ _ _ _ := by
    have e := F.map₂_associator (homOfLE h₁).toLoc (homOfLE h₂).toLoc (homOfLE h₃).toLoc
    rw [Subsingleton.elim (α_ (homOfLE h₁).toLoc (homOfLE h₂).toLoc (homOfLE h₃).toLoc).hom (𝟙 _)]
      at e
    have e' := (Iso.inv_comp_eq _).2 ((F.map₂_id _).symm.trans e)
    rw [Category.comp_id] at e'
    refine (congrArg (_ ≫ ·) e').trans ?_
    exact inv_hom_whiskerRight_assoc _ _ _

/-- **The simplices of the Duskin nerve** are the strictly unitary pseudofunctors from ordinals. -/
theorem bijective_duskinNerve (B : Type v) [Bicategory.{w, w'} B] (n : ℕ) : Function.Bijective
    fun F : StrictlyUnitaryPseudofunctor (LocallyDiscrete (Fin (n + 1))) B =>
      ((SimplexData.ofPseudofunctor F).toDiagram : (duskinNerve B) _⦋n⦌) := by
  refine ⟨fun F G h => ?_, fun X => ?_⟩
  · have h₁ : ∀ {X Y : Diagram (Δ[n] : SSet.{max v w w'}) B}, X = Y →
        ∀ {x y : (Δ[n] : SSet.{max v w w'}) _⦋0⦌} (e : Edge x y), X.map e ≍ Y.map e := by
      rintro X _ rfl x y e
      rfl
    have h₂ : ∀ {X Y : Diagram (Δ[n] : SSet.{max v w w'}) B}, X = Y →
        ∀ {x y z : (Δ[n] : SSet.{max v w w'}) _⦋0⦌} {e : Edge x y} {f : Edge y z} {g : Edge x z}
          (t : Edge.CompStruct e f g), (X.comp t).symm ≍ (Y.comp t).symm := by
      rintro X _ rfl x y z e f g t
      rfl
    exact strictlyUnitary_ext (fun x => congrArg (fun X => Diagram.obj X (obj₀Equiv.symm x.as)) h)
      (fun f => h₁ h (stdEdge (leOfHom f.as)))
      fun f g => h₂ h (stdTriangle (leOfHom f.as) (leOfHom g.as))
  · let X : Diagram (Δ[n] : SSet.{max v w w'}) B := X
    refine ⟨.mk'
      { obj x := X.obj (obj₀Equiv.symm x.as)
        map f := X.map (stdEdge (leOfHom f.as))
        map_id x := map_stdEdge_refl X x.as
        map₂ η := eqToHom (congrArg (fun f => X.map (stdEdge (leOfHom f))) (Discrete.eq_of_hom η))
        map₂_id _ := rfl
        map₂_comp _ _ := (eqToHom_trans _ _).symm
        mapComp f g := (X.comp (stdTriangle (leOfHom f.as) (leOfHom g.as))).symm
        map₂_whisker_left _ g h η := by
          obtain rfl : g = h := Discrete.ext (Discrete.eq_of_hom η)
          simp
        map₂_whisker_right {_ _ _ f g} η h := by
          obtain rfl : f = g := Discrete.ext (Discrete.eq_of_hom η)
          simp
        map₂_left_unitor f :=
          (X.comp (stdTriangle (le_refl _) (leOfHom f.as))).inv_hom_id.symm.trans
            (congrArg (_ ≫ ·) (comp_stdTriangle_refl_left X _))
        map₂_right_unitor f :=
          (X.comp (stdTriangle (leOfHom f.as) (le_refl _))).inv_hom_id.symm.trans
            (congrArg (_ ≫ ·) (comp_stdTriangle_refl_right X _))
        map₂_associator f g h := by
          have hf := leOfHom f.as
          have hg := leOfHom g.as
          have hh := leOfHom h.as
          have e := X.comp_assoc (stdTriangle hg hh) (stdTriangle (hf.trans hg) hh)
            (stdTriangle hf (hg.trans hh)) (stdTriangle hf hg) (stdTetrahedron hf hg hh)
            (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
            (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
            (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
            (stdSimplex.ext _ _ fun q => by fin_cases q <;> rfl)
          refine Eq.trans ?_ (congrArg (fun θ => (X.comp (stdTriangle (hf.trans hg) hh)).inv ≫
            (X.comp (stdTriangle hf hg)).inv ▷ X.map (stdEdge hh) ≫ θ) e)
          rw [inv_hom_whiskerRight_assoc, Iso.inv_hom_id]
          rfl }, ?_⟩
    exact ext_of_lt (fun _ => rfl) (fun _ _ => HEq.rfl) fun _ _ _ _ => HEq.rfl

/-- **The rows of a bicategory form its 2-nerve**: the simplices of dimension `n` of the row at
`[l]` are the strictly unitary pseudofunctors from `[n]` to the bicategory of chains of `l`
composable 2-cells.  Such a pseudofunctor is a chain of `l` icons between strictly unitary
pseudofunctors from `[n]`. -/
theorem bijective_rows (B : Type v) [Bicategory.{w, w'} B] (l : SimplexCategory) (n : ℕ) :
    Function.Bijective
      fun F : StrictlyUnitaryPseudofunctor (LocallyDiscrete (Fin (n + 1))) (Chains B l) =>
        ((SimplexData.ofPseudofunctor F).toDiagram : ((rows B).obj (op fun _ => l)) _⦋n⦌) :=
  bijective_duskinNerve _ n

end ComparisonTheorems.TCPresentation

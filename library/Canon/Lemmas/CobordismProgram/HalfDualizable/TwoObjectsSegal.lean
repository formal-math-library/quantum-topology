import Canon.CobordismProgram.HalfDualizable
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.UnderlyingSegalTwo
import Canon.Lemmas.HigherCat.VertexPowerSegal

/-!
# The Segal conditions of the full sub-(∞,2)-category on two objects

For a 2-uple Segal space `X` the bisimplicial space `CobordismProgram.twoObjects X x` satisfies
the Segal condition in both directions: each of its slices is a levelwise homotopy fibre product
of a slice of `X`, of powers of the levels with first index `0`, and of powers of the labels.

## Main results

* `CobordismProgram.isSegalSpace_twoObjects_obj`: the second direction.
* `CobordismProgram.isSegalSpace_twoObjects_flip_obj`: the first direction.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismProgram

variable {X : NUpleSimplicialSpace.{0} 2} (hX : IsNUpleSegal X) (x : Fin 2 → X.Obj)

/-- One index as a multi-index. -/
abbrev oneEntryIndex : SimplexCategory ⥤ (Fin 1 → SimplexCategory) :=
  Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory

include hX in
/-- With the first index fixed, the levels of a 2-uple Segal space form a Segal space. -/
theorem isSegalSpace_splitFirst_obj (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace (oneEntryIndex.op ⋙ ((splitFirst 1).obj X).obj a) := by
  have h := hX (0 : Fin 1).succ ((consAt 1 a.unop).obj fun _ => a.unop)
  rw [← NUpleSimplicialSpace.slice_curry_obj] at h
  have e : sliceFunctor (0 : Fin 1) (fun _ => a.unop) = oneEntryIndex :=
    Functor.pi_ext _ _ fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  rwa [NUpleSimplicialSpace.slice, e] at h

include hX in
/-- With the second index fixed, the levels of a 2-uple Segal space form a Segal space. -/
theorem isSegalSpace_splitFirst_flip (b : SimplexCategory) :
    IsSegalSpace ((splitFirst 1).obj X ⋙ (evaluation _ _).obj (op (oneEntryIndex.obj b))) := by
  have h := hX 0 fun _ => b
  rw [NUpleSimplicialSpace.slice, sliceFunctor_zero_eq] at h
  exact h.of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun {a a'} φ => by simp)

/-- The labels form a Kan complex. -/
theorem kanComplex_labels : SSet.KanComplex ((SimplicialObject.const Type).obj (Fin 2)) :=
  discrete_kanComplex (Fin 2)

include hX in
/-- With the first index fixed, the sub-(∞,2)-category on two objects is a Segal space. -/
theorem isSegalSpace_twoObjects_obj (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((twoObjects X x).obj a) := by
  let S := (splitFirst 1).obj X
  let K : SSet.{0} := (SimplicialObject.const Type).obj (Fin 2)
  have := kanComplex_labels
  have := kanComplex_vertexPower a K
  let Φ := oneEntryIndex.op ⋙ Prod.sectR a (Fin 1 → SimplexCategory)ᵒᵖ
  let f := Functor.uncurry.map ((vertexMaps 1).app S)
  let g := Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x))
  suffices h : IsSegalSpace (hoPullbackFunctor (Functor.whiskerLeft Φ f)
      (Functor.whiskerLeft Φ g)) from h.of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
        fun φ => (Category.comp_id _).trans (Category.id_comp _).symm)
  refine isSegalSpace_hoPullbackFunctor _ _ ?_ ?_ ?_
  · let e : oneEntryIndex.op ⋙ S.obj a ≅ Φ ⋙ Functor.uncurry.obj S :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun {b b'} φ => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (S.obj a).map (oneEntryIndex.op.map φ) =
          (S.map (𝟙 a)).app _ ≫ (S.obj a).map (oneEntryIndex.op.map φ)
        simp
    exact (isSegalSpace_splitFirst_obj hX a).of_iso e
  · exact (isSegalSpace_comp_vertexPower_obj (isSegalSpace_splitFirst_obj hX (op ⦋0⦌)) a).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun {b b'} φ => by simp [Φ, S])
  · exact (isSegalSpace_const ((vertexPower.obj a).obj K)).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun {b b'} φ => by simp [Φ])

include hX in
/-- With the second index fixed, the sub-(∞,2)-category on two objects is a Segal space. -/
theorem isSegalSpace_twoObjects_flip_obj (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((twoObjects X x).flip.obj b) := by
  let S := (splitFirst 1).obj X
  let K : SSet.{0} := (SimplicialObject.const Type).obj (Fin 2)
  let k : (Fin 1 → SimplexCategory)ᵒᵖ := oneEntryIndex.op.obj b
  have := kanComplex_labels
  have : SSet.KanComplex ((S.obj (op ⦋0⦌)).obj k) := (isSegalSpace_splitFirst_flip hX b.unop).1 0
  let Φ := Prod.sectL SimplexCategoryᵒᵖ k
  let f := Functor.uncurry.map ((vertexMaps 1).app S)
  let g := Functor.uncurry.map ((vertexPowers 1).map (labelPoints X x))
  suffices h : IsSegalSpace (hoPullbackFunctor (Functor.whiskerLeft Φ f)
      (Functor.whiskerLeft Φ g)) from h.of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
        fun φ => (Category.comp_id _).trans (Category.id_comp _).symm)
  refine isSegalSpace_hoPullbackFunctor _ _ ?_ ?_ ?_
  · let e : S ⋙ (evaluation _ _).obj k ≅ Φ ⋙ Functor.uncurry.obj S :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun {a a'} φ => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (S.map φ).app k = (S.map φ).app k ≫ (S.obj a').map (𝟙 k)
        simp
    exact (isSegalSpace_splitFirst_flip hX b.unop).of_iso e
  · let e : vertexPower.flip.obj ((S.obj (op ⦋0⦌)).obj k) ≅
        Φ ⋙ Functor.uncurry.obj ((vertexPowers 1).obj (S.obj (op ⦋0⦌))) :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun {a a'} φ => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        show (vertexPower.map φ).app ((S.obj (op ⦋0⦌)).obj k) =
          (((vertexPowers 1).obj (S.obj (op ⦋0⦌))).map φ).app k ≫
            (((vertexPowers 1).obj (S.obj (op ⦋0⦌))).obj a').map (𝟙 k)
        simp
        rfl
    exact (isSegalSpace_vertexPower_flip_obj ((S.obj (op ⦋0⦌)).obj k)).of_iso e
  · exact (isSegalSpace_vertexPower_flip_obj K).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun {a a'} φ => by simp [Φ])

end CobordismProgram

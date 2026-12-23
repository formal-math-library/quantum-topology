import Canon.DerivedGeometry.DG.Comparison
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.CellCoordinates

/-!
# Forms with coefficients in subalgebras

A map of dg algebras with a linear left inverse is injective on forms, and if a directed family of
maps reaches every coefficient it reaches every form. A map into the cycles of the forms whose
values come from such a subalgebra lifts to its cycles.

* `DerivedGeometry.mapForms_injective`, `DerivedGeometry.exists_mapForms_eq_of_exhausted`.
* `DerivedGeometry.cyclesLift`: the lift.
-/

universe u v

open CategoryTheory Simplicial Opposite DirectSum CommDGAlgCat
open DerivedGeometry.CellCoordinates
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {S T : CommDGAlgCat.{u} k} {i : S ⟶ T}

/-- A map with a linear left inverse is injective on forms. -/
theorem mapForms_injective (r : T.obj.carrier →ₗ[k] S.obj.carrier)
    (hr : ∀ a, r (i.hom.toAlgHom a) = a) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (mapForms i d) := by
  let e := GradedTensorProduct.of k T.obj.deg ((polynomialForms k).obj d).obj.deg
  let e' := GradedTensorProduct.of k S.obj.deg ((polynomialForms k).obj d).obj.deg
  let L : (Level T d).obj.carrier →ₗ[k] (Level S d).obj.carrier :=
    e'.toLinearMap ∘ₗ r.rTensor ((polynomialForms k).obj d).obj.carrier ∘ₗ e.symm.toLinearMap
  have h : ∀ x, L (mapForms i d x) = x := fun x => by
    induction x using level_induction with
    | h0 => rw [map_zero, map_zero]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | h p q a w _ _ => exact congrArg (fun a => tm a w) (hr a)
  exact Function.LeftInverse.injective h

/-- A directed family that reaches every coefficient reaches every form. -/
theorem exists_mapForms_eq_of_exhausted {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)]
    [Nonempty I] {S : I → CommDGAlgCat.{u} k} (f : ∀ j, S j ⟶ T)
    (hf : ∀ a : T.obj.carrier, ∃ j, ∀ j', j ≤ j' → ∃ b, (f j').hom.toAlgHom b = a)
    {d : SimplexCategoryᵒᵖ} (x : (Level T d).obj.carrier) :
    ∃ j, ∀ j', j ≤ j' → ∃ y, mapForms (f j') d y = x := by
  induction x using level_induction with
  | h0 => exact ⟨Classical.arbitrary I, fun j _ => ⟨0, map_zero _⟩⟩
  | hadd x y hx hy =>
    obtain ⟨j, hj⟩ := hx
    obtain ⟨l, hl⟩ := hy
    obtain ⟨m, hjm, hlm⟩ := exists_ge_ge j l
    refine ⟨m, fun m' hm => ?_⟩
    obtain ⟨a, ha⟩ := hj m' (hjm.trans hm)
    obtain ⟨b, hb⟩ := hl m' (hlm.trans hm)
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | h p q a w _ _ =>
    obtain ⟨j, hj⟩ := hf a
    refine ⟨j, fun j' hj' => ?_⟩
    obtain ⟨b, hb⟩ := hj j' hj'
    exact ⟨tm b w, congrArg (fun a => tm a w) hb⟩

/-- A cycle of degree zero whose form comes from a subalgebra comes from a cycle there. -/
theorem exists_zeroCyclesMap_eq {d : SimplexCategoryᵒᵖ} (hd : Function.Injective (mapForms i d))
    (w : zeroCycles (Level T d)) (hw : ∃ z, mapForms i d z = w.1) :
    ∃ z, zeroCyclesMap ((tensorFormsHom i).app d) z = w := by
  obtain ⟨z, hz⟩ := hw
  have h0 : (decompose (Level S d).obj.deg z 0 : (Level S d).obj.carrier) = z := hd <| by
    refine (CommDGAlgCat.map_decompose ((tensorFormsHom i).app d) z 0).trans ?_
    rw [show ((tensorFormsHom i).app d).hom.toAlgHom z = w.1 from hz,
      decompose_of_mem_same _ w.2.1]
  have hdz : (Level S d).obj.d z = 0 := hd <| by
    refine (((tensorFormsHom i).app d).hom.map_d z).trans ?_
    rw [show ((tensorFormsHom i).app d).hom.toAlgHom z = w.1 from hz, w.2.2, map_zero]
  exact ⟨⟨z, h0 ▸ (decompose (Level S d).obj.deg z 0).2, hdz⟩, Subtype.ext hz⟩

section Lift

variable (hi : ∀ d, Function.Injective (mapForms i d))
  {A : SimplicialObject (CommAlgCat.{u} k)} (φ' : A ⟶ cycleAlgebra T)
  (h : ∀ (d : SimplexCategoryᵒᵖ) (a : A.obj d), ∃ z, mapForms i d z = ((φ'.app d).hom a).1)

theorem zeroCyclesMap_injective_of_mapForms (d : SimplexCategoryᵒᵖ) (hd : Function.Injective
    (mapForms i d)) : Function.Injective (zeroCyclesMap ((tensorFormsHom i).app d)) :=
  fun _ _ e => Subtype.ext (hd (congrArg Subtype.val e))

include hi h in
theorem mem_range_zeroCyclesMap (d : SimplexCategoryᵒᵖ) (a : A.obj d) :
    (φ'.app d).hom a ∈ (zeroCyclesMap ((tensorFormsHom i).app d)).range :=
  exists_zeroCyclesMap_eq (hi d) ((φ'.app d).hom a) (h d a)

/-- The lift to the cycles with coefficients in the subalgebra. -/
def cyclesLiftApp (d : SimplexCategoryᵒᵖ) : A.obj d →ₐ[k] zeroCycles (Level S d) :=
  ((AlgEquiv.ofInjective _ (zeroCyclesMap_injective_of_mapForms d (hi d))).symm.toAlgHom).comp
    ((φ'.app d).hom.codRestrict _ (mem_range_zeroCyclesMap hi φ' h d))

theorem mapForms_cyclesLiftApp (d : SimplexCategoryᵒᵖ) (a : A.obj d) :
    mapForms i d (cyclesLiftApp hi φ' h d a).1 = ((φ'.app d).hom a).1 := by
  refine congrArg Subtype.val (?_ :
    zeroCyclesMap ((tensorFormsHom i).app d) (cyclesLiftApp hi φ' h d a) = (φ'.app d).hom a)
  exact congrArg Subtype.val ((AlgEquiv.ofInjective _
    (zeroCyclesMap_injective_of_mapForms d (hi d))).apply_symm_apply
      ⟨(φ'.app d).hom a, mem_range_zeroCyclesMap hi φ' h d a⟩)

/-- The map to the cycles of the subalgebra. -/
def cyclesLift : A ⟶ cycleAlgebra S where
  app d := CommAlgCat.ofHom (cyclesLiftApp hi φ' h d)
  naturality d e g := by
    ext a
    refine Subtype.ext (hi e ?_)
    refine (mapForms_cyclesLiftApp hi φ' h e _).trans (Eq.trans ?_
      (congrArg (fun f : (tensorForms S).obj d ⟶ (tensorForms T).obj e =>
        f.hom.toAlgHom (cyclesLiftApp hi φ' h d a).1) ((tensorFormsHom i).naturality g)).symm)
    refine (congrArg Subtype.val (NatTrans.naturality_apply φ' g a)).trans ?_
    exact congrArg ((tensorForms T).map g).hom.toAlgHom (mapForms_cyclesLiftApp hi φ' h d a).symm

theorem mapForms_cyclesLift (d : SimplexCategoryᵒᵖ) (a : A.obj d) :
    mapForms i d (((cyclesLift hi φ' h).app d).hom a).1 = ((φ'.app d).hom a).1 :=
  mapForms_cyclesLiftApp hi φ' h d a

end Lift

end DerivedGeometry

end

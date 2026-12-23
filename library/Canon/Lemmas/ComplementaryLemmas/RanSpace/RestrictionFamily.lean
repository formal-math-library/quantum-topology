import Canon.LanglandsStatement.RestrictionFamily
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.RelativeNerveCartesian
import Canon.Lemmas.InfinityCat.RelativeNerveConeAdjoint

/-!
# Families of restrictions over a small category

A diagram `D` of quasicategories on a small category `I`, read as restriction functors, has a family
over the opposite of the nerve of `I` whose Cartesian edges are the restrictions.  When the
restrictions have left adjoints the family is a coCartesian fibration whose transports are these
left adjoints, so they preserve colimits, and its fibre over `i` is the value `D i`.

## Main results

* `ComplementaryLemmas.RestrictionFamily.isCoCartesianFibration_proj`: the fibration.
* `ComplementaryLemmas.RestrictionFamily.preservesSmallColimits_transport`: its transports.
* `ComplementaryLemmas.RestrictionFamily.exists_iso_fibre`: its fibres.
* `ComplementaryLemmas.RestrictionFamily.isCartesianEdge_cone`: the edges of a cone are Cartesian.
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace ComplementaryLemmas.RestrictionFamily

open InfinityCat InfinityCat.Monadicity LanglandsStatement

variable {I : Type w} [SmallCategory I] {D : I ⥤ SSet.{w}}

section

variable (hD : ∀ i, Quasicategory (D.obj i))

include hD

/-- The opposite values of a diagram of quasicategories are quasicategories. -/
theorem quasicategory_op_obj (i : I) : Quasicategory ((D ⋙ opFunctor).obj i) :=
  have := hD i
  SSet.JoyalHorn.quasicategory_op

/-- The projection of the family is an inner fibration. -/
theorem innerFibration_proj : InnerFibration (restrictionFamily.proj D) :=
  have := Monadicity.innerFibration_proj (D ⋙ opFunctor) (quasicategory_op_obj hD)
  SSet.JoyalHorn.innerFibration_op

/-- **The family is a coCartesian fibration** when the restrictions have left adjoints. -/
theorem isCoCartesianFibration_proj
    (hl : ∀ {i j : I} (f : i ⟶ j), ∃ l : (⟨D.obj j, hD j⟩ : SSet.QCat.{w}) ⟶ ⟨D.obj i, hD i⟩,
      Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk (D.map f)))) :
    IsCoCartesianFibration (restrictionFamily.proj D) :=
  isCoCartesianFibration_op_proj_of_adjunction (quasicategory_op_obj hD) fun f => by
    obtain ⟨l, ⟨a⟩⟩ := hl f
    exact ⟨qcatOpMap l, ⟨a.op⟩⟩

/-- The family has Cartesian lifts, given by the restrictions. -/
theorem exists_cartesian_edge (y : (restrictionFamily D) _⦋0⦌) (g : (nerve I).op _⦋1⦌)
    (hg : (nerve I).op.δ 0 g = (restrictionFamily.proj D).app _ y) :
    ∃ e : (restrictionFamily D) _⦋1⦌, (restrictionFamily D).δ 0 e = y ∧
      (restrictionFamily.proj D).app _ e = g ∧
        SSet.IsCartesianEdge (restrictionFamily.proj D) e := by
  have hq := isCoCartesianFibration_proj_comp (F := D ⋙ opFunctor) (quasicategory_op_obj hD)
    (𝟙 (nerve I))
  obtain ⟨g, rfl⟩ := opObjEquiv.symm.surjective g
  obtain ⟨y, rfl⟩ := opObjEquiv.symm.surjective y
  obtain ⟨e, he₁, hep, he⟩ := hq.2 y g (by
    have h := congrArg opObjEquiv hg
    rw [op_δ] at h
    simp only [Equiv.apply_symm_apply] at h
    exact h)
  refine ⟨opObjEquiv.symm e, ?_, congrArg opObjEquiv.symm hep, ?_⟩
  · change (Export.relativeNerve (D ⋙ opFunctor)).op.δ 0 (opObjEquiv.symm e) = _
    rw [op_δ]
    exact congrArg opObjEquiv.symm he₁
  · refine isCartesianEdge_op_of_isCoCartesianEdge ?_
    rw [Category.comp_id] at he
    exact he

/-- **The transports of the family preserve small colimits.** -/
theorem preservesSmallColimits_transport (s t : (nerve I).op _⦋0⦌) (f : Edge s t)
    (T : (fibre (restrictionFamily.proj D) s : SSet.{w}) ⟶ fibre (restrictionFamily.proj D) t)
    (hT : IsAssociatedFunctor (restrictionFamily.proj D) f T) :
    SSet.PreservesSmallColimits.{v} T :=
  have := innerFibration_proj hD
  preservesSmallColimits_associatedFunctor f (quasicategory_fibre _ s) (quasicategory_fibre _ t) T
    hT fun y hy => exists_cartesian_edge hD y f.edge (f.tgt_eq.trans hy.symm)

end

variable (D)

/-- The value at an index as a part of the family. -/
noncomputable def value (i : I) : D.obj i ⟶ restrictionFamily D :=
  opFunctorCompOpFunctorIso.inv.app (D.obj i) ≫ opFunctor.map (valueIncl (D ⋙ opFunctor) i)

/-- The value lies over its index. -/
theorem value_proj (i : I) :
    value D i ≫ restrictionFamily.proj D = SSet.const (opObjEquiv.symm (objVertex i)) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((opFunctor.map_comp _ _).symm.trans
    (congrArg opFunctor.map (valueIncl_proj (F := D ⋙ opFunctor) i)))).trans rfl)

/-- The value maps injectively. -/
theorem mono_value (i : I) : Mono (value D i) := by
  have : Mono (valueIncl (D ⋙ opFunctor) i) := by
    have h : valueToFibre (D ⋙ opFunctor) (𝟙 (nerve I)) i ≫
        (fibre (Export.relativeNerve.proj (D ⋙ opFunctor) ≫ 𝟙 _) _).ι =
          valueIncl (D ⋙ opFunctor) i := Subcomplex.lift_ι _ _
    have : IsIso (valueToFibre (D ⋙ opFunctor) (𝟙 (nerve I)) i) :=
      (fibreValueIso (D ⋙ opFunctor) (𝟙 _) i).isIso_hom
    rw [← h]
    infer_instance
  have : opFunctor.{w}.PreservesMonomorphisms :=
    inferInstanceAs opEquivalence.functor.PreservesMonomorphisms
  have : Mono (opFunctor.map (valueIncl (D ⋙ opFunctor) i)) := inferInstance
  exact mono_comp' (inferInstance : Mono (opFunctorCompOpFunctorIso.inv.app (D.obj i))) this

/-- The fibre over an index is the image of the value. -/
theorem range_value (i : I) :
    Subcomplex.range (value D i) =
      fibre (restrictionFamily.proj D) (opObjEquiv.symm (objVertex i)) := by
  refine le_antisymm (range_le_fibre _ _ _ (value_proj D i)) ?_
  rintro ⟨k⟩ x ⟨φ, hφ⟩
  let a : (Export.relativeNerve (D ⋙ opFunctor)).obj (op k) := opObjEquiv x
  have ha : SSet.yonedaEquiv.symm a ≫ Export.relativeNerve.proj (D ⋙ opFunctor) =
      SSet.const (objVertex i) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine (congrArg opObjEquiv hφ).symm.trans ?_
    exact congrArg (fun g : k ⟶ ⦋0⦌ => (nerve I).map g.op (objVertex i)) (Subsingleton.elim _ _)
  obtain ⟨v, hv⟩ := exists_eq_comp_valueIncl (SSet.yonedaEquiv.symm a) ha
  refine ⟨(opFunctorCompOpFunctorIso.app (D.obj i)).hom.app _
    (opObjEquiv.symm (SSet.yonedaEquiv v)), ?_⟩
  refine (congrArg ((opFunctor.map (valueIncl (D ⋙ opFunctor) i)).app _) ?_).trans
    (congrArg opObjEquiv.symm ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hv).trans (Equiv.apply_symm_apply _ a))))
  rfl

/-- **The fibre of the family over an index is the value there.** -/
theorem exists_iso_fibre (i : I) :
    ∃ e : D.obj i ≅ (fibre (restrictionFamily.proj D) (opObjEquiv.symm (objVertex i)) : SSet.{w}),
      e.hom ≫ (fibre (restrictionFamily.proj D) _).ι = value D i := by
  have := mono_value D i
  exact ⟨asIso (Subcomplex.toRange (value D i)) ≪≫
    Subcomplex.toSSetFunctor.mapIso (eqToIso (range_value D i)), rfl⟩

variable {D}

/-- A map to the family over a single index is a map to the value there. -/
theorem exists_comp_value_eq {K : SSet.{w}} {i : I} (f : K ⟶ restrictionFamily D)
    (hf : f ≫ restrictionFamily.proj D = SSet.const (opObjEquiv.symm (objVertex i))) :
    ∃ g, g ≫ value D i = f := by
  obtain ⟨e, he⟩ := exists_iso_fibre D i
  exact ⟨Subcomplex.lift f (range_le_fibre _ _ _ hf) ≫ e.inv, by
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.lift_ι]⟩

/-- Every vertex of the base is an index. -/
theorem exists_eq_objVertex (s : (nerve I).op _⦋0⦌) :
    ∃ i : I, s = opObjEquiv.symm (objVertex i) := by
  obtain ⟨c, rfl⟩ := opObjEquiv.symm.surjective s
  let c' : ComposableArrows I 0 := c
  exact ⟨c'.obj 0, congrArg opObjEquiv.symm (ComposableArrows.ext₀ rfl)⟩

/-- The map of a cone is, over an index, the component of the cone. -/
theorem cone_value {C : SSet.{w}} (β : (Functor.const _).obj C ⟶ D) (i : I) :
    lift (𝟙 C) (SSet.const (opObjEquiv.symm (objVertex i))) ≫ restrictionFamilyCone β =
      β.app i ≫ value D i := by
  ext n x
  exact congrArg opObjEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app
    (InfinityCat.lift_relativeNerveCone (G := D ⋙ opFunctor) (C := C.op)
      { app := fun j => opFunctor.map (β.app j)
        naturality := fun j k f => (Category.id_comp _).trans ((congrArg opFunctor.map
          ((Category.id_comp _).symm.trans (β.naturality f))).trans (opFunctor.map_comp _ _)) } i)
    _) (opObjEquiv.symm x))

/-- The map of a cone carries the edges at a fixed object to Cartesian edges. -/
theorem isCartesianEdge_cone (hD : ∀ i, Quasicategory (D.obj i)) {C : SSet.{w}}
    (hC : Quasicategory C) (β : (Functor.const _).obj C ⟶ D) (x : C _⦋0⦌)
    (g : (nerve I).op _⦋1⦌) :
    SSet.IsCartesianEdge (restrictionFamily.proj D)
      ((restrictionFamilyCone β).app _ ((C.σ 0 x, g) : (C ⊗ (nerve I).op : SSet.{w}) _⦋1⦌)) := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  refine isCartesianEdge_op_of_isCoCartesianEdge (isCoCartesianEdge_relativeNerveCone
    (G := D ⋙ opFunctor) (C := C.op) (quasicategory_op_obj hD) _
    (e := opObjEquiv ((opTensor C.op (nerve I)).app _
      ((opFunctorCompOpFunctorIso.inv.app C).app _ (C.σ 0 x), g)))
    (isCoCartesianEdge_snd_of_invertible ?_))
  refine JoyalHorn.nonempty_invStruct_of_edge_eq ?_
    ⟨Edge.InvStruct.invStructId (X := C.op) (opObjEquiv.symm x)⟩
  exact op_σ C 0 (opObjEquiv.symm x)

end ComplementaryLemmas.RestrictionFamily

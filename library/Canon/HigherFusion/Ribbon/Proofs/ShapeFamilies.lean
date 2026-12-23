import Canon.HigherFusion.Ribbon.Proofs.BoxLifts
import Canon.Lemmas.HigherFusion.Ribbon.ContainingIntervals

/-!
# Cells of a given shape around cells

For a multi-index `k` and a cell `J`, a shape element is a map `g` from the numbers of intervals
of `J` to `k` with separated families of `k` intervals over the parameters of `J` around the
intervals of `J` along `g`.  Forgetting the families is a levelwise weak equivalence of the
singular presheaves, as families over prisms are joined by convex combinations, so it is inverted
by every space indexed by numbers of intervals.

## Main definitions

* `HigherFusion.indexMaps k`: the maps to `k`, as a presheaf on boxes.
* `HigherFusion.shapeElements k`, `HigherFusion.shapeForget k`

## Main results

* `HigherFusion.SingularSimplex.app_indexMaps`: singular simplices of maps to `k` are constant.
* `HigherFusion.isWeakEquivalence_precomp_shapeForget`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

variable (k : Fin 3 → SimplexCategory)

/-- The maps from the numbers of intervals to `k`, as a presheaf on boxes. -/
noncomputable def indexMaps : BoxCellᵒᵖ ⥤ Type :=
  BoxCell.toIndex.op ⋙ coyoneda.obj (op (op k))

/-- A map of the numbers of intervals to `k` and separated families of `k` intervals around the
intervals along it. -/
def ShapeElement (J : BoxCell) : Type :=
  {x : (op k ⟶ op (BoxCell.toIndex.obj J)) × (∀ i, IntSimplex (k i).len J.cell.dim) //
    ∀ i, IsSeparatedFamily (x.2 i) ∧
      IntervalsWithin ((x.2 i).reindex (x.1.unop i).toOrderHom) (J.cell.I i)}

variable {k}

/-- Two shape elements with the same map and families are equal. -/
theorem ShapeElement.ext {J : BoxCell} {x y : ShapeElement k J} (h₁ : x.1.1 = y.1.1)
    (h₂ : x.1.2 = y.1.2) : x = y :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- A shape element pulled back along an operator. -/
noncomputable def ShapeElement.comap {J' J : BoxCell} (e : J' ⟶ J) (x : ShapeElement k J) :
    ShapeElement k J' :=
  ⟨(x.1.1 ≫ (BoxCell.toIndex.map e).op, fun i => (x.1.2 i).spatial e.1.1), fun i =>
    ⟨(x.2 i).1.spatial _, fun j s =>
      ⟨((x.2 i).2 (e.1.2 i j) (ExtSimplex.map e.1.1 s)).1.trans (e.2 i j s).1,
        (e.2 i j s).2.trans ((x.2 i).2 (e.1.2 i j) (ExtSimplex.map e.1.1 s)).2⟩⟩⟩

variable (k)

/-- The shape elements, as a presheaf on boxes. -/
noncomputable def shapeElements : BoxCellᵒᵖ ⥤ Type where
  obj J := ShapeElement k J.unop
  map e := ↾fun x => x.comap e.unop
  map_id _ := TypeCat.homEquiv.injective (funext fun _ =>
    ShapeElement.ext (Category.comp_id _) (funext fun _ => IntSimplex.spatial_id _))
  map_comp e e' := TypeCat.homEquiv.injective (funext fun x =>
    ShapeElement.ext (Category.assoc x.1.1 (BoxCell.toIndex.map e.unop).op
      (BoxCell.toIndex.map e'.unop).op).symm
      (funext fun i => IntSimplex.spatial_comp e'.unop.1.1 e.unop.1.1 (x.1.2 i)))

/-- The map of a shape element. -/
noncomputable def shapeForget : shapeElements k ⟶ indexMaps k where
  app _ := ↾fun x => x.1.1
  naturality _ _ _ := rfl

variable {k}

/-- **A singular simplex of maps to `k` is constant.** -/
theorem SingularSimplex.app_indexMaps {J : BoxCellᵒᵖ} {n : SimplexCategoryᵒᵖ}
    (σ : SingularSimplex boxParam (indexMaps k ⋙ discrete) J n) {K : BoxCellᵒᵖ} (f : J ⟶ K)
    (q : boxParam.obj K.unop ⟶ n.unop) :
    σ.app f q = (indexMaps k).map f (σ.app (𝟙 J) (SimplexCategory.const _ _ 0)) := by
  have hid : ∀ (L : BoxCell) {m : SimplexCategory} (α : m ⟶ boxParam.obj L)
      (x : (indexMaps k).obj (op L)),
      (indexMaps k).map (restrictOperator L.cell α.toOrderHom).op x = x :=
    fun L _ α x => Category.comp_id x
  let val : ∀ {m : SimplexCategory} (α : m ⟶ boxParam.obj J.unop) (t : m ⟶ n.unop),
      (indexMaps k).obj J := fun α t =>
    σ.app (K := op (J.unop.cell.restrictParam α.toOrderHom : BoxCell))
      (restrictOperator J.unop.cell α.toOrderHom).op t
  have lift : ∀ {L : BoxCellᵒᵖ} (g : J ⟶ L) {m : SimplexCategory} (α : m ⟶ boxParam.obj J.unop)
      (r : boxParam.obj L.unop ⟶ m) (t : m ⟶ n.unop), r ≫ α = boxParam.map g.unop →
      σ.app g (r ≫ t) = (indexMaps k).map g (val α t) := fun {L} g m α r t hr => by
    obtain ⟨h, ⟨hg, hh⟩, -⟩ :=
      (isParameterLift_restrictOperator J.unop α).2 L.unop g.unop r hr
    have hh' : boxParam.map h = r := (Category.comp_id _).symm.trans hh
    have e : (restrictOperator J.unop.cell α.toOrderHom).op ≫ h.op = g := Quiver.Hom.unop_inj hg
    have := σ.naturality h.op (restrictOperator J.unop.cell α.toOrderHom).op t
    rw [e] at this
    rw [← hh']
    refine this.trans ?_
    rw [← e, Functor.map_comp_apply, hid]
    rfl
  let u := SimplexCategory.const ⦋0⦌ (boxParam.obj K.unop) 0
  let r : K ⟶ op (K.unop.cell.restrictParam u.toOrderHom : BoxCell) :=
    (restrictOperator K.unop.cell u.toOrderHom).op
  let v := SimplexCategory.const ⦋0⦌ (boxParam.obj J.unop) 0
  let s : J ⟶ op (J.unop.cell.restrictParam v.toOrderHom : BoxCell) :=
    (restrictOperator J.unop.cell v.toOrderHom).op
  let E : ⦋1⦌ ⟶ boxParam.obj J.unop :=
    SimplexCategory.mkOfLe 0 ((boxParam.map f.unop).toOrderHom 0) (Fin.zero_le _)
  let T : ⦋1⦌ ⟶ n.unop := SimplexCategory.mkOfLe 0 (q.toOrderHom 0) (Fin.zero_le _)
  have ext0 : ∀ {b : SimplexCategory} (a a' : ⦋0⦌ ⟶ b), a.toOrderHom 0 = a'.toOrderHom 0 →
      a = a' := fun a a' h => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
    exact h))
  have h₁ : σ.app (f ≫ r) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ T) =
      (indexMaps k).map f (val E T) := by
    have hr : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ E = boxParam.map (f ≫ r).unop := ext0 _ _ rfl
    rw [lift (f ≫ r) E _ T hr, Functor.map_comp_apply, hid]
  have h₂ : σ.app (f ≫ r) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ T) = σ.app f q := by
    refine Eq.trans ?_ ((σ.naturality r f q).trans (hid _ _ _))
    exact congrArg (σ.app (f ≫ r)) (ext0 _ _ rfl)
  have h₃ : σ.app s (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ T) =
      val E T := by
    have hr : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ E = boxParam.map s.unop := ext0 _ _ rfl
    rw [lift s E _ T hr, hid]
  have h₄ : σ.app s (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ T) =
      σ.app (𝟙 J) (SimplexCategory.const _ _ 0) := by
    refine Eq.trans ?_ ((σ.naturality s (𝟙 J) (SimplexCategory.const _ _ 0)).trans (hid _ _ _))
    exact congrArg₂ (fun a b => σ.app a b) (Category.id_comp s).symm (ext0 _ _ rfl)
  rw [← h₂, h₁, ← h₃, h₄]

variable (k)

/-- Separated families of `k` intervals around the intervals of a cell along a map. -/
theorem exists_shapeElement {J : BoxCellᵒᵖ} (g : (indexMaps k).obj J) :
    ∃ x : (shapeElements k).obj J, x.1.1 = g := by
  choose K hK using fun i => exists_isSeparatedFamily_around
    (fun a b h s => J.unop.cell.separated i h s) (g.unop i).toOrderHom
  exact ⟨⟨(g, K), hK⟩, rfl⟩

/-- A chosen shape element of a map. -/
noncomputable def shapeSection {J : BoxCellᵒᵖ} (g : (indexMaps k).obj J) :
    (shapeElements k).obj J :=
  (exists_shapeElement k g).choose

/-- The section on singular simplices given by a chosen shape element at the cell. -/
noncomputable def singularSection (J : BoxCellᵒᵖ) :
    (singularPresheaf boxParam (indexMaps k ⋙ discrete)).obj J ⟶
      (singularPresheaf boxParam (shapeElements k ⋙ discrete)).obj J where
  app n := ↾fun σ =>
    { app := fun {K} f _ => (shapeElements k).map f
        (shapeSection k (SingularSimplex.app σ (𝟙 J) (SimplexCategory.const _ _ 0)))
      naturality := fun g f _ => Functor.map_comp_apply (shapeElements k) f g _ }
  naturality n n' a := TypeCat.homEquiv.injective (funext fun σ => by
    refine SingularSimplex.ext' fun K f q => ?_
    refine congrArg (fun g => (shapeElements k).map f (shapeSection k g)) ?_
    change SingularSimplex.app σ (𝟙 J) (SimplexCategory.const _ _ 0 ≫ a.unop) = _
    rw [SingularSimplex.app_indexMaps σ, Functor.map_id_apply])

/-- The vertices of a simplex of the interval at the vertices of a parameter simplex. -/
noncomputable def prismWeight {n : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj n)
    {m : SimplexCategory} (q : m ⟶ n.unop) : Fin (m.len + 1) → ℝ :=
  fun j => (((SSet.stdSimplex.objEquiv t).toOrderHom (q.toOrderHom j) : ℕ) : ℝ)

/-- The families of a singular simplex of shape elements moved to the chosen one. -/
noncomputable def shapeMix {J : BoxCellᵒᵖ} {n : SimplexCategoryᵒᵖ}
    (σ : SingularSimplex boxParam (shapeElements k ⋙ discrete) J n)
    (t : (Δ[1] : SSet.{0}).obj n) {K : BoxCellᵒᵖ} (f : J ⟶ K)
    (q : boxParam.obj K.unop ⟶ n.unop) : (shapeElements k).obj K :=
  let x : ShapeElement k K.unop := σ.app f q
  let y : ShapeElement k K.unop := (shapeElements k).map f
    (shapeSection k (σ.app (𝟙 J) (SimplexCategory.const _ _ 0)).1.1)
  have hy : y.1.1 = x.1.1 := by
    refine Eq.trans ?_ (SingularSimplex.app_indexMaps
      ((singularMap boxParam (Functor.whiskerRight (shapeForget k) discrete)).app J |>.app n σ)
      f q).symm
    exact congrArg (fun g => g ≫ (BoxCell.toIndex.map f.unop).op)
      (exists_shapeElement k _).choose_spec
  ⟨(x.1.1, fun i => IntSimplex.conv (prismWeight t q) (x.1.2 i) (y.1.2 i)), fun i =>
    ⟨(x.2 i).1.conv (y.2 i).1 _, (x.2 i).2.conv_outer
      (hy ▸ (y.2 i).2 : IntervalsWithin ((y.1.2 i).reindex (x.1.1.unop i).toOrderHom) _) _⟩⟩

/-- The homotopy that moves the families of singular simplices to the chosen ones. -/
noncomputable def shapeHomotopyMap (J : BoxCellᵒᵖ) :
    (singularPresheaf boxParam (shapeElements k ⋙ discrete)).obj J ⊗ (Δ[1] : SSet.{0}) ⟶
      (singularPresheaf boxParam (shapeElements k ⋙ discrete)).obj J where
  app n := ↾fun p =>
    { app := fun f q => shapeMix k p.1 p.2 f q
      naturality := fun {K L} g f q => by
        refine ShapeElement.ext ?_ (funext fun i => ?_)
        · exact (congrArg (fun x : ShapeElement k L.unop => x.1.1) (p.1.naturality g f q) :)
        · refine Eq.trans ?_ (IntSimplex.conv_spatial g.unop.1.1 (prismWeight p.2 q) _ _).symm
          exact congrArg₂ (IntSimplex.conv _)
            (congrArg (fun x : ShapeElement k L.unop => x.1.2 i) (p.1.naturality g f q))
            (congrArg (fun x : ShapeElement k L.unop => x.1.2 i)
              (Functor.map_comp_apply (shapeElements k) f g _)) }
  naturality n n' a := TypeCat.homEquiv.injective (funext fun p => by
    refine SingularSimplex.ext' fun K f q => ?_
    refine ShapeElement.ext rfl (funext fun i => congrArg (IntSimplex.conv _ _) ?_)
    refine congrArg (fun g => (ShapeElement.comap f.unop (shapeSection k g)).1.2 i) ?_
    have h := SingularSimplex.app_indexMaps
      ((singularMap boxParam (Functor.whiskerRight (shapeForget k) discrete)).app J |>.app n p.1)
      (𝟙 J) (SimplexCategory.const _ _ 0 ≫ a.unop)
    rw [Functor.map_id_apply] at h
    exact h)

/-- Forgetting the families is a levelwise weak equivalence of singular presheaves. -/
theorem isWeakEquivalence_singularMap_shapeForget (J : BoxCellᵒᵖ) :
    HigherCat.IsWeakEquivalence
      ((singularMap boxParam (Functor.whiskerRight (shapeForget k) discrete)).app J) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (singularSection k J) ?_ ?_
  · refine (HomotopyClass.mk_eq_of_homotopy
      { h := shapeHomotopyMap k J, h₀ := ?_, h₁ := ?_, rel := ?_ }).symm
    · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => ?_
      refine SingularSimplex.ext' fun K f q => ShapeElement.ext rfl (funext fun i => ?_)
      exact IntSimplex.conv_eq_left
        (c := prismWeight ((SSet.ι₀.app n σ).2) q) (fun j => Nat.cast_zero) _ _
    · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ => ?_
      refine SingularSimplex.ext' fun K f q => ShapeElement.ext ?_ (funext fun i => ?_)
      · refine Eq.trans (SingularSimplex.app_indexMaps
          ((singularMap boxParam (Functor.whiskerRight (shapeForget k) discrete)).app J |>.app n σ)
          f q) (congrArg (fun g => g ≫ (BoxCell.toIndex.map f.unop).op)
            (exists_shapeElement k _).choose_spec).symm
      · exact IntSimplex.conv_eq_right
          (c := prismWeight ((SSet.ι₁.app n σ).2) q) (fun j => Nat.cast_one) _ _
    · ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  · refine congrArg HomotopyClass.mk (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ =>
      SingularSimplex.ext' fun K f q => ?_)
    refine Eq.trans ?_ (SingularSimplex.app_indexMaps σ f q).symm
    exact congrArg (fun g => g ≫ (BoxCell.toIndex.map f.unop).op)
      (exists_shapeElement k _).choose_spec

variable {k}

/-- **Forgetting the families is inverted by every space indexed by numbers of intervals.** -/
theorem isWeakEquivalence_precomp_shapeForget {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ l, SSet.KanComplex (Y.obj l)) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerRight (shapeForget k) discrete) (BoxCell.toIndex.op ⋙ Y)) := by
  have h := (Bridge.isWeakEquivalence_precomp
    (α := singularMap boxParam (Functor.whiskerRight (shapeForget k) discrete))
    (G := BoxCell.toIndex.op ⋙ Y) (isWeakEquivalence_singularMap_shapeForget k)
    fun _ => hY _).comp
      (isWeakEquivalence_precomp_boxSingularUnit hY (shapeElements k ⋙ discrete))
  rw [← coherentNat.precomp_comp, singularUnit_singularMap, coherentNat.precomp_comp] at h
  exact (isWeakEquivalence_precomp_boxSingularUnit hY (indexMaps k ⋙ discrete)).of_comp_left h

end HigherFusion

end

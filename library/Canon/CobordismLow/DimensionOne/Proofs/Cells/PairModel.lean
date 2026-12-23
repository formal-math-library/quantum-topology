import Canon.CobordismLow.DimensionOne.Proofs.Cells.Classes
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Base
import Canon.CobordismLow.DimensionOne.Proofs.Cells.IndexHom
import Canon.CobordismLow.DimensionOne.Proofs.Lists.BaseShapes
import Canon.CobordismLow.DimensionOne.Proofs.Local.Corepresentable

/-!
# The images of a pairing among the lists

The diagram of a pairing becomes, after identifying its simplices without labels, levelwise
equivalent to the diagram of the families isomorphic to its images; so it is local in it.

## Main definitions

* `CobordismLow.DimensionOne.Cells.baseClass`: the families of straight components and caps.
* `CobordismLow.DimensionOne.Cells.pairClass`: the families isomorphic to images of a pairing.

## Main results

* `CobordismLow.DimensionOne.Cells.isLocal_baseToPairs`: a pairing is local in its images.
-/

open CategoryTheory Limits Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Cells

open Local

open Lists

/-- A map from a constant simplicial set to the nerve of a class of objects of a groupoid is a
weak equivalence when it gives one object in each isomorphism class, without automorphisms. -/
theorem isWeakEquivalence_of_constant {B : Type} [Category.{0} B] [hB : IsGroupoid B] {X : SSet.{0}}
    (hX : ∀ l : SimplexCategoryᵒᵖ, Function.Surjective
      (X.map (SimplexCategory.const l.unop ⦋0⦌ 0).op))
    {q : B → Prop} {hq : ∀ {x y : B}, (x ⟶ y) → q x → q y}
    (g : X ⟶ (nerveSub q hq : SSet.{0}))
    (hess : ∀ y, q y → ∃ x : X _⦋0⦌, Nonempty ((g.app (op ⦋0⦌) x).1.obj 0 ⟶ y))
    (hinj : ∀ x x' : X _⦋0⦌,
      Nonempty ((g.app (op ⦋0⦌) x).1.obj 0 ⟶ (g.app (op ⦋0⦌) x').1.obj 0) → x = x')
    (haut : ∀ x : X _⦋0⦌,
      Subsingleton ((g.app (op ⦋0⦌) x).1.obj 0 ⟶ (g.app (op ⦋0⦌) x).1.obj 0)) :
    Canon.IsWeakEquivalence g := by
  let A := Discrete (X _⦋0⦌)
  have hconst : ∀ {l : SimplexCategoryᵒᵖ} (z : (nerve A).obj l) (i : Fin (l.unop.len + 1)),
      z.obj i = z.obj 0 := fun z i => Discrete.ext
    (Discrete.eq_of_hom (z.map (homOfLE (Fin.zero_le i)))).symm
  let h : nerve A ⟶ X :=
    { app := fun l => ↾fun z => X.map (SimplexCategory.const l.unop ⦋0⦌ 0).op (z.obj 0).as
      naturality := fun l l' f => by
        ext z
        change X.map _ (z.obj (f.unop.toOrderHom 0)).as = X.map f (X.map _ (z.obj 0).as)
        rw [← Functor.map_comp_apply, hconst z]
        exact congrArg (fun e => X.map e (z.obj 0).as)
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) }
  have : IsIso h := (NatTrans.isIso_iff_isIso_app _).2 fun l => (isIso_iff_bijective _).2
    ⟨fun z z' e => by
      have e' : (z.obj 0).as = (z'.obj 0).as := by
        have e' := congrArg (X.map (SimplexCategory.const ⦋0⦌ l.unop 0).op) e
        simp only [h] at e'
        change X.map _ (X.map _ _) = X.map _ (X.map _ _) at e'
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply,
          show ((SimplexCategory.const l.unop ⦋0⦌ 0).op ≫
            (SimplexCategory.const ⦋0⦌ l.unop 0).op) = 𝟙 _ from
            Quiver.Hom.unop_inj (Subsingleton.elim _ _), Functor.map_id_apply,
          Functor.map_id_apply] at e'
        exact e'
      refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
      rw [hconst z, hconst z']
      exact Discrete.ext e', fun x => by
      obtain ⟨a, rfl⟩ := hX l x
      exact ⟨(Functor.const _).obj ⟨a⟩, rfl⟩⟩
  let G : A ⥤ B :=
    (nerveFunctor.preimage (X := Cat.of A) (Y := Cat.of B)
      (h ≫ g ≫ (nerveSub q hq).ι)).toFunctor
  have hG : nerveMap G = h ≫ g ≫ (nerveSub q hq).ι :=
    (nerveFunctor.map_preimage (X := Cat.of A) (Y := Cat.of B) (h ≫ g ≫ (nerveSub q hq).ι) :)
  have hobj : ∀ x : X _⦋0⦌, G.obj ⟨x⟩ = (g.app (op ⦋0⦌) x).1.obj 0 := fun x => by
    have e := congrArg (fun t => (t.app (op ⦋0⦌) (ComposableArrows.mk₀ (⟨x⟩ : A))).obj 0) hG
    refine e.trans (congrArg (fun y => (g.app (op ⦋0⦌) y).1.obj 0) ?_)
    exact (congrArg (fun e => X.map e x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
      (X.map_id_apply _ x)
  have hr : Canon.IsWeakEquivalence
      (restrictNerve (p := fun _ : A => True) (hp := fun _ h => h) (hq := hq) (F := G)
        fun x _ => (hobj x.as).symm ▸ (g.app (op ⦋0⦌) x.as).2) := by
    refine isWeakEquivalence_restrict _ (fun y hy => ?_) fun x y _ _ => ?_
    · obtain ⟨x, ⟨f⟩⟩ := hess y hy
      exact ⟨⟨x⟩, trivial, ⟨eqToHom (hobj x) ≫ f⟩⟩
    · refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ?_⟩
      obtain ⟨x⟩ := x
      obtain ⟨y⟩ := y
      obtain rfl := hinj x y ⟨eqToHom (hobj x).symm ≫ f ≫ eqToHom (hobj y)⟩
      have := haut x
      refine ⟨𝟙 _, ?_⟩
      exact (cancel_epi (eqToHom (hobj x).symm)).1
        ((cancel_mono (eqToHom (hobj x))).1 (Subsingleton.elim _ _))
  have : IsIso (nerveSub (A := A) (fun _ => True) (fun _ h => h)).ι :=
    (NatTrans.isIso_iff_isIso_app _).2 fun _ => (isIso_iff_bijective _).2
      ⟨fun _ _ e => Subtype.ext e, fun z => ⟨⟨z, trivial⟩, rfl⟩⟩
  have e : restrictNerve (p := fun _ : A => True) (hp := fun _ h => h) (hq := hq) (F := G)
        (fun x _ => (hobj x.as).symm ▸ (g.app (op ⦋0⦌) x.as).2) =
      ((nerveSub (A := A) (fun _ => True) (fun _ h => h)).ι ≫ h) ≫ g := by
    refine (cancel_mono (nerveSub q hq).ι).1 ?_
    simp only [Category.assoc]
    rw [← hG]
    rfl
  rw [e] at hr
  exact (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _)).1 hr

variable {d : Index} {l : SimplexCategoryᵒᵖ}

/-- A subdiagram containing the images of both maps of a pushout is everything. -/
theorem mem_of_isPushout {P Q R S : Diagram} {f : P ⟶ Q} {g : P ⟶ R} {i : Q ⟶ S} {j : R ⟶ S}
    (sq : IsPushout f g i j) (U : Sub S)
    (hi : ∀ {d : Index} {l : SimplexCategoryᵒᵖ} (u : (Q.obj d).obj l), U.Mem ((i.app d).app l u))
    (hj : ∀ {d : Index} {l : SimplexCategoryᵒᵖ} (u : (R.obj d).obj l), U.Mem ((j.app d).app l u))
    (z : (S.obj d).obj l) : U.Mem z := by
  let a := Sub.lift i U hi
  let b := Sub.lift j U hj
  have w : f ≫ a = g ≫ b := (cancel_mono U.ι).1 (by
    rw [Category.assoc, Category.assoc, Sub.lift_ι, Sub.lift_ι]
    exact sq.w)
  have e : sq.desc a b w ≫ U.ι = 𝟙 S := sq.hom_ext
    (by rw [← Category.assoc, sq.inl_desc, Sub.lift_ι, Category.comp_id])
    (by rw [← Category.assoc, sq.inr_desc, Sub.lift_ι, Category.comp_id])
  have hz : ((sq.desc a b w ≫ U.ι).app d).app l z = z := by rw [e]; rfl
  rw [← hz]
  exact (((sq.desc a b w).app d).app l z).2

/-- A subdiagram containing both summands of a coproduct is everything. -/
theorem mem_of_coprod {A B : Diagram} (U : Sub (A ⨿ B))
    (hA : ∀ {d : Index} {l : SimplexCategoryᵒᵖ} (u : (A.obj d).obj l),
      U.Mem (((coprod.inl : A ⟶ A ⨿ B).app d).app l u))
    (hB : ∀ {d : Index} {l : SimplexCategoryᵒᵖ} (u : (B.obj d).obj l),
      U.Mem (((coprod.inr : B ⟶ A ⨿ B).app d).app l u))
    (z : ((A ⨿ B).obj d).obj l) : U.Mem z := by
  let a := Sub.lift coprod.inl U hA
  let b := Sub.lift coprod.inr U hB
  have e : coprod.desc a b ≫ U.ι = 𝟙 _ := coprod.hom_ext
    (by rw [← Category.assoc, coprod.inl_desc, Sub.lift_ι, Category.comp_id])
    (by rw [← Category.assoc, coprod.inr_desc, Sub.lift_ι, Category.comp_id])
  have hz : ((coprod.desc a b ≫ U.ι).app d).app l z = z := by rw [e]; rfl
  rw [← hz]
  exact (((coprod.desc a b).app d).app l z).2

/-- Every simplex of the diagram of a pairing is one of the arrow, of the points or of the
unit. -/
theorem dualBase_cases (z : (dualBase.obj d).obj l) :
    (∃ u, (dualBase.arrow.app d).app l u = z) ∨ (∃ u, (dualBase.points.app d).app l u = z) ∨
      ∃ u, (dualBase.unit.app d).app l u = z := by
  refine mem_of_isPushout (IsPushout.of_hasPushout pairingEnds pairingAttach)
    ((Sub.range dualBase.arrow).union
      ((Sub.range dualBase.points).union (Sub.range dualBase.unit)))
    (fun u => Or.inl ⟨u, rfl⟩) (fun u => Or.inr ?_) z
  exact mem_of_coprod (Sub.preimage (pushout.inr pairingEnds pairingAttach)
    ((Sub.range dualBase.points).union (Sub.range dualBase.unit)))
    (fun v => Or.inl ⟨v, rfl⟩) (fun v => Or.inr ⟨v, rfl⟩) u

/-- The pairing without labels. -/
def nullArrow : Index.mk 1 1 ⟶ Index.mk 0 1 :=
  (SegalGamma.ofFun ![0], 𝟙 _)

/-- The simplices without labels of an arrow, in a pairing. -/
noncomputable def nullMap : corep (Index.mk 0 1) ⟶ dualBase :=
  corepMap nullArrow ≫ dualBase.arrow

/-- The degeneracy of the unit. -/
def nullDeg : Index.mk 0 0 ⟶ Index.mk 0 1 :=
  (𝟙 _, Quiver.Hom.op fun _ => SimplexCategory.σ 0)

/-- A map out of an index over one level is determined by its labels. -/
theorem hom_ext_zero {m : ℕ} {u v : Index.mk m 0 ⟶ d} (h : homLabels u = homLabels v) : u = v :=
  index_hom_ext h (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-- A map out of the index without labels and levels is unique. -/
instance : Subsingleton (Index.mk 0 0 ⟶ d) :=
  ⟨fun _ _ => hom_ext_zero (funext fun i => i.elim0)⟩

/-- The simplices without labels form a copy of the corepresented diagram of an arrow. -/
instance : Mono nullMap := by
  let back : Index.mk 0 1 ⟶ Index.mk 1 1 := (SegalGamma.ofFun ![], 𝟙 _)
  let pt : Index.mk 0 1 ⟶ Index.mk 2 0 :=
    (SegalGamma.ofFun ![], Quiver.Hom.op fun _ => SimplexCategory.δ 1)
  let un : Index.mk 0 1 ⟶ Index.mk 0 0 := (𝟙 _, Quiver.Hom.op fun _ => SimplexCategory.δ 0)
  have sub : ∀ {a : ℕ} (u v : @Quiver.Hom SegalGamma _ (0 : ℕ) a), u = v := fun u v =>
    SegalGamma.hom_ext fun j => by
      obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
      exact u.hom.map_point.trans v.hom.map_point.symm
  let r : dualBase ⟶ corep (Index.mk 0 1) :=
    pushout.desc (corepMap back) (coprod.desc (corepMap pt) (corepMap un)) (by
      refine coprod.hom_ext ?_ ?_ <;>
        simp only [pairingEnds, pairingAttach, coprod.inl_desc_assoc, coprod.inr_desc_assoc,
          coprod.inl_map_assoc, coprod.inr_map_assoc, coprod.inl_desc, coprod.inr_desc,
          corepMap_comp]
      · exact congrArg corepMap (Prod.ext (sub _ _) rfl)
      · exact congrArg corepMap (Prod.ext (sub _ _) rfl))
  have e : nullMap ≫ r = 𝟙 _ := by
    rw [nullMap, Category.assoc,
      show dualBase.arrow ≫ r = corepMap back from pushout.inl_desc _ _ _, corepMap_comp,
      show back ≫ nullArrow = 𝟙 _ from Prod.ext (sub _ _) rfl]
    exact (congrArg (Functor.whiskerRight · discrete)
      ((congrArg coyoneda.map op_id).trans (coyoneda.map_id _))).trans
        (Functor.whiskerRight_id _)
  exact (SplitMono.mk r e).mono

/-- The corepresented diagrams without labels are locally equivalent. -/
theorem isLocal_nullDeg : IsLocal (corepMap nullDeg) := by
  let z : (Sub.empty (corep (Index.mk 0 1))).toDiagram ⟶
      (Sub.empty (corep (Index.mk 0 0))).toDiagram :=
    Sub.lift ((Sub.empty _).ι ≫ corepMap nullDeg) _ fun y => y.2.elim
  have : IsIso z := Sub.isIso_of_isEmpty z (fun _ _ => ⟨fun y => y.2⟩) fun _ _ => ⟨fun y => y.2⟩
  refine IsLocal.of_comp_left (isLocal_empty_corep fun _ => ⦋1⦌) ?_
  rw [← Sub.lift_ι ((Sub.empty _).ι ≫ corepMap nullDeg) (Sub.empty (corep (Index.mk 0 0)))
    fun y => y.2.elim]
  exact (isLocal_of_isIso z).comp (isLocal_empty_corep fun _ => ⦋0⦌)

/-- The diagram of a pairing with its simplices without labels identified. -/
noncomputable def collapsed : Diagram :=
  pushout nullMap (corepMap nullDeg)

/-- The identification of the simplices without labels. -/
noncomputable def toCollapsed : dualBase ⟶ collapsed :=
  pushout.inl _ _

/-- Identifying the simplices without labels is local. -/
theorem isLocal_toCollapsed : IsLocal toCollapsed := by
  have sq : IsPushout (𝟙 (corep (Index.mk 0 1))) nullMap nullMap (𝟙 dualBase) :=
    IsPushout.of_horiz_isIso ⟨by simp⟩
  exact IsLocal.pushout_map sq (IsPushout.of_hasPushout nullMap (corepMap nullDeg)).flip
    (p := 𝟙 _) (q := corepMap nullDeg) (r := 𝟙 _) (by simp) (by simp)
    pushout.condition (by simp [toCollapsed]) (isLocal_of_isIso _) isLocal_nullDeg
    (isLocal_of_isIso _)

/-- The two points of a pairing, after the identification. -/
noncomputable def pointsElt (l : SimplexCategoryᵒᵖ) (u : Index.mk 2 0 ⟶ d) :
    (collapsed.obj d).obj l :=
  (toCollapsed.app d).app l ((dualBase.points.app d).app l u)

/-- The arrow of a pairing, after the identification. -/
noncomputable def arrowElt (l : SimplexCategoryᵒᵖ) (u : Index.mk 1 1 ⟶ d) :
    (collapsed.obj d).obj l :=
  (toCollapsed.app d).app l ((dualBase.arrow.app d).app l u)

/-- The ends of the arrows, with the null ones all equal. -/
theorem arrowElt_null (u v : Index.mk 0 1 ⟶ d) :
    arrowElt l (nullArrow ≫ u) = arrowElt l (nullArrow ≫ v) := by
  have h : ∀ u : Index.mk 0 1 ⟶ d, arrowElt l (nullArrow ≫ u) =
      ((pushout.inr nullMap (corepMap nullDeg)).app d).app l (nullDeg ≫ u) := fun u =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (pushout.condition (f := nullMap) (g := corepMap nullDeg)) d) l) u
  rw [h, h]
  exact congrArg (fun w => ((pushout.inr nullMap (corepMap nullDeg)).app d).app l w)
    (Subsingleton.elim (α := Index.mk 0 0 ⟶ d) _ _)

/-- The source of an arrow is the fold of the points. -/
theorem arrowElt_source (v : Index.mk 1 0 ⟶ d) :
    arrowElt l (endArrow 1 ≫ v) = pointsElt l (foldTwo ≫ v) :=
  congrArg ((toCollapsed.app d).app l) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app dualBase.source_arrow d) l) v)

/-- All targets of arrows are the unit. -/
theorem arrowElt_target (v : Index.mk 1 0 ⟶ d) (w : Index.mk 0 0 ⟶ d) :
    arrowElt l (endArrow 0 ≫ v) = (toCollapsed.app d).app l ((dualBase.unit.app d).app l w) := by
  refine (congrArg ((toCollapsed.app d).app l) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app dualBase.target_arrow d) l) v)).trans ?_
  exact congrArg (fun t => (toCollapsed.app d).app l ((dualBase.unit.app d).app l t))
    (Subsingleton.elim (α := Index.mk 0 0 ⟶ d) _ _)

/-- A map with no label kept. -/
def noLabel (d : Index) (m : ℕ) : Index.mk m 0 ⟶ d :=
  indexHom (fun _ => none) ⟨fun _ => 0, monotone_const⟩

/-- An arrow without a label is one without labels. -/
theorem exists_nullArrow {u : Index.mk 1 1 ⟶ d} (h : Lists.labelMap u.1 0 = none) :
    ∃ v : Index.mk 0 1 ⟶ d, nullArrow ≫ v = u := by
  refine ⟨indexHom (fun i => i.elim0) (homLevels u), index_hom_ext (funext fun i => ?_) ?_⟩
  swap
  · exact OrderHom.ext _ _ rfl
  obtain rfl := Subsingleton.elim i 0
  refine Eq.trans ?_ h.symm
  rfl

/-- The unit is the pair of points without labels. -/
theorem unit_eq_pointsElt (w : Index.mk 0 0 ⟶ d) :
    (toCollapsed.app d).app l ((dualBase.unit.app d).app l w) = pointsElt l (noLabel d 2) := by
  let v : Index.mk 1 0 ⟶ d := noLabel d 1
  have hnone : ∀ i : Fin 2, Lists.labelMap (endArrow i ≫ v).1 0 = none := fun i => by
    change Lists.labelMap (𝟙 _ ≫ v.1) 0 = none
    rw [Category.id_comp]
    exact congrFun (homLabels_indexHom _ _) 0
  obtain ⟨a, ha⟩ := exists_nullArrow (hnone 0)
  obtain ⟨b, hb⟩ := exists_nullArrow (hnone 1)
  rw [← arrowElt_target v w, ← ha, arrowElt_null _ b, hb, arrowElt_source]
  refine congrArg (pointsElt l) (hom_ext_zero (funext fun i => ?_))
  refine Eq.trans ?_ (congrFun (homLabels_indexHom _ _) i).symm
  fin_cases i <;> rfl

/-- An arrow has an inner turn with a label, or is the pair of its points. -/
theorem arrowElt_cases (u : Index.mk 1 1 ⟶ d) :
    ((∃ β, Lists.labelMap u.1 0 = some β) ∧ 1 ≤ slabMap (u.2.unop 0).toOrderHom 1 ∧
        slabMap (u.2.unop 0).toOrderHom 1 ≤ (d.2.unop 0).len) ∨
      ∃ v, arrowElt l u = pointsElt l v := by
  set θ := (u.2.unop 0).toOrderHom with hθ
  by_cases hnone : Lists.labelMap u.1 0 = none
  · obtain ⟨a, rfl⟩ := exists_nullArrow hnone
    have hv : Lists.labelMap (endArrow 1 ≫ noLabel d 1).1 0 = none := by
      change Lists.labelMap (𝟙 _ ≫ (noLabel d 1).1) 0 = none
      rw [Category.id_comp]
      exact congrFun (homLabels_indexHom _ _) 0
    obtain ⟨b, hb⟩ := exists_nullArrow hv
    exact Or.inr ⟨_, by rw [arrowElt_null _ b, hb, arrowElt_source]⟩
  have key : ∀ i : Fin 2, (∀ j, (θ j : ℕ) = 1 - (i : ℕ)) →
      ∃ v : Index.mk 1 0 ⟶ d, u = endArrow i ≫ v := fun i hi => by
    refine ⟨(u.1, Quiver.Hom.op fun j => SimplexCategory.const (d.2.unop j) ⦋0⦌ 0),
      index_hom_ext (congrArg Lists.labelMap (Category.id_comp u.1).symm)
        (OrderHom.ext _ _ (funext fun j => Fin.ext ?_))⟩
    refine (hi j).trans ?_
    fin_cases i <;> rfl
  by_cases h₀ : slabMap θ 1 = 0
  · have hall : ∀ j, (θ j : ℕ) = 1 - ((0 : Fin 2) : ℕ) := fun j => by
      have := mt (lt_slabMap_iff θ 1 j).2 (by omega)
      have hlt : (θ j : ℕ) < 2 := (θ j).isLt
      simp only [Fin.val_zero]
      omega
    obtain ⟨v, rfl⟩ := key 0 hall
    exact Or.inr ⟨_, (arrowElt_target v (noLabel d 0)).trans (unit_eq_pointsElt _)⟩
  by_cases h₁ : (d.2.unop 0).len < slabMap θ 1
  · have hall : ∀ j, (θ j : ℕ) = 1 - ((1 : Fin 2) : ℕ) := fun j => by
      have := (lt_slabMap_iff θ 1 j).1 (by omega)
      simp only [Fin.val_one]
      omega
    obtain ⟨v, rfl⟩ := key 1 hall
    exact Or.inr ⟨_, arrowElt_source v⟩
  exact Or.inl ⟨Option.ne_none_iff_exists'.1 hnone, by omega, by omega⟩

/-- Every simplex after the identification is a pair of points or an arrow with an inner turn. -/
theorem collapsed_cases (z : (collapsed.obj d).obj l) :
    (∃ u, pointsElt l u = z) ∨
      ∃ u : Index.mk 1 1 ⟶ d, ((∃ β, Lists.labelMap u.1 0 = some β) ∧
        1 ≤ slabMap (u.2.unop 0).toOrderHom 1 ∧
        slabMap (u.2.unop 0).toOrderHom 1 ≤ (d.2.unop 0).len) ∧ arrowElt l u = z := by
  obtain ⟨y, rfl⟩ : ∃ y, (toCollapsed.app d).app l y = z := by
    refine mem_of_isPushout (IsPushout.of_hasPushout nullMap (corepMap nullDeg))
      (Sub.range toCollapsed) (fun u => ⟨u, rfl⟩) (fun {d l} w => ?_) z
    obtain ⟨v, rfl⟩ : ∃ v : Index.mk 0 1 ⟶ d, nullDeg ≫ v = w :=
      ⟨indexHom (fun i => i.elim0) ⟨fun _ => 0, monotone_const⟩,
        Subsingleton.elim (α := Index.mk 0 0 ⟶ d) _ _⟩
    exact ⟨(nullMap.app d).app l v, ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app (pushout.condition (f := nullMap) (g := corepMap nullDeg)) d) l) v⟩
  rcases dualBase_cases y with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
  · rcases arrowElt_cases (l := l) u with h | ⟨v, hv⟩
    · exact Or.inr ⟨u, h, rfl⟩
    · exact Or.inl ⟨v, hv.symm⟩
  · exact Or.inl ⟨u, rfl⟩
  · exact Or.inl ⟨_, (unit_eq_pointsElt u).symm⟩

/-- The families whose components are straight or caps. -/
abbrev baseClass : FamilyClass :=
  stageUpTo (mkStage 1 1 1)

/-- The families isomorphic to images of a pairing. -/
def pairClass : FamilyClass where
  Mem F := (∃ φ θ, Nonempty ((capFamily posName_ne_negName).pull φ θ ⟶ F)) ∨
    ∃ φ θ, Nonempty (pointPair.pull φ θ ⟶ F)
  of_hom {_ _ _ _} f h := h.imp (fun ⟨φ, θ, ⟨g⟩⟩ => ⟨φ, θ, ⟨g ≫ f⟩⟩)
    fun ⟨φ, θ, ⟨g⟩⟩ => ⟨φ, θ, ⟨g ≫ f⟩⟩
  mem_pull {_ _ _ _} ψ η {_} h := h.imp
    (fun ⟨φ, θ, ⟨g⟩⟩ => ⟨fun i => (φ i).bind ψ, θ.comp η,
      ⟨eqToHom (Family.pull_pull φ ψ θ η).symm ≫ (pullFunctor ψ η).map g⟩⟩)
    fun ⟨φ, θ, ⟨g⟩⟩ => ⟨fun i => (φ i).bind ψ, θ.comp η,
      ⟨eqToHom (Family.pull_pull φ ψ θ η).symm ≫ (pullFunctor ψ η).map g⟩⟩

/-- Images of a pairing consist of straight components and caps. -/
theorem pairClass_le_baseClass : pairClass ≤ baseClass := by
  intro m k F hF
  have key : ∀ {n j : ℕ} {E : Family n j}, baseClass.Mem E → ∀ {φ θ},
      Nonempty (E.pull φ θ ⟶ F) → baseClass.Mem F := by
    rintro n j E hE φ θ ⟨g⟩
    exact baseClass.of_hom g (baseClass.mem_pull φ θ hE)
  rcases hF with ⟨φ, θ, g⟩ | ⟨φ, θ, g⟩
  · refine key (fun i l hl => ?_) g
    obtain rfl := Finset.mem_singleton.1 hl
    fin_cases i
    exact LowerSet.mem_Iic_iff.2 (le_of_eq rfl)
  · refine key (fun i l hl => LowerSet.mem_Iic_iff.2 ?_) g
    obtain rfl := Finset.mem_singleton.1 hl
    rw [← not_lt]
    fin_cases i <;> exact fun h => by simp [stage, turns, wordStage, mkStage_lt_iff] at h

/-- The empty family without labels is an image of a pairing. -/
theorem pairClass_noPoint : pairClass.Mem noPoint :=
  Or.inr ⟨fun _ => none, OrderHom.id, ⟨eqToHom (Family.ext (funext fun i => i.elim0))⟩⟩

/-- A pairing in the subdiagram of its images. -/
noncomputable def baseToPairs : dualBase ⟶ pairClass.sub.toDiagram :=
  Sub.lift baseToList pairClass.sub fun {d l} z => by
    rcases dualBase_cases z with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [show (baseToList.app d).app l ((dualBase.arrow.app d).app l u) =
        ((corepAt (familyVertex (capFamily posName_ne_negName))).app d).app l u from
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (NatTrans.congr_app arrow_baseToList d) l) u]
      exact Or.inl ⟨_, _, ⟨𝟙 _⟩⟩
    · rw [show (baseToList.app d).app l ((dualBase.points.app d).app l u) =
        ((corepAt (familyVertex pointPair)).app d).app l u from
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (NatTrans.congr_app points_baseToList d) l) u]
      exact Or.inr ⟨_, _, ⟨𝟙 _⟩⟩
    · rw [show (baseToList.app d).app l ((dualBase.unit.app d).app l u) =
        ((corepAt (familyVertex noPoint)).app d).app l u from
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (NatTrans.congr_app unit_baseToList d) l) u]
      exact pairClass.mem_pull _ _ pairClass_noPoint

/-- The pairing in its images is the pairing in the lists. -/
theorem baseToPairs_ι : baseToPairs ≫ pairClass.sub.ι = baseToList := by
  rfl

/-- The map at a family of a class lands in the class. -/
noncomputable def corepToClass (V : FamilyClass) {m k : ℕ} {F : Family m k} (hF : V.Mem F) :
    corep (Index.mk m k) ⟶ V.sub.toDiagram :=
  Sub.lift (corepAt (familyVertex F)) V.sub fun {_ _} _ => V.mem_pull _ _ hF

/-- The map at a family in a class is the one in the lists. -/
theorem corepToClass_ι (V : FamilyClass) {m k : ℕ} {F : Family m k} (hF : V.Mem F) :
    corepToClass V hF ≫ V.sub.ι = corepAt (familyVertex F) := by
  rfl

/-- The simplices without labels go to the families without components. -/
theorem nullMap_baseToList :
    nullMap ≫ baseToList = corepMap nullDeg ≫ corepAt (familyVertex noPoint) := by
  rw [nullMap, Category.assoc, arrow_baseToList, corepMap_corepAt, corepMap_corepAt,
    map_familyVertex, map_familyVertex]
  exact congrArg (fun F => corepAt (familyVertex F)) (Family.ext (funext fun i => i.elim0))

/-- The diagram after the identification in the subdiagram of the images. -/
noncomputable def collapsedToPairs : collapsed ⟶ pairClass.sub.toDiagram :=
  pushout.desc baseToPairs (corepToClass pairClass pairClass_noPoint)
    ((cancel_mono pairClass.sub.ι).1 ((Category.assoc _ _ _).trans
      ((congrArg (nullMap ≫ ·) baseToPairs_ι).trans (nullMap_baseToList.trans
        ((congrArg (corepMap nullDeg ≫ ·) (corepToClass_ι _ _).symm).trans
          (Category.assoc _ _ _).symm)))))

/-- Identifying and then mapping is mapping. -/
theorem toCollapsed_collapsedToPairs : toCollapsed ≫ collapsedToPairs = baseToPairs :=
  pushout.inl_desc _ _ _

/-- The vertex family of a pair of points. -/
theorem obj_pointsElt (u : Index.mk 2 0 ⟶ d) :
    ((collapsedToPairs.app d).app l (pointsElt l u)).1.obj 0 =
      pointPair.pull (Lists.labelMap u.1) (u.2.unop 0).toOrderHom := by
  rw [show (collapsedToPairs.app d).app l (pointsElt l u) =
    (baseToPairs.app d).app l ((dualBase.points.app d).app l u) from ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app toCollapsed_collapsedToPairs d) l) _]
  exact congrArg (fun z : (listsDiagram.obj d).obj l => z.obj 0) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app points_baseToList d) l) u)

/-- The vertex family of an arrow. -/
theorem obj_arrowElt (u : Index.mk 1 1 ⟶ d) :
    ((collapsedToPairs.app d).app l (arrowElt l u)).1.obj 0 =
      (capFamily posName_ne_negName).pull (Lists.labelMap u.1) (u.2.unop 0).toOrderHom := by
  rw [show (collapsedToPairs.app d).app l (arrowElt l u) =
    (baseToPairs.app d).app l ((dualBase.arrow.app d).app l u) from ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app toCollapsed_collapsedToPairs d) l) _]
  exact congrArg (fun z : (listsDiagram.obj d).obj l => z.obj 0) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (NatTrans.congr_app arrow_baseToList d) l) u)

variable {m m' k : ℕ}

/-- The shapes in an image of two points. -/
theorem hasShape_pointPair {φ : Fin 2 → Option (Fin m)} {θ : Fin (k + 1) →o Fin 1} {i : Fin m}
    {w : List (Crossing k Unit)} :
    (pointPair.pull φ θ).HasShape i w ↔ ∃ j : Fin 2, φ j = some i ∧ w = word k (j == 0) [] := by
  refine Family.hasShape_pull_ofVec.trans (exists_congr fun j => and_congr_right fun _ => ?_)
  have e : shape (![[upAt 0 posName], [downAt 0 negName]] j) = word 0 (j == 0) [] := by
    fin_cases j <;> rfl
  rw [e, pieces_word_nil, List.mem_singleton]

/-- Words with different data differ. -/
theorem word_inj {up up' : Bool} {t t' : List ℕ} (h : Zigzag k up (startSlab k up) t)
    (h' : Zigzag k up' (startSlab k up') t') (e : word k up t = word k up' t') :
    up = up' ∧ t = t' := by
  obtain ⟨-, h₁, h₂⟩ := word_spec h
  obtain ⟨-, h₁', h₂'⟩ := word_spec h'
  exact ⟨h₁.symm.trans ((congrArg startsUp e).trans h₁'),
    h₂.symm.trans ((congrArg turns e).trans h₂')⟩

/-- An image of two points has no two components of one shape and label. -/
theorem shapeInjective_pointPair (φ : Fin 2 → Option (Fin m)) (θ : Fin (k + 1) →o Fin 1) :
    (pointPair.pull φ θ).ShapeInjective := by
  have e : ∀ j : Fin 2, pieces θ (shape (![[upAt 0 posName], [downAt 0 negName]] j)) =
      [word k (j == 0) []] := fun j => by
    rw [← pieces_word_nil θ]
    fin_cases j <;> rfl
  refine Family.shapeInjective_pull_ofVec (fun j _ => ⟨_, e j⟩) fun j j' _ _ h => ?_
  rw [e, e, List.cons.injEq] at h
  have := (word_inj (t := []) (t' := []) trivial trivial h.1).1
  revert this
  fin_cases j <;> fin_cases j' <;> simp

/-- The shapes in the image of a cap with an inner turn. -/
theorem hasShape_cap {φ : Fin 1 → Option (Fin m)} {θ : Fin (k + 1) →o Fin 2}
    (h₁ : 1 ≤ slabMap θ 1) (h₂ : slabMap θ 1 ≤ k) {i : Fin m} {w : List (Crossing k Unit)} :
    ((capFamily posName_ne_negName).pull φ θ).HasShape i w ↔
      φ 0 = some i ∧ w = word k true [slabMap θ 1] := by
  refine Family.hasShape_pull_ofVec.trans (Fin.exists_fin_one.trans (and_congr_right fun _ => ?_))
  rw [show shape (![[upAt 0 posName, downAt 0 negName]] 0) = word 1 true [1] from rfl,
    pieces_word_single θ (by omega) h₁ h₂, List.mem_singleton]

/-- The image of a cap with an inner turn has one component. -/
theorem shapeInjective_cap (φ : Fin 1 → Option (Fin m)) {θ : Fin (k + 1) →o Fin 2}
    (h₁ : 1 ≤ slabMap θ 1) (h₂ : slabMap θ 1 ≤ k) :
    ((capFamily posName_ne_negName).pull φ θ).ShapeInjective := by
  refine Family.shapeInjective_pull_ofVec (fun j _ => ⟨word k true [slabMap θ 1], ?_⟩)
    fun j j' _ _ _ => Subsingleton.elim _ _
  obtain rfl := Subsingleton.elim j 0
  exact pieces_word_single θ (by omega) h₁ h₂

/-- Isomorphic images of two points have the same labels. -/
theorem eq_of_hom_pointPair {φ φ' : Fin 2 → Option (Fin m)} {θ θ' : Fin (k + 1) →o Fin 1}
    (f : pointPair.pull φ θ ⟶ pointPair.pull φ' θ') : φ = φ' := by
  funext j
  refine Option.ext fun i => ?_
  have key : ∀ {χ : Fin 2 → Option (Fin m)} {η : Fin (k + 1) →o Fin 1},
      ((pointPair.pull χ η).HasShape i (word k (j == 0) []) ↔ χ j = some i) := by
    intro χ η
    rw [hasShape_pointPair]
    refine ⟨fun ⟨j', hj', e⟩ => ?_, fun h => ⟨j, h, rfl⟩⟩
    have := (word_inj (t := []) (t' := []) trivial trivial e).1
    obtain rfl : j = j' := by revert this; fin_cases j <;> fin_cases j' <;> simp
    exact hj'
  rw [← key (χ := φ) (η := θ), ← key (χ := φ') (η := θ')]
  exact Family.hasShape_iff_of_hom f

/-- Images of two points and of a cap with an inner turn are not isomorphic. -/
theorem false_of_hom_cap_pointPair {φ : Fin 1 → Option (Fin m)} {φ' : Fin 2 → Option (Fin m)}
    {θ : Fin (k + 1) →o Fin 2} {θ' : Fin (k + 1) →o Fin 1} {β : Fin m} (hβ : φ 0 = some β)
    (h₁ : 1 ≤ slabMap θ 1) (h₂ : slabMap θ 1 ≤ k)
    (f : (capFamily posName_ne_negName).pull φ θ ⟶ pointPair.pull φ' θ') : False := by
  obtain ⟨j, -, e⟩ :=
    hasShape_pointPair.1 ((Family.hasShape_iff_of_hom f).1 ((hasShape_cap h₁ h₂).2 ⟨hβ, rfl⟩))
  have hz : Zigzag k true (startSlab k true) [slabMap θ 1] :=
    ⟨h₁, h₂, by simp [startSlab]; omega, trivial⟩
  simpa using (word_inj hz (t' := []) trivial e).2

/-- The diagram after the identification is levelwise equivalent to its images. -/
theorem isWeakEquivalence_collapsedToPairs (d : Index) :
    IsWeakEquivalence (collapsedToPairs.app d) := by
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_of_constant (hB := isGroupoid_listsCat d) (q := fun F => pairClass.Mem F)
      (hq := fun f => pairClass.of_hom f) (fun l z => ?_) _ (fun F hF => ?_)
      (fun x x' h => ?_) fun x => ?_)
  · rcases collapsed_cases z with ⟨u, rfl⟩ | ⟨u, -, rfl⟩
    · exact ⟨pointsElt _ u, (NatTrans.naturality_apply
        ((dualBase.points ≫ toCollapsed).app d) (SimplexCategory.const l.unop ⦋0⦌ 0).op u).symm⟩
    · exact ⟨arrowElt _ u, (NatTrans.naturality_apply
        ((dualBase.arrow ≫ toCollapsed).app d) (SimplexCategory.const l.unop ⦋0⦌ 0).op u).symm⟩
  · have hom : ∀ {n j : ℕ} (φ : Fin n → Option (Fin (d.1 : ℕ)))
        (θ : Fin ((d.2.unop 0).len + 1) →o Fin (j + 1)),
        ∃ u : Index.mk n j ⟶ d, Lists.labelMap u.1 = φ ∧ (u.2.unop 0).toOrderHom = θ := fun φ θ =>
      ⟨indexHom φ θ, homLabels_indexHom φ θ, rfl⟩
    rcases hF with ⟨φ, θ, ⟨g⟩⟩ | ⟨φ, θ, ⟨g⟩⟩
    · obtain ⟨u, rfl, rfl⟩ := hom φ θ
      exact ⟨arrowElt _ u, ⟨eqToHom (obj_arrowElt u) ≫ g⟩⟩
    · obtain ⟨u, rfl, rfl⟩ := hom φ θ
      exact ⟨pointsElt _ u, ⟨eqToHom (obj_pointsElt u) ≫ g⟩⟩
  · obtain ⟨f⟩ := h
    rcases collapsed_cases x with ⟨u, rfl⟩ | ⟨u, ⟨⟨β, hβ⟩, h₁, h₂⟩, rfl⟩ <;>
      rcases collapsed_cases x' with ⟨u', rfl⟩ | ⟨u', ⟨⟨β', hβ'⟩, h₁', h₂'⟩, rfl⟩
    · refine congrArg (pointsElt _) (hom_ext_zero ?_)
      exact eq_of_hom_pointPair (eqToHom (obj_pointsElt u).symm ≫ f ≫ eqToHom (obj_pointsElt u'))
    · exact (false_of_hom_cap_pointPair hβ' h₁' h₂'
        (Groupoid.inv (eqToHom (obj_pointsElt u).symm ≫ f ≫ eqToHom (obj_arrowElt u') :
          pointPair.pull _ _ ⟶ (capFamily posName_ne_negName).pull _ _))).elim
    · exact (false_of_hom_cap_pointPair hβ h₁ h₂
        (eqToHom (obj_arrowElt u).symm ≫ f ≫ eqToHom (obj_pointsElt u'))).elim
    · have g := eqToHom (obj_arrowElt u).symm ≫ f ≫ eqToHom (obj_arrowElt u')
      obtain ⟨hl, e⟩ := (hasShape_cap h₁' h₂').1
        ((Family.hasShape_iff_of_hom g).1 ((hasShape_cap h₁ h₂).2 ⟨hβ, rfl⟩))
      have hz : ∀ {v : Index.mk 1 1 ⟶ d}, 1 ≤ slabMap (v.2.unop 0).toOrderHom 1 →
          slabMap (v.2.unop 0).toOrderHom 1 ≤ (d.2.unop 0).len →
          Zigzag (d.2.unop 0).len true (startSlab (d.2.unop 0).len true)
            [slabMap (v.2.unop 0).toOrderHom 1] := fun a b =>
        ⟨a, b, by simp [startSlab]; omega, trivial⟩
      refine congrArg (arrowElt _) (index_hom_ext (funext fun i => ?_) ?_)
      · obtain rfl := Subsingleton.elim i 0
        exact hβ.trans hl.symm
      · refine orderHom_ext_slabMap fun s hs hs' => ?_
        obtain rfl : s = 1 := le_antisymm hs' hs
        exact List.cons.inj (word_inj (hz h₁ h₂) (hz h₁' h₂') e).2 |>.1
  · rcases collapsed_cases x with ⟨u, rfl⟩ | ⟨u, ⟨-, h₁, h₂⟩, rfl⟩
    · exact obj_pointsElt u ▸ Family.subsingleton_hom (shapeInjective_pointPair _ _)
    · exact obj_arrowElt u ▸ Family.subsingleton_hom (shapeInjective_cap _ h₁ h₂)

/-- A pairing is local in its images. -/
theorem isLocal_baseToPairs : IsLocal baseToPairs :=
  toCollapsed_collapsedToPairs ▸
    isLocal_toCollapsed.comp (isLocal_of_levelwise isWeakEquivalence_collapsedToPairs)

end CobordismLow.DimensionOne.Cells

import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Descend

/-!
# Homotopy fixed points as diagrams on families of frames

The homotopy fixed points of the rotations on rigid braided categories are the diagrams on the boxes
with a family of frames that are families of calculi over every simplex of frames.

## Main definition

* `Supplements.fixedPointOf F`: the homotopy fixed point that a diagram gives.

## Main results

* `Supplements.exists_fixedPointOf`: every homotopy fixed point is given by a diagram.
* `Supplements.mk_fixedPointOf_eq`: the fixed points at the ends of a family over an interval are
  in the same component.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

section Glue

variable {C : Type} [SmallCategory C] {T : Type*} [Category* T]

/-- The values of a diagram on elements at two arrows over the same arrow, with the same target up
to an equality of values. -/
theorem map_comp_eqToHom {S : C ⥤ Type} (A : S.Elements ⥤ T) {w : S.Elements} {c : C}
    {s s' : S.obj c} (t : w ⟶ S.elementsMk c s) (t' : w ⟶ S.elementsMk c s') (h : t.1 = t'.1)
    {Z : T} (hZ : A.obj (S.elementsMk c s) = Z) (hZ' : A.obj (S.elementsMk c s') = Z) :
    A.map t ≫ eqToHom hZ = A.map t' ≫ eqToHom hZ' := by
  obtain rfl : s = s' := t.2.symm.trans ((congrArg (fun f => S.map f w.2) h).trans t'.2)
  obtain rfl : t = t' := Subtype.ext h
  rfl

variable {Q : C ⥤ Type} {I : Type*} {S : I → C ⥤ Type} {ξ : ∀ i, S i ⟶ Q}
  {a : ∀ i, (S i).Elements ⥤ T} {e : ∀ c, Q.obj c → I} {u : ∀ c q, (S (e c q)).obj c}

/-- Compatible diagrams on elements glue. -/
theorem exists_glued (hu : ∀ c q, (ξ (e c q)).app c (u c q) = q)
    (hα : ∀ i c (s : (S i).obj c) q, (ξ i).app c s = q → ∃ α : S (e c q) ⟶ S i,
      α.app c (u c q) = s ∧ a (e c q) = CategoryOfElements.map α ⋙ a i) :
    ∃ F : Q.Elements ⥤ T, ∀ i, CategoryOfElements.map (ξ i) ⋙ F = a i := by
  let val (c : C) (q : Q.obj c) : T := (a (e c q)).obj ((S (e c q)).elementsMk c (u c q))
  have hval {i : I} {c : C} (s : (S i).obj c) {q : Q.obj c} (hq : (ξ i).app c s = q) :
      (a i).obj ((S i).elementsMk c s) = val c q := by
    obtain ⟨α, rfl, hαa⟩ := hα i c s q hq
    exact (Functor.congr_obj hαa ((S (e c q)).elementsMk c (u c q))).symm
  have hnat {c c' : C} (t : c ⟶ c') (q : Q.obj c) {q' : Q.obj c'} (hq : Q.map t q = q') :
      (ξ (e c q)).app c' ((S (e c q)).map t (u c q)) = q' := by
    rw [NatTrans.naturality_apply, hu, hq]
  let mp {c c' : C} (t : c ⟶ c') (q : Q.obj c) (q' : Q.obj c') (hq : Q.map t q = q') :
      val c q ⟶ val c' q' :=
    (a (e c q)).map (elementsPush (S (e c q)) t (u c q)) ≫ eqToHom (hval _ (hnat t q hq))
  have hmp {i : I} {c c' : C} (t : c ⟶ c') {s : (S i).obj c} {s' : (S i).obj c'}
      (ht : (S i).map t s = s') {q : Q.obj c} {q' : Q.obj c'} (hs : (ξ i).app c s = q)
      (hs' : (ξ i).app c' s' = q') (hq : Q.map t q = q') :
      mp t q q' hq = eqToHom (hval s hs).symm ≫
        (a i).map (⟨t, ht⟩ : (S i).elementsMk c s ⟶ (S i).elementsMk c' s') ≫
          eqToHom (hval s' hs') := by
    obtain ⟨α, hαs, hαa⟩ := hα i c s q hs
    subst hαs
    dsimp only [mp]
    rw [Functor.congr_hom hαa]
    simp only [Category.assoc, eqToHom_trans]
    refine congrArg (eqToHom _ ≫ ·) ?_
    exact map_comp_eqToHom (a i)
      ((CategoryOfElements.map α).map (elementsPush (S (e c q)) t (u c q))) ⟨t, ht⟩ rfl _ _
  let F : Q.Elements ⥤ T :=
    { obj := fun w => val w.1 w.2
      map := fun {w w'} f => mp f.1 w.2 w'.2 f.2
      map_id := fun w => by
        refine (map_comp_eqToHom _ (elementsPush _ (𝟙 w.1) (u w.1 w.2)) (𝟙 _) rfl _ rfl).trans ?_
        rw [CategoryTheory.Functor.map_id]
        exact Category.id_comp _
      map_comp := fun {w w' w''} f g => by
        rw [hmp g.1 rfl (hnat f.1 w.2 f.2) ((NatTrans.naturality_apply _ _ _).trans
          ((congrArg _ (hnat f.1 w.2 f.2)).trans g.2)) g.2]
        dsimp only [mp]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Functor.map_comp_assoc]
        exact map_comp_eqToHom _ (elementsPush _ (f.1 ≫ g.1) (u w.1 w.2)) (elementsPush _ f.1 _ ≫
          elementsPush _ g.1 _) rfl _ _ }
  refine ⟨F, fun i => ?_⟩
  refine CategoryTheory.Functor.ext (fun x => (hval x.2 rfl).symm) ?_
  intro x y t
  exact hmp t.1 t.2 rfl rfl ((CategoryOfElements.map (ξ i)).map t).2

/-- Diagrams on elements are equal when they are on parts that cover. -/
theorem ext_glued {F F' : Q.Elements ⥤ T} (hu : ∀ c q, ∃ i s, (ξ i).app c s = q)
    (h : ∀ i, CategoryOfElements.map (ξ i) ⋙ F = CategoryOfElements.map (ξ i) ⋙ F') : F = F' := by
  refine CategoryTheory.Functor.ext (fun x => ?_) fun x y f => ?_
  · obtain ⟨c, q⟩ := x
    obtain ⟨i, s, rfl⟩ := hu c q
    exact Functor.congr_obj (h i) ((S i).elementsMk c s)
  · obtain ⟨c, q⟩ := x
    obtain ⟨c', q'⟩ := y
    obtain ⟨f, hf⟩ := f
    change c ⟶ c' at f
    obtain ⟨i, s, rfl⟩ := hu c q
    obtain rfl : (ξ i).app c' ((S i).map f s) = q' := (NatTrans.naturality_apply (ξ i) f s).trans hf
    exact Functor.congr_hom (h i) (elementsPush (S i) f s)

end Glue

variable {p q r : SimplexCategory}

/-- A family of rotations for every vertex of a simplex turns the framings over it into families of
frames. -/
def solidFramings.frames (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3)) :
    solidFramings p ⟶ frameFamilies where
  app _ := ↾fun x i => x.1 * (g (x.2 i)).comp ⟨ExtSimplex.map x.2, ExtSimplex.continuous_map _⟩
  naturality K J f := by
    apply ConcreteCategory.hom_ext
    intro x
    refine funext fun i => ContinuousMap.ext fun s => ?_
    change (Picture.rot f.unop s)⁻¹ * x.1 _ * g (x.2 _) (ExtSimplex.map (x.2.comp _) s) =
      (Picture.rot f.unop s)⁻¹ * (x.1 _ * g (x.2 _) (ExtSimplex.map x.2 _))
    rw [mul_assoc, OrderHom.comp_coe, ExtSimplex.map_comp]

/-- The frames of a family over a simplex, seen from another simplex. -/
theorem solidFramings.map_frames (θ : p ⟶ q)
    (g : Fin (q.len + 1) → C(ExtSimplex q.len, Matrix.rotationGroup 3)) :
    map θ ≫ frames g = frames fun i => (g (θ.toOrderHom i)).comp (extSimplexMap θ) :=
  NatTrans.ext <| funext fun _ => by
    apply ConcreteCategory.hom_ext
    intro x
    refine funext fun i => ContinuousMap.ext fun s => ?_
    exact congrArg (fun t => x.1 s * g _ t) (ExtSimplex.map_comp x.2 θ.toOrderHom s)

/-- Turning the framings turns the frames. -/
theorem solidFramings.turn_frames (h : C(ExtSimplex p.len, Matrix.rotationGroup 3))
    (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3)) :
    turn h ≫ frames g = frames fun i => h * g i :=
  NatTrans.ext <| funext fun _ => by
    apply ConcreteCategory.hom_ext
    intro x
    exact funext fun i => ContinuousMap.ext fun s => mul_assoc (x.1 s) _ _

/-- The frames of a family at the vertices of its own simplex are those of the family. -/
theorem solidFramings.frames_one (J : PictureCellᵒᵖ) (g : frameFamilies.obj J) :
    (frames (p := ⦋J.unop.cell.dim⦌) g).app J (1, OrderHom.id) = g :=
  funext fun i => ContinuousMap.ext fun s => by
    change 1 * g i (ExtSimplex.map id s) = g i s
    rw [ExtSimplex.map_id, one_mul]

/-- The rotations at the points of a simplex. -/
abbrev rotations.eval {n : SimplexCategoryᵒᵖ} (a : rotations.obj n) :
    C(ExtSimplex n.unop.len, Matrix.rotationGroup 3) := ULift.down a

theorem rotations.eval_mul {n : SimplexCategoryᵒᵖ} (a b : rotations.obj n) :
    eval (mulApp rotations a b) = eval a * eval b := rfl

/-- The families of frames with an operator to a simplex. -/
def framesOver (r : SimplexCategory) : PictureCellᵒᵖ ⥤ Type where
  obj J := frameFamilies.obj J × (Fin (J.unop.cell.dim + 1) →o Fin (r.len + 1))
  map f := ↾fun x => (frameFamilies.map f x.1, x.2.comp (Picture.tube f.unop).param)
  map_id J := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (frameFamilies.map_id_apply J x.1) rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (frameFamilies.map_comp_apply f g x.1) rfl

namespace framesOver

/-- The families of frames over a simplex that an operator to this simplex gives. -/
def lift {P : PictureCellᵒᵖ ⥤ Type} (α : P ⟶ frameFamilies)
    (β : ∀ J, P.obj J → (Fin (J.unop.cell.dim + 1) →o Fin (r.len + 1)))
    (hβ : ∀ {K J} (f : K ⟶ J) x, β J (P.map f x) = (β K x).comp (Picture.tube f.unop).param) :
    P ⟶ framesOver r where
  app J := ↾fun x => (α.app J x, β J x)
  naturality K J f := by
    apply ConcreteCategory.hom_ext
    intro x
    change (α.app J (P.map f x), β J (P.map f x)) =
      (frameFamilies.map f (α.app K x), (β K x).comp (Picture.tube f.unop).param)
    rw [NatTrans.naturality_apply, hβ]

variable (r) in
/-- Forget the operator to the simplex. -/
abbrev fst : framesOver r ⟶ frameFamilies where
  app J := ↾fun x => x.1

/-- The families of frames over a vertex. -/
abbrev atVertex (i : Fin (r.len + 1)) : frameFamilies ⟶ framesOver r :=
  lift (𝟙 _) (fun _ _ => OrderHom.const _ i) fun _ _ => rfl

/-- The families of frames over a simplex that an operator to it gives. -/
abbrev frames (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3)) (b : p ⟶ r) :
    solidFramings p ⟶ framesOver r :=
  lift (solidFramings.frames g) (fun _ x => b.toOrderHom.comp x.2) fun _ _ => rfl

end framesOver

/-- The frames of a family over a constant operator are over a vertex. -/
theorem framesOver.frames_eq (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3))
    {b : p ⟶ r} {i : Fin (r.len + 1)} (hb : ∀ j, b.toOrderHom j = i) :
    frames g b = solidFramings.frames g ≫ atVertex i :=
  NatTrans.ext <| funext fun J => by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext rfl (OrderHom.ext _ _ (funext fun j => hb _))

/-- The frames over a simplex that a family gives, seen from another simplex. -/
theorem framesOver.map_frames (θ : p ⟶ q)
    (g : Fin (q.len + 1) → C(ExtSimplex q.len, Matrix.rotationGroup 3)) (b : q ⟶ r) :
    solidFramings.map θ ≫ frames g b =
      frames (fun i => (g (θ.toOrderHom i)).comp (extSimplexMap θ)) (θ ≫ b) :=
  NatTrans.ext <| funext fun J => by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun t => t.app J x) (solidFramings.map_frames θ g)) rfl

/-- Turning the framings turns the frames over a simplex. -/
theorem framesOver.turn_frames (h : C(ExtSimplex p.len, Matrix.rotationGroup 3))
    (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3)) (b : p ⟶ r) :
    solidFramings.turn h ≫ frames g b = frames (fun i => h * g i) b :=
  NatTrans.ext <| funext fun J => by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun t => t.app J x) (solidFramings.turn_frames h g)) rfl

/-- Frames over a simplex are given by a family over the simplex of their parameters. -/
theorem framesOver.frames_one (J : PictureCellᵒᵖ) (x : (framesOver r).obj J) :
    (frames (p := ⦋J.unop.cell.dim⦌) x.1 (SimplexCategory.Hom.mk x.2)).app J (1, OrderHom.id) = x :=
  Prod.ext (solidFramings.frames_one J x.1) rfl

/-- A diagram on the cells with frames only depends on the simplex of parameters, up to weak
equivalence: the operators of cells that keep the numbers of intervals go to weak equivalences. -/
def IsLocallyConstant {P : PictureCellᵒᵖ ⥤ Type} (H : P.Elements ⥤ SSet.{0}) : Prop :=
  ∀ {J K : BoxCell} (e : J ⟶ K), IsIso (BoxCell.toIndex.map e) →
    ∀ {x y} (f : P.elementsMk (op (BoxCell.toPicture.obj K)) x ⟶
      P.elementsMk (op (BoxCell.toPicture.obj J)) y),
      f.1 = (BoxCell.toPicture.map e).op → IsWeakEquivalence (H.map f)

/-- A diagram that gives families of calculi along framings that reach all elements is locally
constant. -/
theorem isLocallyConstant_of_cover {P : PictureCellᵒᵖ ⥤ Type} {W : P.Elements ⥤ SSet.{0}}
    (h : ∀ J (x : P.obj J), ∃ (p : SimplexCategory) (ξ : solidFramings p ⟶ P) (s : _),
      ξ.app J s = x ∧ IsCalculusFamily (CategoryOfElements.map ξ ⋙ W)) : IsLocallyConstant W := by
  rintro J K e he x y ⟨_, hy⟩ rfl
  obtain ⟨p, ξ, s, rfl, hW⟩ := h _ x
  obtain rfl : ξ.app _ ((solidFramings p).map (BoxCell.toPicture.map e).op s) = y :=
    (NatTrans.naturality_apply ξ _ s).trans hy
  exact hW.2.1 e he (elementsPush (solidFramings p) (BoxCell.toPicture.map e).op s) rfl

/-- The diagram is a family of calculi over every simplex of frames. -/
def IsFrameFamily (F : frameFamilies.Elements ⥤ SSet.{0}) : Prop :=
  ∀ (p : SimplexCategory) (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3)),
    IsCalculusFamily (CategoryOfElements.map (solidFramings.frames g) ⋙ F)

/-- Such a diagram is locally constant. -/
theorem IsFrameFamily.isLocallyConstant {F : frameFamilies.Elements ⥤ SSet.{0}}
    (hF : IsFrameFamily F) : IsLocallyConstant F :=
  isLocallyConstant_of_cover fun J x => ⟨⦋J.unop.cell.dim⦌,
    solidFramings.frames (p := ⦋J.unop.cell.dim⦌) x, (1, OrderHom.id),
    solidFramings.frames_one J x, hF ⦋J.unop.cell.dim⦌ x⟩

/-- The homotopy fixed point that a diagram on families of frames gives. -/
def fixedPointOf (F : frameFamilies.Elements ⥤ SSet.{0}) (hF : IsFrameFamily F) :
    (homotopyFixedPoints rotations Brd) _⦋0⦌ :=
  ⟨{ app := fun c _ => ↾fun g => ⟨_, hF c.unop (fun i => rotations.eval (g i))⟩
     naturality := fun {c d} θ _ => by
       apply ConcreteCategory.hom_ext
       intro g
       refine Subtype.ext ?_
       exact congrArg (fun α => CategoryOfElements.map α ⋙ F)
         (solidFramings.map_frames θ.unop fun i => rotations.eval (g i)).symm },
    fun c _ h g => by
      refine Subtype.ext ?_
      have e := (congrArg solidFramings.frames (funext fun i =>
        rotations.eval_mul h (g i))).trans (solidFramings.turn_frames (rotations.eval h) fun i =>
          rotations.eval (g i)).symm
      exact congrArg (fun α => CategoryOfElements.map α ⋙ F) e⟩

/-- A diagram on families of frames over an interval joins the fixed points at its ends. -/
theorem mk_fixedPointOf_eq (W : (framesOver ⦋1⦌).Elements ⥤ SSet.{0})
    (hW : ∀ (p : SimplexCategory) g (b : p ⟶ ⦋1⦌), IsCalculusFamily
      (CategoryOfElements.map (framesOver.frames g b) ⋙ W))
    (h₀ h₁) : SSet.π₀.mk (fixedPointOf (CategoryOfElements.map (framesOver.atVertex 0) ⋙ W) h₀) =
      SSet.π₀.mk (fixedPointOf (CategoryOfElements.map (framesOver.atVertex 1) ⋙ W) h₁) := by
  refine SSet.π₀.sound (SSet.Edge.mk
    ⟨{ app := fun c b => ↾fun g => ⟨_, hW c.unop (fun i => rotations.eval (g i)) b.unop⟩
       naturality := fun {c d} θ b => by
         apply ConcreteCategory.hom_ext
         intro g
         refine Subtype.ext ?_
         exact congrArg (fun α => CategoryOfElements.map α ⋙ W)
           (framesOver.map_frames θ.unop (fun i => rotations.eval (g i)) b.unop).symm },
      fun c b h g => by
        refine Subtype.ext ?_
        have e := (congrArg (framesOver.frames · b.unop) (funext fun i =>
          rotations.eval_mul h (g i))).trans (framesOver.turn_frames (rotations.eval h) (fun i =>
            rotations.eval (g i)) b.unop).symm
        exact congrArg (fun α => CategoryOfElements.map α ⋙ W) e⟩ ?_ ?_)
  · refine Subtype.ext (Functor.functorHom_ext fun c b => ?_)
    apply ConcreteCategory.hom_ext
    intro g
    refine Subtype.ext ?_
    exact congrArg (fun α => CategoryOfElements.map α ⋙ W)
      (framesOver.frames_eq (i := 0) (fun i => rotations.eval (g i)) fun j =>
        congrArg (SimplexCategory.δ (1 : Fin 2)).toOrderHom
          (Subsingleton.elim (α := Fin 1) (b.unop.toOrderHom j) 0))
  · refine Subtype.ext (Functor.functorHom_ext fun c b => ?_)
    apply ConcreteCategory.hom_ext
    intro g
    refine Subtype.ext ?_
    exact congrArg (fun α => CategoryOfElements.map α ⋙ W)
      (framesOver.frames_eq (i := 1) (fun i => rotations.eval (g i)) fun j =>
        congrArg (SimplexCategory.δ (0 : Fin 2)).toOrderHom
          (Subsingleton.elim (α := Fin 1) (b.unop.toOrderHom j) 0))

/-- Every simplex of homotopy fixed points is given by a diagram on the families of frames over the
simplex. -/
theorem exists_familyOver (y : (homotopyFixedPoints rotations Brd).obj (op r)) :
    ∃ W : (framesOver r).Elements ⥤ SSet.{0}, ∀ (p : SimplexCategory)
      (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3)) (b : p ⟶ r),
        CategoryOfElements.map (framesOver.frames g b) ⋙ W =
          (y.1.app (op p) b.op fun i => ULift.up (g i)).1 := by
  let I : Type := Σ p : SimplexCategory,
    (Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3)) × (p ⟶ r)
  let g' (i : I) : (homotopyFixedPoints.universalSpace rotations).obj (op i.1) :=
    fun j => ULift.up (i.2.1 j)
  let a (i : I) : Brd.obj (op i.1) := y.1.app (op i.1) i.2.2.op (g' i)
  have hmap {p q : SimplexCategory} (θ : p ⟶ q)
      (g : Fin (q.len + 1) → C(ExtSimplex q.len, Matrix.rotationGroup 3)) (b : q ⟶ r) :
      a ⟨p, fun i => (g (θ.toOrderHom i)).comp (extSimplexMap θ), θ ≫ b⟩ =
        Brd.map θ.op (a ⟨q, g, b⟩) :=
    ConcreteCategory.congr_hom (y.1.naturality θ.op b.op) (g' ⟨q, g, b⟩)
  have hturn {p : SimplexCategory} (h : C(ExtSimplex p.len, Matrix.rotationGroup 3))
      (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3)) (b : p ⟶ r) :
      a ⟨p, fun i => h * g i, b⟩ = smulApp rotations Brd (ULift.up h) (a ⟨p, g, b⟩) :=
    y.2 (op p) b.op (ULift.up h) (g' ⟨p, g, b⟩)
  obtain ⟨F, hF⟩ := exists_glued (Q := framesOver r) (I := I) (S := fun i => solidFramings i.1)
    (ξ := fun i => framesOver.frames i.2.1 i.2.2) (a := fun i => (a i).1)
    (e := fun J q => ⟨⦋J.unop.cell.dim⦌, q.1, SimplexCategory.Hom.mk q.2⟩)
    (u := fun J q => (1, OrderHom.id))
    framesOver.frames_one
    (fun i J s q hq => by
      obtain ⟨p, g, b⟩ := i
      obtain ⟨h, σ⟩ := s
      subst hq
      let θ : ⦋J.unop.cell.dim⦌ ⟶ p := SimplexCategory.Hom.mk σ
      refine ⟨solidFramings.turn h ≫ solidFramings.map θ,
        Prod.ext (ContinuousMap.ext fun s => ?_) rfl, ?_⟩
      · change 1 * h (ExtSimplex.map id s) = h s
        rw [ExtSimplex.map_id, one_mul]
      · exact congrArg Subtype.val ((hturn h (fun i =>
          (g (θ.toOrderHom i)).comp (extSimplexMap θ)) (θ ≫ b)).trans (congrArg _ (hmap θ g b))))
  exact ⟨F, fun p g b => hF ⟨p, g, b⟩⟩

/-- The diagram over a vertex gives the homotopy fixed point at this vertex. -/
theorem exists_fixedPointOf_atVertex {y : (homotopyFixedPoints rotations Brd).obj (op r)}
    {W : (framesOver r).Elements ⥤ SSet.{0}} (hW : ∀ (p : SimplexCategory)
      (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3)) (b : p ⟶ r),
        CategoryOfElements.map (framesOver.frames g b) ⋙ W =
          (y.1.app (op p) b.op fun i => ULift.up (g i)).1) (i : Fin (r.len + 1)) :
    ∃ h, fixedPointOf (CategoryOfElements.map (framesOver.atVertex i) ⋙ W) h =
      (homotopyFixedPoints rotations Brd).map (SimplexCategory.const ⦋0⦌ r i).op y := by
  have key (p : SimplexCategory) (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3))
      (c : p ⟶ ⦋0⦌) : CategoryOfElements.map (solidFramings.frames g) ⋙
        CategoryOfElements.map (framesOver.atVertex i) ⋙ W =
          (y.1.app (op p) (c ≫ SimplexCategory.const ⦋0⦌ r i).op fun i => ULift.up (g i)).1 := by
    refine Eq.trans ?_ (hW p g (c ≫ SimplexCategory.const ⦋0⦌ r i))
    exact congrArg (fun α => CategoryOfElements.map α ⋙ W)
      (framesOver.frames_eq (i := i) g fun _ => rfl).symm
  refine ⟨fun p g => (key p g (SimplexCategory.isTerminalZero.from p)).symm ▸ Subtype.property _,
    Subtype.ext (Functor.functorHom_ext fun c b => ?_)⟩
  apply ConcreteCategory.hom_ext
  intro g
  exact Subtype.ext (key c.unop (fun i => rotations.eval (g i)) b.unop)

/-- Every homotopy fixed point is given by a diagram on the families of frames. -/
theorem exists_fixedPointOf (x : (homotopyFixedPoints rotations Brd) _⦋0⦌) :
    ∃ (F : frameFamilies.Elements ⥤ SSet.{0}) (hF : IsFrameFamily F), fixedPointOf F hF = x := by
  obtain ⟨W, hW⟩ := exists_familyOver x
  obtain ⟨h, hx⟩ := exists_fixedPointOf_atVertex hW 0
  refine ⟨_, h, hx.trans ?_⟩
  have e : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact (congrArg (fun f => (homotopyFixedPoints rotations Brd).map f x) e).trans
    ((homotopyFixedPoints rotations Brd).map_id_apply _ x)

end Supplements

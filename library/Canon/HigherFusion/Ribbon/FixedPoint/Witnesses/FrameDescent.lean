import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.FramedSimplices
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.SectionExtension
import Canon.Lemmas.Supplements.HigherFusion.RestrictionOperators

/-!
# Descent along families of frames

Let an injectively fibrant diagram on the cells with frames only depend on the simplex of parameters
up to weak equivalence.  Then its sections over the pictures to a cell are equivalent to its value
at the cell with any frames, since the simplices with frames contract.

## Main results

* `Supplements.isInjectivelyFibrant_comp_of_unit`: restriction along a left adjoint.
* `Supplements.isWeakEquivalence_counit`: the sections have the values of the diagram.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

/-- Left anodyne maps are anodyne. -/
theorem anodyneExtensions_of_leftAnodyne {A B : SSet.{0}} {i : A ⟶ B} (hi : SSet.leftAnodyne i) :
    SSet.anodyneExtensions i := fun _ _ p hp => hi p fun _ _ _ h => by
  rw [SSet.modelCategoryQuillen.fibrations_eq] at hp
  obtain ⟨j, -⟩ := h
  refine hp _ ?_
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff]
  exact ⟨_, ⟨j⟩⟩

/-- Injectively fibrant diagrams restrict along left adjoints: restriction along the right adjoint
is left adjoint to this restriction. -/
theorem isInjectivelyFibrant_comp_of_unit {C D : Type} [SmallCategory C] [SmallCategory D]
    {T : C ⥤ D} {R : D ⥤ C} (e : 𝟭 C ⟶ T ⋙ R) (a : R ⋙ T ⟶ 𝟭 D)
    (h : ∀ c, T.map (e.app c) ≫ a.app (T.obj c) = 𝟙 _) {F : D ⥤ SSet.{0}}
    (hF : IsInjectivelyFibrant F) : IsInjectivelyFibrant (T ⋙ F) := by
  intro A B i _ hi f
  have (d : D) : Mono ((Functor.whiskerLeft R i).app d) :=
    inferInstanceAs (Mono (i.app (R.obj d)))
  have : Mono (Functor.whiskerLeft R i) := NatTrans.mono_of_mono_app _
  obtain ⟨g, hg⟩ := hF (Functor.whiskerLeft R i) (fun d => hi _)
    { app d := f.app (R.obj d) ≫ F.map (a.app d)
      naturality d d' u := by
        have := congrArg F.map (a.naturality u)
        simp only [Functor.comp_map, Functor.id_map, F.map_comp] at this
        simp [← this] }
  refine ⟨{ app c := B.map (e.app c) ≫ g.app (T.obj c)
            naturality c c' u := ?_ }, ?_⟩
  · have h₁ := congrArg B.map (e.naturality u)
    have h₂ := g.naturality (T.map u)
    simp only [Functor.comp_map, Functor.id_map, B.map_comp] at h₁ h₂
    simp only [Functor.comp_map, Category.assoc, ← h₂]
    simp only [← Category.assoc, h₁]
  · ext c : 2
    have h₁ := NatTrans.congr_app hg (T.obj c)
    have h₂ := congrArg F.map (h c)
    simp only [F.map_comp, F.map_id] at h₂
    change i.app c ≫ B.map (e.app c) ≫ g.app (T.obj c) = f.app c
    rw [← i.naturality_assoc]
    refine (congrArg (A.map (e.app c) ≫ ·) h₁).trans ?_
    refine (f.naturality_assoc (e.app c) _).trans ?_
    exact (congrArg (f.app c ≫ ·) h₂).trans (Category.comp_id _)

/-! ### Values of sections -/

section Values

variable {C : Type} [SmallCategory C] {P : C ⥤ Type} {H : P.Elements ⥤ SSet.{0}} {c : C}

variable (P c) in
/-- The arrows from an object of the category to the elements. -/
abbrev ArrowsTo : Type :=
  (CategoryOfElements.π P ⋙ coyoneda.obj (op c)).Elements

variable (H) in
/-- The value of sections at an arrow. -/
def descend.eval (q : ArrowsTo P c) : (descend H).obj c ⟶ H.obj q.1 where
  app m := ↾fun s => s.1 q.1 q.2

/-- The values of sections are natural. -/
theorem descend.eval_map {q q' : ArrowsTo P c} (u : q ⟶ q') : eval H q ≫ H.map u.1 = eval H q' := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_
  exact (s.2 u.1 q.2).trans (congrArg (s.1 q'.1) u.2)

/-- Let the simplices of a simplicial set be coreflective among the arrows from an object, and let
an injectively fibrant diagram send their maps to weak equivalences.  If the inclusion of a simplex
is anodyne, the value of sections at it lifts against monomorphisms. -/
theorem descend.rlp_monomorphisms_eval (hH : IsInjectivelyFibrant H) {X : SSet.{0}}
    {T : X.Elements ⥤ ArrowsTo P c} {R : ArrowsTo P c ⥤ X.Elements} (e : 𝟭 _ ⟶ T ⋙ R)
    (a : R ⋙ T ⟶ 𝟭 _)
    (h : ∀ w, T.map (e.app w) ≫ a.app (T.obj w) = 𝟙 _)
    (hT : ∀ {w w' : X.Elements} (f : w ⟶ w'), IsWeakEquivalence (H.map (T.map f).1)) {n : ℕ}
    (x : X _⦋n⦌) (hx : SSet.anodyneExtensions (SSet.yonedaEquiv.symm x)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (eval H (T.obj (X.elementsMk _ x))) := by
  intro A L i hi
  have := (MorphismProperty.monomorphisms.iff i).1 hi
  refine ⟨fun {κ u} sq => ?_⟩
  obtain ⟨v, hv, hv'⟩ := exists_extension_of_anodyneExtensions (W := T ⋙ CategoryOfElements.π _ ⋙ H)
    (isInjectivelyFibrant_comp_of_unit e a h (isInjectivelyFibrant_constant hH _)) hT x hx i
    ⟨fun w => κ ≫ eval H (T.obj w), fun f =>
      (Category.assoc _ _ _).trans (congrArg (κ ≫ ·) (eval_map (T.map f)))⟩ u sq.w.symm
  let V (q : ArrowsTo P c) : L ⟶ H.obj q.1 := v.1 (R.obj q) ≫ H.map (a.app q).1
  have hV {q q' : ArrowsTo P c} (u : q ⟶ q') : V q ≫ H.map u.1 = V q' := by
    have h₁ : v.1 (R.obj q) ≫ H.map (T.map (R.map u)).1 = v.1 (R.obj q') := v.2 (R.map u)
    have h₂ : (T.map (R.map u)).1 ≫ (a.app q').1 = (a.app q).1 ≫ u.1 :=
      congrArg Subtype.val (a.naturality u)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (congrArg (· ≫ H.map (a.app q').1) h₁))
    exact (congrArg (v.1 (R.obj q) ≫ ·) ((H.map_comp _ _).symm.trans
      ((congrArg H.map h₂.symm).trans (H.map_comp _ _)))).trans (Category.assoc _ _ _).symm
  have h₁ (q : ArrowsTo P c) : i ≫ V q = κ ≫ eval H q := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H.map (a.app q).1) (hv _)).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (κ ≫ ·) (eval_map (a.app q)))
  have h₂ : V (T.obj (X.elementsMk _ x)) = u := by
    have h₃ : v.1 (X.elementsMk _ x) ≫ H.map (T.map (e.app _)).1 = v.1 (R.obj (T.obj _)) :=
      v.2 (e.app _)
    refine (congrArg (· ≫ H.map (a.app _).1) h₃.symm).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (v.1 (X.elementsMk _ x) ≫ ·)
      ((H.map_comp _ _).symm.trans ((congrArg (fun t => H.map t.1) (h (X.elementsMk _ x))).trans
        (H.map_id _)))).trans ?_)
    exact (Category.comp_id _).trans hv'
  refine ⟨⟨{ app m := ↾fun l => ⟨fun w f => (V ⟨w, f⟩).app m l, fun {w w'} u f =>
               congrArg (fun t => t.app m l) (hV (q := ⟨w, f⟩) (q' := ⟨w', f ≫ u.1⟩) ⟨u, rfl⟩)⟩
             naturality m m' θ := ?_ }, ?_, h₂⟩⟩
  · refine ConcreteCategory.hom_ext _ _ fun l => Subtype.ext <| funext fun w => funext fun f => ?_
    exact NatTrans.naturality_apply (V ⟨w, f⟩) θ l
  · refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun l => Subtype.ext <|
      funext fun w => funext fun f => ?_
    exact congrArg (fun t => t.app m l) (h₁ ⟨w, f⟩)

end Values

/-! ### Families of frames -/

/-- What operators neither create nor destroy does not depend on an operator to a simplex. -/
theorem iff_operator {r : SimplexCategory} {X Y : SSet.{0}} (φ : Y ⊗ operatorSSet r ⟶ X)
    {P : ∀ m, X.obj m → Prop} (hP : ∀ {m m'} (θ : m ⟶ m') a, P m a ↔ P m' (X.map θ a)) {n : ℕ}
    (y : Y _⦋n⦌) (b b' : Fin (n + 1) →o Fin (r.len + 1)) :
    P _ (φ.app (op ⦋n⦌) (y, b)) ↔ P _ (φ.app (op ⦋n⦌) (y, b')) := by
  let Q (m : SimplexCategoryᵒᵖ) (z : Y.obj m) (c : Fin (m.unop.len + 1) →o Fin (r.len + 1)) :
    Prop := P m (φ.app m (z, c))
  have hQ {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (z : Y.obj m) c :
      Q m z c ↔ Q m' (Y.map θ z) (c.comp θ.unop.toOrderHom) :=
    (hP θ _).trans (iff_of_eq (congrArg (P m')
      (NatTrans.naturality_apply φ θ ((z, c) : (Y ⊗ operatorSSet r).obj m)).symm))
  have h₀ (z : Y _⦋0⦌) (i : Fin (r.len + 1)) :
      Q (op ⦋0⦌) z (OrderHom.const _ i) ↔ Q (op ⦋0⦌) z (OrderHom.const _ 0) := by
    let β : Fin 2 →o Fin (r.len + 1) := ⟨![0, i], by
      rw [Fin.monotone_iff_le_succ]
      simp⟩
    have h (j : Fin 2) : Q (op ⦋1⦌) (Y.σ 0 z) β ↔ Q (op ⦋0⦌) z (OrderHom.const _ (β j)) := by
      let d : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const _ _ j
      have hd : (SimplexCategory.σ 0).op ≫ d.op = 𝟙 (op ⦋0⦌) :=
        Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
      refine (hQ d.op (Y.σ 0 z) β).trans (iff_of_eq (congrArg₂ (Q (op ⦋0⦌)) ?_ rfl))
      exact (Y.map_comp_apply _ _ z).symm.trans ((congrArg (fun f => Y.map f z) hd).trans
        (Y.map_id_apply _ z))
    exact (h 1).symm.trans (h 0)
  have h (c : Fin (n + 1) →o Fin (r.len + 1)) : Q _ y c ↔ Q _ y (OrderHom.const _ 0) :=
    (hQ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op y c).trans
      ((h₀ _ (c 0)).trans (hQ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op y (OrderHom.const _ 0)).symm)
  exact (h b).trans (h b').symm

/-- The inclusion of the restriction along a face is an operator of cells. -/
theorem faceInclusion_push {J : Cell} {Z : SSet.{0}} (w : (Δ[J.dim] ⊗ Z).Elements)
    {m : SimplexCategoryᵒᵖ} (θ : w.1 ⟶ m) :
    faceInclusion (elementsPush (Δ[J.dim] ⊗ Z) θ w.2) =
      BoxCell.toPicture.map (restrictOperatorTo J (simplexOperator w) θ.unop.toOrderHom) :=
  (eq_faceInclusion (elementsPush (Δ[J.dim] ⊗ Z) θ w.2)
    (BoxCell.toPicture.map_comp (restrictOperatorTo J (simplexOperator w) θ.unop.toOrderHom)
      (restrictOperator J (simplexOperator w))).symm rfl).symm

/-- **Descent along families of frames over a simplex.** If a diagram is injectively fibrant and
locally constant, its sections have its values. -/
theorem isWeakEquivalence_counit_framesOver {r : SimplexCategory}
    {H : (framesOver r).Elements ⥤ SSet.{0}} (hH : IsInjectivelyFibrant H)
    (hc : IsLocallyConstant H) (w : (framesOver r).Elements) :
    IsWeakEquivalence ((descend.counit H).app w) := by
  let J : Cell := w.1.unop.cell
  have hT (v : (framedSimplices r J).Elements) : ∀ (m : SimplexCategoryᵒᵖ)
      (b : (framedSimplices r J).obj m) (θ : v.1 ⟶ m) (hθ : (framedSimplices r J).map θ v.2 = b),
        IsWeakEquivalence (H.map ((restrictions r J).map
          (show v ⟶ (framedSimplices r J).elementsMk m b from ⟨θ, hθ⟩)).1) := by
    rintro m _ θ rfl
    exact hc (restrictOperatorTo J (simplexOperator v) θ.unop.toOrderHom)
      (isIso_toIndex_map_restrictOperatorTo J _ _) _
      (congrArg Quiver.Hom.op (faceInclusion_push v θ))
  let x : frameSSet _⦋J.dim⦌ := w.2.1
  have h₀ := isWeakEquivalence_of_rlp_monomorphisms (descend.rlp_monomorphisms_eval hH
    restrictions.unit restrictions.counit restrictions.triangle
      (fun {v v'} f => hT v v'.1 v'.2 f.1 f.2)
      (SSet.stdSimplex.objEquiv.symm (𝟙 _), (x, OrderHom.const _ 0)) (by
        convert anodyneExtensions_of_leftAnodyne (leftAnodyne_frames (r := r) x)
        exact SSet.yonedaEquiv.symm_apply_eq.2 (Prod.ext rfl (Prod.ext
          (SSet.yonedaEquiv.apply_symm_apply x).symm (SSet.yonedaEquiv.apply_symm_apply _).symm))))
  let P (m : SimplexCategoryᵒᵖ) (a : (framedSimplices r J).obj m) : Prop := IsWeakEquivalence
    (descend.eval H ((restrictions r J).obj ((framedSimplices r J).elementsMk m a)))
  have hP {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (a : (framedSimplices r J).obj m) :
      P m a ↔ P m' ((framedSimplices r J).map θ a) := by
    have h := hT ((framedSimplices r J).elementsMk m a) m' _ θ rfl
    have e := descend.eval_map (H := H)
      ((restrictions r J).map (elementsPush (framedSimplices r J) θ a))
    exact ⟨fun h' => (congrArg IsWeakEquivalence e).mp (h'.comp h),
      fun h' => .of_comp_right h ((congrArg IsWeakEquivalence e).mpr h')⟩
  let y : (framedSimplices r J) _⦋J.dim⦌ := (SSet.stdSimplex.objEquiv.symm (𝟙 _), w.2)
  have h₁ : P _ y := (iff_operator (α_ Δ[J.dim] frameSSet (operatorSSet r)).hom (P := P) hP
    (SSet.stdSimplex.objEquiv.symm (𝟙 _), x) (OrderHom.const _ 0) w.2.2).1 h₀
  let v₀ := (framedSimplices r J).elementsMk _ y
  let f : w ⟶ ((restrictions r J).obj v₀).1 := ⟨(restrictPicture J (simplexOperator v₀)).op,
    Prod.ext (funext fun i => ContinuousMap.ext fun s =>
      ((congrArg (· * _) inv_one).trans (one_mul _)).trans
        (congrArg (w.2.1 i) (ExtSimplex.map_id s))) rfl⟩
  have h₂ : IsWeakEquivalence (H.map f) :=
    hc (restrictOperator J (simplexOperator v₀)) (isIso_toIndex_map_restrictOperator J _) f rfl
  refine .of_comp_right h₂ ?_
  exact (congrArg IsWeakEquivalence (descend.eval_map (H := H) (q := ⟨w, 𝟙 w.1⟩)
    (q' := (restrictions r J).obj v₀) ⟨f, show 𝟙 w.1 ≫ f.1 = f.1 from Category.id_comp f.1⟩)).mpr h₁

/-- Sections restrict along maps of families of frames. -/
def descend.pull {C : Type} [SmallCategory C] {P Q : C ⥤ Type} (α : P ⟶ Q)
    (H : Q.Elements ⥤ SSet.{0}) : descend H ⟶ descend (CategoryOfElements.map α ⋙ H) where
  app c := { app := fun m => ↾fun s => ⟨fun w f => s.1 ((CategoryOfElements.map α).obj w) f,
    fun u f => s.2 ((CategoryOfElements.map α).map u) f⟩ }

/-- **Descent along families of frames.** If a diagram is injectively fibrant and locally constant,
its sections have its values. -/
theorem isWeakEquivalence_counit {H : frameFamilies.Elements ⥤ SSet.{0}}
    (hH : IsInjectivelyFibrant H) (hc : IsLocallyConstant H) (w : frameFamilies.Elements) :
    IsWeakEquivalence ((descend.counit H).app w) := by
  let H' : (framesOver ⦋0⦌).Elements ⥤ SSet.{0} := CategoryOfElements.map (framesOver.fst ⦋0⦌) ⋙ H
  have h := isWeakEquivalence_counit_framesOver (H := H') (isInjectivelyFibrant_elements hH)
    (fun e he _ _ f hf => hc e he ((CategoryOfElements.map (framesOver.fst ⦋0⦌)).map f) hf)
    ((CategoryOfElements.map (framesOver.atVertex 0)).obj w)
  exact fun W _ => HomotopyClass.precomp_bijective_of_retract
    ((descend.pull (framesOver.fst ⦋0⦌) H).app w.1) (𝟙 (H.obj w))
    ((descend.pull (framesOver.atVertex 0) H').app w.1) (𝟙 (H.obj w)) rfl rfl rfl rfl W (h W)

end Supplements

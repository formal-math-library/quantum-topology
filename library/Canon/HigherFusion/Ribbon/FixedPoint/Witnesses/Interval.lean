import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.FrameFamilies
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Hull
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Subdiagram

/-!
# Weakly equivalent diagrams give homotopy fixed points in one component

Two diagrams on the families of frames that are joined by a weak equivalence embed in a third one by
weak equivalences.  A diagram that another one contains in this way is joined to it by a family over
an interval, made of the simplices of the larger diagram that lie in the smaller one over the first
vertex.

## Main results

* `Supplements.IsCalculusFamily.of_isWeakEquivalence`: weak equivalences keep families of calculi.
* `Supplements.mk_fixedPointOf_eq_of_isWeakEquivalence`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The values of an injectively fibrant diagram are Kan complexes. -/
theorem kanComplex_of_isInjectivelyFibrant {C : Type} [SmallCategory C] {F : C ⥤ SSet.{0}}
    (hF : IsInjectivelyFibrant F) (c : C) : SSet.KanComplex (F.obj c) := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  refine ⟨fun {t _} _ => ?_⟩
  let P : C ⥤ Type := coyoneda.obj (op c)
  let K : SSet.{0} ⥤ P.Elements ⥤ SSet.{0} := Functor.const P.Elements
  have : ∀ w, Mono ((K.map Λ[n + 1, i].ι).app w) := fun w => inferInstanceAs (Mono Λ[n + 1, i].ι)
  have := NatTrans.mono_of_mono_app (K.map Λ[n + 1, i].ι)
  obtain ⟨g, hg⟩ := isInjectivelyFibrant_constant hF P (K.map Λ[n + 1, i].ι)
    (fun _ => .of_anodyneExtensions (SSet.anodyneExtensions.horn_ι i))
    { app := fun w => t ≫ F.map w.2
      naturality := fun w w' u => by
        refine (Category.id_comp _).trans ((congrArg (fun f => t ≫ F.map f) u.2.symm).trans ?_)
        exact (congrArg (t ≫ ·) (F.map_comp w.2 u.1)).trans (Category.assoc _ _ _).symm }
  refine ⟨⟨⟨g.app (P.elementsMk c (𝟙 c)), ?_, Limits.terminal.hom_ext _ _⟩⟩⟩
  refine (congrArg (fun f => f.app (P.elementsMk c (𝟙 c))) hg).trans ?_
  exact (congrArg (t ≫ ·) (F.map_id c)).trans (Category.comp_id t)

/-- Weak equivalences to injectively fibrant diagrams keep families of calculi. -/
theorem IsCalculusFamily.of_isWeakEquivalence {p : SimplexCategory}
    {F F' : (solidFramings p).Elements ⥤ SSet.{0}} (hF : IsCalculusFamily F)
    (hF' : IsInjectivelyFibrant F') (v : F ⟶ F') (hv : ∀ x, IsWeakEquivalence (v.app x)) :
    IsCalculusFamily F' := by
  refine ⟨hF', fun e he x y f hf => .of_comp_left (hv _) ?_, fun i g => ?_⟩
  · rw [← v.naturality f]
    exact (hF.2.1 e he f hf).comp (hv _)
  · obtain ⟨Y, Γ, hY, ha, ⟨e⟩⟩ := hF.2.2 i g
    obtain ⟨Γ', hΓ'⟩ := exists_calculus (fun k => hY.1.2.1 k.unop) Γ
      (fun J => kanComplex_of_isInjectivelyFibrant hF' _)
      (e.hom ≫ Functor.whiskerLeft (solidFramings.atVertex i g) v)
      fun J => (isWeakEquivalence_of_isIso (e.hom.app J)).comp (hv _)
    exact ⟨Y, Γ', hY, ha, ⟨eqToIso hΓ'⟩⟩

/-- Weak equivalences from injectively fibrant diagrams keep families of calculi. -/
theorem IsCalculusFamily.of_isWeakEquivalence' {p : SimplexCategory}
    {F F' : (solidFramings p).Elements ⥤ SSet.{0}} (hF : IsCalculusFamily F)
    (hF' : IsInjectivelyFibrant F') (v : F' ⟶ F) (hv : ∀ x, IsWeakEquivalence (v.app x)) :
    IsCalculusFamily F' := by
  obtain ⟨w, hw⟩ := exists_inverse hF' v hv
  exact hF.of_isWeakEquivalence hF' w hw

/-- Being a family of calculi is invariant under isomorphism. -/
theorem IsCalculusFamily.of_iso {p : SimplexCategory} {F F' : (solidFramings p).Elements ⥤ SSet.{0}}
    (hF : IsCalculusFamily F) (e : F ≅ F') : IsCalculusFamily F' :=
  hF.of_isWeakEquivalence (isInjectivelyFibrant_of_retract hF.1 e.inv_hom_id) e.hom
    fun x => isWeakEquivalence_of_isIso (e.hom.app x)

/-- A copy of a functor with the values of an isomorphic one is the latter. -/
theorem copyObj_eq {D E : Type*} [Category* D] [Category* E] {G G' : D ⥤ E} (e : G ≅ G')
    {Z : ∀ d, Σ Z, (G.obj d ≅ Z)} (h : ∀ d, Z d = ⟨G'.obj d, e.app d⟩) :
    G.copyObj (fun d => (Z d).1) (fun d => (Z d).2) = G' := by
  obtain rfl : Z = fun d => ⟨G'.obj d, e.app d⟩ := funext h
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun d d' f => ?_
  change e.inv.app d ≫ G.map f ≫ e.hom.app d' = 𝟙 _ ≫ G'.map f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, e.hom.naturality, Iso.inv_hom_id_app_assoc]

open Classical in
/-- A family over an interval is isomorphic to one with given isomorphic ends. -/
theorem exists_iso_ends {W : (framesOver ⦋1⦌).Elements ⥤ SSet.{0}}
    {F₀ F₁ : frameFamilies.Elements ⥤ SSet.{0}}
    (e₀ : CategoryOfElements.map (framesOver.atVertex 0) ⋙ W ≅ F₀)
    (e₁ : CategoryOfElements.map (framesOver.atVertex 1) ⋙ W ≅ F₁) :
    ∃ W' : (framesOver ⦋1⦌).Elements ⥤ SSet.{0}, Nonempty (W ≅ W') ∧
      CategoryOfElements.map (framesOver.atVertex 0) ⋙ W' = F₀ ∧
      CategoryOfElements.map (framesOver.atVertex 1) ⋙ W' = F₁ := by
  let e (x : (framesOver ⦋1⦌).Elements) {i : Fin 2} (h : x.2.2 = OrderHom.const _ i) :
      W.obj x ≅ W.obj ⟨x.1, (x.2.1, OrderHom.const _ i)⟩ :=
    eqToIso (congrArg (fun σ => W.obj ⟨x.1, (x.2.1, σ)⟩) h)
  let Z (x : (framesOver ⦋1⦌).Elements) : Σ Z, (W.obj x ≅ Z) :=
    if h : x.2.2 = OrderHom.const _ 0 then ⟨F₀.obj ⟨x.1, x.2.1⟩, e x h ≪≫ e₀.app ⟨x.1, x.2.1⟩⟩
    else if h : x.2.2 = OrderHom.const _ 1 then
      ⟨F₁.obj ⟨x.1, x.2.1⟩, e x h ≪≫ e₁.app ⟨x.1, x.2.1⟩⟩
    else ⟨W.obj x, Iso.refl _⟩
  refine ⟨W.copyObj (fun x => (Z x).1) (fun x => (Z x).2), ⟨Functor.isoCopyObj _ _ _⟩,
    copyObj_eq (G := CategoryOfElements.map (framesOver.atVertex 0) ⋙ W) e₀ (Z := fun q => Z _)
      fun q => ?_,
    copyObj_eq (G := CategoryOfElements.map (framesOver.atVertex 1) ⋙ W) e₁ (Z := fun q => Z _)
      fun q => ?_⟩
  · refine (dif_pos rfl).trans (Sigma.ext rfl (heq_of_eq (Iso.ext ?_)))
    exact Category.id_comp _
  · have hne : OrderHom.const (Fin (q.1.unop.cell.dim + 1)) (1 : Fin 2) ≠ OrderHom.const _ 0 :=
      fun h => one_ne_zero (DFunLike.congr_fun h 0)
    refine (dif_neg hne).trans ((dif_pos rfl).trans (Sigma.ext rfl (heq_of_eq (Iso.ext ?_))))
    exact Category.id_comp _

/-- Diagrams that are isomorphic to the ends of a family over an interval give fixed points in the
same component. -/
theorem mk_fixedPointOf_eq_of_iso {W : (framesOver ⦋1⦌).Elements ⥤ SSet.{0}}
    (hW : ∀ (p : SimplexCategory) g (b : p ⟶ ⦋1⦌), IsCalculusFamily
      (CategoryOfElements.map (framesOver.frames g b) ⋙ W))
    {F₀ F₁ : frameFamilies.Elements ⥤ SSet.{0}} (h₀ : IsFrameFamily F₀) (h₁ : IsFrameFamily F₁)
    (e₀ : CategoryOfElements.map (framesOver.atVertex 0) ⋙ W ≅ F₀)
    (e₁ : CategoryOfElements.map (framesOver.atVertex 1) ⋙ W ≅ F₁) :
    SSet.π₀.mk (fixedPointOf F₀ h₀) = SSet.π₀.mk (fixedPointOf F₁ h₁) := by
  obtain ⟨W', ⟨e⟩, rfl, rfl⟩ := exists_iso_ends e₀ e₁
  exact mk_fixedPointOf_eq W' (fun p g b => (hW p g b).of_iso (Functor.isoWhiskerLeft _ e)) h₀ h₁

/-- Every arrow out of the image of an element is the image of an arrow. -/
theorem forall_arrow_iff {C : Type} [SmallCategory C] {P Q : C ⥤ Type} (α : P ⟶ Q) (x : P.Elements)
    {p : ∀ y, ((CategoryOfElements.map α).obj x ⟶ y) → Prop} :
    (∀ y f, p y f) ↔ ∀ (y : P.Elements) (f : x ⟶ y), p _ ((CategoryOfElements.map α).map f) := by
  refine ⟨fun h y f => h _ _, fun h y f => ?_⟩
  have key {c : C} (f : x.1 ⟶ c) {q : Q.obj c} (hf : Q.map f (α.app x.1 x.2) = q) :
      p (Q.elementsMk c q) ⟨f, hf⟩ := by
    obtain rfl : α.app c (P.map f x.2) = q := (NatTrans.naturality_apply α f x.2).trans hf
    exact h _ (elementsPush P f x.2)
  exact key f.1 f.2

section Mono

variable {F M : frameFamilies.Elements ⥤ SSet.{0}} (w : F ⟶ M)

/-- The simplices that lie in the smaller diagram over the first vertex of the interval. -/
def pathComplex (x : (framesOver ⦋1⦌).Elements) :
    (M.obj ((CategoryOfElements.map (framesOver.fst ⦋1⦌)).obj x)).Subcomplex where
  obj m := {c | ∀ y (f : x ⟶ y), y.2.2 = OrderHom.const _ 0 → ∃ b, (w.app _).app m b =
    (M.map ((CategoryOfElements.map (framesOver.fst ⦋1⦌)).map f)).app m c}
  map θ c hc y f hy := by
    obtain ⟨b, hb⟩ := hc y f hy
    refine ⟨(F.obj _).map θ b, ?_⟩
    rw [NatTrans.naturality_apply, hb]
    exact (NatTrans.naturality_apply (M.map _) θ c).symm

/-- A map of diagrams that is bijective on simplices is an isomorphism. -/
theorem isIso_of_bijective {D : Type} [SmallCategory D] {A B : D ⥤ SSet.{0}} (τ : A ⟶ B)
    (h : ∀ x m, Function.Bijective ((τ.app x).app m)) : IsIso τ := by
  have (x : D) (m : SimplexCategoryᵒᵖ) : IsIso ((τ.app x).app m) :=
    (isIso_iff_bijective _).2 (h x m)
  have (x : D) : IsIso (τ.app x) := NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The simplices of the path complexes restrict to such simplices. -/
theorem pathComplex_le {x y : (framesOver ⦋1⦌).Elements} (f : x ⟶ y) :
    pathComplex w x ≤ (pathComplex w y).preimage
      ((CategoryOfElements.map (framesOver.fst ⦋1⦌) ⋙ M).map f) := fun m c hc z g hz => by
  obtain ⟨b, hb⟩ := hc z (f ≫ g) hz
  exact ⟨b, hb.trans (congrArg (fun t => t.app m c)
    ((CategoryOfElements.map (framesOver.fst ⦋1⦌) ⋙ M).map_comp f g))⟩

/-- The family over the interval from one diagram to another one that contains it. -/
def pathDiagram : (framesOver ⦋1⦌).Elements ⥤ SSet.{0} :=
  subdiagram (CategoryOfElements.map (framesOver.fst ⦋1⦌) ⋙ M) (pathComplex w) (pathComplex_le w)

/-- The family over the interval is a family of calculi. -/
theorem isCalculusFamily_pathDiagram [Mono w] (hw : ∀ x, IsWeakEquivalence (w.app x))
    (hF : IsFrameFamily F) (hM : IsFrameFamily M) (p : SimplexCategory)
    (g : Fin (p.len + 1) → C(ExtSimplex p.len, Matrix.rotationGroup 3)) (b : p ⟶ ⦋1⦌) :
    IsCalculusFamily (CategoryOfElements.map (framesOver.frames g b) ⋙ pathDiagram w) := by
  let w' := Functor.whiskerLeft (CategoryOfElements.map (solidFramings.frames g)) w
  have (x : (solidFramings p).Elements) : Mono (w'.app x) := inferInstanceAs (Mono (w.app _))
  have : Mono w' := NatTrans.mono_of_mono_app _
  have hA {x y : (solidFramings p).Elements} (f : x ⟶ y)
      (hx : b.toOrderHom.comp x.2.2 = OrderHom.const _ 0) :
      b.toOrderHom.comp y.2.2 = OrderHom.const _ 0 := by
    rw [← f.2]
    exact congrArg (fun σ => OrderHom.comp σ (Picture.tube f.1.unop).param) hx
  have hSA (x : (solidFramings p).Elements) (m : SimplexCategoryᵒᵖ)
      (c : ((CategoryOfElements.map (solidFramings.frames g) ⋙ M).obj x).obj m) :
      c ∈ (pathComplex w ((CategoryOfElements.map (framesOver.frames g b)).obj x)).obj m ↔
        ∀ y (f : x ⟶ y), b.toOrderHom.comp y.2.2 = OrderHom.const _ 0 → ∃ b, (w'.app y).app m b =
          ((CategoryOfElements.map (solidFramings.frames g) ⋙ M).map f).app m c :=
    forall_arrow_iff (framesOver.frames g b) x (p := fun y f => y.2.2 = OrderHom.const _ 0 →
      ∃ b, (w.app _).app m b =
        (M.map ((CategoryOfElements.map (framesOver.fst ⦋1⦌)).map f)).app m c)
  obtain ⟨h₁, h₂⟩ := isInjectivelyFibrant_subdiagram w'
    (A := fun x => b.toOrderHom.comp x.2.2 = OrderHom.const _ 0) hA
    (S := fun x => pathComplex w ((CategoryOfElements.map (framesOver.frames g b)).obj x))
    (fun f => pathComplex_le w ((CategoryOfElements.map (framesOver.frames g b)).map f))
    (hF p g).1 (hM p g).1 (fun x => hw _) hSA
  let v : CategoryOfElements.map (framesOver.frames g b) ⋙ pathDiagram w ⟶
      CategoryOfElements.map (solidFramings.frames g) ⋙ M :=
    Functor.whiskerLeft (CategoryOfElements.map (framesOver.frames g b))
      (subdiagram.ι (pathComplex_le w))
  exact (hM p g).of_isWeakEquivalence' h₁ v h₂

/-- If one diagram includes in another by weak equivalences, they give fixed points in the same
component. -/
theorem mk_fixedPointOf_eq_of_mono [Mono w] (hw : ∀ x, IsWeakEquivalence (w.app x))
    (hF : IsFrameFamily F) (hM : IsFrameFamily M) :
    SSet.π₀.mk (fixedPointOf F hF) = SSet.π₀.mk (fixedPointOf M hM) := by
  have hwi (q : frameFamilies.Elements) (m : SimplexCategoryᵒᵖ) :
      Function.Injective ((w.app q).app m) := (mono_iff_injective _).1 inferInstance
  let τ₀ : F ⟶ CategoryOfElements.map (framesOver.atVertex 0) ⋙ pathDiagram w :=
    { app := fun q =>
        { app := fun m => ↾fun b => ⟨(w.app q).app m b, fun y f _ =>
            ⟨(F.map ((CategoryOfElements.map (framesOver.fst ⦋1⦌)).map f)).app m b,
              congrArg (fun t => t.app m b) (w.naturality
                ((CategoryOfElements.map (framesOver.fst ⦋1⦌)).map f))⟩⟩
          naturality := fun m m' θ => ConcreteCategory.hom_ext _ _ fun b =>
            Subtype.ext (NatTrans.naturality_apply (w.app q) θ b) }
      naturality := fun q q' f => NatTrans.ext <| funext fun m =>
        ConcreteCategory.hom_ext _ _ fun b =>
          Subtype.ext (congrArg (fun t => t.app m b) (w.naturality f)) }
  have : IsIso τ₀ := isIso_of_bijective τ₀ fun q m => by
    refine ⟨fun b b' h => hwi q m (congrArg Subtype.val h), fun c => ?_⟩
    obtain ⟨b, hb⟩ := c.2 _ (𝟙 _) rfl
    refine ⟨b, Subtype.ext (hb.trans ?_)⟩
    exact congrArg (fun t => t.app m c.1)
      ((CategoryOfElements.map (framesOver.fst ⦋1⦌) ⋙ M).map_id _)
  let τ₁ : CategoryOfElements.map (framesOver.atVertex 1) ⋙ pathDiagram w ⟶ M :=
    Functor.whiskerLeft (CategoryOfElements.map (framesOver.atVertex 1))
      (subdiagram.ι (pathComplex_le w))
  have : IsIso τ₁ := isIso_of_bijective τ₁ fun q m => by
    refine ⟨Subtype.val_injective, fun c => ⟨⟨c, fun y f hy => ?_⟩, rfl⟩⟩
    exact absurd (DFunLike.congr_fun ((congrArg Prod.snd f.2).trans hy) 0) one_ne_zero
  exact mk_fixedPointOf_eq_of_iso (isCalculusFamily_pathDiagram w hw hF hM) hF hM (asIso τ₀).symm
    (asIso τ₁)

end Mono

/-- Weak equivalences to injectively fibrant diagrams keep families of calculi over the frames. -/
theorem IsFrameFamily.of_isWeakEquivalence {F F' : frameFamilies.Elements ⥤ SSet.{0}}
    (hF : IsFrameFamily F) (hF' : IsInjectivelyFibrant F') (v : F ⟶ F')
    (hv : ∀ x, IsWeakEquivalence (v.app x)) : IsFrameFamily F' := fun p g =>
  (hF p g).of_isWeakEquivalence (isInjectivelyFibrant_elements hF') (Functor.whiskerLeft _ v)
    fun _ => hv _

/-- Weak equivalences from injectively fibrant diagrams keep families of calculi over the frames. -/
theorem IsFrameFamily.of_isWeakEquivalence' {F F' : frameFamilies.Elements ⥤ SSet.{0}}
    (hF : IsFrameFamily F) (hF' : IsInjectivelyFibrant F') (v : F' ⟶ F)
    (hv : ∀ x, IsWeakEquivalence (v.app x)) : IsFrameFamily F' := fun p g =>
  (hF p g).of_isWeakEquivalence' (isInjectivelyFibrant_elements hF') (Functor.whiskerLeft _ v)
    fun _ => hv _

/-- Weakly equivalent diagrams give fixed points in the same component. -/
theorem mk_fixedPointOf_eq_of_isWeakEquivalence {F F' : frameFamilies.Elements ⥤ SSet.{0}}
    (hF : IsFrameFamily F) (hF' : IsFrameFamily F') (h : IsInjectivelyFibrant F') (v : F ⟶ F')
    (hv : ∀ x, IsWeakEquivalence (v.app x)) :
    SSet.π₀.mk (fixedPointOf F hF) = SSet.π₀.mk (fixedPointOf F' hF') := by
  obtain ⟨M, i, j, _, _, hi, hj, hM⟩ := exists_mono_mono v hv
  have hM' := hF'.of_isWeakEquivalence (hM h) j hj
  exact (mk_fixedPointOf_eq_of_mono i hi hF hM').trans
    (mk_fixedPointOf_eq_of_mono j hj hF' hM').symm

end Supplements

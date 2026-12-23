import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Presented

/-!
# The diagram that presents a homotopy fixed point

Homotopy fixed points of the rotations on rigid braided monoidal (∞,1)-categories that are joined by
a path are given by weakly equivalent diagrams on the families of frames, since a diagram over an
interval descends to the families of frames.  Diagrams on all pictures that present fixed points in
one component are then weakly equivalent as well.

## Main results

* `Supplements.fixedPointOf_injective`: a homotopy fixed point is given by one diagram only.
* `Supplements.Presents.mk_eq_iff`: the diagram on all pictures that presents a homotopy fixed
  point is unique up to weak equivalence.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

/-- Weakly equivalent diagrams map to the same injectively fibrant ones by weak equivalences. -/
theorem exists_weakEquivalence_iff {D : Type} [SmallCategory D] {F F' M : D ⥤ SSet.{0}}
    (hM : IsInjectivelyFibrant M) (v : F ⟶ F') (hv : ∀ d, IsWeakEquivalence (v.app d)) :
    (∃ u : F ⟶ M, ∀ d, IsWeakEquivalence (u.app d)) ↔
      ∃ u : F' ⟶ M, ∀ d, IsWeakEquivalence (u.app d) := by
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ⟨v ≫ u, fun d => (hv d).comp (hu d)⟩⟩
  obtain ⟨N, i, j, _, _, hi, hj, -⟩ := exists_mono_mono v hv
  obtain ⟨g, rfl⟩ := hM i hi u
  exact ⟨j ≫ g, fun d => (hj d).comp (.of_comp_left (hi d) (hu d))⟩

/-- Diagrams on elements are equal when they agree along maps that reach all elements. -/
theorem elements_functor_ext {C : Type} [SmallCategory C] {Q : C ⥤ Type}
    {F F' : Q.Elements ⥤ SSet.{0}}
    (h : ∀ c (q : Q.obj c), ∃ (S : C ⥤ Type) (ξ : S ⟶ Q) (s : S.obj c), ξ.app c s = q ∧
      CategoryOfElements.map ξ ⋙ F = CategoryOfElements.map ξ ⋙ F') : F = F' := by
  have hobj (w : Q.Elements) : F.obj w = F'.obj w := by
    obtain ⟨c, q⟩ := w
    obtain ⟨S, ξ, s, rfl, e⟩ := h c q
    exact Functor.congr_obj e (S.elementsMk c s)
  refine CategoryTheory.Functor.hext hobj fun w w' f => ?_
  obtain ⟨c, q⟩ := w
  obtain ⟨S, ξ, s, rfl, e⟩ := h c q
  exact (forall_arrow_iff ξ (S.elementsMk c s) (p := fun y f => HEq (F.map f) (F'.map f))).2
    (fun _ f => by exact Functor.hcongr_hom e f) w' f

/-- A homotopy fixed point is given by one diagram only. -/
theorem fixedPointOf_injective {F F' : frameFamilies.Elements ⥤ SSet.{0}} {hF : IsFrameFamily F}
    {hF' : IsFrameFamily F'} (h : fixedPointOf F hF = fixedPointOf F' hF') : F = F' := by
  refine elements_functor_ext fun J x => ⟨solidFramings ⦋J.unop.cell.dim⦌,
    solidFramings.frames (p := ⦋J.unop.cell.dim⦌) x, (1, OrderHom.id),
    solidFramings.frames_one J x, ?_⟩
  exact congrArg (fun z : (homotopyFixedPoints rotations Brd) _⦋0⦌ =>
    (z.1.app (op ⦋J.unop.cell.dim⦌) (SimplexCategory.isTerminalZero.from _).op
      fun i => ULift.up (x i)).1) h

/-- Every path of homotopy fixed points is given by a diagram on the families of frames over the
interval. -/
theorem exists_familyOver_of_edge {F₀ F₁ : frameFamilies.Elements ⥤ SSet.{0}}
    {h₀ : IsFrameFamily F₀} {h₁ : IsFrameFamily F₁}
    (e : SSet.Edge (fixedPointOf F₀ h₀) (fixedPointOf F₁ h₁)) :
    ∃ W : (framesOver ⦋1⦌).Elements ⥤ SSet.{0}, (∀ (p : SimplexCategory) g (b : p ⟶ ⦋1⦌),
      IsCalculusFamily (CategoryOfElements.map (framesOver.frames g b) ⋙ W)) ∧
      CategoryOfElements.map (framesOver.atVertex 0) ⋙ W = F₀ ∧
        CategoryOfElements.map (framesOver.atVertex 1) ⋙ W = F₁ := by
  obtain ⟨W, hW⟩ := exists_familyOver (r := ⦋1⦌) e.edge
  obtain ⟨k₀, hk₀⟩ := exists_fixedPointOf_atVertex hW 0
  obtain ⟨k₁, hk₁⟩ := exists_fixedPointOf_atVertex hW 1
  refine ⟨W, fun p g b => (hW p g b).symm ▸ Subtype.property _,
    fixedPointOf_injective (hF' := h₀) (hk₀.trans ?_),
    fixedPointOf_injective (hF' := h₁) (hk₁.trans ?_)⟩
  · rw [← SimplexCategory.δ_one_eq_const]
    exact e.src_eq
  · rw [← SimplexCategory.δ_zero_eq_const]
    exact e.tgt_eq

/-- Diagrams whose homotopy fixed points are joined by a path are weakly equivalent. -/
theorem exists_weakEquivalence_iff_of_edge {F₀ F₁ M : frameFamilies.Elements ⥤ SSet.{0}}
    (hM : IsInjectivelyFibrant M) {h₀ : IsFrameFamily F₀} {h₁ : IsFrameFamily F₁}
    (e : SSet.Edge (fixedPointOf F₀ h₀) (fixedPointOf F₁ h₁)) :
    (∃ u : F₀ ⟶ M, ∀ q, IsWeakEquivalence (u.app q)) ↔
      ∃ u : F₁ ⟶ M, ∀ q, IsWeakEquivalence (u.app q) := by
  obtain ⟨W, hW, rfl, rfl⟩ := exists_familyOver_of_edge e
  have hx (J : PictureCellᵒᵖ) (x : (framesOver ⦋1⦌).obj J) :
      (framesOver.frames (p := ⦋J.unop.cell.dim⦌) x.1 (SimplexCategory.Hom.mk x.2)).app J
        (1, OrderHom.id) = x := Prod.ext (solidFramings.frames_one J x.1) rfl
  have hK (q : (framesOver ⦋1⦌).Elements) : SSet.KanComplex (W.obj q) :=
    (congrArg (fun g => SSet.KanComplex (W.obj ⟨q.1, g⟩)) (hx q.1 q.2)).mp
      (kanComplex_of_isInjectivelyFibrant (hW ⦋q.1.unop.cell.dim⦌ q.2.1
        (SimplexCategory.Hom.mk q.2.2)).1 ⟨q.1, (1, OrderHom.id)⟩)
  have hI := isInjectivelyFibrant_cobar hK
  have hV : IsLocallyConstant (cobar W) := isLocallyConstant_of_cover fun J x =>
    ⟨⦋J.unop.cell.dim⦌, framesOver.frames (p := ⦋J.unop.cell.dim⦌) x.1 (SimplexCategory.Hom.mk x.2),
      (1, OrderHom.id), hx J x, (hW _ _ _).of_isWeakEquivalence (isInjectivelyFibrant_elements hI)
        (Functor.whiskerLeft _ (cobar.unit W)) fun _ => cobar.isWeakEquivalence_unit_app W _⟩
  have key (i : Fin 2) : (∃ u : CategoryOfElements.map (framesOver.atVertex (r := ⦋1⦌) i) ⋙ W ⟶ M,
      ∀ q, IsWeakEquivalence (u.app q)) ↔
        ∃ u : CategoryOfElements.π frameFamilies ⋙ descend (cobar W) ⟶ M,
          ∀ q, IsWeakEquivalence (u.app q) :=
    (exists_weakEquivalence_iff hM (Functor.whiskerLeft (CategoryOfElements.map
      (framesOver.atVertex (r := ⦋1⦌) i)) (cobar.unit W)) fun _ =>
        cobar.isWeakEquivalence_unit_app W _).trans
      (exists_weakEquivalence_iff hM (Functor.whiskerLeft (CategoryOfElements.map
        (framesOver.atVertex (r := ⦋1⦌) i)) (descend.counit (cobar W))) fun _ =>
          isWeakEquivalence_counit_framesOver hI hV _).symm
  exact (key 0).trans (key 1).symm

/-- Diagrams that give homotopy fixed points in one component are weakly equivalent. -/
theorem exists_weakEquivalence_iff_of_mk_eq {F₀ F₁ M : frameFamilies.Elements ⥤ SSet.{0}}
    (hM : IsInjectivelyFibrant M) {h₀ : IsFrameFamily F₀} {h₁ : IsFrameFamily F₁}
    (e : SSet.π₀.mk (fixedPointOf F₀ h₀) = SSet.π₀.mk (fixedPointOf F₁ h₁)) :
    (∃ u : F₀ ⟶ M, ∀ q, IsWeakEquivalence (u.app q)) ↔
      ∃ u : F₁ ⟶ M, ∀ q, IsWeakEquivalence (u.app q) := by
  let B (x : (homotopyFixedPoints rotations Brd) _⦋0⦌) : Prop :=
    ∃ (F : _) (hF : IsFrameFamily F), fixedPointOf F hF = x ∧
      ∃ u : F ⟶ M, ∀ q, IsWeakEquivalence (u.app q)
  have hB (F : frameFamilies.Elements ⥤ SSet.{0}) (hF : IsFrameFamily F) :
      B (fixedPointOf F hF) ↔ ∃ u : F ⟶ M, ∀ q, IsWeakEquivalence (u.app q) := by
    refine ⟨fun ⟨F', hF', h, hu⟩ => ?_, fun h => ⟨F, hF, rfl, h⟩⟩
    obtain rfl := fixedPointOf_injective h
    exact hu
  have h := congrArg (SSet.π₀.lift B fun x y e' => by
    obtain ⟨F, hF, rfl⟩ := exists_fixedPointOf x
    obtain ⟨F', hF', rfl⟩ := exists_fixedPointOf y
    exact propext ((hB F hF).trans ((exists_weakEquivalence_iff_of_edge hM e').trans
      (hB F' hF').symm))) e
  exact (hB F₀ h₀).symm.trans ((iff_of_eq h).trans (hB F₁ h₁))

/-- A diagram on all pictures whose constant family consists of calculi gives such families over the
frames. -/
theorem isFrameFamily_constant {G : PictureCellᵒᵖ ⥤ SSet.{0}}
    (h : IsCalculusFamily (CategoryOfElements.π (solidFramings ⦋0⦌) ⋙ G)) :
    IsFrameFamily (CategoryOfElements.π frameFamilies ⋙ G) := fun p _ =>
  (Brd.map (SimplexCategory.isTerminalZero.from p).op ⟨_, h⟩).2

/-- The homotopy fixed point of a diagram on all pictures is that of its constant family over the
frames. -/
theorem fixedPoint_eq {G : PictureCellᵒᵖ ⥤ SSet.{0}}
    (h : IsCalculusFamily (CategoryOfElements.π (solidFramings ⦋0⦌) ⋙ G)) :
    Brd.fixedPoint G h = fixedPointOf _ (isFrameFamily_constant h) :=
  Subtype.ext (Functor.functorHom_ext fun _ _ => rfl)

/-- Diagrams on all pictures are weakly equivalent if their constant families are. -/
theorem exists_weakEquivalence_of_constant {G N : PictureCellᵒᵖ ⥤ SSet.{0}}
    (hN : IsInjectivelyFibrant N) (hN' : IsLocallyConstant (CategoryOfElements.π frameFamilies ⋙ N))
    (u : CategoryOfElements.π frameFamilies ⋙ G ⟶ CategoryOfElements.π frameFamilies ⋙ N)
    (hu : ∀ q, IsWeakEquivalence (u.app q)) : ∃ v : G ⟶ N, ∀ J, IsWeakEquivalence (v.app J) := by
  have hc := isWeakEquivalence_counit (isInjectivelyFibrant_constant hN _) hN'
  have key {B : PictureCellᵒᵖ ⥤ SSet.{0}}
      (g : CategoryOfElements.π frameFamilies ⋙ B ⟶ CategoryOfElements.π frameFamilies ⋙ N)
      (hg : ∀ q, IsWeakEquivalence (g.app q)) (J : PictureCellᵒᵖ) :
      IsWeakEquivalence ((descend.lift g).app J) := by
    let q : frameFamilies.Elements := ⟨J, fun _ => 1⟩
    have e : (descend.lift g).app J ≫ (descend.counit _).app q = g.app q :=
      (congrArg (· ≫ g.app q) (B.map_id J)).trans (Category.id_comp _)
    exact .of_comp_right (hc q) (e ▸ hg q)
  obtain ⟨v, hv⟩ := exists_inverse hN (descend.lift (𝟙 (CategoryOfElements.π frameFamilies ⋙ N)))
    (key _ fun _ => isWeakEquivalence_id _)
  exact ⟨descend.lift u ≫ v, fun J => (key u hu J).comp (hv J)⟩

/-- **The diagram that presents a homotopy fixed point is unique up to weak equivalence**: diagrams
present fixed points in one component exactly when they are weakly equivalent. -/
theorem Presents.mk_eq_iff {G G' N : PictureCellᵒᵖ ⥤ SSet.{0}}
    {x y : (homotopyFixedPoints rotations Brd) _⦋0⦌} (hx : Presents G x) (hy : Presents G' y)
    (hN : IsInjectivelyFibrant N) (v : G' ⟶ N) (hv : ∀ J, IsWeakEquivalence (v.app J)) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔ ∃ w : G ⟶ N, ∀ J, IsWeakEquivalence (w.app J) := by
  obtain ⟨G₀, w₀, h₀, hw₀, ex⟩ := hx
  obtain ⟨G₁, w₁, h₁, hw₁, ey⟩ := hy
  obtain ⟨u₁, hu₁⟩ := (exists_weakEquivalence_iff hN w₁ hw₁).1 ⟨v, hv⟩
  have hI := isInjectivelyFibrant_constant hN frameFamilies
  have hF := (isFrameFamily_constant h₁).of_isWeakEquivalence hI (Functor.whiskerLeft _ u₁)
    fun _ => hu₁ _
  rw [ex, ey, fixedPoint_eq, fixedPoint_eq, exists_weakEquivalence_iff hN w₀ hw₀]
  refine ⟨fun e => ?_, fun ⟨u₀, hu₀⟩ => ?_⟩
  · obtain ⟨u, hu⟩ := (exists_weakEquivalence_iff_of_mk_eq hI e).2
      ⟨Functor.whiskerLeft _ u₁, fun _ => hu₁ _⟩
    exact exists_weakEquivalence_of_constant hN hF.isLocallyConstant u hu
  · exact (mk_fixedPointOf_eq_of_isWeakEquivalence _ hF hI (Functor.whiskerLeft _ u₀)
      fun _ => hu₀ _).trans (mk_fixedPointOf_eq_of_isWeakEquivalence _ hF hI
        (Functor.whiskerLeft _ u₁) fun _ => hu₁ _).symm

/-- The homotopy fixed points that a diagram of spaces presents lie in one component. -/
theorem Presents.mk_eq {G : PictureCellᵒᵖ ⥤ SSet.{0}}
    {x y : (homotopyFixedPoints rotations Brd) _⦋0⦌} (hx : Presents G x) (hy : Presents G y)
    (hG : ∀ J, SSet.KanComplex (G.obj J)) : SSet.π₀.mk x = SSet.π₀.mk y :=
  (hx.mk_eq_iff hy (isInjectivelyFibrant_cobar hG) (cobar.unit G)
    (cobar.isWeakEquivalence_unit_app G)).2 ⟨cobar.unit G, cobar.isWeakEquivalence_unit_app G⟩

end Supplements

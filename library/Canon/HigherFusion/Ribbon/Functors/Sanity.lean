import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.KMonoidal.Sanity
import Canon.HigherCat.LoopGamma.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherFusion.Ribbon.Functors
import Canon.HigherFusion.Ribbon.OrientedTangle.Sanity
import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.FurtherTheory.RibbonCompletion.Examples
import Canon.Lemmas.FusionFieldTheory.Components.Basic
import Canon.Lemmas.HigherCat.CoherentEdge
import Canon.Lemmas.Bordism.Higher.TrivialFixedPoint
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.LoopingCompletion
import Canon.Lemmas.HigherFusion.Condensation.SourceInvariance
import Canon.Lemmas.HigherFusion.Ribbon.CoherentInverse
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Completeness
import Canon.Lemmas.HigherFusion.Ribbon.Examples.FlaggedExample
import Canon.Lemmas.HigherFusion.Ribbon.Examples.GroupExample
import Canon.Lemmas.HigherFusion.Ribbon.Examples.ParitySections
import Canon.Lemmas.HigherFusion.Ribbon.ObjectClasses
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Lemmas.HigherCat.HomotopyClassComponents
import Canon.Lemmas.HigherFusion.Ribbon.CutTangles

/-!
# Tests of objects, functors and descriptions by tangles

Evaluation takes the identity to the object and a strict functor to the image of the object, and a
ribbon functor commutes with all pictures up to homotopy. Ribbon functors keep the twist, which
braided functors need not do. Between the ribbon categories of groups a homomorphism gives a ribbon
functor with itself as values, and all are additive. The objects of the ribbon category of a group
are its elements. A family of tangles over a single interval of heights is empty if it is empty
over one parameter, so the empty configuration and the point lie in different components: the
category with one object is not described by tangles. Without a horizontal gap the only tangle is
the empty one, up to a contractible choice. In a description by tangles the generator is, through
the comparison, the class of the vertical strand. A ribbon category is its own completion,
the chaotic flagged category of two labels is completed by the point, and the zero map of two
elements is no completion. The integers are not free on zero, and two elements are not free on one,
though every functor between them is fixed by its value there. A completion of a ribbon category is
an equivalence at every picture cell, so a ribbon category presents a free one exactly when it is
free itself.
-/

namespace HigherFusion.Functors.Sanity

open CategoryTheory Simplicial Opposite HigherBord HigherCat NUpleSimplicialSpace
  MonoidalCategory
open FurtherTheory (groupRibbon)

noncomputable section

/-- A strict ribbon functor is evaluated to the image of the object. -/
theorem evalFunctors_ofNatTrans {C D : RotatedPictureExtension} (F : C.G ⟶ D.G)
    (a : C.objects _⦋0⦌) :
    (C.evalFunctors D a).app (op ⦋0⦌) (coherentNat.ofNatTrans F) =
      (F.app (op (PictureCell.mk pointCell))).app (op ⦋0⦌) a :=
  coherentNat.evalAt_ofNatTrans _ _ _

/-- The identity functor is evaluated to the object. -/
theorem evalFunctors_id (C : RotatedPictureExtension) (a : C.objects _⦋0⦌) :
    (C.evalFunctors C a).app (op ⦋0⦌) (coherentNat.ofNatTrans (𝟙 C.G)) = a :=
  evalFunctors_ofNatTrans _ a

/-- A coherent transformation commutes with the maps of the diagrams on components. -/
theorem π₀_mk_evalAt_map {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}
    (φ : coherentNat F G _⦋0⦌) {d d' : D} (f : d ⟶ d')
    (x : F.obj d _⦋0⦌) :
    SSet.π₀.mk (SSet.yonedaEquiv (φ.1.evalAt d' ((F.map f).app (op ⦋0⦌) x))) =
      SSet.π₀.mk (SSet.yonedaEquiv (φ.1.evalAt d x ≫ G.map f)) := by
  refine (SSet.π₀.sound (X := G.obj d')
    { edge := SSet.yonedaEquiv (coherentNat.edge φ f x)
      src_eq := ?_
      tgt_eq := ?_ }).symm
  · refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2))
      (coherentNat.edge φ f x)).trans ?_
    refine congrArg SSet.yonedaEquiv ?_
    exact (congrArg (· ≫ coherentNat.edge φ f x) SSet.stdSimplex.δ_one_eq_const).trans
      (coherentNat.const_zero_comp_edge φ f x)
  · refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2))
      (coherentNat.edge φ f x)).trans ?_
    refine congrArg SSet.yonedaEquiv ?_
    exact (congrArg (· ≫ coherentNat.edge φ f x) SSet.stdSimplex.δ_zero_eq_const).trans
      (coherentNat.const_one_comp_edge φ f x)

/-- A ribbon functor commutes with every picture, not only with the operators of cells, on
components. -/
theorem functors_comm_picture {C D : RotatedPictureExtension} (φ : (C.functors D) _⦋0⦌)
    {J K : PictureCellᵒᵖ} (f : J ⟶ K) (x : (C.G.obj J) _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt K ((C.G.map f).app (op ⦋0⦌) x)).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((D.G.map f).app (op ⦋0⦌) ((coherentNat.evalAt J x).app (op ⦋0⦌) φ)) :=
  π₀_mk_evalAt_map φ f x

/-- An automorphism of the cell of one point acts on objects compatibly with every ribbon
functor. -/
theorem evalFunctors_picture {C D : RotatedPictureExtension} (φ : (C.functors D) _⦋0⦌)
    (f : op (PictureCell.mk pointCell) ⟶ op (PictureCell.mk pointCell)) (a : C.objects _⦋0⦌) :
    SSet.π₀.mk ((C.evalFunctors D ((C.G.map f).app (op ⦋0⦌) a)).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((D.G.map f).app (op ⦋0⦌) ((C.evalFunctors D a).app (op ⦋0⦌) φ)) :=
  functors_comm_picture φ f a

open SSet in
/-- A ribbon functor has an underlying functor: on components it gives a map of the values of the
two underlying categories, natural in the operators of cells, that agrees with it through the
comparisons. -/
theorem exists_underlying {C D : RotatedPictureExtension} (φ : (C.functors D) _⦋0⦌) :
    ∃ u : ∀ J : BoxCellᵒᵖ, π₀ ((BoxCell.toIndex.op ⋙ C.Y).obj J) →
        π₀ ((BoxCell.toIndex.op ⋙ D.Y).obj J),
      (∀ J (x : ((BoxCell.toPicture.op ⋙ C.G).obj J) _⦋0⦌),
        u J (π₀.mk ((coherentNat.component C.comparison J).app (op ⦋0⦌) x)) =
          π₀.mk ((coherentNat.component D.comparison J).app (op ⦋0⦌)
            ((coherentNat.evalAt (F := C.G) (G := D.G) (BoxCell.toPicture.op.obj J) x).app
              (op ⦋0⦌) φ))) ∧
      ∀ {J J' : BoxCellᵒᵖ} (e : J ⟶ J') y,
        u J' (mapπ₀ ((BoxCell.toIndex.op ⋙ C.Y).map e) y) =
          mapπ₀ ((BoxCell.toIndex.op ⋙ D.Y).map e) (u J y) := by
  have hb := fun J => (C.isWeakEquivalence_comparison J).bijective_mapπ₀
  choose i hi using fun J y => (hb J).2 y
  choose x hx using fun J y => π₀.mk_surjective (i J y)
  let v (J : BoxCellᵒᵖ) (a : ((BoxCell.toPicture.op ⋙ C.G).obj J) _⦋0⦌) :=
    (coherentNat.evalAt (F := C.G) (G := D.G) (BoxCell.toPicture.op.obj J) a).app (op ⦋0⦌) φ
  have hwd : ∀ J a b, π₀.mk a = π₀.mk b →
      π₀.mk (v J a) = π₀.mk (v J b) := by
    intro J a b h
    have e : ∀ c, v J c = (coherentNat.component φ (BoxCell.toPicture.op.obj J)).app (op ⦋0⦌) c :=
      fun c => (MonoidalFunSanity.component_app_eq_evalAt_app φ _ c).symm
    rw [e, e, ← mapπ₀_mk, ← mapπ₀_mk]
    exact congrArg _ h
  let u (J : BoxCellᵒᵖ) (y : π₀ ((BoxCell.toIndex.op ⋙ C.Y).obj J)) :
      π₀ ((BoxCell.toIndex.op ⋙ D.Y).obj J) :=
    mapπ₀ (coherentNat.component D.comparison J) (π₀.mk (v J (x J y)))
  have hu : ∀ J a, u J (π₀.mk ((coherentNat.component C.comparison J).app (op ⦋0⦌) a)) =
      π₀.mk ((coherentNat.component D.comparison J).app (op ⦋0⦌) (v J a)) := by
    intro J a
    refine (congrArg (mapπ₀ _) (hwd J _ a ((hx J _).trans ((hb J).1 ?_)))).trans (mapπ₀_mk _ _)
    exact (hi J _).trans (mapπ₀_mk _ _).symm
  refine ⟨u, hu, fun {J J'} e y => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a, π₀.mk ((coherentNat.component C.comparison J).app (op ⦋0⦌) a) = y :=
    ⟨x J y, (mapπ₀_mk _ _).symm.trans ((congrArg _ (hx J y)).trans (hi J y))⟩
  have hC := MonoidalFunSanity.π₀_mk_evalAt_map C.comparison e a
  have hD := MonoidalFunSanity.π₀_mk_evalAt_map D.comparison e (v J a)
  simp only [← MonoidalFunSanity.component_app_eq_evalAt_app] at hC hD
  rw [mapπ₀_mk, ← hC, hu, hu, mapπ₀_mk, ← hD, ← mapπ₀_mk, ← mapπ₀_mk]
  exact congrArg _ (MonoidalFunSanity.π₀_mk_evalAt_map φ (BoxCell.toPicture.op.map e) a)

/-- **A ribbon functor keeps the twist, a braided functor need not.**  The full turn does nothing
to the elements of `ℤ/2`, and among lines with a parity it is `-1` on the odd one.  A transformation
on the operators of cells alone, which is a braided functor, may take an element to the odd line;
the values of every ribbon functor are even. -/
theorem parity_evalFunctors :
    (∃ (ψ : (coherentNat (BoxCell.toPicture.op ⋙ (GroupExample.ribbon (ZMod 2)).G)
        (BoxCell.toPicture.op ⋙ ParityExample.ribbon.G)) _⦋0⦌)
      (a : (GroupExample.ribbon (ZMod 2)).objects _⦋0⦌),
      ParityExample.parity ((coherentNat.evalAt
        (F := BoxCell.toPicture.op ⋙ (GroupExample.ribbon (ZMod 2)).G)
        (G := BoxCell.toPicture.op ⋙ ParityExample.ribbon.G) (op pointCell) a).app (op ⦋0⦌) ψ) =
          1) ∧
    ∀ (φ : ((GroupExample.ribbon (ZMod 2)).functors ParityExample.ribbon) _⦋0⦌)
      (a : (GroupExample.ribbon (ZMod 2)).objects _⦋0⦌),
      ParityExample.parity (((GroupExample.ribbon (ZMod 2)).evalFunctors
        ParityExample.ribbon a).app (op ⦋0⦌) φ) = 0 :=
  ⟨ParityExample.exists_parity_evalAt_eq_one, ParityExample.parity_evalAt_group⟩

/-- The objects are the level `(1, 1, 0)` of the underlying category, through the comparison. -/
theorem exists_objects_equivalence (C : RotatedPictureExtension) :
    ∃ f : C.objects ⟶ C.Y.obj (op fun i => ⦋pointCell.len i⦌), IsWeakEquivalence f :=
  ⟨coherentNat.component C.comparison (op pointCell), C.isWeakEquivalence_comparison _⟩

/-- The objects of a ribbon category form the core of the underlying category: the space of
invertible morphisms, by a weak equivalence, so that two objects lie in one component exactly
when they are isomorphic. -/
theorem exists_objects_core (D : RibbonCategory) :
    ∃ f : D.objects ⟶
        (invSpace (D.Y.slice (Fin.last 2) (zeroAfter (Fin.last 2) fun i => ⦋pointCell.len i⦌)) :
          SSet.{0}),
      IsWeakEquivalence f ∧ Function.Bijective (SSet.mapπ₀ f) := by
  have hk : (fun i => ⦋pointCell.len i⦌) = (sliceFunctor (Fin.last 2)
      (zeroAfter (Fin.last 2) fun i => ⦋pointCell.len i⦌)).obj ⦋0⦌ := by
    funext i
    fin_cases i <;> rfl
  let e : D.Y.obj (op fun i => ⦋pointCell.len i⦌) ⟶
      (D.Y.slice (Fin.last 2) (zeroAfter (Fin.last 2) fun i => ⦋pointCell.len i⦌)) _⦋0⦌ :=
    eqToHom (congrArg (fun k => D.Y.obj (op k)) hk)
  have : IsIso e := (eqToIso (congrArg (fun k => D.Y.obj (op k)) hk)).isIso_hom
  have h : IsWeakEquivalence (coherentNat.component D.comparison (op pointCell) ≫ e ≫
      toInvSpace _) :=
    (D.isWeakEquivalence_comparison _).comp ((isWeakEquivalence_of_isIso e).comp
      (D.isKMonoidal.1.2.2.1 (Fin.last 2) le_rfl _).2)
  exact ⟨_, h, h.bijective_mapπ₀⟩

/-- In a ribbon category the components of the space of objects are the isomorphism classes of
the truncated category. -/
theorem exists_objectClasses (D : RibbonCategory) :
    ∃ e : SSet.π₀ D.objects ≃ Quotient (isIsomorphicSetoid (BraidedTruncation D.Y)),
      ∀ a, e (SSet.π₀.mk a) = Quotient.mk _ (D.objectClass a) :=
  D.isFixedPoint.exists_objectClasses_equiv

/-- The objects of the ribbon category of two elements do not form one component. -/
theorem objects_not_contractible :
    ¬ IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      (GroupExample.ribbon (ZMod 2)).objects) := by
  intro h
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff
    ((barSet 2 (ZMod 2)).obj (op fun i : Fin 2 => ⦋pointCell.len i.castSucc⦌))).1 h
  have hlen : (fun i : Fin 2 => ⦋pointCell.len i.castSucc⦌) = fun _ => ⦋1⦌ :=
    funext fun i => by fin_cases i <;> rfl
  rw [hlen] at u
  exact absurd ((barSet.cubeEquiv (k := 2) (A := ZMod 2)).symm.injective
    ((u.uniq ((barSet.cubeEquiv (k := 2) (A := ZMod 2)).symm (0 : ZMod 2))).trans
      (u.uniq ((barSet.cubeEquiv (k := 2) (A := ZMod 2)).symm 1)).symm)) zero_ne_one

/-- The cell with one interval `[-4, 4]` in every direction. -/
def wideCell : Cell :=
  ⟨0, fun _ => 0, fun _ =>
    { a := fun _ _ => -4
      b := fun _ _ => 4
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun _ _ => by norm_num
      a_mono := fun _ _ _ _ => le_rfl
      b_mono := fun _ _ _ _ => le_rfl }, fun _ j j' h => absurd h (by simp [Fin.fin_one_eq_zero])⟩

/-- Every ribbon functor between ribbon categories of groups keeps the zero object, by naturality
for the operator that sends the point into one wide interval. -/
theorem evalFunctors_zero (A B : Type) [AddCommGroup A] [AddCommGroup B]
    (φ : ((GroupExample.ribbon A).functors (GroupExample.ribbon B)) _⦋0⦌) :
    ((GroupExample.ribbon A).evalFunctors (GroupExample.ribbon B)
        (barSet.zero A _)).app (op ⦋0⦌) φ =
      barSet.zero B _ := by
  let e : @Quiver.Hom BoxCell _ pointCell wideCell :=
    ⟨(OrderHom.id, fun _ => OrderHom.const _ 0), fun i j s => by
      change (-4 : ℝ) ≤ 4 * ((j : ℕ) : ℝ) - 3 ∧ 4 * ((j : ℕ) : ℝ) - 1 ≤ 4
      have h1 : ((j : ℕ) : ℝ) ≤ 1 := by
        have : (j : ℕ) ≤ 1 := by
          have hj := j.2
          have hl : pointCell.len i ≤ 1 := by fin_cases i <;> decide
          change (j : ℕ) < pointCell.len i + 1 at hj
          omega
        exact_mod_cast this
      have h0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      constructor <;> linarith⟩
  let g : op (PictureCell.mk wideCell) ⟶ op (PictureCell.mk pointCell) :=
    (BoxCell.toPicture.map e).op
  have h0 : ((GroupExample.ribbon A).G.map g).app (op ⦋0⦌) (barSet.zero A _) =
      barSet.zero A _ := Subtype.ext (funext fun P => funext fun Q =>
    (GroupExample.sum_flux_tube_smul e (barSet.zero A _) P Q).trans rfl)
  have key := coherentNat.evalAt_map (F := (GroupExample.ribbon A).G)
    (G := (GroupExample.ribbon B).G) g (hasConstantPaths_discrete _) (barSet.zero A _)
  rw [h0] at key
  refine (congrArg (fun f => f.app (op ⦋0⦌) φ) key).trans ?_
  let β : (GroupExample.boxes B).obj (op wideCell) :=
    (coherentNat.evalAt (F := (GroupExample.ribbon A).G) (G := (GroupExample.ribbon B).G)
      (op (PictureCell.mk wideCell)) (barSet.zero A _)).app (op ⦋0⦌) φ
  refine Subtype.ext (funext fun P => funext fun Q => ?_)
  refine (GroupExample.sum_flux_tube_smul e β P Q).trans ?_
  exact congrFun (congrFun (congrArg Subtype.val
    (barSet.eq_zero_of_len_eq_zero (i := (0 : Fin 2)) rfl _)) _) _

/-- The two maps of a description agree at every cell: through the comparison they send values that
correspond to one another to the same value, up to homotopy. -/
theorem isDescription_homotopic {C : RotatedPictureExtension} {T : PictureCellᵒᵖ ⥤ SSet.{0}}
    {O : NUpleSimplicialSpace.{0} 3} {A : BoxCellᵒᵖ ⥤ SSet.{0}}
    {t : A ⟶ BoxCell.toPicture.op ⋙ T} {o : A ⟶ BoxCell.toIndex.op ⋙ O}
    {j : T ⟶ C.G} {i : O ⟶ C.Y} (h : C.IsDescription t o j i) (J : BoxCellᵒᵖ) :
    HomotopyClass.mk (t.app J ≫ j.app (BoxCell.toPicture.op.obj J) ≫
        coherentNat.component C.comparison J) =
      HomotopyClass.mk (o.app J ≫ i.app (BoxCell.toIndex.op.obj J)) := by
  have h' := coherentNat.homotopyClass_component_eq h.2.2 J
  rw [FusionFieldTheory.component_precomp, coherentNat.component_ofNatTrans] at h'
  exact h'

/-- The ribbon category of a group is described by its labellings of the boxes of cells. -/
theorem isDescription_group (A : Type) [AddCommGroup A] :
    (GroupExample.ribbon A).IsDescription (T := (GroupExample.ribbon A).G)
      (O := (GroupExample.ribbon A).Y) (𝟙 _)
      (Functor.whiskerRight (GroupExample.boxesIso A).hom discrete) (𝟙 _) (𝟙 _) :=
  ⟨fun _ => isWeakEquivalence_id _, fun _ => isWeakEquivalence_id _, rfl⟩

/-- Two points do not describe the trivial ribbon category on the cells, whatever corresponds to
what. -/
theorem not_isDescription_bool_cells {O : NUpleSimplicialSpace.{0} 3} {A : BoxCellᵒᵖ ⥤ SSet.{0}}
    (t : A ⟶ BoxCell.toPicture.op ⋙ (Functor.const _).obj (discrete.obj Bool))
    (o : A ⟶ BoxCell.toIndex.op ⋙ O)
    (j : (Functor.const _).obj (discrete.obj Bool) ⟶ (GroupExample.ribbon PUnit.{1}).G)
    (i : O ⟶ (GroupExample.ribbon PUnit.{1}).Y) :
    ¬ (GroupExample.ribbon PUnit.{1}).IsDescription t o j i := fun h => by
  have h1 := (h.1 (op (PictureCell.mk pointCell))).comp
    ((isWeakEquivalence_toUnit_discrete_iff _).2
      ⟨{ default := barSet.zero PUnit _
         uniq := fun _ => Subtype.ext (funext fun _ => funext fun _ => Subsingleton.elim _ _) }⟩)
  have h2 : IsWeakEquivalence (CartesianMonoidalCategory.toUnit (discrete.obj Bool)) :=
    (congrArg (fun f => IsWeakEquivalence f) (CartesianMonoidalCategory.toUnit_unique _ _)).mp h1
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff Bool).1 h2
  exact Bool.false_ne_true ((u.uniq false).trans (u.uniq true).symm)

/-- Two points at every level do not describe the trivial ribbon category either. -/
theorem not_isDescription_bool_levels {T : PictureCellᵒᵖ ⥤ SSet.{0}} {A : BoxCellᵒᵖ ⥤ SSet.{0}}
    (t : A ⟶ BoxCell.toPicture.op ⋙ T)
    (o : A ⟶ BoxCell.toIndex.op ⋙ (Functor.const _).obj (discrete.obj Bool))
    (j : T ⟶ (GroupExample.ribbon PUnit.{1}).G)
    (i : (Functor.const _).obj (discrete.obj Bool) ⟶ (GroupExample.ribbon PUnit.{1}).Y) :
    ¬ (GroupExample.ribbon PUnit.{1}).IsDescription t o j i := fun h => by
  have h1 := (h.2.1 (op fun i => ⦋pointCell.len i⦌)).comp
    ((isWeakEquivalence_toUnit_discrete_iff _).2
      ⟨{ default := barSet.zero PUnit _
         uniq := fun _ => Subtype.ext (funext fun _ => funext fun _ => Subsingleton.elim _ _) }⟩)
  have h2 : IsWeakEquivalence (CartesianMonoidalCategory.toUnit (discrete.obj Bool)) :=
    (congrArg (fun f => IsWeakEquivalence f) (CartesianMonoidalCategory.toUnit_unique _ _)).mp h1
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff Bool).1 h2
  exact Bool.false_ne_true ((u.uniq false).trans (u.uniq true).symm)

/-- Equivalences that do not agree are no description: here every labelling corresponds to zero. -/
theorem not_isDescription_disagree :
    ¬ (GroupExample.ribbon (ZMod 2)).IsDescription (T := (GroupExample.ribbon (ZMod 2)).G)
      (O := (GroupExample.ribbon (ZMod 2)).Y) (𝟙 _)
      { app := fun _ => SSet.const (barSet.zero (ZMod 2) _), naturality := fun _ _ _ => rfl }
      (𝟙 _) (𝟙 _) := fun h => by
  have hx : ∀ x : (barSet 2 (ZMod 2)).obj (op fun i : Fin 2 => ⦋pointCell.len i.castSucc⦌),
      x = barSet.zero (ZMod 2) _ := fun x =>
    ((congrArg (fun f => f.app (op ⦋0⦌) x) (coherentNat.component_ofNatTrans
        (Functor.whiskerRight (GroupExample.boxesIso (ZMod 2)).hom discrete)
        (op pointCell))).symm.trans
      (congrArg (fun f => f.app (op ⦋0⦌) x)
        (eq_of_homotopyClass_mk_eq_discrete (isDescription_homotopic h (op pointCell)))) :)
  have hlen : (fun i : Fin 2 => ⦋pointCell.len i.castSucc⦌) = fun _ => ⦋1⦌ :=
    funext fun i => by fin_cases i <;> rfl
  revert hx
  rw [hlen]
  intro hx
  have := congrArg (barSet.cubeEquiv (k := 2) (A := ZMod 2))
    ((hx ((barSet.cubeEquiv (k := 2) (A := ZMod 2)).symm 1)).trans
      (hx ((barSet.cubeEquiv (k := 2) (A := ZMod 2)).symm 0)).symm)
  simp only [Equiv.apply_symm_apply] at this
  exact one_ne_zero this

/-! ### Tangles and their cuts -/

/-- A tangle has exactly one cut to any intervals inside its own. -/
theorem existsUnique_cut {k : Fin 3 → ℕ} {l : ℕ} (σ : OrientedTangSimplex k l)
    (S : ∀ i, IntSimplex (k i) l)
    (hS : ∀ i j s, (σ.I i).a j s ≤ (S i).a j s ∧ (S i).b j s ≤ (σ.I i).b j s) :
    ∃! τ : OrientedTangSimplex k l, τ.I = S ∧ Supplements.IsCut σ τ :=
  Supplements.existsUnique_isCut σ S hS

/-- At every cell, however its boxes move with the parameters, the tangles with their cuts to the
boxes are the tangles in these boxes, up to homotopy: a tangle is moved along with the boxes. -/
theorem isWeakEquivalence_cuts (J : BoxCell) :
    IsWeakEquivalence (Supplements.cutTangles.toCells.app (op J)) :=
  Supplements.isWeakEquivalence_toCells J

/-- Every tangle has a cut to some cell without parameters. -/
theorem exists_cut {k : Fin 3 → ℕ} (σ : OrientedTangSimplex k 0) :
    ∃ (I : {I : ∀ i, IntSimplex (k i) 0 // ∀ i, ∀ j j', j < j' → ∀ s, (I i).b j s < (I i).a j' s})
      (x : (Supplements.cutTangles.obj (op (⟨0, k, I⟩ : Cell))) _⦋0⦌),
      (Supplements.cutTangles.toLevels.app _).app _ x = σ :=
  Supplements.exists_cutTangle σ

/-- The standard intervals over a segment of parameters, shifted by the last coordinate of the
parameter. -/
def driftingCell (k : Fin 3 → ℕ) : Cell :=
  ⟨1, k, fun i =>
    { a := fun j s => (HigherTangle.standardIntervals (k i) 1).a j s + s.1 1
      b := fun j s => (HigherTangle.standardIntervals (k i) 1).b j s + s.1 1
      smooth_a := fun j => (IntSimplex.smooth_a _ j).add (ExtSimplex.isSmooth_coord 1)
      smooth_b := fun j => (IntSimplex.smooth_b _ j).add (ExtSimplex.isSmooth_coord 1)
      lt := fun j s => by simpa using IntSimplex.lt _ j s
      a_mono := fun j j' h s => by simpa using IntSimplex.a_mono _ j j' h s
      b_mono := fun j j' h s => by simpa using IntSimplex.b_mono _ j j' h s },
    fun i _ _ h s =>
      add_lt_add_left ((Cell.standard k).separated i h (ExtSimplex.vertex 0)) (s.1 1)⟩

/-- The boxes of the drifting cell leave any given intervals, so no tangle that stands still has
intervals around them all. Moved along with the boxes every tangle in them is a cut. -/
theorem driftingCell_leaves (k : Fin 3 → ℕ) :
    (∀ i (I : IntSimplex (k i) 0) j t, ∃ s, I.b j t < ((driftingCell k).I i).b j s) ∧
      ∀ τ : (OrientedTang.onCells.obj (op (driftingCell k))) _⦋0⦌,
        ∃ x, (Supplements.cutTangles.toCells.app (op (driftingCell k))).app (op ⦋0⦌) x = τ := by
  refine ⟨fun i I j t => ⟨(⟨![1 - (I.b j t + 4), I.b j t + 4], by simp⟩ : ExtSimplex 1), ?_⟩, fun τ =>
    ⟨(Supplements.ofCell (driftingCell k)).app (op ⦋0⦌) τ, rfl⟩⟩
  change I.b j t < 4 * ((j : ℕ) : ℝ) - 1 + (I.b j t + 4)
  have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

/-- Over a single interval of heights a family of oriented tangles is empty as soon as it is
empty over one parameter. -/
theorem spatial_M_eq_empty_iff {k : Fin 3 → ℕ} {l m : ℕ} (hk : k 2 = 0)
    (σ : OrientedTangSimplex k l) (f : Fin (m + 1) → Fin (l + 1)) :
    (σ.toPBordSimplex.spatial f).M = ∅ ↔ σ.M = ∅ := by
  refine ⟨fun h => σ.toPBordSimplex.eq_empty_of_spatial_eq_empty 2 (fun x hx => ?_)
    (fun x hx i hi => ?_) f h, fun h => ?_⟩
  · have hb := σ.subset_box x hx 2
    rw [show Fin.last (k 2) = 0 from Fin.ext hk] at hb
    exact ⟨0, hb.1.le, hb.2.le⟩
  · have hb := σ.subset_box x hx i
    have hi' : 1 + (i : ℕ) < 3 := by
      have : (i : ℕ) < 2 := hi
      omega
    constructor
    · by_contra hlt
      exact σ.toPBordSimplex.not_mem_interval i hi' 0 hx ⟨hb.1.le, (not_le.1 hlt).le⟩
    · by_contra hlt
      exact σ.toPBordSimplex.not_mem_interval i hi' (Fin.last _) hx
        ⟨(not_le.1 hlt).le, hb.2.le⟩
  · change Total.map f ⁻¹' σ.M = ∅
    rw [h]
    rfl

/-- The family without curves over given intervals. -/
def emptyFamily {k : Fin 3 → ℕ} {l : ℕ} (I : ∀ i, IntSimplex (k i) l) :
    OrientedTangSimplex k l where
  toPBordSimplex := (HigherTangle.TangSimplex.empty 0 (e := 2) (n := 1) I).toPBordSimplex
  normal := 0
  normal_eq_zero _ _ := rfl
  continuousOn_normal := continuousOn_const
  surjective_normal _ h := h.elim
  normal_eq_zero_iff _ h := h.elim

/-- The configuration without points. -/
def emptyTangle (k : Fin 3 → ℕ) : OrientedTangSimplex k 0 :=
  emptyFamily fun i => HigherTangle.standardIntervals (k i) 0

/-- Where a horizontal direction has no gap there are only empty tangles, and their intervals form
a contractible space. -/
theorem isWeakEquivalence_toUnit_of_no_gap (K : (Fin 3 → SimplexCategory)ᵒᵖ) {i : Fin 3}
    (hi : i ≠ 2) (hK : (K.unop i).len = 0) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit (OrientedTang.obj K)) := by
  let s : OrientedTang.obj K ⟶ (IntN 3).obj K :=
    { app := fun L => TypeCat.ofHom fun σ => OrientedTangSimplex.toPBordSimplex σ |>.I
      naturality := fun L L' f => by
        ext σ : 3
        rfl }
  let r : (IntN 3).obj K ⟶ OrientedTang.obj K :=
    { app := fun L => TypeCat.ofHom fun I => emptyFamily I
      naturality := fun L L' f => by
        ext I : 3
        exact OrientedTangSimplex.ext_normal (PBordSimplex.ext rfl rfl) fun _ h => h.elim }
  refine isWeakEquivalence_toUnit_of_retract s r ?_ (IntN.isWeakEquivalence_toUnit 3 K)
  ext L σ : 4
  exact OrientedTangSimplex.ext_normal (PBordSimplex.ext rfl
    (OrientedTangle.Sanity.eq_empty_of_no_gap σ hi hK).symm) fun _ h => h.elim

/-- **The empty tangle is the only one in the disk of dimension zero.** In a description by tangles
every level of the underlying delooping without a gap in a horizontal direction is contractible. -/
theorem isWeakEquivalence_toUnit_of_tangleModel {C : RotatedPictureExtension} (e : C.TangleModel)
    (K : (Fin 3 → SimplexCategory)ᵒᵖ) {i : Fin 3} (hi : i ≠ 2) (hK : (K.unop i).len = 0) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit (C.Y.obj K)) :=
  (isWeakEquivalence_toUnit_iff (e.isDescription.2.1 K)).1
    (isWeakEquivalence_toUnit_of_no_gap K hi hK)

/-- The empty configuration and the point lie in different components: being empty is constant
on components. -/
theorem π₀_mk_emptyTangle_ne_point :
    SSet.π₀.mk (X := OrientedTang.obj (op fun i => ⦋pointCell.len i⦌))
        (emptyTangle pointCell.len) ≠ SSet.π₀.mk (OrientedTangSimplex.point 0) := by
  let X := OrientedTang.obj (op fun i => ⦋pointCell.len i⦌)
  let φ : SSet.π₀ X → Prop :=
    SSet.π₀.lift (fun σ => (σ : OrientedTangSimplex pointCell.len 0).M = ∅) fun σ τ ed =>
      (congrArg (fun ρ : OrientedTangSimplex pointCell.len 0 => ρ.M = ∅) ed.src_eq.symm).trans
        ((propext ((spatial_M_eq_empty_iff rfl ed.edge _).trans
          (spatial_M_eq_empty_iff rfl ed.edge _).symm)).trans
        (congrArg (fun ρ : OrientedTangSimplex pointCell.len 0 => ρ.M = ∅) ed.tgt_eq))
  intro h01
  have he : ((emptyTangle pointCell.len).M = ∅) = ((OrientedTangSimplex.point 0).M = ∅) :=
    congrArg φ h01
  have hm : OrientedTangle.Sanity.middle ∈ (OrientedTangSimplex.point 0).M :=
    OrientedTangle.Sanity.middle_mem
  rw [he.mp rfl] at hm
  exact hm

/-- The space of configurations of framed points is not connected. -/
theorem not_isWeakEquivalence_toUnit_points :
    ¬ IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      (OrientedTang.obj (op fun i => ⦋pointCell.len i⦌))) := fun hW =>
  π₀_mk_emptyTangle_ne_point ((IsWeakEquivalence.bijective_mapπ₀ hW).1
    (congrArg SSet.π₀.mk (@Subsingleton.elim _ (inferInstanceAs (Subsingleton PUnit)) _ _)))

/-- A ribbon category described by tangles has more than one component of objects at the level
`(1, 1, 0)`. -/
theorem not_isWeakEquivalence_toUnit_of_tangleModel {C : RotatedPictureExtension}
    (e : C.TangleModel) :
    ¬ IsWeakEquivalence (CartesianMonoidalCategory.toUnit
      (C.Y.obj (op fun i => ⦋pointCell.len i⦌))) := fun h =>
  not_isWeakEquivalence_toUnit_points
    (CartesianMonoidalCategory.toUnit_unique (e.toUnderlying.app _ ≫
      CartesianMonoidalCategory.toUnit _) (CartesianMonoidalCategory.toUnit _) ▸
      (e.isDescription.2.1 _).comp h)

/-- The ribbon category of the trivial group, with one object and one morphism, is not described
by tangles. -/
theorem isEmpty_tangleModel_trivialGroup :
    IsEmpty (GroupExample.ribbon PUnit.{1}).TangleModel := by
  refine ⟨fun e => not_isWeakEquivalence_toUnit_of_tangleModel e ?_⟩
  exact (isWeakEquivalence_toUnit_discrete_iff _).2
    ⟨{ default := barSet.zero PUnit _
       uniq := fun _ => Subtype.ext (funext fun _ => funext fun _ => Subsingleton.elim _ _) }⟩

/-- In a description by tangles the generator is the image of the generator among the tangles
themselves: the strand through the middle of the cell of one point, on which the trivialisation
reads off the horizontal coordinates in their order. -/
theorem point_eq_map_strand :
    (∀ {C : RotatedPictureExtension} (e : C.TangleModel),
      e.point = (e.toDiagram.app (op (PictureCell.mk pointCell))).app (op ⦋0⦌)
        (RotatedPictureExtension.diagramPoint (𝟙 (Picture.forget.op ⋙ OrientedTang.onCells)))) ∧
    ∃ p : OrientedTangSimplex pointCell.len 0,
      (OrientedTang.onCells.reading fun i => ⦋pointCell.len i⦌).app (op ⦋0⦌)
        (RotatedPictureExtension.diagramPoint (𝟙 (Picture.forget.op ⋙ OrientedTang.onCells))) = p ∧
      OrientedTangle.Sanity.middle ∈ p.M ∧
      ∀ v b, p.normal OrientedTangle.Sanity.middle v b = v b.castSucc :=
  ⟨fun _ => rfl, _, rfl, OrientedTangle.Sanity.middle_mem, OrientedTangle.Sanity.point_normal⟩

/-- Read back among the tangles the generator is the oriented point with all its framing. -/
theorem reading_diagramPoint :
    (OrientedTang.onCells.reading fun i => ⦋pointCell.len i⦌).app (op ⦋0⦌)
        (RotatedPictureExtension.diagramPoint (𝟙 (Picture.forget.op ⋙ OrientedTang.onCells))) =
      OrientedTangSimplex.point 0 :=
  rfl

/-- In a description by tangles a tangle and its cut to the boxes of a cell go to the same
component. -/
theorem tangleModel_component {C : RotatedPictureExtension} (e : C.TangleModel) (J : BoxCellᵒᵖ)
    (x : (Supplements.cutTangles.obj J) _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.component C.comparison J).app (op ⦋0⦌)
        ((e.toDiagram.app (BoxCell.toPicture.op.obj J)).app (op ⦋0⦌)
          ((Supplements.cutTangles.toCells.app J).app (op ⦋0⦌) x))) =
      SSet.π₀.mk ((e.toUnderlying.app (BoxCell.toIndex.op.obj J)).app (op ⦋0⦌)
        ((Supplements.cutTangles.toLevels.app J).app (op ⦋0⦌) x)) :=
  π₀_mk_app_eq_of_mk_eq (isDescription_homotopic e.isDescription J) x

/-- In a description by tangles the generator lies, through the comparison, in the component of
the vertical strand. -/
theorem point_component {C : RotatedPictureExtension} (e : C.TangleModel) :
    SSet.π₀.mk ((coherentNat.component C.comparison (op pointCell)).app (op ⦋0⦌) e.point) =
      SSet.π₀.mk ((e.toUnderlying.app (op fun i => ⦋pointCell.len i⦌)).app (op ⦋0⦌)
        (OrientedTangSimplex.point 0)) :=
  tangleModel_component e (op pointCell)
    ((Supplements.ofCell pointCell).app (op ⦋0⦌) OrientedTang.onCells.point)

/-- Any two categories described by tangles are equivalent: some ribbon functor between them is a
weak equivalence at every cell and takes the generator to the generator. -/
theorem exists_equivalence_of_tangleModel {C D : RotatedPictureExtension} (e : C.TangleModel)
    (e' : D.TangleModel) :
    ∃ φ : (C.functors D) _⦋0⦌, (∀ J, IsWeakEquivalence (coherentNat.component φ J)) ∧
      SSet.π₀.mk ((C.evalFunctors D e.point).app (op ⦋0⦌) φ) = SSet.π₀.mk e'.point := by
  obtain ⟨φ, hφ, h⟩ := coherentNat.exists_isWeakEquivalence_component e.toDiagram e'.toDiagram
    e.isDescription.1 e'.isDescription.1 D.kanComplex
  refine ⟨φ, hφ, ?_⟩
  have h' := coherentNat.homotopyClass_component_eq h (op (PictureCell.mk pointCell))
  rw [FusionFieldTheory.component_precomp, coherentNat.component_ofNatTrans] at h'
  refine Eq.trans ?_ (π₀_mk_app_eq_of_mk_eq h' OrientedTang.onCells.point)
  exact congrArg SSet.π₀.mk (MonoidalFunSanity.component_app_eq_evalAt_app φ _ e.point).symm

/-- In a description by tangles the generator is not in the component of the empty
configuration, the unit object. -/
theorem point_component_ne_emptyTangle {C : RotatedPictureExtension} (e : C.TangleModel) :
    SSet.π₀.mk ((coherentNat.component C.comparison (op pointCell)).app (op ⦋0⦌) e.point) ≠
      SSet.π₀.mk ((e.toUnderlying.app (op fun i => ⦋pointCell.len i⦌)).app (op ⦋0⦌)
        (emptyTangle pointCell.len)) := fun h =>
  π₀_mk_emptyTangle_ne_point ((IsWeakEquivalence.bijective_mapπ₀ (e.isDescription.2.1 _)).1
    (h.symm.trans (point_component e)))

/-! ### Ribbon functors between the ribbon categories of groups -/

section Groups

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- The map of labellings of a homomorphism of groups. -/
def labelMap (φ : A →+ B) : GroupExample.boxes A ⟶ GroupExample.boxes B where
  app J := TypeCat.ofHom fun
      (β : (barSet 2 A).obj (op fun i : Fin 2 => ⦋J.unop.len i.castSucc⦌)) =>
    (⟨fun P Q => φ (β.1 P Q), fun P Q h => (congrArg φ (β.2.1 P Q h)).trans (map_zero φ),
      fun i P Q y hp hq => (congrArg φ (β.2.2 i P Q y hp hq)).trans (map_add φ _ _)⟩ :
      (barSet 2 B).obj (op fun i : Fin 2 => ⦋J.unop.len i.castSucc⦌))
  naturality J K f := ConcreteCategory.hom_ext _ _ fun
      (β : (barSet 2 A).obj (op fun i : Fin 2 => ⦋J.unop.len i.castSucc⦌)) =>
    Subtype.ext (funext fun P => funext fun Q => by
      change φ (∑ q : J.unop.GapIndex, TubeMap.flux f.unop q P Q • β.1 q.lo q.hi) =
        ∑ q : J.unop.GapIndex, TubeMap.flux f.unop q P Q • φ (β.1 q.lo q.hi)
      rw [map_sum]
      exact Finset.sum_congr rfl fun q _ => map_zsmul φ _ _)

/-- The ribbon functor of a homomorphism of groups. -/
def groupMap (φ : A →+ B) : (GroupExample.ribbon A).G ⟶ (GroupExample.ribbon B).G :=
  Functor.whiskerLeft Picture.forget.op (Functor.whiskerRight (labelMap φ) discrete)

/-- The ribbon functor of a homomorphism takes an element to its image. -/
theorem evalFunctors_groupMap (φ : A →+ B)
    (a : (barSet 2 A).obj (op fun i : Fin 2 => ⦋pointCell.len i.castSucc⦌))
    (P Q : pointCell.GridPoint) :
    (((GroupExample.ribbon A).evalFunctors (GroupExample.ribbon B) a).app (op ⦋0⦌)
      (coherentNat.ofNatTrans (groupMap φ)) :
        (barSet 2 B).obj (op fun i : Fin 2 => ⦋pointCell.len i.castSucc⦌)).1 P Q =
      φ (a.1 P Q) := by
  rw [evalFunctors_ofNatTrans (groupMap φ) a]
  rfl

/-- A cell with `n` gaps in the second direction, the intervals `[p + u j, q + v j]` there and
the standard ones in the other directions. -/
def rowCell (n : ℕ) (p u q v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hlt : ∀ j : ℕ, j ≤ n → p + u * j < q + v * j)
    (hsep : ∀ j : ℕ, j < n → q + v * j < p + u * (j + 1)) : Cell :=
  ⟨0, ![1, n, 0], fun i =>
    { a := fun j _ => if i = 1 then p + u * ((j : ℕ) : ℝ) else 4 * ((j : ℕ) : ℝ) - 3
      b := fun j _ => if i = 1 then q + v * ((j : ℕ) : ℝ) else 4 * ((j : ℕ) : ℝ) - 1
      smooth_a := fun _ => ExtSimplex.isSmooth_const _
      smooth_b := fun _ => ExtSimplex.isSmooth_const _
      lt := fun j _ => by
        by_cases h : i = 1
        · subst h
          simp only [if_true]
          exact hlt _ (Nat.lt_succ_iff.1 j.2)
        · simp only [if_neg h]
          linarith
      a_mono := fun _ _ h _ => by split_ifs <;> (gcongr; exact h)
      b_mono := fun _ _ h _ => by split_ifs <;> (gcongr; exact h) },
    fun i j j' h s => by
      have h' : ((j : ℕ) : ℝ) + 1 ≤ ((j' : ℕ) : ℝ) := by exact_mod_cast h
      dsimp only
      by_cases hi : i = 1
      · subst hi
        simp only [if_true]
        have hj : (j : ℕ) < n := lt_of_lt_of_le h (Nat.lt_succ_iff.1 j'.2)
        exact (hsep _ hj).trans_le (by gcongr)
      · simp only [if_neg hi]
        linarith⟩

/-- The operator into a row cell given on the intervals of the second direction. -/
def rowOperator {m n : ℕ} {p u q v p' u' q' v' : ℝ} {hu hv hlt hsep hu' hv' hlt' hsep'}
    (g : Fin (m + 1) →o Fin (n + 1))
    (h : ∀ j : Fin (m + 1), p' + u' * (g j : ℕ) ≤ p + u * (j : ℕ) ∧
      q + v * (j : ℕ) ≤ q' + v' * (g j : ℕ)) :
    @Quiver.Hom BoxCell _ (rowCell m p u q v hu hv hlt hsep)
      (rowCell n p' u' q' v' hu' hv' hlt' hsep') :=
  ⟨(OrderHom.id, fun i => match i with
    | 0 => OrderHom.id
    | 1 => g
    | 2 => OrderHom.id), fun i j s => by
    fin_cases i
    · exact ⟨le_rfl, le_rfl⟩
    · exact h j
    · exact ⟨le_rfl, le_rfl⟩⟩

/-- The operator from the cell of one point into a row cell with one gap that contains it. -/
def pointOperator {p u q v : ℝ} {hu hv hlt hsep} (h0 : p ≤ -3) (h0' : -1 ≤ q)
    (h1 : p + u ≤ 1) (h1' : 3 ≤ q + v) :
    @Quiver.Hom BoxCell _ pointCell (rowCell 1 p u q v hu hv hlt hsep) :=
  ⟨(OrderHom.id, fun i => match i with
    | 0 => OrderHom.id
    | 1 => OrderHom.id
    | 2 => OrderHom.id), fun i j s => by
    fin_cases i
    · exact ⟨le_rfl, le_rfl⟩
    · change Fin 2 at j
      change p + u * ((j : ℕ) : ℝ) ≤ 4 * ((j : ℕ) : ℝ) - 3 ∧
        4 * ((j : ℕ) : ℝ) - 1 ≤ q + v * ((j : ℕ) : ℝ)
      fin_cases j <;> constructor <;> norm_num <;> linarith
    · exact ⟨le_rfl, le_rfl⟩⟩

/-- The labelling of a row with one gap in the first direction that has the potential `φ`. -/
def rowLabel (φ : ℕ → A) (J : Cell) (hJ : J.len 0 = 1) :
    (barSet 2 A).obj (op fun i : Fin 2 => ⦋J.len i.castSucc⦌) :=
  ⟨fun P Q => if (P 0 : ℕ) < Q 0 ∧ (P 1 : ℕ) < Q 1 then φ (Q 1) - φ (P 1) else 0,
    fun P Q ⟨i, hi⟩ => if_neg fun h => by
      fin_cases i
      · exact not_lt.2 hi h.1
      · exact not_lt.2 hi h.2,
    fun i P Q y hP hQ => by
      fin_cases i
      · have hy : y = P 0 ∨ y = Q 0 := by
          have h1 : (P 0 : ℕ) ≤ (y : ℕ) := hP
          have h2 : (y : ℕ) ≤ (Q 0 : ℕ) := hQ
          have h3 : (Q 0 : ℕ) < J.len 0 + 1 := (Q 0).2
          rcases Nat.lt_or_ge (P 0 : ℕ) y with h | h
          · exact Or.inr (Fin.ext (by omega))
          · exact Or.inl (Fin.ext (by omega))
        rcases hy with rfl | rfl <;> simp
      · simp only [Function.update_self, ne_eq, Fin.zero_ne_one, not_false_eq_true,
          Function.update_of_ne, Fin.mk_one]
        by_cases h0 : (P 0 : ℕ) < Q 0
        · rcases eq_or_lt_of_le (show (P 1 : ℕ) ≤ y from hP) with h | h
          · simp [h]
          · rcases eq_or_lt_of_le (show (y : ℕ) ≤ Q 1 from hQ) with h' | h'
            · simp [h']
            · simp [h0, h, h', h.trans h']
        · simp [h0]⟩

/-- The value of a ribbon functor at an operator. -/
theorem value_operator (F : ((GroupExample.ribbon A).functors (GroupExample.ribbon B)) _⦋0⦌)
    {J K : Cell} (e : @Quiver.Hom BoxCell _ J K)
    (β : (barSet 2 A).obj (op fun i : Fin 2 => ⦋K.len i.castSucc⦌))
    (α : (barSet 2 A).obj (op fun i : Fin 2 => ⦋J.len i.castSucc⦌))
    (hα : ∀ P Q, α.1 P Q = β.1 (fun i => e.1.2 i.castSucc (P i))
      (fun i => e.1.2 i.castSucc (Q i)))
    (P Q : J.GridPoint) :
    ((coherentNat.evalAt (F := (GroupExample.ribbon A).G) (G := (GroupExample.ribbon B).G)
      (op (PictureCell.mk J)) α).app (op ⦋0⦌) F :
        (barSet 2 B).obj (op fun i : Fin 2 => ⦋J.len i.castSucc⦌)).1 P Q =
    ((coherentNat.evalAt (F := (GroupExample.ribbon A).G) (G := (GroupExample.ribbon B).G)
      (op (PictureCell.mk K)) β).app (op ⦋0⦌) F :
        (barSet 2 B).obj (op fun i : Fin 2 => ⦋K.len i.castSucc⦌)).1
      (fun i => e.1.2 i.castSucc (P i)) (fun i => e.1.2 i.castSucc (Q i)) := by
  let g : op (PictureCell.mk K) ⟶ op (PictureCell.mk J) := (BoxCell.toPicture.map e).op
  have h0 : ((GroupExample.ribbon A).G.map g).app (op ⦋0⦌) β = α :=
    Subtype.ext (funext fun P => funext fun Q =>
      (GroupExample.sum_flux_tube_smul e β P Q).trans (hα P Q).symm)
  have key := coherentNat.evalAt_map (F := (GroupExample.ribbon A).G)
    (G := (GroupExample.ribbon B).G) g (hasConstantPaths_discrete _) β
  rw [h0] at key
  rw [key]
  exact GroupExample.sum_flux_tube_smul e _ P Q

/-- The element as a labelling of the cell of one point, and the value of a ribbon functor. -/
def valueAt (F : ((GroupExample.ribbon A).functors (GroupExample.ribbon B)) _⦋0⦌) (a : A) : B :=
  (((GroupExample.ribbon A).evalFunctors (GroupExample.ribbon B)
    (rowLabel (fun j => j • a) pointCell rfl)).app (op ⦋0⦌) F :
      (barSet 2 B).obj (op fun i : Fin 2 => ⦋pointCell.len i.castSucc⦌)).1
    (fun _ => 0) (fun _ => Fin.last _)

/-- A labelling of a row with one gap is evaluated as the element of its difference. -/
theorem value_row (F : ((GroupExample.ribbon A).functors (GroupExample.ribbon B)) _⦋0⦌)
    {p u q v p' u' q' v' : ℝ} {hu hv hlt hsep} (hu' : 0 ≤ u') (hv' : 0 ≤ v')
    (hlt' : ∀ j : ℕ, j ≤ 1 → p' + u' * j < q' + v' * j)
    (hsep' : ∀ j : ℕ, j < 1 → q' + v' * j < p' + u' * (j + 1))
    (h0 : p' ≤ -3) (h0' : -1 ≤ q') (h1 : p' + u' ≤ 1) (h1' : 3 ≤ q' + v')
    (g0 : p' ≤ p) (g0' : q ≤ q') (g1 : p' + u' ≤ p + u) (g1' : q + v ≤ q' + v')
    (φ : ℕ → A) :
    ((coherentNat.evalAt (F := (GroupExample.ribbon A).G) (G := (GroupExample.ribbon B).G)
      (op (PictureCell.mk (rowCell 1 p u q v hu hv hlt hsep)))
      (rowLabel φ (rowCell 1 p u q v hu hv hlt hsep) rfl)).app (op ⦋0⦌) F :
        (barSet 2 B).obj (op fun i : Fin 2 =>
          ⦋(rowCell 1 p u q v hu hv hlt hsep).len i.castSucc⦌)).1
      (fun _ => 0) (fun _ => Fin.last _) = valueAt F (φ 1 - φ 0) := by
  let W := rowCell 1 p' u' q' v' hu' hv' hlt' hsep'
  let e : @Quiver.Hom BoxCell _ (rowCell 1 p u q v hu hv hlt hsep) W :=
    rowOperator OrderHom.id fun j => by
      fin_cases j <;> constructor <;> norm_num <;> linarith
  let e' : @Quiver.Hom BoxCell _ pointCell W := pointOperator h0 h0' h1 h1'
  let X : (barSet 2 A).obj (op fun i : Fin 2 => ⦋W.len i.castSucc⦌) := rowLabel φ W rfl
  have h2 := value_operator F e X (rowLabel φ _ rfl) (fun P Q => rfl)
    (fun _ => 0) (fun _ => Fin.last _)
  have h3 := value_operator F e' X (rowLabel (fun j => j • (φ 1 - φ 0)) pointCell rfl)
    (fun P Q => by
      change (if (P 0 : ℕ) < Q 0 ∧ (P 1 : ℕ) < Q 1 then _ else _) =
        if (P 0 : ℕ) < Q 0 ∧ (P 1 : ℕ) < Q 1 then _ else _
      split_ifs with h
      · have hq : (Q 1 : ℕ) < 2 := (Q 1).2
        obtain ⟨hP, hQ⟩ : (P 1 : ℕ) = 0 ∧ (Q 1 : ℕ) = 1 := by omega
        change (Q 1 : ℕ) • (φ 1 - φ 0) - (P 1 : ℕ) • (φ 1 - φ 0) =
          φ (Q 1 : ℕ) - φ (P 1 : ℕ)
        rw [hP, hQ, one_nsmul, zero_nsmul, sub_zero]
      · rfl) (fun _ => 0) (fun _ => Fin.last _)
  refine h2.trans (Eq.trans ?_ h3.symm)
  rfl

/-- Every ribbon functor between ribbon categories of groups is additive on objects: the two
gaps of a row fuse to one. -/
theorem valueAt_add (F : ((GroupExample.ribbon A).functors (GroupExample.ribbon B)) _⦋0⦌)
    (a b : A) : valueAt F (a + b) = valueAt F a + valueAt F b := by
  have hlt : ∀ j : ℕ, j ≤ 2 → (-37 / 4 : ℝ) + 9 * j < -35 / 4 + 9 * j :=
    fun j _ => by linarith
  have hsep : ∀ j : ℕ, j < 2 → (-35 / 4 : ℝ) + 9 * j < -37 / 4 + 9 * (j + 1) :=
    fun j _ => by linarith
  let J := rowCell 2 (-37 / 4) 9 (-35 / 4) 9 (by norm_num) (by norm_num) hlt hsep
  let φ : ℕ → A := fun j => if j = 0 then 0 else if j = 1 then a else a + b
  let γ := ((coherentNat.evalAt (F := (GroupExample.ribbon A).G) (G := (GroupExample.ribbon B).G)
    (op (PictureCell.mk J)) (rowLabel φ J rfl)).app (op ⦋0⦌) F :
      (barSet 2 B).obj (op fun i : Fin 2 => ⦋J.len i.castSucc⦌))
  let L := rowCell 1 (-37 / 4) 9 (-35 / 4) 9 (by norm_num) (by norm_num)
    (fun j _ => by linarith) (fun j _ => by linarith)
  let R := rowCell 1 (-1 / 4) 9 (1 / 4) 9 (by norm_num) (by norm_num)
    (fun j _ => by linarith) (fun j _ => by linarith)
  let T := rowCell 1 (-37 / 4) 18 (-35 / 4) 18 (by norm_num) (by norm_num)
    (fun j _ => by linarith) (fun j _ => by linarith)
  let eL : @Quiver.Hom BoxCell _ L J :=
    rowOperator Fin.castSuccOrderEmb.toOrderHom fun j => by
      fin_cases j <;> constructor <;> norm_num
  let eR : @Quiver.Hom BoxCell _ R J :=
    rowOperator (Fin.succOrderEmb 2).toOrderHom fun j => by
      fin_cases j <;> constructor <;> norm_num
  let eT : @Quiver.Hom BoxCell _ T J :=
    rowOperator ⟨fun j => ⟨2 * (j : ℕ), by have := j.2; omega⟩,
      fun i j h => Nat.mul_le_mul_left 2 h⟩ fun j => by
      change -37 / 4 + 9 * ((2 * (j : ℕ) : ℕ) : ℝ) ≤ -37 / 4 + 18 * ((j : ℕ) : ℝ) ∧
        -35 / 4 + 18 * ((j : ℕ) : ℝ) ≤ -35 / 4 + 9 * ((2 * (j : ℕ) : ℕ) : ℝ)
      push_cast
      constructor <;> linarith
  have hL := value_operator F eL (rowLabel φ J rfl) (rowLabel φ L rfl) (fun _ _ => rfl)
    (fun _ => 0) (fun _ => Fin.last _)
  have vL := value_row F (p := -37 / 4) (u := 9) (q := -35 / 4) (v := 9) (p' := -37 / 4) (u' := 9)
    (q' := -1) (v' := 4) (hu := by norm_num) (hv := by norm_num)
    (hlt := fun j _ => by linarith) (hsep := fun j _ => by linarith) (by norm_num) (by norm_num)
    (fun j hj => by interval_cases j <;> norm_num) (fun j hj => by interval_cases j; norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num) φ
  have hR := value_operator F eR (rowLabel φ J rfl) (rowLabel (fun j => φ (j + 1)) R rfl)
    (fun P Q => by
      change (if _ then _ else _) = if _ then _ else _
      refine if_congr ?_ rfl rfl
      change _ ↔ (P 0 : ℕ) < Q 0 ∧ (P 1 : ℕ) + 1 < (Q 1 : ℕ) + 1
      rw [Nat.add_lt_add_iff_right])
    (fun _ => 0) (fun _ => Fin.last _)
  have vR := value_row F (p := -1 / 4) (u := 9) (q := 1 / 4) (v := 9) (p' := -3) (u' := 4)
    (q' := 1 / 4) (v' := 9) (hu := by norm_num) (hv := by norm_num)
    (hlt := fun j _ => by linarith) (hsep := fun j _ => by linarith) (by norm_num) (by norm_num)
    (fun j hj => by interval_cases j <;> norm_num) (fun j hj => by interval_cases j; norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl
    (fun j => φ (j + 1))
  have hT := value_operator F eT (rowLabel φ J rfl) (rowLabel (fun j => φ (2 * j)) T rfl)
    (fun P Q => by
      change (if _ then _ else _) = if _ then _ else _
      refine if_congr ?_ rfl rfl
      change _ ↔ (P 0 : ℕ) < Q 0 ∧ 2 * (P 1 : ℕ) < 2 * (Q 1 : ℕ)
      omega)
    (fun _ => 0) (fun _ => Fin.last _)
  have vT := value_row F (p := -37 / 4) (u := 18) (q := -35 / 4) (v := 18) (p' := -37 / 4)
    (u' := 41 / 4) (q' := -1) (v' := 41 / 4) (hu := by norm_num) (hv := by norm_num)
    (hlt := fun j _ => by linarith) (hsep := fun j _ => by linarith) (by norm_num) (by norm_num)
    (fun j hj => by interval_cases j <;> norm_num) (fun j hj => by interval_cases j; norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (fun j => φ (2 * j))
  let pt : Fin 2 → Fin 3 → J.GridPoint := fun x j i => match i with
    | 0 => x
    | 1 => j
  have kL : γ.1 (pt 0 0) (pt 1 1) = valueAt F a := by
    refine Eq.trans ?_ (((Eq.symm hL).trans vL).trans (congrArg (valueAt F) (by simp [φ])))
    exact congrArg₂ γ.1 (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
  have kR : γ.1 (pt 0 1) (pt 1 2) = valueAt F b := by
    refine Eq.trans ?_ (((Eq.symm hR).trans vR).trans (congrArg (valueAt F) (by simp [φ])))
    exact congrArg₂ γ.1 (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
  have kT : γ.1 (pt 0 0) (pt 1 2) = valueAt F (a + b) := by
    refine Eq.trans ?_ (((Eq.symm hT).trans vT).trans (congrArg (valueAt F) (by simp [φ])))
    exact congrArg₂ γ.1 (funext fun i => by fin_cases i <;> rfl)
      (funext fun i => by fin_cases i <;> rfl)
  rw [← kL, ← kR, ← kT]
  refine (γ.2.2 1 (pt 0 0) (pt 1 2) (1 : Fin 3) (Fin.zero_le _) (Fin.le_last _)).trans ?_
  exact congrArg₂ (· + ·)
    (congrArg (γ.1 _) (funext fun i => by fin_cases i <;> rfl))
    (congrArg (γ.1 · _) (funext fun i => by fin_cases i <;> rfl))

/-- The ribbon functor of a homomorphism has the homomorphism as its values on objects. -/
theorem valueAt_groupMap (φ : A →+ B) (a : A) :
    valueAt (coherentNat.ofNatTrans (groupMap φ)) a = φ a := by
  refine (evalFunctors_groupMap φ _ _ _).trans (congrArg φ ?_)
  change (if (0 : ℕ) < 1 ∧ (0 : ℕ) < 1 then (1 : ℕ) • a - (0 : ℕ) • a else 0) = a
  rw [if_pos ⟨Nat.one_pos, Nat.one_pos⟩, one_nsmul, zero_nsmul, sub_zero]

/-- Squaring fixes zero and is no ribbon functor on the group of four elements. -/
theorem not_exists_functor_square :
    ¬ ∃ F : ((GroupExample.ribbon (ZMod 4)).functors (GroupExample.ribbon (ZMod 4))) _⦋0⦌,
      ∀ x, valueAt F x = x * x := by
  rintro ⟨F, hF⟩
  have h := valueAt_add F 1 1
  rw [hF, hF] at h
  exact absurd h (by decide)

/-- Objects of a group's ribbon category in one component are equal. -/
theorem eq_of_π₀_mk_eq {x y : (GroupExample.ribbon A).objects _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : x = y :=
  (π₀DiscreteEquiv_mk _).symm.trans
    ((congrArg (π₀DiscreteEquiv _) h).trans (π₀DiscreteEquiv_mk _))

/-! ### Completions -/

/-- A Dwyer–Kan equivalence between 2-monoidal deloopings is a weak equivalence at the levels
`(1, 1, •)`. -/
theorem isWeakEquivalence_app_loopIndex {X Y : NUpleSimplicialSpace.{0} 3}
    (hX : IsKMonoidal 2 0 X) (hY : IsKMonoidal 2 0 Y) {f : X ⟶ Y} (hf : IsDwyerKanEquivalence f)
    (x : X.Obj) (K : Fin 1 → SimplexCategory) :
    IsWeakEquivalence (f.app (op (loopIndex 2 K))) := by
  have hl := IsDwyerKanEquivalence.iteratedLoopingMap (n := 1) 2 hf (x := x) (y := objMap f x) rfl
  have hc : ∀ {Z : NUpleSimplicialSpace.{0} 3}, IsKMonoidal 2 0 Z → ∀ z : Z.Obj,
      IsCompleteNFoldSegal (NUpleSimplicialSpace.iteratedLooping (n := 1) 2 Z z) := fun hZ z => by
    have h := IsHybrid.iteratedLooping (n := 1) 2 hZ.1 z
    exact ⟨h.1, h.2.1, fun i => h.2.2.1 i (by omega)⟩
  have hw := hl.isWeakEquivalence_app_of_isCompleteNFoldSegal (hc hX x) (hc hY _) (op K)
  exact IsWeakEquivalence.of_comp_left (hX.isWeakEquivalence_toCell (n := 1) x K)
    (LoopGammaSanity.iteratedLoopingMap_toCell (n := 1) 2 f rfl K ▸
      hw.comp (hY.isWeakEquivalence_toCell (n := 1) _ K))

/-- A completion agrees with its underlying map on components, at every cell. -/
theorem π₀_mk_component_eq {C : RotatedPictureExtension} {D : RibbonCategory} (η : C.G ⟶ D.G)
    (c : C.Y ⟶ D.Y)
    (h : SSet.π₀.mk ((coherentNat.precomp (Functor.whiskerLeft BoxCell.toPicture.op η)
        (BoxCell.toIndex.op ⋙ D.Y)).app (op ⦋0⦌) D.comparison) =
      SSet.π₀.mk ((coherentNat.postcomp (BoxCell.toPicture.op ⋙ C.G)
        (Functor.whiskerLeft BoxCell.toIndex.op c)).app (op ⦋0⦌) C.comparison))
    (J : BoxCellᵒᵖ) (x : ((BoxCell.toPicture.op ⋙ C.G).obj J) _⦋0⦌) :
    SSet.π₀.mk ((coherentNat.evalAt J
        (((Functor.whiskerLeft BoxCell.toPicture.op η).app J).app _ x)).app
          (op ⦋0⦌) D.comparison) =
      SSet.π₀.mk ((((Functor.whiskerLeft BoxCell.toIndex.op c).app J)).app _
        ((coherentNat.evalAt J x).app (op ⦋0⦌) C.comparison)) := by
  have h' := congrArg (SSet.mapπ₀ (coherentNat.evalAt (F := BoxCell.toPicture.op ⋙ C.G)
    (G := BoxCell.toIndex.op ⋙ D.Y) J x)) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  refine (congrArg SSet.π₀.mk ?_).trans (h'.trans (congrArg SSet.π₀.mk ?_))
  · exact (congrArg (fun f => f.app (op ⦋0⦌) D.comparison)
      (coherentNat.precomp_evalAt (Functor.whiskerLeft BoxCell.toPicture.op η) J x)).symm
  · exact ((congrArg SSet.yonedaEquiv (CoherentFamily.evalAt_postcomp _ J x _)).trans
      (SSet.yonedaEquiv_comp _ _))

/-! ### Freeness on an object -/

/-- A ribbon category free on an object has a functor into each ribbon category with value in
the component of any given object, and functors with values in one component are homotopic. -/
theorem exists_functor_of_isFreeOn {D : RibbonCategory} {E : RotatedPictureExtension}
    {a : D.objects _⦋0⦌} (h : D.IsFreeOn a) (hE : E.IsFixedPoint) (d : E.objects _⦋0⦌) :
    (∃ F : (D.functors E) _⦋0⦌,
      SSet.π₀.mk ((D.evalFunctors E a).app (op ⦋0⦌) F) = SSet.π₀.mk d) ∧
    ∀ F F' : (D.functors E) _⦋0⦌, SSet.π₀.mk ((D.evalFunctors E a).app (op ⦋0⦌) F) =
      SSet.π₀.mk ((D.evalFunctors E a).app (op ⦋0⦌) F') → SSet.π₀.mk F = SSet.π₀.mk F' := by
  obtain ⟨E, rfl⟩ := hE
  obtain ⟨hi, hs⟩ := (h E).bijective_mapπ₀
  refine ⟨?_, fun F F' e => hi e⟩
  obtain ⟨x, hx⟩ := hs (SSet.π₀.mk d)
  obtain ⟨F, rfl⟩ := SSet.π₀.mk_surjective x
  exact ⟨F, hx⟩

/-- A ribbon functor from a free ribbon category to itself that keeps the generator, up to
homotopy, is homotopic to the identity, and any two keeping it are homotopic. -/
theorem π₀_mk_eq_id_of_isFreeOn {D : RibbonCategory} {a : D.objects _⦋0⦌} (h : D.IsFreeOn a)
    (F : (D.functors D.toRotatedPictureExtension) _⦋0⦌)
    (hF : SSet.π₀.mk ((D.evalFunctors D.toRotatedPictureExtension a).app (op ⦋0⦌) F) =
      SSet.π₀.mk a) :
    SSet.π₀.mk F = SSet.π₀.mk (coherentNat.ofNatTrans (𝟙 D.G)) :=
  (exists_functor_of_isFreeOn h D.isFixedPoint a).2 F _
    (hF.trans (congrArg SSet.π₀.mk (evalFunctors_id D.toRotatedPictureExtension a).symm))

/-- Freeness concerns the whole space of functors, not only its components: every map from it to
a Kan complex factors, up to homotopy, through evaluation at the generator. -/
theorem exists_factor_of_isFreeOn {D : RibbonCategory} {a : D.objects _⦋0⦌} (h : D.IsFreeOn a)
    (E : RibbonCategory) {W : SSet.{0}} [SSet.KanComplex W]
    (g : D.functors E.toRotatedPictureExtension ⟶ W) :
    ∃ k : E.objects ⟶ W,
      HomotopyClass.mk (D.evalFunctors E.toRotatedPictureExtension a ≫ k) = HomotopyClass.mk g := by
  obtain ⟨x, hx⟩ := (h E W).2 (HomotopyClass.mk g)
  obtain ⟨k, rfl⟩ := Quot.exists_rep x
  exact ⟨k, hx⟩

/-- The integers are not free on zero: the identity and the zero map both fix it. -/
theorem not_isFreeOn_zero : ¬ (groupRibbon ℤ).IsFreeOn (barSet.zero ℤ _) := by
  intro h
  obtain ⟨-, hu⟩ := exists_functor_of_isFreeOn h GroupExample.isFixedPoint_ribbon (barSet.zero ℤ _)
  let F := coherentNat.ofNatTrans (groupMap (AddMonoidHom.id ℤ))
  let F' := coherentNat.ofNatTrans (groupMap (0 : ℤ →+ ℤ))
  have e := hu F F' (congrArg SSet.π₀.mk
    ((evalFunctors_zero ℤ ℤ F).trans (evalFunctors_zero ℤ ℤ F').symm))
  have e' := congrArg (SSet.mapπ₀ ((GroupExample.ribbon ℤ).evalFunctors (GroupExample.ribbon ℤ)
    (rowLabel (fun j => j • (1 : ℤ)) pointCell rfl))) e
  have e'' := eq_of_π₀_mk_eq e'
  have h1 : valueAt F (1 : ℤ) = valueAt F' 1 := congrArg (fun
    x : (barSet 2 ℤ).obj (op fun i : Fin 2 => ⦋pointCell.len i.castSucc⦌) =>
      x.1 (fun _ => 0) (fun _ => Fin.last _)) e''
  rw [valueAt_groupMap, valueAt_groupMap] at h1
  exact one_ne_zero h1

/-- Two elements are not free on one: no functor sends it to one of the integers, though each
functor is fixed by its value there. -/
theorem not_isFreeOn_one : ¬ (groupRibbon (ZMod 2)).IsFreeOn
    (rowLabel (fun j => j • (1 : ZMod 2)) pointCell rfl) := by
  intro h
  obtain ⟨⟨F, hF⟩, -⟩ := exists_functor_of_isFreeOn h GroupExample.isFixedPoint_ribbon
    (rowLabel (fun j => j • (1 : ℤ)) pointCell rfl)
  have h1 : valueAt F (1 : ZMod 2) = (1 : ℤ) :=
    (congrArg (fun x : (barSet 2 ℤ).obj (op fun i : Fin 2 => ⦋pointCell.len i.castSucc⦌) =>
      x.1 (fun _ => 0) (fun _ => Fin.last _)) (eq_of_π₀_mk_eq hF)).trans
        (by
          change (if (0 : ℕ) < 1 ∧ (0 : ℕ) < 1 then (1 : ℕ) • (1 : ℤ) - (0 : ℕ) • 1 else 0) = 1
          rw [if_pos ⟨Nat.one_pos, Nat.one_pos⟩, one_nsmul, zero_nsmul, sub_zero])
  have h2 := valueAt_add F (1 : ZMod 2) 1
  have h0 := valueAt_add F (0 : ZMod 2) 0
  rw [show (1 : ZMod 2) + 1 = 0 from rfl, h1] at h2
  rw [add_zero] at h0
  omega

/-! ### Presentations of free categories -/

/-- A presentation of a free category has ribbon functors into every ribbon category with any
value at the generator: those of its completion, composed with the completion. -/
theorem exists_functor_of_presentsFree {C : RotatedPictureExtension} {a : C.objects _⦋0⦌}
    (h : C.IsFreeOn a) (E : RibbonCategory) (d : E.objects _⦋0⦌) :
    ∃ F : (C.functors E.toRotatedPictureExtension) _⦋0⦌,
      SSet.π₀.mk ((C.evalFunctors E.toRotatedPictureExtension a).app (op ⦋0⦌) F) =
        SSet.π₀.mk d := by
  obtain ⟨D, η, -, hD⟩ := h
  obtain ⟨⟨F, hF⟩, -⟩ := exists_functor_of_isFreeOn hD E.isFixedPoint d
  exact ⟨(coherentNat.precomp η E.G).app (op ⦋0⦌) F, (congrArg (fun f => SSet.π₀.mk (f.app _ F))
    (coherentNat.precomp_evalAt (G := E.G) η _ a)).trans hF⟩

/-- No group's ribbon category presents the free one on zero, which every functor fixes. -/
theorem not_presentsFree_zero (A : Type) [AddCommGroup A] :
    ¬ (GroupExample.ribbon A).IsFreeOn (barSet.zero A _) := by
  intro h
  obtain ⟨F, hF⟩ := exists_functor_of_presentsFree h (groupRibbon ℤ)
    (rowLabel (fun j => j • (1 : ℤ)) pointCell rfl)
  have h1 := (evalFunctors_zero A ℤ F).symm.trans (eq_of_π₀_mk_eq hF)
  have h2 := congrArg (fun x : (barSet 2 ℤ).obj (op fun i : Fin 2 => ⦋pointCell.len i.castSucc⦌) =>
    x.1 (fun _ => 0) (fun _ => Fin.last _)) h1
  refine zero_ne_one (α := ℤ) (h2.trans ?_)
  change (if (0 : ℕ) < 1 ∧ (0 : ℕ) < 1 then (1 : ℕ) • (1 : ℤ) - (0 : ℕ) • 1 else 0) = 1
  rw [if_pos ⟨Nat.one_pos, Nat.one_pos⟩, one_nsmul, zero_nsmul, sub_zero]

/-! ### Examples of completions -/

/-- A ribbon category is its own completion. -/
theorem isRibbonCompletion_id (D : RibbonCategory) :
    RotatedPictureExtension.IsRibbonCompletion (C := D.toRotatedPictureExtension) (D := D)
      (𝟙 D.G) := by
  refine ⟨𝟙 D.Y, isDwyerKanEquivalence_id_hom _, ?_⟩
  rw [Functor.whiskerLeft_id', Functor.whiskerLeft_id', coherentNat.precomp_id,
    coherentNat.postcomp_id]

/-- A completion of a category that is already complete changes nothing: at the cells of morphisms
`(1, 1, •)` objects with equal images lie in one component. -/
theorem π₀_mk_evalAt_eq_of_isRibbonCompletion {C : RotatedPictureExtension} {D : RibbonCategory}
    {η : C.G ⟶ D.G} (h : RotatedPictureExtension.IsRibbonCompletion η) (hC : IsKMonoidal 2 0 C.Y)
    (x : C.Y.Obj) {J : BoxCellᵒᵖ} {K : Fin 1 → SimplexCategory}
    (hJ : loopIndex 2 K = BoxCell.toIndex.obj J.unop)
    {y y' : ((BoxCell.toPicture.op ⋙ C.G).obj J) _⦋0⦌}
    (e : ((Functor.whiskerLeft BoxCell.toPicture.op η).app J).app (op ⦋0⦌) y =
      ((Functor.whiskerLeft BoxCell.toPicture.op η).app J).app (op ⦋0⦌) y') :
    SSet.π₀.mk ((coherentNat.evalAt J y).app (op ⦋0⦌) C.comparison) =
      SSet.π₀.mk ((coherentNat.evalAt J y').app (op ⦋0⦌) C.comparison) := by
  obtain ⟨c, hc, he⟩ := h
  have hb := (isWeakEquivalence_app_loopIndex hC D.isKMonoidal hc x K).bijective_mapπ₀.1
  rw [hJ] at hb
  refine hb ((SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm))
  exact (π₀_mk_component_eq η c he J y).symm.trans
    ((congrArg (fun z => SSet.π₀.mk ((coherentNat.evalAt J z).app (op ⦋0⦌) D.comparison)) e).trans
      (π₀_mk_component_eq η c he J y'))

/-- A free ribbon category is a presentation of itself. -/
theorem presentsFree_of_isFreeOn {D : RibbonCategory} {a : D.objects _⦋0⦌} (h : D.IsFreeOn a) :
    D.toRotatedPictureExtension.IsFreeOn a :=
  ⟨D, 𝟙 D.G, isRibbonCompletion_id D, h⟩

/-- No group's ribbon category is free on zero. The trivial one is not either, although its functors
to itself are determined by their value there: none to the integers sends zero to one. -/
theorem not_isFreeOn_zero_group (A : Type) [AddCommGroup A] :
    ¬ (groupRibbon A).IsFreeOn (barSet.zero A _) := fun h =>
  not_presentsFree_zero A (presentsFree_of_isFreeOn h)

/-- A retract of a weakly contractible space is weakly contractible. -/
theorem isWeakEquivalence_toUnit_of_retract {A B : SSet.{0}} (s : A ⟶ B) (r : B ⟶ A)
    (h : s ≫ r = 𝟙 A) (hB : IsWeakEquivalence (CartesianMonoidalCategory.toUnit B)) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit A) := by
  intro W _
  have hs : ∀ x, HomotopyClass.precomp s W (HomotopyClass.precomp r W x) = x := fun x => by
    rw [← Function.comp_apply (f := HomotopyClass.precomp s W), ← HomotopyClass.precomp_comp, h,
      HomotopyClass.precomp_id]
    rfl
  have ht : ∀ z, HomotopyClass.precomp r W
      (HomotopyClass.precomp (CartesianMonoidalCategory.toUnit A) W z) =
        HomotopyClass.precomp (CartesianMonoidalCategory.toUnit B) W z := fun z => by
    rw [← Function.comp_apply (f := HomotopyClass.precomp r W), ← HomotopyClass.precomp_comp,
      CartesianMonoidalCategory.comp_toUnit]
  refine ⟨fun z z' e => (hB W).1 ?_, fun x => ?_⟩
  · rw [← ht, ← ht, e]
  · obtain ⟨z, hz⟩ := (hB W).2 (HomotopyClass.precomp r W x)
    exact ⟨z, (hs _).symm.trans ((congrArg _ ((ht z).trans hz)).trans (hs x))⟩

/-- A map of weakly contractible spaces is a weak equivalence. -/
theorem isWeakEquivalence_of_toUnit {A B : SSet.{0}} (f : A ⟶ B)
    (hA : IsWeakEquivalence (CartesianMonoidalCategory.toUnit A))
    (hB : IsWeakEquivalence (CartesianMonoidalCategory.toUnit B)) : IsWeakEquivalence f :=
  IsWeakEquivalence.of_comp_right hB (by rwa [CartesianMonoidalCategory.comp_toUnit])

/-- The levels `(1, 0, •)` of a 2-monoidal delooping are weakly contractible. -/
theorem isWeakEquivalence_toUnit_one_zero {X : NUpleSimplicialSpace.{0} 3} (hX : IsKMonoidal 2 0 X)
    (k : SimplexCategory) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit (X.obj (op ![⦋1⦌, ⦋0⦌, k]))) := by
  have h := hX.2 1 rfl 1 rfl fun _ => k
  convert h using 4
  funext a; fin_cases a <;> rfl

/-- A Dwyer–Kan equivalence between 2-monoidal deloopings is a weak equivalence at every level. -/
theorem isWeakEquivalence_app_of_isKMonoidal {X Y : NUpleSimplicialSpace.{0} 3}
    (hX : IsKMonoidal 2 0 X) (hY : IsKMonoidal 2 0 Y) {f : X ⟶ Y} (hf : IsDwyerKanEquivalence f)
    (x : X.Obj) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (f.app K) := by
  let P : (Fin 3 → SimplexCategory) → Prop := fun K => IsWeakEquivalence (f.app (op K))
  have seg : ∀ (i : Fin 3) (k : Fin 3 → SimplexCategory), P (Function.update k i ⦋0⦌) →
      P (Function.update k i ⦋1⦌) → P k := by
    intro i k h0 h1
    have e : ∀ a : SimplexCategory, (sliceFunctor i k).obj a = Function.update k i a := fun a =>
      funext fun j => by
        by_cases hj : j = i
        · subst hj; simp [sliceFunctor]
        · simp [sliceFunctor, hj]
    have h := isWeakEquivalence_app_of_isSegalSpace (hX.1.1.1 i k) (hY.1.1.1 i k)
      (Functor.whiskerLeft (sliceFunctor i k).op f)
      (show P ((sliceFunctor i k).obj ⦋0⦌) by rw [e]; exact h0)
      (show P ((sliceFunctor i k).obj ⦋1⦌) by rw [e]; exact h1) (k i).len
    have hk : (sliceFunctor i k).obj ⦋(k i).len⦌ = k := by
      rw [e, SimplexCategory.mk_len, Function.update_eq_self]
    exact hk ▸ (h : P ((sliceFunctor i k).obj ⦋(k i).len⦌))
  have zero : ∀ a b : SimplexCategory, P ![⦋0⦌, a, b] := by
    intro a b
    have c : ∀ {Z : NUpleSimplicialSpace.{0} 3}, IsKMonoidal 2 0 Z →
        IsWeakEquivalence (CartesianMonoidalCategory.toUnit
          (Z.obj (op ![⦋0⦌, ⦋0⦌, ⦋0⦌]))) := fun {Z} hZ => by
      let u : (![⦋1⦌, ⦋0⦌, ⦋0⦌] : Fin 3 → SimplexCategory) ⟶ ![⦋0⦌, ⦋0⦌, ⦋0⦌] := fun j =>
        SimplexCategory.const _ _ 0
      let v : (![⦋0⦌, ⦋0⦌, ⦋0⦌] : Fin 3 → SimplexCategory) ⟶ ![⦋1⦌, ⦋0⦌, ⦋0⦌] := fun j =>
        SimplexCategory.const _ _ 0
      refine isWeakEquivalence_toUnit_of_retract (Z.map u.op) (Z.map v.op) ?_
        (isWeakEquivalence_toUnit_one_zero hZ _)
      rw [← Z.map_comp, ← op_comp, ← Z.map_id]
      exact congrArg _ (congrArg Quiver.Hom.op (funext fun j => by
        fin_cases j <;> exact SimplexCategory.isTerminalZero.hom_ext _ _))
    let k : Fin 3 → SimplexCategory := ![⦋0⦌, a, b]
    have e : (freezeFunctor 0 fun _ => (⦋0⦌ : SimplexCategory)).obj k = k := funext fun j => by
      fin_cases j <;> rfl
    have hx := hX.1.1.2 0 (fun _ => ⦋0⦌) k
    have hy := hY.1.1.2 0 (fun _ => ⦋0⦌) k
    suffices h : P ((freezeFunctor 0 fun _ => (⦋0⦌ : SimplexCategory)).obj k) by
      rw [e] at h; exact h
    refine IsWeakEquivalence.of_comp_left hx ?_
    erw [f.naturality]
    refine IsWeakEquivalence.comp ?_ hy
    have ez : (freezeFunctor 0 fun _ => (⦋0⦌ : SimplexCategory)).obj (zeroIndex 3) =
        ![⦋0⦌, ⦋0⦌, ⦋0⦌] := funext fun j => by fin_cases j <;> rfl
    refine isWeakEquivalence_of_toUnit _ ?_ ?_
    · change IsWeakEquivalence (CartesianMonoidalCategory.toUnit
        (X.obj (op ((freezeFunctor 0 fun _ => (⦋0⦌ : SimplexCategory)).obj (zeroIndex 3)))))
      rw [ez]
      exact c hX
    · change IsWeakEquivalence (CartesianMonoidalCategory.toUnit
        (Y.obj (op ((freezeFunctor 0 fun _ => (⦋0⦌ : SimplexCategory)).obj (zeroIndex 3)))))
      rw [ez]
      exact c hY
  have one : ∀ a b : SimplexCategory, P ![⦋1⦌, a, b] := by
    intro a b
    refine seg 1 _ ?_ ?_
    · rw [show Function.update ![⦋1⦌, a, b] 1 ⦋0⦌ = ![⦋1⦌, ⦋0⦌, b] from funext fun j => by
        fin_cases j <;> rfl]
      exact isWeakEquivalence_of_toUnit _ (isWeakEquivalence_toUnit_one_zero hX b)
        (isWeakEquivalence_toUnit_one_zero hY b)
    · rw [show Function.update ![⦋1⦌, a, b] 1 ⦋1⦌ = loopIndex (n := 1) 2 (fun _ => b) from
        funext fun j => by fin_cases j <;> rfl]
      exact isWeakEquivalence_app_loopIndex hX hY hf x _
  obtain ⟨k, rfl⟩ : ∃ k, K = op k := ⟨K.unop, rfl⟩
  refine seg 0 k ?_ ?_
  · rw [show Function.update k 0 ⦋0⦌ = ![⦋0⦌, k 1, k 2] from funext fun j => by
      fin_cases j <;> rfl]
    exact zero _ _
  · rw [show Function.update k 0 ⦋1⦌ = ![⦋1⦌, k 1, k 2] from funext fun j => by
      fin_cases j <;> rfl]
    exact one _ _

/-- A completion of a ribbon category is an equivalence at every picture cell. -/
theorem isWeakEquivalence_app_of_isRibbonCompletion {C : RotatedPictureExtension}
    {D : RibbonCategory} {η : C.G ⟶ D.G} (h : RotatedPictureExtension.IsRibbonCompletion η)
    (hC : IsKMonoidal 2 0 C.Y) (x : C.Y.Obj) (J : PictureCellᵒᵖ) :
    IsWeakEquivalence (η.app J) := by
  obtain ⟨c, hc, he⟩ := h
  let J' : BoxCellᵒᵖ := op J.unop.cell
  have h' := coherentNat.homotopyClass_component_eq he J'
  rw [FusionFieldTheory.component_precomp, FusionFieldTheory.component_postcomp] at h'
  exact IsWeakEquivalence.of_comp_right (D.isWeakEquivalence_comparison J')
    (((C.isWeakEquivalence_comparison J').comp
      (isWeakEquivalence_app_of_isKMonoidal hC D.isKMonoidal hc x _)).of_homotopyClass_eq h'.symm)

/-- A ribbon category has an object of its delooping. -/
theorem nonempty_obj (D : RibbonCategory) : Nonempty D.Y.Obj := by
  let v : zeroIndex 3 ⟶ (![⦋1⦌, ⦋0⦌, ⦋0⦌] : Fin 3 → SimplexCategory) := fun j =>
    SimplexCategory.const _ _ 0
  obtain ⟨q, -⟩ := (isWeakEquivalence_toUnit_one_zero D.isKMonoidal ⦋0⦌).bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (CartesianMonoidalCategory.toUnit Δ[0])))
  obtain ⟨y, -⟩ := SSet.π₀.mk_surjective q
  exact ⟨(D.Y.map v.op).app _ y⟩

/-- For a ribbon category being a presentation of a free one is being free. -/
theorem presentsFree_iff (D : RibbonCategory) (a : D.objects _⦋0⦌) :
    D.toRotatedPictureExtension.IsFreeOn a ↔ D.IsFreeOn a := by
  refine ⟨fun ⟨D', η, hη, hD'⟩ E => ?_, presentsFree_of_isFreeOn⟩
  obtain ⟨x⟩ := nonempty_obj D
  have hw := HigherFusion.coherentNat.isWeakEquivalence_precomp η
    (isWeakEquivalence_app_of_isRibbonCompletion hη D.isKMonoidal x) E.kanComplex
  have key : coherentNat.precomp η E.G ≫
      D.evalFunctors E.toRotatedPictureExtension a =
      D'.evalFunctors E.toRotatedPictureExtension
        ((η.app (op (PictureCell.mk pointCell))).app (op ⦋0⦌) a) :=
    coherentNat.precomp_evalAt η _ a
  exact IsWeakEquivalence.of_comp_left hw (key ▸ hD' E)

/-- Every value of the trivial ribbon category is a point. -/
theorem subsingleton_groupRibbon_punit (K : (Fin 3 → SimplexCategory)ᵒᵖ) (q : SimplexCategoryᵒᵖ) :
    Subsingleton (((groupRibbon PUnit.{1}).Y.obj K).obj q) :=
  ⟨fun _ _ => Subtype.ext (funext fun _ => funext fun _ => Subsingleton.elim _ _)⟩

/-- The chaotic flagged category of two labels has the trivial ribbon category as its completion,
by a ribbon functor that is no equivalence on objects: completing identifies isomorphic objects. -/
theorem exists_isRibbonCompletion_flagged :
    ∃ η : (FlaggedExample.ribbon (ZMod 2)).G ⟶ (groupRibbon PUnit.{1}).G,
      RotatedPictureExtension.IsRibbonCompletion η ∧
        ¬ IsWeakEquivalence (η.app (op (PictureCell.mk pointCell))) := by
  let η : (FlaggedExample.ribbon (ZMod 2)).G ⟶ (groupRibbon PUnit.{1}).G :=
    { app := fun J => SSet.const (barSet.zero PUnit _)
      naturality := fun _ _ _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
        Subtype.ext (funext fun _ => funext fun _ => Subsingleton.elim _ _) }
  let c : (FlaggedExample.ribbon (ZMod 2)).Y ⟶ (groupRibbon PUnit.{1}).Y :=
    { app := fun K => SSet.const (barSet.zero PUnit _)
      naturality := fun _ _ _ => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
        (subsingleton_groupRibbon_punit _ _).elim _ _ }
  refine ⟨η, ⟨c, FlaggedExample.isDwyerKanEquivalence_to_point _ c fun K => ?_, ?_⟩, fun h => ?_⟩
  · have := subsingleton_groupRibbon_punit K
    exact ⟨Limits.IsTerminal.ofUniqueHom (fun _ => SSet.const (barSet.zero PUnit _))
      fun _ _ => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun _ => (this q).elim _ _⟩
  · refine congrArg SSet.π₀.mk (Subtype.ext (funext fun _ => funext fun _ => SSet.hom_ext fun q =>
      ConcreteCategory.hom_ext _ _ fun _ => ?_))
    exact (subsingleton_groupRibbon_punit _ q).elim _ _
  · have hb := h.bijective_mapπ₀.1
    let label : ZMod 2 → ((FlaggedExample.ribbon (ZMod 2)).G.obj
        (op (PictureCell.mk pointCell))) _⦋0⦌ := fun b =>
      Codiscrete.functor fun _ => rowLabel (fun j => j • b) pointCell rfl
    have he : SSet.π₀.mk (label 0) = SSet.π₀.mk (label 1) := hb (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
      rfl)
    have h01 := congrArg (fun c : ComposableArrows (Codiscrete _) (pointCell.len 2) =>
      (c.obj 0).as.1 (fun _ => 0) (fun _ => Fin.last _))
      (((π₀DiscreteEquiv_mk _).symm.trans
        ((congrArg (π₀DiscreteEquiv _) he).trans (π₀DiscreteEquiv_mk _))))
    change (if (0 : ℕ) < 1 ∧ (0 : ℕ) < 1 then (1 : ℕ) • (0 : ZMod 2) - (0 : ℕ) • 0 else 0) =
      if (0 : ℕ) < 1 ∧ (0 : ℕ) < 1 then (1 : ℕ) • (1 : ZMod 2) - (0 : ℕ) • 1 else 0 at h01
    simp at h01

/-- The comparison of the ribbon category of a group reads a labelling of the point as itself. -/
theorem comparison_rowLabel {A : Type} [AddCommGroup A] (b : A) :
    (coherentNat.evalAt (F := BoxCell.toPicture.op ⋙ (GroupExample.ribbon A).G)
      (G := BoxCell.toIndex.op ⋙ (GroupExample.ribbon A).Y) (op pointCell)
      (rowLabel (fun j => j • b) pointCell rfl)).app (op ⦋0⦌)
      (GroupExample.ribbon A).comparison = rowLabel (fun j => j • b) pointCell rfl := by
  refine (coherentNat.evalAt_ofNatTrans (F := BoxCell.toPicture.op ⋙ (GroupExample.ribbon A).G)
    (G := BoxCell.toIndex.op ⋙ GroupExample.category A)
    (Functor.whiskerRight (GroupExample.boxesIso A).hom discrete) (op pointCell) _).trans ?_
  rfl

/-- The zero ribbon functor of the group of two elements is no completion, whatever map of
deloopings is chosen under it: a completion of a complete category is bijective on objects. -/
theorem not_isRibbonCompletion_zero :
    ¬ RotatedPictureExtension.IsRibbonCompletion (C := GroupExample.ribbon (ZMod 2))
      (D := groupRibbon (ZMod 2)) (FurtherTheory.zeroFunctor (ZMod 2)) := by
  intro h
  have hK : loopIndex (n := 1) 2 (fun _ => ⦋0⦌) = BoxCell.toIndex.obj pointCell :=
    funext fun i => by fin_cases i <;> rfl
  have hzero : ∀ b : ZMod 2,
      ((Functor.whiskerLeft BoxCell.toPicture.op (FurtherTheory.zeroFunctor (ZMod 2))).app
          (op pointCell)).app (op ⦋0⦌) (rowLabel (fun j => j • b) pointCell rfl) =
        barSet.zero (ZMod 2) _ :=
    fun _ => Subtype.ext (funext fun _ => funext fun _ => rfl)
  have key := π₀_mk_evalAt_eq_of_isRibbonCompletion h (GroupExample.isKMonoidal_category _)
    (barSet.zero _ _) (J := op pointCell) hK ((hzero 0).trans (hzero 1).symm)
  rw [comparison_rowLabel, comparison_rowLabel] at key
  replace key := eq_of_π₀_mk_eq key
  have := congrArg (fun z : (barSet 2 (ZMod 2)).obj
    (op fun i : Fin 2 => ⦋pointCell.len i.castSucc⦌) => z.1 (fun _ => 0) (fun _ => Fin.last _)) key
  change (if (0 : ℕ) < 1 ∧ (0 : ℕ) < 1 then (1 : ℕ) • (0 : ZMod 2) - (0 : ℕ) • 0 else 0) =
    if (0 : ℕ) < 1 ∧ (0 : ℕ) < 1 then (1 : ℕ) • (1 : ZMod 2) - (0 : ℕ) • 1 else 0 at this
  simp at this

end Groups

end

end HigherFusion.Functors.Sanity

import Canon.HigherCat.KMonoidal.Sanity
import Canon.HigherFusion.Ribbon.FixedPoint.RigidBraided
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Kan
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Vertices
import Canon.Lemmas.FurtherTheory.RibbonTurns.HalfTurn
import Canon.Lemmas.Supplements.HigherCat.DiscreteFibrant
import Canon.Lemmas.Supplements.HigherFusion.GroupCalculus
import Canon.Lemmas.Supplements.HigherFusion.RestrictionOperators
import Canon.Published3.SimplicialSet.InjectivelyFibrant.Sanity

/-!
# Tests of the rotations of rigid braided categories

`Brd` is a Kan complex.  Every rigid braided category with a graphical calculus is a vertex of it,
and two of them lie in one component exactly when their values are equivalent.  The twice delooped
groups are vertices.  Every vertex has the values of a rigid braided category, so neither the empty
diagram nor two points are one, and the trivial group and the integers lie in different components.
A rotation turns the framings: this is the action by automorphisms of the framed pictures, the half
turn about the axis of composition reverses the delooping directions, and the action is not trivial.
A diagram on all pictures presents its own fixed point and none with other values.
-/

namespace Supplements.RigidBraided.Sanity

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat HigherFusion
open FurtherTheory.RibbonTurns

noncomputable section

variable {p : SimplexCategory}

/-! ### Examples -/

/-- The labellings by the elements of a group are a constant family of calculi: the twice delooped
group is a rigid braided category. -/
theorem isCalculusFamily_group (A : Type) [AddCommGroup A] :
    IsCalculusFamily (CategoryOfElements.π (solidFramings p) ⋙ (GroupExample.ribbon A).G) := by
  refine ⟨isInjectivelyFibrant_discrete (CategoryOfElements.π _ ⋙ Picture.forget.op ⋙
    GroupExample.boxes A), fun {J K} e he x y f hf => ?_, fun i g =>
    ⟨GroupExample.category A, groupCalculus A, GroupExample.isKMonoidal_category A,
      GroupExample.hasAdjoints_category A, ⟨Iso.refl _⟩⟩⟩
  have h' : IsWeakEquivalence ((BoxCell.toIndex.op ⋙ GroupExample.category A).map e.op) :=
    isWeakEquivalence_of_isIso ((GroupExample.category A).map (BoxCell.toIndex.map e).op)
  have := isWeakEquivalence_map_of_component
    (GroupExample.ribbon A).isWeakEquivalence_comparison h'
  change IsWeakEquivalence ((GroupExample.ribbon A).G.map f.1)
  rw [hf]
  exact this

/-! ### Values -/

/-- A calculus has the values of a rigid braided category on the boxes over a vertex, whatever the
constant framing. -/
theorem exists_values {F : (solidFramings p).Elements ⥤ SSet.{0}} (hF : IsCalculusFamily F)
    (i : Fin (p.len + 1)) (g : Matrix.rotationGroup 3) :
    ∃ Y : NUpleSimplicialSpace.{0} 3, IsKMonoidal 2 0 Y ∧ HasAdjoints Y ∧
      ∀ k : Fin 3 → SimplexCategory, ∃ f : F.obj ((solidFramings.atVertex i g).obj
        (op (FramedPictureCell.mk (Cell.standard fun i => (k i).len)))) ⟶ Y.obj (op k),
          IsWeakEquivalence f := by
  obtain ⟨Y, Γ, hY, ha, ⟨e⟩⟩ := hF.2.2 i g
  exact ⟨Y, hY, ha, fun k => ⟨e.inv.app _ ≫ coherentNat.component Γ.comparison
      (op (Cell.standard fun i => (k i).len)),
    (isWeakEquivalence_of_isIso _).comp (Γ.isWeakEquivalence_comparison _)⟩⟩

/-- The values are those of a double delooping: contractible on a box without gaps in the second
direction. -/
theorem isWeakEquivalence_toUnit_values {F : (solidFramings p).Elements ⥤ SSet.{0}}
    (hF : IsCalculusFamily F) (i : Fin (p.len + 1)) (g : Matrix.rotationGroup 3) :
    IsWeakEquivalence (CartesianMonoidalCategory.toUnit (F.obj ((solidFramings.atVertex i g).obj
      (op (FramedPictureCell.mk (Cell.standard fun i =>
        ((fun a : Fin 3 => if a = 0 then ⦋1⦌ else ⦋0⦌) i).len)))))) := by
  obtain ⟨Y, hY, -, h⟩ := exists_values hF i g
  obtain ⟨f, hf⟩ := h fun a : Fin 3 => if a = 0 then ⦋1⦌ else ⦋0⦌
  rw [← CartesianMonoidalCategory.comp_toUnit f]
  exact hf.comp ((isJConnected_iff 1 Y).1 (hY.2 1 rfl) 1 rfl _ rfl fun a ha => by
    rw [if_pos (show a = 0 from Fin.ext (Nat.lt_one_iff.1 ha))])

/-- Neither the empty diagram nor a constant diagram at several points is a calculus. -/
theorem not_isCalculusFamily_constant (S : Type) (h : IsEmpty S ∨ Nontrivial S) :
    ¬ IsCalculusFamily ((Functor.const (solidFramings p).Elements).obj (discrete.obj S)) := by
  intro hF
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff S).1 (isWeakEquivalence_toUnit_values hF 0 1)
  obtain h | ⟨a, b, h⟩ := h
  · exact h.elim u.default
  · exact h ((u.uniq a).trans (u.uniq b).symm)

/-- The values of a family are spaces. -/
theorem kanComplex_values {F : (solidFramings p).Elements ⥤ SSet.{0}} (hF : IsCalculusFamily F)
    (x : (solidFramings p).Elements) : SSet.KanComplex (F.obj x) :=
  Published3.InjectivelyFibrantSanity.kanComplex_obj hF.1 x

/-! ### Edges -/

/-- The values of a family over the two ends of an edge have the same components. -/
theorem nonempty_components_equiv {F : (solidFramings p).Elements ⥤ SSet.{0}}
    (hF : IsCalculusFamily F) (e : ⦋1⦌ ⟶ p) (g : Matrix.rotationGroup 3) (J : Cell) :
    Nonempty (SSet.π₀ (F.obj ((solidFramings.atVertex (e.toOrderHom 0) g).obj
        (op (FramedPictureCell.mk J)))) ≃
      SSet.π₀ (F.obj ((solidFramings.atVertex (e.toOrderHom 1) g).obj
        (op (FramedPictureCell.mk J))))) := by
  let θ : Fin (1 + 1) →o Fin (J.dim + 1) := OrderHom.const _ 0
  have h : ∀ i : Fin 2, Nonempty (SSet.π₀ (F.obj ((solidFramings.atVertex (e.toOrderHom i) g).obj
        (op (FramedPictureCell.mk J)))) ≃
      SSet.π₀ (F.obj ⟨op (PictureCell.mk (J.restrictParam θ)),
        (ContinuousMap.const _ g, e.toOrderHom)⟩)) := fun i => by
    let α : Fin (0 + 1) →o Fin (1 + 1) := OrderHom.const _ i
    have h₁ := hF.2.1 (restrictOperator J (θ.comp α)) (isIso_toIndex_map_restrictOperator J _)
      (⟨_, map_operator _ g _⟩ : (solidFramings.atVertex (e.toOrderHom i) g).obj
          (op (FramedPictureCell.mk J)) ⟶ (solidFramings.atVertex (e.toOrderHom i) g).obj
        (op (FramedPictureCell.mk (J.restrictParam (θ.comp α))))) rfl
    have h₂ := hF.2.1 (restrictOperatorTo J θ α) (isIso_toIndex_map_restrictOperatorTo J θ α)
      (⟨_, map_operator _ g _⟩ : (solidFramings p).elementsMk
          (op (BoxCell.toPicture.obj (J.restrictParam θ))) (ContinuousMap.const _ g, e.toOrderHom) ⟶
        (solidFramings.atVertex (e.toOrderHom i) g).obj
          (op (FramedPictureCell.mk (J.restrictParam (θ.comp α))))) rfl
    exact ⟨(Equiv.ofBijective _ h₁.bijective_mapπ₀).trans
      (Equiv.ofBijective _ h₂.bijective_mapπ₀).symm⟩
  exact ⟨(h 0).some.trans (h 1).some.symm⟩

/-- Edges are equivalences: calculi in one component of `Brd` have values with the same
components. -/
theorem nonempty_components_equiv_of_eq {x y : Brd _⦋0⦌} (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (g : Matrix.rotationGroup 3) (J : FramedPictureCellᵒᵖ) :
    Nonempty (SSet.π₀ (x.1.obj ((solidFramings.atVertex 0 g).obj J)) ≃
      SSet.π₀ (y.1.obj ((solidFramings.atVertex 0 g).obj J))) := by
  let P : SSet.π₀ Brd → Prop := SSet.π₀.lift (fun z : Brd _⦋0⦌ =>
    Nonempty (SSet.π₀ (x.1.obj ((solidFramings.atVertex 0 g).obj J)) ≃
      SSet.π₀ (z.1.obj ((solidFramings.atVertex 0 g).obj J)))) fun z z' e => by
      obtain ⟨F, rfl, rfl⟩ := e
      obtain ⟨c⟩ := nonempty_components_equiv F.2 (𝟙 _) g J.unop.cell
      exact propext ⟨fun ⟨a⟩ => ⟨a.trans c⟩, fun ⟨a⟩ => ⟨a.trans c.symm⟩⟩
  exact (congrArg P h).mp ⟨Equiv.refl _⟩

/-- The twice delooped group. -/
def group (A : Type) [AddCommGroup A] : Brd _⦋0⦌ :=
  ⟨_, isCalculusFamily_group A⟩

/-- The trivial category and the twice delooped integers lie in different components. -/
theorem π₀_mk_group_ne : SSet.π₀.mk (group PUnit) ≠ SSet.π₀.mk (group ℤ) := by
  intro h
  let J : Cell := Cell.standard ![1, 1, 0]
  obtain ⟨e⟩ := nonempty_components_equiv_of_eq h 1 (op (FramedPictureCell.mk J))
  obtain ⟨a, b, hab⟩ := exists_ne_label
  have : Subsingleton (discrete.obj (GroupExample.Labels PUnit J) _⦋0⦌) :=
    inferInstanceAs (Subsingleton (GroupExample.Labels PUnit J))
  have : Subsingleton (SSet.π₀ (discrete.obj (GroupExample.Labels PUnit J))) :=
    SSet.π₀.mk_surjective.subsingleton
  exact hab (congrArg (discreteHomEquiv (𝟙 (discrete.obj (GroupExample.Labels ℤ J))))
    (e.symm.injective (Subsingleton.elim (α := SSet.π₀ (discrete.obj (GroupExample.Labels PUnit J)))
      (e.symm (.mk a)) (e.symm (.mk b)))))

/-! ### The ∞-groupoid -/

/-- Rigid braided categories form an ∞-groupoid: every horn of families of calculi is part of a
family over the simplex. -/
theorem kanComplex_brd : SSet.KanComplex Brd :=
  Supplements.kanComplex_brd

/-! ### Vertices -/

/-- Every rigid braided category with a graphical calculus is a vertex of `Brd`: the values of the
vertex in the constant framing are a calculus of the category. -/
theorem exists_vertex {Y : NUpleSimplicialSpace.{0} 3} (hY : IsKMonoidal 2 0 Y) (ha : HasAdjoints Y)
    (Γ : FramedPictureKanExtension Y) :
    ∃ (x : Brd _⦋0⦌) (Γ' : FramedPictureKanExtension Y),
      Nonempty (Γ'.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) :=
  Supplements.exists_vertex hY ha Γ

/-- The components are the categories up to equivalence: two vertices lie in one component exactly
when levelwise weak equivalences join the values of their categories on cells to a third diagram. -/
theorem mk_eq_mk_iff {Y Y' : NUpleSimplicialSpace.{0} 3} (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (hY' : ∀ k, SSet.KanComplex (Y'.obj k)) {Γ : FramedPictureKanExtension Y}
    {Γ' : FramedPictureKanExtension Y'} {x x' : Brd _⦋0⦌}
    (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) (e' : Γ'.G ≅ solidFramings.atVertex 0 1 ⋙ x'.1) :
    SSet.π₀.mk x = SSet.π₀.mk x' ↔ ∃ (M : BoxCellᵒᵖ ⥤ SSet.{0}) (a : BoxCell.toIndex.op ⋙ Y ⟶ M)
      (a' : BoxCell.toIndex.op ⋙ Y' ⟶ M), (∀ J, SSet.KanComplex (M.obj J)) ∧
        (∀ J, IsWeakEquivalence (a.app J)) ∧ ∀ J, IsWeakEquivalence (a'.app J) :=
  Supplements.mk_eq_mk_iff hY hY' e e'

/-- Equivalent categories lie in one component. -/
theorem mk_eq_mk_of_isWeakEquivalence {Y Y' : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ k, SSet.KanComplex (Y.obj k)) (hY' : ∀ k, SSet.KanComplex (Y'.obj k)) (f : Y ⟶ Y')
    (hf : ∀ k, IsWeakEquivalence (f.app k)) {Γ : FramedPictureKanExtension Y}
    {Γ' : FramedPictureKanExtension Y'} {x x' : Brd _⦋0⦌}
    (e : Γ.G ≅ solidFramings.atVertex 0 1 ⋙ x.1) (e' : Γ'.G ≅ solidFramings.atVertex 0 1 ⋙ x'.1) :
    SSet.π₀.mk x = SSet.π₀.mk x' :=
  (mk_eq_mk_iff hY hY' e e').2 ⟨_, Functor.whiskerLeft BoxCell.toIndex.op f, 𝟙 _, fun _ => hY' _,
    fun _ => hf _, fun _ => isWeakEquivalence_id _⟩

/-! ### The action -/

/-- A rotation as a vertex of the simplicial group. -/
abbrev constantRotation (g : Matrix.rotationGroup 3) : rotations _⦋0⦌ :=
  ULift.up (ContinuousMap.const _ g)

/-- A rotation turns the framings: the calculus of the turned category is that of the category in
the turned framing. -/
theorem atVertex_comp_smul (g h : Matrix.rotationGroup 3) (x : Brd _⦋0⦌) :
    solidFramings.atVertex 0 g ⋙ (smulApp rotations Brd (constantRotation h) x).1 =
      solidFramings.atVertex 0 (g * h) ⋙ x.1 :=
  rfl

/-- The half turn about the axis of composition reverses the two delooping directions: on cells the
turned category has the values of the category on the reversed cells. -/
theorem nonempty_halfTurn (x : Brd _⦋0⦌) :
    Nonempty (BoxCell.toFramed.op ⋙ solidFramings.atVertex 0 1 ⋙
        (smulApp rotations Brd (constantRotation halfTurn) x).1 ≅
      flipDirections.op ⋙ BoxCell.toFramed.op ⋙ solidFramings.atVertex 0 1 ⋙ x.1) := by
  refine ⟨NatIso.ofComponents (fun J => x.1.mapIso (CategoryOfElements.isoMk _ _
    (halfTurnIso.app J.unop).op ?_)) fun {J K} e => ?_⟩
  · refine Prod.ext (ContinuousMap.ext fun s => ?_) rfl
    change halfTurn⁻¹ * (1 * halfTurn) = 1
    rw [one_mul, inv_mul_cancel]
  · refine (x.1.map_comp _ _).symm.trans (Eq.trans (congrArg x.1.map (Subtype.ext ?_))
      (x.1.map_comp _ _))
    exact congrArg Quiver.Hom.op (halfTurnIso.hom.naturality e.unop).symm

/-- The rotation at the end of a path turns a category as the path turns the frames of the pictures:
the action on calculi is the one by automorphisms of the framed pictures. -/
theorem nonempty_turnFramed (x : Brd _⦋0⦌) (q : framePaths) :
    Nonempty (solidFramings.atVertex 0 1 ⋙
        (smulApp rotations Brd (constantRotation (q.1 1)) x).1 ≅
      (turnFramed q⁻¹).op ⋙ solidFramings.atVertex 0 1 ⋙ x.1) := by
  obtain ⟨e⟩ := nonempty_atVertex_iso x.1 0 q
  exact ⟨eqToIso (congrArg (fun g => solidFramings.atVertex 0 g ⋙ x.1) (one_mul (q.1 1))) ≪≫ e⟩

/-- Diagrams isomorphic to families of calculi are families of calculi. -/
theorem isCalculusFamily_of_iso {F F' : (solidFramings p).Elements ⥤ SSet.{0}} (e : F ≅ F')
    (hF : IsCalculusFamily F) : IsCalculusFamily F' := by
  refine ⟨fun A B i _ hi f => ?_, fun o ho x y f hf => ?_, fun i g => ?_⟩
  · obtain ⟨b, hb⟩ := hF.1 i hi (f ≫ e.inv)
    exact ⟨b ≫ e.hom, by rw [← Category.assoc, hb, Category.assoc, e.inv_hom_id, Category.comp_id]⟩
  · have h := hF.2.1 o ho f hf
    have h' : F'.map f = e.inv.app _ ≫ F.map f ≫ e.hom.app _ := by
      rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
    rw [h']
    exact (isWeakEquivalence_of_isIso _).comp (h.comp (isWeakEquivalence_of_isIso _))
  · obtain ⟨Y, Γ, hY, ha, ⟨c⟩⟩ := hF.2.2 i g
    exact ⟨Y, Γ, hY, ha, ⟨c ≪≫ Functor.isoWhiskerLeft _ e⟩⟩

/-- The half turn is not the identity. -/
theorem halfTurn_ne_one : halfTurn ≠ 1 := fun h => by
  have h' : (-1 : ℝ) = 1 := congrFun (congrFun (congrArg rotationMatrix h) 0) 0
  norm_num at h'

open scoped Classical in
/-- A diagram that a functor fixes, relabelled at one object that the functor moves, is not
fixed. -/
theorem map_comp_relabel_eq {C : Type} [SmallCategory C] {F : C ⥤ SSet.{0}} {T : C ⥤ C} {x y : C}
    (f : x ⟶ y) (σ : F.obj y ≅ F.obj y) (hx : x ≠ y) (hTx : T.obj x ≠ y) (hTy : T.obj y ≠ y)
    (hF : T ⋙ F = F)
    (h : T ⋙ F.copyObj F.obj (Function.update (fun z => Iso.refl (F.obj z)) y σ) =
      F.copyObj F.obj (Function.update (fun z => Iso.refl (F.obj z)) y σ)) :
    F.map f ≫ σ.hom = F.map f := by
  have h₁ := Functor.congr_hom h f
  have h₂ := Functor.congr_hom hF f
  simp only [Functor.comp_map, Functor.copyObj, Function.update_of_ne hx, Function.update_of_ne hTx,
    Function.update_of_ne hTy, Function.update_self, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id] at h₁ h₂
  rw [h₂] at h₁
  exact ((cancel_mono (eqToHom (congrArg (fun G => G.obj y) hF.symm))).1
    ((cancel_epi (eqToHom (congrArg (fun G => G.obj x) hF))).1 h₁)).symm

/-- The action is not trivial: the half turn moves a calculus that is relabelled on one box. -/
theorem exists_smul_ne : ∃ (g : rotations _⦋0⦌) (x : Brd _⦋0⦌), smulApp rotations Brd g x ≠ x := by
  obtain ⟨a, b, hab⟩ := exists_ne_label
  let J : Cell := Cell.standard ![1, 1, 0]
  let θ : Fin (1 + 1) →o Fin (J.dim + 1) := OrderHom.const _ 0
  let F : (solidFramings ⦋0⦌).Elements ⥤ SSet.{0} := (group ℤ).1
  let y : (solidFramings ⦋0⦌).Elements :=
    (solidFramings.atVertex 0 1).obj (op (FramedPictureCell.mk (J.restrictParam θ)))
  let f : (solidFramings.atVertex 0 1).obj (op (FramedPictureCell.mk J)) ⟶ y :=
    ⟨_, map_operator (restrictOperator J θ) 1 _⟩
  have hf : IsWeakEquivalence (F.map f) :=
    (group ℤ).2.2.1 _ (isIso_toIndex_map_restrictOperator J θ) f rfl
  let V := (GroupExample.boxes ℤ).obj (op (J.restrictParam θ))
  let a' : V := (F.map f).app (op ⦋0⦌) a
  let b' : V := (F.map f).app (op ⦋0⦌) b
  have hab' : a' ≠ b' := fun h => hab (congrArg (discreteHomEquiv (𝟙 (discrete.obj _)))
    (hf.bijective_mapπ₀.1 (a₁ := .mk a) (a₂ := .mk b) (congrArg SSet.π₀.mk h)))
  classical
  let σ : F.obj y ≅ F.obj y := discrete.mapIso (Equiv.swap a' b').toIso
  refine ⟨constantRotation halfTurn, ⟨_, isCalculusFamily_of_iso (F.isoCopyObj F.obj
    (Function.update (fun z => Iso.refl (F.obj z)) y σ)) (group ℤ).2⟩, fun h => ?_⟩
  have hdim : ∀ r, (⟨op (PictureCell.mk J), r⟩ : (solidFramings ⦋0⦌).Elements) ≠ y := fun r h =>
    Nat.zero_ne_one (congrArg (fun z => z.1.unop.cell.dim) h)
  have e := map_comp_relabel_eq (T := CategoryOfElements.map (solidFramings.turn
      (ContinuousMap.const _ halfTurn))) f σ (hdim _) (hdim _) (fun h => halfTurn_ne_one
    ((one_mul halfTurn).symm.trans (congrArg (fun z : (solidFramings ⦋0⦌).Elements =>
      z.2.1 (ExtSimplex.vertex 0)) h))) rfl (congrArg Subtype.val h)
  have e' : Equiv.swap a' b' a' = a' :=
    congrArg (fun t : F.obj ((solidFramings.atVertex 0 1).obj (op (FramedPictureCell.mk J))) ⟶
      F.obj y => t.app (op ⦋0⦌) a) e
  exact hab' ((Equiv.swap_apply_left a' b').symm.trans e').symm

/-- A diagram on all pictures gives a fixed point whose underlying category is its constant
calculus. -/
theorem forget_fixedPoint (G : PictureCellᵒᵖ ⥤ SSet.{0})
    (h : IsCalculusFamily (CategoryOfElements.π (solidFramings ⦋0⦌) ⋙ G)) :
    (homotopyFixedPoints.forget rotations Brd).app (op ⦋0⦌) (Brd.fixedPoint G h) = ⟨_, h⟩ :=
  rfl

/-! ### Presentations of fixed points -/

/-- The components of the labellings of a box with two intervals are the elements of the group. -/
theorem nonempty_components_labels_equiv (A : Type) [AddCommGroup A] :
    Nonempty (SSet.π₀ (discrete.obj (GroupExample.Labels A (Cell.standard ![1, 1, 0]))) ≃ A) := by
  have h : (fun i : Fin 2 => ⦋(Cell.standard ![1, 1, 0]).len i.castSucc⦌) = fun _ => ⦋1⦌ :=
    funext fun i => by fin_cases i <;> rfl
  exact ⟨(Equiv.ofBijective _ (bijective_discreteHomEquiv (isWeakEquivalence_id _))).trans
    ((Equiv.cast (congrArg (fun k => (barSet 2 A).obj (op k)) h)).trans (barSet.cubeEquiv A))⟩

/-- The labellings by the elements of a group present the fixed point of this group, and that of no
group with another number of elements. -/
theorem presents_group (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    Presents (GroupExample.ribbon A).G (Brd.fixedPoint _ (isCalculusFamily_group A)) ∧
      (Presents (GroupExample.ribbon A).G (Brd.fixedPoint _ (isCalculusFamily_group B)) →
        Nonempty (A ≃ B)) := by
  refine ⟨⟨_, 𝟙 _, isCalculusFamily_group A, fun J => isWeakEquivalence_of_isIso _, rfl⟩, ?_⟩
  rintro ⟨G, w, hG, hw, hx⟩
  have h : SSet.π₀.mk (group B) = SSet.π₀.mk (⟨_, hG⟩ : Brd _⦋0⦌) :=
    congrArg (SSet.mapπ₀ (homotopyFixedPoints.forget rotations Brd)) hx
  obtain ⟨e⟩ := nonempty_components_equiv_of_eq h 1
    (op (FramedPictureCell.mk (Cell.standard ![1, 1, 0])))
  obtain ⟨a⟩ := nonempty_components_labels_equiv A
  obtain ⟨b⟩ := nonempty_components_labels_equiv B
  exact ⟨a.symm.trans ((Equiv.ofBijective _ (hw (op (PictureCell.mk
    (Cell.standard ![1, 1, 0])))).bijective_mapπ₀).trans (e.symm.trans b))⟩

end

end Supplements.RigidBraided.Sanity

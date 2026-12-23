import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.Equivariant
import Canon.HigherFusion.Ribbon.Calculus
import Canon.Lemmas.Bordism.Higher.StripCover
import Canon.Lemmas.HigherFusion.Pants.CobarFibrant
import Canon.Lemmas.Supplements.HigherCat.CoherentEquivalence
import Canon.Lemmas.Supplements.HigherCat.ElementsFibrant
import Canon.Lemmas.Supplements.HigherFusion.CalculusInvariance

/-!
# The rotations of rigid braided monoidal (∞,1)-categories

The group `SO(3)` acts on the ∞-groupoid `Brd` of rigid braided monoidal (∞,1)-categories (Lurie,
Remark 4.4.10 and Example 4.4.14).  Here such a category is given by its graphical calculus, its
values on solidly framed boxes, and a rotation turns the framings.  For a topological group to act,
and not only its points, the simplices of `Brd` are families of calculi, and a family of rotations
over a simplex turns the framings over each point by the rotation at that point.

This is the action that the cobordism hypothesis gives
(`Supplements.exists_areEquivalentOver_components`), and idempotent completion respects it.
The map that takes an object of a symmetric
monoidal (∞,3)-category with duals to the rigid braided category of its 2-endomorphisms over an
identity respects the rotations on all objects
(`Supplements.exists_map_brd_of_isFullyDualizableAction`).
Functors between rigid braided categories are turned in the same way: those from a turned category
to the one of a turned object are those from the category to the one of the object
(`Supplements.Brd.functors.bijOn_smulApp`).  The homotopy fixed points over ordinary categories
are the ordinary ribbon categories (`HigherFusion.RibbonCategory.mk_fixedPoint_eq_iff`,
`Supplements.Brd.exists_fixedPoint_iff_exists_isRibbon`).

## Main definitions

* `Supplements.solidFramings p`: the solid framings of boxes with parameters in a simplex.
* `Supplements.Brd`: the ∞-groupoid of rigid braided monoidal (∞,1)-categories.
* `Supplements.Brd.rotationAction`: the action of the rotations.
* `Supplements.Presents G x`: a diagram on all pictures presents a homotopy fixed point.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion

noncomputable section

namespace Supplements

/-- The solid framings of boxes over the simplex `p`: a continuous family of rotations over the
parameters of the box, its framing, and an operator from these parameters to the simplex.  A picture
pulls framings back along its tube and its rotations, so that the elements are the solidly framed
boxes over the simplex and the arrows between them are the pictures that respect the framings. -/
def solidFramings (p : SimplexCategory) : PictureCellᵒᵖ ⥤ Type where
  obj J := C(ExtSimplex J.unop.cell.dim, Matrix.rotationGroup 3) ×
    (Fin (J.unop.cell.dim + 1) →o Fin (p.len + 1))
  map {K J} f := ↾fun x =>
    ((⟨fun s => (Picture.rot f.unop s)⁻¹ * x.1 (ExtSimplex.map (Picture.tube f.unop).param s),
      (Picture.rot f.unop).continuous.inv.mul
        (x.1.continuous.comp' (ExtSimplex.continuous_map _))⟩ :
        C(ExtSimplex J.unop.cell.dim, Matrix.rotationGroup 3)),
      x.2.comp (Picture.tube f.unop).param)
  map_id J := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext (ContinuousMap.ext fun s => ?_) rfl
    change (1 : Matrix.rotationGroup 3)⁻¹ * x.1 (ExtSimplex.map id s) = x.1 s
    rw [ExtSimplex.map_id, inv_one, one_mul]
  map_comp {L K J} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext (ContinuousMap.ext fun s => ?_) rfl
    change (Picture.rot f.unop (ExtSimplex.map (Picture.tube g.unop).param s) *
        Picture.rot g.unop s)⁻¹ *
          x.1 (ExtSimplex.map ((Picture.tube f.unop).param.comp (Picture.tube g.unop).param) s) =
      (Picture.rot g.unop s)⁻¹ * ((Picture.rot f.unop _)⁻¹ * x.1 _)
    rw [mul_inv_rev, mul_assoc, OrderHom.comp_coe, ExtSimplex.map_comp]

namespace solidFramings

variable {p q : SimplexCategory}

/-- An operator of simplices acts on the parameters. -/
def map (θ : p ⟶ q) : solidFramings p ⟶ solidFramings q where
  app _ := ↾fun x => (x.1, θ.toOrderHom.comp x.2)

/-- A family of rotations over the simplex turns the framings. -/
def turn (h : C(ExtSimplex p.len, Matrix.rotationGroup 3)) :
    solidFramings p ⟶ solidFramings p where
  app _ := ↾fun x => (x.1 * h.comp ⟨ExtSimplex.map x.2, ExtSimplex.continuous_map _⟩, x.2)
  naturality K J f := by
    apply ConcreteCategory.hom_ext
    intro x
    refine Prod.ext (ContinuousMap.ext fun s => ?_) rfl
    change (Picture.rot f.unop s)⁻¹ * x.1 _ * h (ExtSimplex.map (x.2.comp _) s) =
      (Picture.rot f.unop s)⁻¹ * (x.1 _ * h (ExtSimplex.map x.2 _))
    rw [mul_assoc, OrderHom.comp_coe, ExtSimplex.map_comp]

/-- The framed pictures, with the constant framing `g` and over the vertex `i` of the simplex. -/
def atVertex (i : Fin (p.len + 1)) (g : Matrix.rotationGroup 3) :
    FramedPictureCellᵒᵖ ⥤ (solidFramings p).Elements where
  obj J := ⟨op (PictureCell.mk J.unop.cell), (ContinuousMap.const _ g, OrderHom.const _ i)⟩
  map f := ⟨(FramedPictureCell.incl.map f.unop).op, Prod.ext (ContinuousMap.ext fun s => by
    change (f.unop.1.rot s)⁻¹ * g = g
    rw [f.unop.2]
    exact (congrArg (· * g) inv_one).trans (one_mul g)) rfl⟩

/-- The turns are natural in the simplex. -/
theorem turn_map (θ : p ⟶ q) (h : C(ExtSimplex q.len, Matrix.rotationGroup 3)) :
    turn (h.comp (extSimplexMap θ)) ≫ map θ = map θ ≫ turn h :=
  NatTrans.ext <| funext fun _ => by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (ContinuousMap.ext fun s => congrArg (fun t => x.1 s * h t)
      (ExtSimplex.map_comp x.2 θ.toOrderHom s).symm) rfl

/-- The unit turns nothing. -/
theorem turn_one : turn (1 : C(ExtSimplex p.len, Matrix.rotationGroup 3)) = 𝟙 _ :=
  NatTrans.ext <| funext fun _ => by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (ContinuousMap.ext fun s => mul_one (x.1 s)) rfl

/-- A product turns one after the other. -/
theorem turn_mul (h h' : C(ExtSimplex p.len, Matrix.rotationGroup 3)) :
    turn (h * h') = turn h ≫ turn h' :=
  NatTrans.ext <| funext fun _ => by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (ContinuousMap.ext fun s => (mul_assoc (x.1 s) _ _).symm) rfl

end solidFramings

variable {p q : SimplexCategory}

/-- The families of graphical calculi over a simplex: the diagrams of simplicial sets on the solidly
framed boxes over it that are injectively fibrant, locally constant (the operators of cells that
keep the numbers of intervals, and so only change the boxes and the parameters, go to weak
equivalences), and over every vertex, in every constant framing, the graphical calculus of a rigid
braided monoidal (∞,1)-category. -/
def IsCalculusFamily (F : (solidFramings p).Elements ⥤ SSet.{0}) : Prop :=
  Published3.IsInjectivelyFibrant F ∧
  (∀ {J K : BoxCell} (e : J ⟶ K), IsIso (BoxCell.toIndex.map e) →
    ∀ {x y} (f : (solidFramings p).elementsMk (op (BoxCell.toPicture.obj K)) x ⟶
      (solidFramings p).elementsMk (op (BoxCell.toPicture.obj J)) y),
      f.1 = (BoxCell.toPicture.map e).op → IsWeakEquivalence (F.map f)) ∧
  ∀ (i : Fin (p.len + 1)) (g : Matrix.rotationGroup 3),
    ∃ (Y : NUpleSimplicialSpace.{0} 3) (Γ : FramedPictureKanExtension Y),
      IsKMonoidal 2 0 Y ∧ HasAdjoints Y ∧ Nonempty (Γ.G ≅ solidFramings.atVertex i g ⋙ F)

/-- Families of calculi restrict along maps of framings that carry the constant framings over
vertices to such framings. -/
theorem IsCalculusFamily.restrict {F : (solidFramings q).Elements ⥤ SSet.{0}}
    (hF : IsCalculusFamily F) (α : solidFramings p ⟶ solidFramings q)
    (hα : ∀ i g, ∃ i' g', ∀ J, α.app (op J) (ContinuousMap.const _ g, OrderHom.const _ i) =
      (ContinuousMap.const _ g', OrderHom.const _ i')) :
    IsCalculusFamily (CategoryOfElements.map α ⋙ F) := by
  refine ⟨isInjectivelyFibrant_elements hF.1, fun e he _ _ f hf =>
    hF.2.1 e he ((CategoryOfElements.map α).map f) hf, fun i g => ?_⟩
  obtain ⟨i', g', h⟩ := hα i g
  obtain ⟨Y, Γ, hY, ha, ⟨e⟩⟩ := hF.2.2 i' g'
  refine ⟨Y, Γ, hY, ha, ⟨e ≪≫ NatIso.ofComponents (fun J => F.mapIso (CategoryOfElements.isoMk _ _
    (Iso.refl _) (((solidFramings q).map_id_apply _ _).trans (h _).symm))) fun {J K} f => ?_⟩⟩
  refine (F.map_comp _ _).symm.trans (Eq.trans (congrArg F.map (Subtype.ext ?_)) (F.map_comp _ _))
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The ∞-groupoid `Brd` of rigid braided monoidal (∞,1)-categories, as a simplicial set: it is
weakly equivalent to the nerve of the category of these categories and their equivalences, each of
them going to its graphical calculus (`Supplements.exists_isWeakEquivalence_nerve_brd`).  Every
such category is a vertex, since it has a graphical calculus
(`Supplements.exists_vertex_of_isKMonoidal`).  The simplices are the families of graphical calculi
over the standard simplices.  It is a Kan complex.

See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: ayala-francis-cobordism-hypothesis p.16
Convention: a rigid braided category is its double delooping, given by its graphical calculus (each has one, unique up to equivalence, by theorems): its values on solidly 3-framed boxes, right Kan extended from cells; equivalences and higher ones are locally constant families of calculi over simplices; small. -/
def Brd : SSet.{1} where
  obj n := {F : (solidFramings n.unop).Elements ⥤ SSet.{0} // IsCalculusFamily F}
  map θ := ↾fun F => ⟨CategoryOfElements.map (solidFramings.map θ.unop) ⋙ F.1,
    F.2.restrict _ fun i g => ⟨θ.unop.toOrderHom i, g, fun _ => rfl⟩⟩

/-- The simplicial group of rotations of `ℝ³`. -/
abbrev rotations : SSet.{1} :=
  CobordismLurie.liftSSet (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup 3))

/-- The action of `SO(3)` on the ∞-groupoid of rigid braided monoidal (∞,1)-categories.  A rotation
turns the solid framings of the boxes on which a graphical calculus takes its values; a family of
rotations over a simplex turns the framings over each point by the rotation at that point.

Convention: only SO(3) acts, not O(3); it acts on calculi as on the framings of bordisms, by turning them, which the source carries over to categories by the cobordism hypothesis; the group is the simplicial group of its continuous families over simplices.

This is the restriction of the action of `O(3)` that the cobordism hypothesis gives on these
categories, seen as pointed (∞,3)-categories with adjoints
(`Supplements.exists_areEquivalentOver_components`): wherever the categories of a class are
objects of a symmetric monoidal (∞,3)-category with duals, each being that of the 2-endomorphisms of
its object over the identity, weak equivalences that respect `SO(3)` join their part of `Brd` with
these objects.  This is so for the categories with one object
and for the braided ∞-groups; the source asserts it for all idempotent complete
ones.  Idempotent completion respects the action.  Diagonal rotations act by opposites
(`Supplements.eqvGen_diagonalAction_oppositeAction`), over ordinary categories a full turn by the
inverse double braiding (`HigherFusion.exists_turnIso`).

See more: lurie-classification-tft-cobordism-hypothesis p.110
See more: lurie-classification-tft-cobordism-hypothesis p.44 -/
instance Brd.rotationAction : ModObj rotations Brd where
  smul :=
    { app n := ↾fun x => ⟨CategoryOfElements.map (solidFramings.turn (ULift.down x.1)) ⋙ x.2.1,
        x.2.2.restrict _ fun i g => ⟨i, g * (ULift.down x.1 : C(ExtSimplex n.unop.len, _))
          (ExtSimplex.vertex i), fun J => Prod.ext (ContinuousMap.ext fun s =>
            congrArg (fun t => g * (ULift.down x.1 : C(ExtSimplex n.unop.len, _)) t)
              (ExtSimplex.map_fun_const i s)) rfl⟩⟩
      naturality n m θ := by
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext (congrArg (fun α => CategoryOfElements.map α ⋙ x.2.1)
          (solidFramings.turn_map θ.unop (ULift.down x.1))) }
  one_smul := NatTrans.ext <| funext fun _ => by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrArg (fun α => CategoryOfElements.map α ⋙ x.2.1) solidFramings.turn_one)
  mul_smul := NatTrans.ext <| funext fun _ => by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrArg (fun α => CategoryOfElements.map α ⋙ x.2.1)
      (solidFramings.turn_mul (ULift.down x.1.1) (ULift.down x.1.2)))

/-- The homotopy fixed point of a diagram on all pictures whose constant family consists of
calculi. -/
def Brd.fixedPoint (G : PictureCellᵒᵖ ⥤ SSet.{0})
    (hG : IsCalculusFamily (CategoryOfElements.π (solidFramings ⦋0⦌) ⋙ G)) :
    (homotopyFixedPoints rotations Brd) _⦋0⦌ :=
  ⟨Functor.HomObj.ofNatTrans (SSet.const ⟨_, hG⟩), fun _ _ _ _ => rfl⟩

/-- A diagram `G` on all pictures presents a homotopy fixed point when the constant families of a
levelwise weakly equivalent diagram are families of calculi and give a fixed point in the same
component. -/
def Presents (G : PictureCellᵒᵖ ⥤ SSet.{0}) (x : (homotopyFixedPoints rotations Brd) _⦋0⦌) : Prop :=
  ∃ (G' : PictureCellᵒᵖ ⥤ SSet.{0}) (w : G ⟶ G')
    (h : IsCalculusFamily (CategoryOfElements.π (solidFramings ⦋0⦌) ⋙ G')),
    (∀ J, IsWeakEquivalence (w.app J)) ∧ SSet.π₀.mk x = SSet.π₀.mk (Brd.fixedPoint G' h)

/-- A diagram presents the fixed point that its cobar resolution gives. -/
theorem presents_fixedPoint {G : PictureCellᵒᵖ ⥤ SSet.{0}}
    (h : IsCalculusFamily (CategoryOfElements.π (solidFramings ⦋0⦌) ⋙ cobar G)) :
    Presents G (Brd.fixedPoint (cobar G) h) :=
  ⟨cobar G, cobar.unit G, h, cobar.isWeakEquivalence_unit_app G, rfl⟩

/-- The extension of the graphical calculus of a rigid braided category to all pictures gives
constant families of calculi, once it is made fibrant by its cobar resolution. -/
theorem isCalculusFamily_constant (C : RotatedPictureExtension) (hY : IsKMonoidal 2 0 C.Y)
    (ha : HasAdjoints C.Y) (h : IsHomotopyRightKanExtension BoxCell.toFramed
      (𝟙 (BoxCell.toFramed.op ⋙ FramedPictureCell.incl.op ⋙ C.G))) :
    IsCalculusFamily (CategoryOfElements.π (solidFramings p) ⋙ cobar C.G) := by
  obtain ⟨Γ, hΓ⟩ := exists_calculus (fun k => hY.1.2.1 k.unop)
    { G := FramedPictureCell.incl.op ⋙ C.G
      kanComplex := fun _ => C.kanComplex _
      comparison := C.comparison
      isWeakEquivalence_comparison := C.isWeakEquivalence_comparison
      isRightKanExtension := h }
    (fun _ => HigherCat.coherentNat.kanComplex_of_kanComplex C.kanComplex)
    (Functor.whiskerLeft FramedPictureCell.incl.op (cobar.unit C.G))
    fun _ => cobar.isWeakEquivalence_unit_app _ _
  refine ⟨isInjectivelyFibrant_constant (isInjectivelyFibrant_cobar C.kanComplex) _,
    fun {J K} e he x y f hf => ?_, fun i g => ⟨C.Y, Γ, hY, ha, ⟨eqToIso hΓ⟩⟩⟩
  have h' : IsWeakEquivalence ((BoxCell.toIndex.op ⋙ C.Y).map e.op) :=
    isWeakEquivalence_of_isIso (C.Y.map (BoxCell.toIndex.map e).op)
  have := isWeakEquivalence_cobar_map (H := C.G)
    (isWeakEquivalence_map_of_component C.isWeakEquivalence_comparison h')
  change IsWeakEquivalence ((cobar C.G).map f.1)
  rw [hf]
  exact this

end Supplements

end

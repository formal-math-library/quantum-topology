import Canon.Bordism.Higher.FramedPoint
import Canon.CobordismProgram.Noncompact
import Canon.CobordismProgram.HalfDualizable
import Canon.CobordismProgram.UnitSourceArrows
import Canon.HigherCat.DualizableObject
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.Truncation
import Canon.Lemmas.CobordismProgram.TruncationMonoidal
import Canon.Lemmas.CobordismProgram.TwoObjectsLevels
import Canon.Lemmas.HigherCat.ClosedCellsUnit
import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.PathArrow
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# Calabi–Yau objects of a symmetric monoidal (∞,2)-category

A dualizable object `X` of a symmetric monoidal (∞,2)-category determines an oriented
one-dimensional theory, and the values of the theory on the circles of the oriented planes of
`ℝ^∞`, a family over `BSO(2)`, are the 1-morphism `dim X` with its action of the rotations.  A
homotopy fixed point in the 2-morphisms from `dim X` to the identity of the unit is then a family
over the same space of 2-morphisms with these boundaries.  In the bordisms this family is that
of the discs bounding the circles.

A 2-morphism between endomorphisms of the unit has fixed ends.  Boundary data are therefore
coherent families on a small category of faces: a square, its two horizontal edges and their
ends, the sides and ends identified with the unit through `⟨0⟩`.  Restriction of families on the
square to families on the two edges is the boundary map.

## Main definitions

* `CobordismProgram.oneDimensional E`: the oriented one-dimensional bordisms.
* `CobordismProgram.oneDimensional.evalPoint E C x b`: the value of a one-dimensional theory at
  a point, the dualizable object it comes from.
* `CobordismProgram.roundDiscs E`: the space of round discs with their boundary circles.
* `CobordismProgram.circleLifts E C hC`: the pairs of an oriented one-dimensional theory and a
  fixed point, a lift over the round discs of its values on their boundaries.
* `CobordismProgram.IsCircleCut E k T`: a cut of the circle of a disc into its two hemispheres.
* `CobordismProgram.IsCounitLift E C hC x`: the lift is nondegenerate, that is the counit of an
  adjunction between the two halves of the circle.
* `CobordismProgram.calabiYauSpace E C hC`: the space of Calabi–Yau objects.
* `CobordismProgram.evalDiscs E C hC`: the restriction of a theory on the noncompact part and its
  values on the discs.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HigherCat HigherBord Bundle
open HigherCat.NUpleSimplicialSpace (truncation)

namespace CobordismProgram

noncomputable section

section Shape

/-- A span with two legs: an interval and its two end points. -/
abbrev Ends : Type := WidePushoutShape (Fin 2)

/-- The map from the interval to an end, or to itself. -/
def fromCenter (a : Ends) : @Quiver.Hom Ends _ none a :=
  Option.rec (motive := fun a => @Quiver.Hom Ends _ none a) (@CategoryStruct.id Ends _ none)
    WidePushoutShape.Hom.init a

/-- An interval and its ends as multi-indices of length one. -/
def endsIndex : Ends ⥤ (Fin 1 → SimplexCategory)ᵒᵖ :=
  WidePushoutShape.wideSpan (op fun _ => ⦋1⦌) (fun _ => op (zeroIndex 1))
    fun j => Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ j :
      zeroIndex 1 ⟶ fun _ : Fin 1 => (⦋1⦌ : SimplexCategory))

/-- Putting an interval in the second direction. -/
def appendOne : (Fin 1 → SimplexCategory) ⥤ (Fin (1 + 1) → SimplexCategory) :=
  Functor.pi' (Fin.addCases (fun j => Pi.eval (fun _ : Fin 1 => SimplexCategory) j)
    fun _ => (Functor.const _).obj ⦋1⦌)

/-- The end `j` of the interval in the second direction. -/
def appendFace (j : Fin 2) : appendZeroFunctor 1 1 ⟶ appendOne where
  app k := Fin.cases
    (motive := fun i => (appendZeroFunctor 1 1).obj k i ⟶ appendOne.obj k i)
    (𝟙 (k 0)) fun i => Fin.cases
      (motive := fun i => (appendZeroFunctor 1 1).obj k i.succ ⟶ appendOne.obj k i.succ)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (fun i => i.elim0) i
  naturality _ _ f := funext <| Fin.forall_fin_two.2
    ⟨(Category.comp_id (f 0)).trans (Category.id_comp (f 0)).symm,
      (Category.id_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).trans (Category.comp_id _).symm⟩

/-- An interval and its ends in the second direction. -/
def heightIndex :
    Ends ⥤ (Fin 1 → SimplexCategory)ᵒᵖ ⥤ (Fin (1 + 1) → SimplexCategory)ᵒᵖ :=
  WidePushoutShape.wideSpan appendOne.op (fun _ => (appendZeroFunctor 1 1).op)
    fun j => NatTrans.op (appendFace j)

/-- A 1-morphism with both ends identified with the unit: the interval and its ends at `⟨1⟩`, and
the two ends at `⟨0⟩`. -/
abbrev UnitalArrowShape : Type :=
  ObjectProperty.FullSubcategory fun w : Fin 2 × Ends => w.1 = 1 ∨ w.2 ≠ none

/-- The shape of a 1-morphism with unital ends, as a diagram of indices. -/
def unitalArrowIndex :
    UnitalArrowShape ⥤ SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ :=
  ObjectProperty.ι _ ⋙ Functor.prod (ComposableArrows.mk₁ (SegalGamma.unitHom (1 : ℕ))) endsIndex

/-- The faces of a square as multi-indices: the height first. -/
def squareIndex : Ends × Ends ⥤ (Fin (1 + 1) → SimplexCategory)ᵒᵖ :=
  Functor.prod (𝟭 _) endsIndex ⋙ Functor.uncurry.obj heightIndex

/-- The shape of a 2-morphism whose sides are identified with the unit, as a diagram of
indices: over each end of the second direction it is the shape of a 1-morphism. -/
def unitalCellIndex :
    Ends × UnitalArrowShape ⥤ SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ :=
  Functor.prod'
    (CategoryTheory.Prod.snd _ _ ⋙ ObjectProperty.ι _ ⋙ CategoryTheory.Prod.fst _ _ ⋙
      ComposableArrows.mk₁ (SegalGamma.unitHom (1 : ℕ)))
    (Functor.prod' (CategoryTheory.Prod.fst _ _)
      (CategoryTheory.Prod.snd _ _ ⋙ ObjectProperty.ι _ ⋙ CategoryTheory.Prod.snd _ _) ⋙
      squareIndex)

/-- Indices of the truncation as indices. -/
def lowIndex :
    SegalGamma × (Fin 1 → SimplexCategory)ᵒᵖ ⥤
      SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ :=
  Functor.prod (𝟭 _) (appendZeroFunctor 1 1).op

/-- The face at the height `j`. -/
def heightFace (j : Fin 2) :
    Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ unitalCellIndex ⟶
      unitalArrowIndex ⋙ lowIndex where
  app _ := 𝟙 _
  naturality w w' f := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine Prod.ext rfl ?_
    show (heightIndex.map (𝟙 _)).app _ ≫ (heightIndex.obj (some j)).map _ = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.id_comp _

end Shape

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The noncompact part of the surfaces with an `(X, E)`-structure. -/
abbrev ncPart : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1) :=
  PBordStrNcGamma (EuclideanSpace ℝ (Fin 2)) E

section Discs

/-- The multi-index of the discs: the top of the shape of a 2-morphism with unital sides. -/
abbrev cellTop : SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ :=
  unitalCellIndex.obj (none, ⟨(1, none), Or.inl rfl⟩)

/-- The point of the standard disc in the plane of `v` under `w`, tilted by `c`, with the tangent
vector under `a`, sent to the fibre over `x` by the frame `b`. -/
def roundPoint {l : ℕ} (v : Fin 2 → ℕ → ℝ) (c : Fin 2 → ℝ) (x : X) (b : Fin 2 → E x)
    (s : ExtSimplex l) (w a : Fin 2 → ℝ) : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l :=
  (((w 0 • v 0 + w 1 • v 1, ![c 0 * w 0 + c 1 * w 1, -(w 0 ^ 2 + w 1 ^ 2)], s),
      (a 0 • v 0 + a 1 • v 1, ![c 0 * a 0 + c 1 * a 1, -(2 * (w 0 * a 0 + w 1 * a 1))])),
    TotalSpace.mk x (a 0 • b 0 + a 1 • b 1))

/-- An orthonormal pair of vectors of `ℝ^∞`, the finitely supported sequences. -/
def IsOrthonormalPair (v : Fin 2 → ℕ → ℝ) : Prop :=
  ∃ N, (∀ i r, N ≤ r → v i r = 0) ∧
    ∀ i j, ∑ r ∈ Finset.range N, v i r * v j r = if i = j then 1 else 0

/-- A family of standard discs in the intervals `[-4, -2] ≤ [2, 4]`: for every parameter a plane,
a small tilt and an orthonormal frame over one point carried to the plane. -/
def IsRoundDiscFamily {l : ℕ} {k : Fin (1 + 1) → ℕ} (I : ∀ i, IntSimplex (k i) l)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l)) : Prop :=
  (∀ (i) (j : Fin (k i + 1)) (s), (I i).a j s = (if (j : ℕ) = 0 then -4 else 2) ∧
    (I i).b j s = if (j : ℕ) = 0 then -2 else 4) ∧
  ∀ s : ExtSimplex l, ∃ (v : Fin 2 → ℕ → ℝ) (c : Fin 2 → ℝ) (x : X) (b : Fin 2 → E x),
    IsOrthonormalPair v ∧ c 0 ^ 2 + c 1 ^ 2 ≤ 1 ∧ Orthonormal ℝ b ∧
    ∀ z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) l, z.1.1.2.2 = s → (z ∈ G ↔
      ∃ w a : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 ∧ z = roundPoint E v c x b s w a)

/-- The round discs, each bounded by its circle: the cells of the noncompact part from a circle
to the empty 1-manifold whose surface is the standard disc of a plane in `ℝ^∞`, with its
orientation carried from the plane.  Their simplices are the families of such discs, so for an
orientation bundle they form the space of oriented planes, a classifying space of `SO(2)`, and
the boundary circles are the universal family of circles with rotations, on which the rotations
act.  As in the bordisms, a simplex of them is a smooth family of discs over the simplex.

See more: lurie-classification-tft-cobordism-hypothesis p.92
See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: oriented planes of R^∞ are BSO(2): a disc of radius 2 in the plane of an orthonormal pair v has times (c·w, -|w|²), a tilt |c| ≤ 1, contractible, and intervals [-4,-2] ≤ [2,4]: a 2-morphism from its circle to ∅ (p.94), as η needs; structure (a₀v₀+a₁v₁) ↦ a₀b₀+a₁b₁ for a frame b at one point. -/
def roundDiscs :
    ((Functor.uncurry.obj (ncPart E)).obj
      cellTop).Subcomplex where
  obj _ := {p | IsRoundDiscFamily E p.1.1.1 (p.1.1.2 (0 : Fin 1))}
  map {_ _} f p hp := by
    refine ⟨fun i j s => hp.1 i j _, fun s => ?_⟩
    obtain ⟨v, c, x, b, hv, hc, hb, h⟩ := hp.2 (ExtSimplex.map f.unop.toOrderHom s)
    refine ⟨v, c, x, b, hv, hc, hb, fun z hz => ?_⟩
    subst hz
    refine (h (GraphInf.map f.unop.toOrderHom z) rfl).trans
      (exists₂_congr fun w a => and_congr_right fun _ => ⟨fun e => ?_, fun e => ?_⟩)
    · obtain ⟨⟨⟨y, t, s⟩, u⟩, e'⟩ := z
      exact Prod.ext (Prod.ext (Prod.ext (congrArg (·.1.1.1) e)
        (Prod.ext (congrArg (·.1.1.2.1) e) rfl)) (congrArg (·.1.2) e)) (congrArg (·.2) e)
    · exact congrArg (GraphInf.map f.unop.toOrderHom) e

/-- The unique map from the top of the shape of a 2-morphism to an object, the collapse to `⟨0⟩`
followed by a face for the objects at `⟨0⟩`. -/
def topHom (w : Ends × UnitalArrowShape) : cellTop ⟶ unitalCellIndex.obj w :=
  Prod.mkHom
    (Fin.cases (motive := fun g => @Quiver.Hom SegalGamma _ (1 : ℕ) ((ComposableArrows.mk₁
        (SegalGamma.unitHom (1 : ℕ))).obj g))
      (SegalGamma.zeroHom (1 : ℕ)) (Fin.cases (𝟙 _) fun i => i.elim0) w.2.obj.1)
    (squareIndex.map
      (Prod.mkHom (fromCenter w.1) (fromCenter w.2.obj.2)))

/-- A map between places of the shape takes the map from the top to that from the top, except at
an end of the direction of 1-morphisms, where it may be that through the collapse. -/
theorem topHom_comp {w w' : Ends × UnitalArrowShape} (f : w ⟶ w') :
    ∃ g, topHom w ≫ unitalCellIndex.map f = Prod.mkHom g (topHom w').2 ∧
      (g = (topHom w').1 ∨ ∃ v : Fin 2, w'.2.obj = (1, some v) ∧
        HEq g (SegalGamma.zeroHom (1 : ℕ) ≫ SegalGamma.unitHom (1 : ℕ))) := by
  obtain ⟨b, ⟨g, a⟩, hw⟩ := w
  obtain ⟨b', ⟨g', a'⟩, hw'⟩ := w'
  refine ⟨(topHom (b, ⟨(g, a), hw⟩)).1 ≫ (unitalCellIndex.map f).1, Prod.ext rfl ?_, ?_⟩
  · exact (squareIndex.map_comp _ (Prod.mkHom f.1 f.2.hom.2)).symm.trans
      (congrArg squareIndex.map (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
  have hle : g ≤ g' := leOfHom f.2.hom.1
  have hf : (unitalCellIndex.map f).1 =
      (ComposableArrows.mk₁ (SegalGamma.unitHom (1 : ℕ))).map (homOfLE hle) := rfl
  rw [hf]
  fin_cases g <;> fin_cases g'
  · exact Or.inl (congrArg _ (CategoryTheory.Functor.map_id _ _) |>.trans (Category.comp_id _))
  · rcases a with _ | v
    · exact absurd hw (by simp)
    · refine Or.inr ⟨v, ?_, HEq.rfl⟩
      cases f.2.hom.2
      rfl
  · exact absurd hle (by decide)
  · exact Or.inl (congrArg _ (CategoryTheory.Functor.map_id _ _) |>.trans (Category.comp_id _))

variable {E}

/-- A round disc has nothing over the intervals at either end of the direction of 1-morphisms:
there it is the image of the empty tuple. -/
theorem roundDiscs_unital (b : Ends) (v : Fin 2) {L : SimplexCategoryᵒᵖ}
    (p : (roundDiscs E : SSet.{0}).obj L) :
    ((Functor.uncurry.obj (ncPart E)).map
        (topHom (b, ⟨(1, some v), Or.inl rfl⟩))).app L p.1 =
      ((Functor.uncurry.obj (ncPart E)).map
        (Prod.mkHom (SegalGamma.zeroHom (1 : ℕ) ≫ SegalGamma.unitHom (1 : ℕ))
          (topHom (b, ⟨(1, some v), Or.inl rfl⟩)).2)).app L p.1 := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun (β : Fin 1) => Set.ext fun z =>
    ⟨fun h => False.elim ?_, fun h => False.elim ?_⟩)))
  · obtain ⟨hz, hbox⟩ := h
    obtain ⟨β', hz⟩ := Set.mem_iUnion.1 hz
    obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
    obtain rfl : β' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨v', c, x, fr, -, hc, -, hiff⟩ := p.2.2 z.1.1.2.2
    obtain ⟨w, a, hw, he⟩ := (hiff z rfl).1 hz
    have ha := hbox 0
    rw [congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) _ => z.1.1.2.1) he] at ha
    have hI := p.2.1 0
    have hlt : (c 0 * w 0 + c 1 * w 1) ^ 2 < 4 := by
      nlinarith [sq_nonneg (c 0 * w 1 - c 1 * w 0), sq_nonneg (c 0), sq_nonneg (c 1)]
    obtain ⟨h1, h2⟩ := ha
    simp only [IntSimplex.reindex] at h1 h2
    rw [show Fin.last (((unitalCellIndex.obj (b, ⟨(1, some v), Or.inl rfl⟩)).2.unop 0).len) = 0 from
      Fin.ext (by cases b <;> rfl)] at h2
    have g1 := (hI _ _).1.symm.trans_lt h1
    have g2 := h2.trans_eq (hI _ _).2
    simp only [roundPoint, Matrix.cons_val_zero] at g1 g2
    split_ifs at g1 g2 <;> nlinarith
  · obtain ⟨hz, -⟩ := h
    obtain ⟨β', hz⟩ := Set.mem_iUnion.1 hz
    obtain ⟨hβ, -⟩ := Set.mem_iUnion.1 hz
    exact (Fin.succ_ne_zero β) hβ.symm

variable (E)

/-- The round discs and their faces, on the shape of a 2-morphism with unital sides. -/
def roundDiscFaces :
    (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}) ⟶
      unitalCellIndex ⋙ Functor.uncurry.obj (ncPart E) where
  app w := (roundDiscs E).ι ≫ (Functor.uncurry.obj (ncPart E)).map (topHom w)
  naturality w w' f := by
    refine (Category.id_comp _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) ((Functor.uncurry.obj (ncPart E)).map_comp
      (topHom w) (unitalCellIndex.map f)))
    obtain ⟨b, ⟨g, a⟩, hw⟩ := w
    obtain ⟨b', ⟨g', a'⟩, hw'⟩ := w'
    obtain ⟨g₀, e, h⟩ := topHom_comp f
    rw [e]
    rcases h with h | ⟨v, hv, h⟩
    · rw [h]
      rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
      obtain rfl := eq_of_heq h
      refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_)
      exact roundDiscs_unital b' v p

end Discs

section Objects

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))

/-- The one cell over each value of a diagram. -/
def oneCell {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)) :
    Functor.uncurry.obj A ⟶ objectsDiagram A :=
  lift (𝟙 _)
    { app := fun d => SSet.const (ULift.up (Quot.mk _ (toZero d.2.unop)))
      naturality := fun _ _ _ => (SSet.comp_const _ _).trans ((congrArg SSet.const
        (congrArg ULift.up (congrArg (Quot.mk _) (hom_zeroIndex_ext _ _)))).trans
        (SSet.const_comp _ _).symm) }

/-- The oriented one-dimensional bordisms inside the two-dimensional ones: the truncation of the
noncompact part to one direction, 0- and 1-manifolds with their diffeomorphisms and isotopies and an
`(X, E)`-structure on the tangent bundle stabilised to rank 2, which for an orientation bundle `E`
is an orientation. -/
abbrev oneDimensional : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  ncPart E ⋙ truncation 1 1

/-- The point with the orientation of an orthonormal frame `b` of the fibre over `x`, as an object
of the oriented one-dimensional bordisms. -/
def oneDimensional.point (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    NUpleSimplicialSpace.Obj ((oneDimensional E).obj (1 : ℕ)) :=
  (((ncPart E).obj (1 : ℕ)).map (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).app
    (op ⦋0⦌) ⟨PBordStrGamma.point x b, isNoncompactTuple_of_eq_zero rfl _⟩

/-- The value of a one-dimensional theory at the point with the orientation of the frame `b` over
`x`, an object of the underlying `(∞,1)`-category of `C`: it is `X = Z(∗)` when `b` gives the
orientation of the fibre, and the value at the point with the opposite orientation, the dual of
`X`, otherwise.

See more: lurie-classification-tft-cobordism-hypothesis p.92
Convention: Z ↦ Z(∗) of p.92 on spaces of objects, for theories of the objects and 1-morphisms of the noncompact part: 1-manifolds with (X, E)-structure on the stabilised tangent bundle, oriented for orientation bundles; the point is framed by b, positive iff b is; these spaces are ∞-groupoids for complete C. -/
def oneDimensional.evalPoint (x : X) (b : OrthonormalBasis (Fin 2) ℝ (E x)) :
    (symmMonoidalFun (oneDimensional E) (C ⋙ truncation 1 1)).core ⟶
      ((C ⋙ truncation 1 1).obj (1 : ℕ)).core :=
  symmMonoidalFun.evalObj (C ⋙ truncation 1 1) (oneDimensional.point E x b)

/-- The families over the round discs of 2-morphisms with sides identified with the unit. -/
abbrev cellFamilies : SSet.{0} :=
  coherentNat ((Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
    (unitalCellIndex ⋙ Functor.uncurry.obj C)

/-- The families over the round discs of 1-morphisms with ends identified with the unit. -/
abbrev arrowFamilies : SSet.{0} :=
  coherentNat ((Functor.const UnitalArrowShape).obj (roundDiscs E : SSet.{0}))
    (unitalArrowIndex ⋙ Functor.uncurry.obj (C ⋙ truncation 1 1))

/-- Source (`j = 0`) or target (`j = 1`) of a family of 2-morphisms. -/
def cellFace (j : Fin 2) : cellFamilies E C ⟶ arrowFamilies E C :=
  coherentNat.reindex (Prod.sectR (C := Ends) (some j) UnitalArrowShape) _ _ ≫
    coherentNat.postcomp _ (Functor.whiskerRight (heightFace j) (Functor.uncurry.obj C))

/-- The faces of the round discs of height `j`, as a diagram of one-dimensional bordisms. -/
def discFace (j : Fin 2) :
    (Functor.const UnitalArrowShape).obj (roundDiscs E : SSet.{0}) ⟶
      unitalArrowIndex ⋙ Functor.uncurry.obj (oneDimensional E) :=
  Functor.whiskerLeft (Prod.sectR (C := Ends) (some j) UnitalArrowShape) (roundDiscFaces E) ≫
    Functor.whiskerRight (heightFace j) (Functor.uncurry.obj (ncPart E))

/-- The values of a theory on the boundary circles (`j = 0`) or the empty targets (`j = 1`). -/
def theoryFace (j : Fin 2) :
    (symmMonoidalFun (oneDimensional E) (C ⋙ truncation 1 1)).core ⟶ arrowFamilies E C :=
  coherentNat.precomp (oneCell (oneDimensional E)) _ ≫ coherentNat.reindex unitalArrowIndex _ _ ≫
    coherentNat.precomp (discFace E j) _

/-- The space of the data (1) and (2) of a Calabi–Yau object, before the counit is asked for: the
pairs of a dualizable object `X`, given by its oriented one-dimensional theory `Z₀`, and a
morphism `η : dim X → 1` equivariant for the rotations, that is a homotopy fixed point in the
2-morphisms from `dim X`, the value of `Z₀` on the circle, to the unit endomorphism.  The circles
of the round discs form the universal family of circles, so such a fixed point is a coherent
family of 2-morphisms over the round discs with sides at the unit, from the values of `Z₀` on the
circles to its values on the empty 1-manifolds.  The pairs whose `η` is a counit make up
`calabiYauSpace`.  As `C` is complete, taking the boundary of a family is a Kan fibration, so the
pullback is a homotopy pullback.

See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: pairs (X, η) of Def. 4.2.6 before the counit; X as its theory on Bord₁: levels (k, 0) of the noncompact part, not completed first, so that 1-manifolds have diffeomorphisms, not h-cobordisms (p.53); η SO(2)-equivariant: coherent over round discs, BSO(2) for orientations; other (X, E): same formula. -/
def circleLifts (_hC : IsSymmetricMonoidalComplete C) : SSet.{0} :=
  pullback (lift (cellFace E C 0) (cellFace E C 1))
    (lift (theoryFace E C 0) (theoryFace E C 1))

/-- The theory `Z₀` of a pair: the dualizable object with all values of its oriented
one-dimensional theory, in particular `dim X` with its action of the rotations.

See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: the component X of Definition 4.2.6 (1): a dualizable object is read as the one-dimensional theory it determines (p.92, p.95), oriented when E is an orientation bundle, with values in the underlying (∞,1)-category. -/
def circleLifts.theory (hC : IsSymmetricMonoidalComplete C) : circleLifts E C hC ⟶
    (symmMonoidalFun (oneDimensional E) (C ⋙ truncation 1 1)).core :=
  pullback.snd _ _

/-- The component `η` of a pair `(X, η)`: the projection to the equivariant 2-morphism, as the
family of its values over the round discs, with both ends of its sources and targets identified
with the unit.  The counit law is asked of pairs by `IsCounitLift`, not of this projection.

See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: the component η of the data of Definition 4.2.6 (2): a plain projection, the counit law being that of IsCounitLift (none in Cor. 3.4.13 (b)); η runs dim X → 1 as in §4.2, against Cor. 3.4.13; equivariance is the dependence on the moving disc. -/
def circleLifts.family (hC : IsSymmetricMonoidalComplete C) :
    circleLifts E C hC ⟶ cellFamilies E C :=
  pullback.fst _ _

/-- The restriction of a theory to objects and 1-morphisms. -/
def theoryRestrict :
    (symmMonoidalFun (ncPart E) C).core ⟶
      (symmMonoidalFun (oneDimensional E) (C ⋙ truncation 1 1)).core :=
  coherentNat.precomp (oneCell (ncPart E)) _ ≫ coherentNat.reindex lowIndex _ _ ≫
    coherentNat.precomp (fst _ _ :
      objectsDiagram (oneDimensional E) ⟶ Functor.uncurry.obj (oneDimensional E)) _

/-- The values of a theory on the round discs and their faces. -/
def discValues : (symmMonoidalFun (ncPart E) C).core ⟶ cellFamilies E C :=
  coherentNat.precomp (oneCell (ncPart E)) _ ≫ coherentNat.reindex unitalCellIndex _ _ ≫
    coherentNat.precomp (roundDiscFaces E) _

set_option maxHeartbeats 1000000 in
/-- The values on the faces of the discs are those of the restricted theory. -/
theorem discValues_cellFace (j : Fin 2) :
    discValues E C ≫ cellFace E C j = theoryRestrict E C ≫ theoryFace E C j := by
  have h : ∀ w w' (f : w ⟶ w'),
      (Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ unitalCellIndex).map f =
        (unitalArrowIndex ⋙ lowIndex).map f := fun w w' f =>
    (Category.comp_id _).symm.trans (((heightFace j).naturality f).trans (Category.id_comp _))
  have h' := CategoryTheory.Functor.ext (h_obj := fun _ => rfl)
    (F := Prod.sectR (C := Ends) (some j) UnitalArrowShape ⋙ unitalCellIndex)
    (G := unitalArrowIndex ⋙ lowIndex) fun w w' f => (h w w' f).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_)
  funext m σ
  refine NatTrans.ext (funext fun q => ConcreteCategory.hom_ext _ _ fun a => ?_)
  let ψ := ((coherentNat.precomp (oneCell (ncPart E)) _).app Δ φ)
  have key : ∀ {Φ Φ' : UnitalArrowShape ⥤ SegalGamma × (Fin (1 + 1) → SimplexCategory)ᵒᵖ},
      Φ = Φ' → ∀ (x : ((Functor.uncurry.obj (ncPart E)).obj (Φ.obj σ.left)).obj q)
        (x' : ((Functor.uncurry.obj (ncPart E)).obj (Φ'.obj σ.left)).obj q), HEq x x' →
      HEq (((ψ.1 m (σ ⋙ Φ)).app q) ⟨x, a.2⟩) (((ψ.1 m (σ ⋙ Φ')).app q) ⟨x', a.2⟩) := by
    rintro Φ _ rfl x x' hx
    obtain rfl := eq_of_heq hx
    rfl
  show ((Functor.uncurry.obj C).map (𝟙 _)).app q _ = _
  rw [CategoryTheory.Functor.map_id]
  refine eq_of_heq (key h' _ _ (heq_of_eq ?_))
  exact (congrArg
    (fun t : (Functor.uncurry.obj (ncPart E)).obj (unitalCellIndex.obj (some j, σ.left)) ⟶
        (Functor.uncurry.obj (ncPart E)).obj (unitalCellIndex.obj (some j, σ.left)) =>
      (ConcreteCategory.hom (t.app q))
        ((ConcreteCategory.hom (((roundDiscFaces E).app (some j, σ.left)).app q)) a.1))
    ((Functor.uncurry.obj (ncPart E)).map_id _)).symm

/-- The data of a theory `Z` on the noncompact part: its restriction `Z₀` to objects and
1-morphisms, which stands for the value at the positively oriented point, and its values on the
round discs, `η` with its fixed point: the discs are read as 2-morphisms from their boundary
circles to the empty 1-manifold, and they move among the oriented planes.

See more: lurie-classification-tft-cobordism-hypothesis p.94
Convention: the assignment of Theorem 4.2.11, Z ↦ (Z(∗), η = Z(disc)): Z(∗) comes as the theory Z₀ it determines, discs run from circle to ∅ as in Definition 4.2.6; rotations act through all round discs, by the paths of the coherent functor; that it is an equivalence onto CY objects is that theorem's claim. -/
def evalDiscs (hC : IsSymmetricMonoidalComplete C) :
    (symmMonoidalFun (ncPart E) C).core ⟶ circleLifts E C hC :=
  pullback.lift (discValues E C) (theoryRestrict E C)
    (CartesianMonoidalCategory.hom_ext _ _
      (by simpa using discValues_cellFace E C 0) (by simpa using discValues_cellFace E C 1))

end Objects

section Counit

variable (Y : NUpleSimplicialSpace.{0} (1 + 1))

/-- Relabelling a level of the first direction. -/
def relabelLow (a : SimplexCategory) :
    (consFunctor 1).obj (a, fun _ => ⦋0⦌) ⟶ (appendZeroFunctor 1 1).obj fun _ => a :=
  Fin.cases (𝟙 _) (Fin.cases (𝟙 _) fun i => i.elim0)

/-- Relabelling a level of 2-morphisms. -/
def relabelHigh (a : SimplexCategory) :
    (consFunctor 1).obj (a, fun _ => ⦋1⦌) ⟶ appendOne.obj fun _ => a :=
  Fin.cases (𝟙 _) (Fin.cases (𝟙 _) fun i => i.elim0)

/-- A point of a path space as a map from the interval. -/
def pathMap {Z : SSet.{0}} (P : (pathSpace Z) _⦋0⦌) : Δ[1] ⟶ Z :=
  lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm P)

/-- The invertible arrow along a path of objects. -/
def pathHoArrow (S : SimplicialObject SSet.{0}) (γ : Δ[1] ⟶ S _⦋0⦌) : HoArrow S :=
  have h : ∀ f : (Δ[0] : SSet.{0}) ⟶ S _⦋0⦌, f = SSet.const (SSet.yonedaEquiv f) := fun f =>
    (SSet.yonedaEquiv.symm_apply_apply f).symm.trans (SSet.yonedaEquiv_symm_zero _)
  ⟨SSet.yonedaEquiv (intervalVertex 0 ≫ γ), SSet.yonedaEquiv (intervalVertex 1 ≫ γ),
    SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint S
      ((S.σ 0).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 0 ≫ γ)))
      (SSet.const (SSet.yonedaEquiv (intervalVertex 0 ≫ γ))) γ
      ((SSet.comp_const _ _).trans (congrArg SSet.const (mapSpace.edgeSource_σ S _).symm))
      (SSet.comp_const _ _)
      ((h _).trans
        (congrArg SSet.const (mapSpace.edgeTarget_σ S _).symm))
      (h _)))⟩

/-- A 4-simplex `ω` of the full sub-(∞,2)-category on two objects presents an adjunction with unit
`η` and counit `ε`. Write `ω_{ab}` for the edges of `ω`. The 1-morphism `ω_{12}` is left adjoint to
`ω_{23}`, and the edges `ω_{34}` and `ω_{01}` are second copies of the two, identified with them by
`T` and its inverse `T'`. The unit goes from the identity `ω_{11}` to the composite `ω_{13}`, and the
counit from the composite `ω_{02}` to the identity `ω_{22}`; `η'` and `ε'` are the two between the
copies. The other four 2-morphisms are whiskerings, and the last two conditions are the triangle
identities.

The objects are labels and have no loops. So the 2-morphisms fix their ends, whiskering is an
operation, and the condition says exactly that `η` and `ε` satisfy the two triangle identities
(`CobordismProgram.isAdjunctionOn_iff`).

See more: lurie-classification-tft-cobordism-hypothesis p.39
See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: an adjunction in the homotopy 2-category, for two chosen objects; the composites of 1-morphisms are supplied by a 4-simplex, whose edges repeat the two 1-morphisms up to invertible 2-morphisms. -/
def IsAdjunctionOn (a : Fin 2 → Y.Obj)
    (ω : (((twoObjects Y a) _⦋4⦌) _⦋0⦌) _⦋0⦌) (η ε : HoArrow ((twoObjects Y a) _⦋1⦌)) : Prop :=
  let B := twoObjects Y a
  ∃ (T T' : HoArrow (B _⦋2⦌)) (η' ε' lη εl ηr rε : HoArrow (B _⦋1⦌)),
    T.src = triangleOf B ω 0 1 2 ∧ T.tgt = triangleOf B ω 2 3 4 ∧
    HoArrow.IsComposite T T' (HoArrow.id T.src) ∧ HoArrow.IsComposite T' T (HoArrow.id T.tgt) ∧
    η.src = edgeOf B ω 1 1 ∧ η.tgt = edgeOf B ω 1 3 ∧
    ε.src = edgeOf B ω 0 2 ∧ ε.tgt = edgeOf B ω 2 2 ∧
    HoArrow.IsComposite (((T'.map (B.δ 0)).map (B.δ 1)).map (B.σ 0)) η η' ∧
    HoArrow.IsComposite (T'.map (B.δ 1)) ε ε' ∧
    AdmitsAdjoints.IsHorizontalComposite B (triangleOf B ω 0 1 1) (triangleOf B ω 0 1 3)
      (HoArrow.id (edgeOf B ω 0 1)) η ηr ∧
    AdmitsAdjoints.IsHorizontalComposite B (triangleOf B ω 0 2 3) (triangleOf B ω 2 2 3)
      ε (HoArrow.id (edgeOf B ω 2 3)) rε ∧
    AdmitsAdjoints.IsHorizontalComposite B (triangleOf B ω 3 3 4) (triangleOf B ω 1 3 4)
      η' (HoArrow.id (edgeOf B ω 3 4)) lη ∧
    AdmitsAdjoints.IsHorizontalComposite B (triangleOf B ω 1 2 4) (triangleOf B ω 1 2 2)
      (HoArrow.id (edgeOf B ω 1 2)) ε' εl ∧
    (∃ z : HoArrow (B _⦋1⦌), HoArrow.IsComposite lη εl z ∧
      HoArrow.IsComposite (T.map (B.δ 0)) z (HoArrow.id (edgeOf B ω 1 2))) ∧
    ∃ z : HoArrow (B _⦋1⦌), HoArrow.IsComposite ηr rε z ∧
      HoArrow.IsComposite z (T'.map (B.δ 2)) (HoArrow.id (edgeOf B ω 0 1))

/-- The 2-morphism `e` is the counit of an adjunction of the composable pair of 1-morphisms of
the triangle `t`, the second being left adjoint to the first: it goes from the composite that `t`
gives to the identity at the last vertex of `t`, and there are an adjunction in the full
sub-(∞,2)-category on two objects, with ends fixed, and an isomorphism `W` of its triangle with
`t` which carries its counit to `e`, the identity at the target being moved by `W` itself.

See more: lurie-classification-tft-cobordism-hypothesis p.39
See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: a counit as in Definition 2.3.6, the unit existential; the homotopy 2-category of a complete 2-fold Segal space is read in `twoObjects`, ends fixed, as for `IsRightAdjointArrow`; the counit starts at the first arrow followed by the second; e is compared through an isomorphism of composable pairs. -/
def IsCounitArrow (_hY : IsCompleteNFoldSegal Y) (t : ((pairLevels Y _⦋2⦌) _⦋0⦌) _⦋0⦌)
    (e : HoArrow (pairLevels Y _⦋1⦌)) : Prop :=
  e.tgt = edgeOf (pairLevels Y) t 2 2 ∧
    ∃ (a : Fin 2 → Y.Obj) (ω : (((twoObjects Y a) _⦋4⦌) _⦋0⦌) _⦋0⦌)
      (η ε : HoArrow ((twoObjects Y a) _⦋1⦌)) (W : HoArrow (pairLevels Y _⦋2⦌))
      (v : HoArrow (pairLevels Y _⦋1⦌)),
      IsAdjunctionOn Y a ω η ε ∧ W.IsIso ∧
      W.src = (((twoObjectsFst Y a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (triangleOf (twoObjects Y a) ω 0 1 2) ∧
      W.tgt = t ∧ HoArrow.IsComposite (W.map ((pairLevels Y).δ 1)) e v ∧
      HoArrow.IsComposite (ε.map ((twoObjectsFst Y a).app (op ⦋1⦌)))
        (W.map ((pairLevels Y).map (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl).op)) v

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))

/-- The value of the theory of a lift on a cut of a circle, as a triangle of 1-morphisms. -/
def cutValue (hC : IsSymmetricMonoidalComplete C) (x : (circleLifts E C hC) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌) :
    ((pairLevels (C.obj (1 : ℕ)) _⦋2⦌) _⦋0⦌) _⦋0⦌ :=
  ((C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _
    ((symmMonoidalFun.evalAt (A := oneDimensional E) (C ⋙ truncation 1 1) (op fun _ => ⦋2⦌) T).app _
      ((circleLifts.theory E C hC).app _ x))

/-- The points in `ℝ^∞ × ℝ²` of the face of a composable pair `T` of 1-morphisms that omits the
vertex `i`: the second factor for `i = 0`, the composite for `i = 1`, the first for `i = 2`. -/
def cutSide (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌) (i : Fin 3) :
    Set (TotalInf (1 + 1) 0) :=
  GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
    (((((oneDimensional E).obj (1 : ℕ)).map
      (Quiver.Hom.op (fun _ => SimplexCategory.δ i :
        (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T).1.1.2 (0 : Fin 1))

/-- `T` breaks the circle of the disc `k` into its two hemispheres: a composable pair of
1-morphisms from and to the empty 0-manifold whose composite is that circle, whose first factor
contains the points of the circle of time at most `0` in the direction of composition, and whose
second contains those of time at least `0`.  On the disc with tilt `c` this time is `c · w`, so
`c ≠ 0` and the factors are the hemispheres `c · w ≤ 0` and `c · w ≥ 0`, each with a collar at
the equator `c · w = 0`.

See more: lurie-classification-tft-cobordism-hypothesis p.92
See more: lurie-classification-tft-cobordism-hypothesis p.53
Convention: the hemispheres S(v,±) for v = c/|c| (p.53; half circles of p.92): composition runs along the time c·w, so the first has (v, w) ≤ 0; every v occurs as the disc moves; the factors overlap in a collar about the equator, as composable bordisms do in this model. -/
def IsCircleCut (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌) : Prop :=
  (((oneDimensional E).obj (1 : ℕ)).map
      (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
        (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
    ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k ∧
  ∀ p ∈ cutSide E T 1, (p.2.1 0 ≤ 0 → p ∈ cutSide E T 2) ∧ (0 ≤ p.2.1 0 → p ∈ cutSide E T 0)

/-- The 2-morphism `v` is `η` of the pair `x` at the disc `k`, read as a 2-morphism from
`ev ∘ coev`: the value of the family at `k`, from the value of the theory on the circle to its
value on the empty 1-manifold, preceded by the identification that the theory gives of the
composite of its values on the two hemispheres of `T` with its value on the circle.

See more: lurie-classification-tft-cobordism-hypothesis p.93
See more: lurie-classification-tft-cobordism-hypothesis p.92
See more: lurie-classification-tft-cobordism-hypothesis p.94
Convention: η : dim X → 1 of Def. 4.2.6 (2) at one disc, no duals asked of C (p.94): the disc runs circle → ∅ as 4.2.10 allows, against η_x : 1 → Φ(x) of §3.1, which needs duals; dim X is read through two half circles (p.92), so a relation; 1 is Z(∅), carried to the identity of the unit in IsCounitLift. -/
def IsCutDiscValue (hC : IsSymmetricMonoidalComplete C) (x : (circleLifts E C hC) _⦋0⦌) (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)
    (v : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)) : Prop :=
  let Ψ := (circleLifts.family E C hC).app _ x
  let Z := (circleLifts.theory E C hC).app _ x
  let c : Ends × UnitalArrowShape := (none, ⟨(1, none), Or.inl rfl⟩)
  let c₀ : Ends × UnitalArrowShape := (some 0, ⟨(1, none), Or.inl rfl⟩)
  let Y := C.obj (1 : ℕ)
  let J₁ : HoArrow (pairLevels Y _⦋1⦌) := pathHoArrow _
    (pathMap ((evalEdge (F := objectsDiagram (oneDimensional E))
      (G := Functor.uncurry.obj (C ⋙ truncation 1 1))
      (Prod.mkHom (𝟙 _) (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
        (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌)) :
          (((1 : ℕ), op fun _ => ⦋2⦌) : SegalGamma × _) ⟶ ((1 : ℕ), op fun _ => ⦋1⦌))
      (withCell (A := oneDimensional E)
        (d := ((1 : ℕ), op fun _ => ⦋2⦌)) T)).app _ Z) ≫ Y.map (relabelLow ⦋1⦌).op)
  let J₂ : HoArrow (pairLevels Y _⦋1⦌) := pathHoArrow _
    (pathMap ((evalEdge
      (F := (Functor.const (Ends × UnitalArrowShape)).obj (roundDiscs E : SSet.{0}))
      (G := unitalCellIndex ⋙ Functor.uncurry.obj C)
      (Prod.mkHom (WidePushoutShape.Hom.init 0) (𝟙 _) : c ⟶ c₀) k).app _ Ψ) ≫
      Y.map (relabelLow ⦋1⦌).op)
  let e : HoArrow (pairLevels Y _⦋1⦌) := HoArrow.ofEdge ((Y.map (relabelHigh ⦋1⦌).op).app _
    ((coherentNat.evalAt (F := (Functor.const (Ends × UnitalArrowShape)).obj
        (roundDiscs E : SSet.{0}))
      (G := unitalCellIndex ⋙ Functor.uncurry.obj C) c k).app _ Ψ))
  IsCircleCut E k T ∧
    ∃ u : HoArrow (pairLevels Y _⦋1⦌), HoArrow.IsComposite u J₂ J₁ ∧ HoArrow.IsComposite u e v

/-- The morphism `η` of the pair is the counit of an adjunction between `ev` and `coev`, with
`ev` left adjoint: at every disc and its two hemispheres, whose values are `coev` followed by `ev`,
`η` read as a 2-morphism from `ev ∘ coev`, followed by an identification of the value at the empty
1-manifold with the identity of the unit, is such a counit.

See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: Definition 4.2.6 (2), η : ev ∘ coev → 1 a counit of ev ⊣ coev, asked at every disc and pair of hemispheres; q, carrying Z(∅) to the identity of 1, is some invertible cell (the unit absorbs its automorphisms); (X, E) other than orientations are a default, as for circleLifts. -/
def IsCounitLift (hC : IsSymmetricMonoidalComplete C) (x : (circleLifts E C hC) _⦋0⦌) : Prop :=
  ∀ (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
    (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌),
    IsCircleCut E k T →
    ∃ v q e : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌), IsCutDiscValue E C hC x k T v ∧
      q.IsIso ∧ HoArrow.IsComposite v q e ∧
      IsCounitArrow (C.obj (1 : ℕ)) (hC.2 (1 : ℕ)) (cutValue E C hC x T) e

/-- The space of Calabi–Yau objects of the symmetric monoidal (∞,2)-category `C`: the pairs of a
dualizable object, as its oriented one-dimensional theory, and a morphism `η : dim X → 1`
equivariant for the rotations, as a homotopy fixed point, that is the counit of an adjunction
between `ev` and `coev`; it is the full simplicial subset of `circleLifts` on these pairs.

See more: lurie-classification-tft-cobordism-hypothesis p.93
See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: Definition 4.2.6: (1) X is given by its theory (cobordism hypothesis in dimension one, p.92; p.95), (2) η with SO(2)-equivariance as coherence over the round discs, which are BSO(2) for an orientation bundle; for other (X, E) the same formula; full on the vertices where η is a counit. -/
def calabiYauSpace (hC : IsSymmetricMonoidalComplete C) : (circleLifts E C hC).Subcomplex where
  obj Δ := {s | ∀ v : ⦋0⦌ ⟶ Δ.unop, IsCounitLift E C hC ((circleLifts E C hC).map v.op s)}
  map f s hs v := by
    have h := hs (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp] at h

end Counit

end

end CobordismProgram

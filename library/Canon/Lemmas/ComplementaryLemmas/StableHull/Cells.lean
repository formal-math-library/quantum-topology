import Canon.Lemmas.ComplementaryLemmas.StableHull.Marked
import Canon.Lemmas.InfinityCat.Stable.FunctorStable

/-!
# Cells of stable ∞-categories

A stable ∞-category has a zero object, every span has a pushout square and every cospan a
pullback square, and these squares are the same. We mark the zero objects and the pushout squares,
and name the cells whose fillers express these properties. By the small object argument every marked
simplicial set maps to one in which these cells, and the opposite ones, have fillers.

## Main results

* `ComplementaryLemmas.StableHull.exists_isFilled`
-/

universe u

open CategoryTheory Limits Opposite MorphismProperty MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.StableHull

/-- The shapes of the marked figures: squares, which are to be pushouts, and points, which are to
be zero. -/
def shape : Bool → SSet.{u}
  | false => stdSimplex.obj (.mk 1) ⊗ stdSimplex.obj (.mk 1)
  | true => stdSimplex.obj (.mk 0)

instance (b : Bool) : IsFinitelyPresentable.{u} (shape.{u} b) := by
  cases b <;> rw [shape] <;> infer_instance

/-- A simplicial set without marked figures. -/
def bare (X : SSet.{u}) : Marked shape.{u} where
  left := PEmpty
  right := X
  hom := ↾PEmpty.elim

/-- A simplicial set with one marked figure. -/
def single {X : SSet.{u}} (x : (figures shape).obj X) : Marked shape.{u} where
  left := PUnit
  right := X
  hom := ↾fun _ => x

/-- Maps out of a simplicial set without marked figures. -/
def bareHom {X : SSet.{u}} {Y : Marked shape.{u}} (f : X ⟶ Y.right) : bare X ⟶ Y where
  left := ↾PEmpty.elim
  right := f
  w := by ext t; exact t.elim

/-- Maps out of a simplicial set with one marked figure. -/
def singleHom {X : SSet.{u}} {x : (figures shape).obj X} {Y : Marked shape.{u}} (f : X ⟶ Y.right)
    (t : Y.left) (h : Y.hom t = (figures shape).map f x) : single x ⟶ Y where
  left := ↾fun _ => t
  right := f
  w := by ext; exact h

/-- Adding simplices to a marked simplicial set. -/
def extend (A : Marked shape.{u}) {Y : SSet.{u}} (f : A.right ⟶ Y) :
    A ⟶ ({ left := A.left
           right := Y
           hom := A.hom ≫ (figures shape).map f } : Marked shape.{u}) where
  left := 𝟙 A.left
  right := f

/-- The names of the cells. -/
inductive Cell
  | horn (n : ℕ) (i : Fin (n + 3)) (h₀ : 0 < i) (hn : i < Fin.last (n + 2))
  | zero
  | initial (n : ℕ)
  | square
  | pushout (n : ℕ)

/-- The cells: inner horns, a marked point, simplices with first vertex a marked point, a marked
square on a span, and families of squares that start at a marked one. -/
def Cell.arrow : Cell → Arrow (Marked shape.{u})
  | .horn n i _ _ => .mk (extend (bare _) (SSet.horn (n + 2) i).ι)
  | .zero => .mk (bareHom (Y := single ⟨true, 𝟙 (stdSimplex.obj (.mk 0))⟩)
      (⊥ : Subcomplex (stdSimplex.obj (.mk 0))).ι)
  | .initial n => .mk (extend (single ⟨true, SSet.yonedaEquiv.symm (boundaryVertex n 0)⟩)
      (SSet.boundary (n + 1)).ι)
  | .square => .mk (bareHom (Y := single ⟨false, 𝟙 (_ ⊗ _)⟩) squareSpan.ι)
  | .pushout n => .mk (extend (single ⟨false, lift (𝟙 _) (const (boundaryVertex n 0)) ≫
      Subcomplex.unionProd.ι₁ squareSpan (SSet.boundary (n + 1))⟩)
        (squareSpan.unionProd (SSet.boundary (n + 1))).ι)

instance subsingleton_arrow : ∀ k : Cell, Subsingleton (Cell.arrow.{u} k).left.left
  | .horn _ _ _ _ | .zero | .square => inferInstanceAs (Subsingleton PEmpty.{u + 1})
  | .initial _ | .pushout _ => inferInstanceAs (Subsingleton PUnit.{u + 1})

instance isFinitelyPresentable_arrow : ∀ k : Cell,
    IsFinitelyPresentable.{u} (Cell.arrow.{u} k).left.right
  | .horn n i _ _ => inferInstanceAs (IsFinitelyPresentable.{u} (SSet.horn (n + 2) i : SSet.{u}))
  | .zero => inferInstanceAs (IsFinitelyPresentable.{u}
      ((⊥ : Subcomplex (stdSimplex.obj (.mk 0))) : SSet.{u}))
  | .square => inferInstanceAs (IsFinitelyPresentable.{u} (squareSpan : SSet.{u}))
  | .initial n => inferInstanceAs (IsFinitelyPresentable.{u} (SSet.boundary (n + 1) : SSet.{u}))
  | .pushout n => inferInstanceAs (IsFinitelyPresentable.{u}
      (squareSpan.unionProd (SSet.boundary (n + 1)) : SSet.{u}))

/-- A vertex, read in the opposite. -/
def reverseVertex {X : SSet.{u}} (v : stdSimplex.obj (.mk 0) ⟶ X) : stdSimplex.obj (.mk 0) ⟶ X.op :=
  SSet.yonedaEquiv.symm (opObjEquiv.symm (SSet.yonedaEquiv v))

/-- A figure, read in the opposite. -/
def reverse {X : SSet.{u}} : (figures shape).obj X → (figures shape).obj X.op
  | ⟨false, s⟩ => ⟨false, opSquare s⟩
  | ⟨true, v⟩ => ⟨true, reverseVertex v⟩

open Simplicial

theorem yonedaEquiv_reverseVertex {X : SSet.{u}} (v : Δ[0] ⟶ X) :
    SSet.yonedaEquiv (reverseVertex v) = opObjEquiv.symm (SSet.yonedaEquiv v) :=
  Equiv.apply_symm_apply _ _

theorem reverseVertex_comp {X Y : SSet.{u}} (v : Δ[0] ⟶ X) (f : X ⟶ Y) :
    reverseVertex (v ≫ f) = reverseVertex v ≫ opFunctor.map f := by
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, reverseVertex, reverseVertex, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  rfl

theorem reverseVertex_reverseVertex {X : SSet.{u}} (v : Δ[0] ⟶ X) :
    reverseVertex (reverseVertex v) ≫ opFunctorCompOpFunctorIso.hom.app X = v := by
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, reverseVertex, reverseVertex, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

/-- Reading figures in the opposite is natural. -/
theorem reverse_map {X Y : SSet.{u}} (f : X ⟶ Y) (x : (figures shape).obj X) :
    reverse ((figures shape).map f x) = (figures shape).map (opFunctor.map f) (reverse x) := by
  obtain ⟨_ | _, s⟩ := x
  · exact congrArg (Sigma.mk false) (opSquare_comp s f).symm
  · exact congrArg (Sigma.mk true) (reverseVertex_comp s f)

/-- A figure read in the opposite twice is the figure. -/
theorem map_reverse_reverse {X : SSet.{u}} (x : (figures shape).obj X) :
    (figures shape).map (opFunctorCompOpFunctorIso.hom.app X) (reverse (reverse x)) = x := by
  obtain ⟨_ | _, s⟩ := x
  · exact congrArg (Sigma.mk false) (opSquare_opSquare s)
  · exact congrArg (Sigma.mk true) (reverseVertex_reverseVertex s)

/-- Marked simplicial sets, read in the opposite. -/
def flip : Marked shape.{u} ⥤ Marked shape.{u} where
  obj X := { left := X.left, right := X.right.op, hom := X.hom ≫ ↾reverse }
  map {X Y} f :=
    { left := f.left
      right := opFunctor.map f.right
      w := by
        ext t
        exact (congrArg reverse (hom_left_apply f t)).trans (reverse_map f.right _) }

/-- Reading in the opposite is an involution. -/
def flipIso : flip ⋙ flip ≅ 𝟭 (Marked shape.{u}) :=
  NatIso.ofComponents (fun X => Comma.isoMk (Iso.refl _) (opFunctorCompOpFunctorIso.app X.right) (by
    ext t
    exact (map_reverse_reverse (X.hom t)).symm)) fun f => by
      ext
      · rfl
      · rfl

/-- Reading in the opposite, as an equivalence. -/
def flipEquivalence : Marked shape.{u} ≌ Marked shape.{u} := .mk flip flip flipIso.symm flipIso

instance : flip.{u}.IsEquivalence := flipEquivalence.isEquivalence_functor

/-- Lifting against a map read in the opposite. -/
theorem hasLiftingProperty_flip_iff {A B X Y : Marked shape.{u}} (g : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty (flip.map g) p ↔ HasLiftingProperty g (flip.map p) :=
  flipEquivalence.toAdjunction.hasLiftingProperty_iff g p

/-- A marked simplicial set in which all cells have fillers. -/
def IsFilled (X : Marked shape.{u}) : Prop :=
  ∀ (k : Cell) (f : (Cell.arrow.{u} k).left ⟶ X), ∃ l, (Cell.arrow.{u} k).hom ≫ l = f

/-- A map with the right lifting property against the cells and their opposites. -/
def Lifts {X Y : Marked shape.{u}} (p : X ⟶ Y) : Prop :=
  ∀ k : Cell, HasLiftingProperty (Cell.arrow.{u} k).hom p ∧
    HasLiftingProperty (Cell.arrow.{u} k).hom (flip.map p)

/-- A marked simplicial set with lifts over a terminal one is filled. -/
theorem isFilled_of_isTerminal {X Y : Marked shape.{u}} (hY : IsTerminal Y) (p : X ⟶ Y)
    (hp : ∀ k : Cell, HasLiftingProperty (Cell.arrow.{u} k).hom p) : IsFilled X := fun k f => by
  have := hp k
  have sq : CommSq f (Cell.arrow.{u} k).hom p (hY.from _) := ⟨hY.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left⟩

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- Every marked simplicial set embeds into one in which all cells and their opposites have
fillers. -/
theorem exists_isFilled (X : Marked shape.{u}) : ∃ (F : Marked shape.{u}) (i : X ⟶ F),
    IsFilled F ∧ IsFilled (flip.obj F) ∧
      ∀ {Y Z : Marked shape.{u}} (p : Y ⟶ Z), Lifts p → HasLiftingProperty i p := by
  let T : Marked shape.{u} := { left := (figures shape).obj Δ[0], right := Δ[0], hom := 𝟙 _ }
  have hT : IsTerminal T := IsTerminal.ofUniqueHom
    (fun A => { left := A.hom ≫ (figures shape).map (stdSimplex.isTerminalObj₀.from A.right)
                right := stdSimplex.isTerminalObj₀.from A.right })
    fun A m => by
      have h : m.right = stdSimplex.isTerminalObj₀.from A.right :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      exact CommaMorphism.ext (h ▸ m.w) h
  let Φ (b : Bool) : Marked shape.{u} ⥤ Marked shape.{u} := cond b flip (𝟭 _)
  obtain ⟨F, i, p, hi, hp, -⟩ := exists_factorization
    (fun k : Cell × Bool => (Φ k.2).map (Cell.arrow.{u} k.1).hom)
    (fun ⟨k, b⟩ => by
      cases b
      · exact inferInstanceAs (IsFinitelyPresentable.{u} (Cell.arrow.{u} k).left)
      · exact inferInstanceAs (IsFinitelyPresentable.{u} (flip.obj (Cell.arrow.{u} k).left)))
    (hT.from X)
  refine ⟨F, i, isFilled_of_isTerminal hT p fun k => ?_,
    isFilled_of_isTerminal (IsTerminal.isTerminalObj flip T hT) (flip.map p) fun k => ?_,
    fun {Y Z} q hq => hi _ ?_⟩
  · exact hp _ ⟨(k, false)⟩
  · exact (hasLiftingProperty_flip_iff _ _).1 (hp _ ⟨(k, true)⟩)
  · rintro _ _ _ ⟨⟨k, _ | _⟩⟩
    · exact (hq k).1
    · exact (hasLiftingProperty_flip_iff _ _).2 (hq k).2

end ComplementaryLemmas.StableHull

/-
Tests of the Gray category with duals of a defect theory.
-/
import Canon.DefectTQFT.Gray.Category.Sanity
import Canon.DefectTQFT.Gray.DualCategory
import Canon.DefectTQFT.Gray.DualEvaluation.Sanity
import Canon.DefectTQFT.Gray.DualOperations.Sanity
import Canon.DefectTQFT.Gray.Reading.Sanity
import Canon.Lemmas.DefectTQFT.Gray.LimitOperations
import Canon.Lemmas.Supplements.DefectGray.DualLaws
import Canon.Lemmas.Supplements.DefectGray.LimitDuals
import Canon.DefectTQFT.Gray.DualDiagram.Sanity

/-!
The operations of `T_Z` are compared with those of every choice of spheres and balls. So evaluation
and coevaluation obey both Zorro moves and triangulators are invertible. For the constant theory all
of them are the scalar one, and in the theory that colours the lines the evaluation of a line is the
canonical pairing of the colours at the two feet of its arch.

All laws of a linear Gray category with duals hold: the dagger is strict and compatible with the
products, folds and triangulators of units are identities, those of composites are given by those of
the factors, and a fold exchanged with itself untwists. Without the diagrams that have folds `T_Z`
is `T'_Z`.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open FurtherTheory.SphereValues hiding value

namespace DefectTQFT.DualCategorySanity

universe v u

variable {D : DefectData.{u} 3} {k : Type v} [Field k] {Z : DefectObj D ⥤ ModuleCat.{v} k}
  [Z.Braided] {a b c : D.reading.data.D3} {f g h : SurfaceWord D.reading.data a b}
  {p q : SurfaceWord D.reading.data b c} {X X' Y W : FoldedSequence f g}

/-- The member of a 3-morphism of `T_Z` at a sphere between its source and target. -/
def member (φ : (tZ Z).Hom₃ X X') (r : SphereDiagram FoldedLabel.glyph X X') : Z.obj r.obj :=
  (show threeMorphisms FoldedLabel.glyph Z X X' from φ).1 r

/-- The sphere that a choice of spheres and balls gives to two diagrams. -/
abbrev sphereOf (P : DualPresentation D.reading) (X X' : FoldedSequence f g) :
    SphereDiagram FoldedLabel.glyph X X' :=
  sphere P.toPresentation FoldedLabel.isLineOrFold_glyph X X'

section Presentation

variable (P : DualPresentation D.reading)

/-- A 3-morphism is determined by its member at the sphere of any choice, and every vector there is
a member. -/
theorem member_bijective :
    Function.Bijective fun φ : (tZ Z).Hom₃ X X' => member φ (sphereOf P X X') :=
  (limitEquiv FoldedLabel.isLineOrFold_glyph P.toPresentation Z X X').bijective

theorem member_id₃ (X : FoldedSequence f g) :
    member ((tZ Z).id₃ X) (sphereOf P X X) = (P.dualOperations Z).id₃ X :=
  limitEquiv_id₃ FoldedLabel.isLineOrFold_glyph P.toPresentation Z X

theorem member_comp₃ (φ : (tZ Z).Hom₃ X Y) (ψ : (tZ Z).Hom₃ Y W) :
    member ((tZ Z).comp₃ φ ψ) (sphereOf P X W) = (P.dualOperations Z).comp₃
      (member φ (sphereOf P X Y)) (member ψ (sphereOf P Y W)) :=
  limitEquiv_comp₃ FoldedLabel.isLineOrFold_glyph P.toPresentation Z φ ψ

theorem member_hcomp₃ {V V' : FoldedSequence g h} (φ : (tZ Z).Hom₃ X X') (ψ : (tZ Z).Hom₃ V V') :
    member ((tZ Z).hcomp₃ φ ψ) (sphereOf P (X.comp V) (X'.comp V')) =
      (P.dualOperations Z).hcomp₃ (member φ (sphereOf P X X')) (member ψ (sphereOf P V V')) :=
  limitEquiv_hcomp₃ FoldedLabel.isLineOrFold_glyph P.toPresentation Z φ ψ

theorem member_box₃ {V V' : FoldedSequence p q} (φ : (tZ Z).Hom₃ X X') (ψ : (tZ Z).Hom₃ V V') :
    member ((tZ Z).box₃ φ ψ) (sphereOf P (X.box V) (X'.box V')) =
      (P.dualOperations Z).box₃ (member φ (sphereOf P X X')) (member ψ (sphereOf P V V')) :=
  limitEquiv_box₃ FoldedLabel.isLineOrFold_glyph P.toPresentation Z φ ψ

theorem member_tensorator (X : FoldedSequence f g) (V : FoldedSequence p q) :
    member ((tZ Z).tensorator X V) (sphereOf P _ _) = (P.dualOperations Z).tensorator X V :=
  limitEquiv_tensorator FoldedLabel.isLineOrFold_glyph P.toPresentation Z X V

theorem member_ev (X : FoldedSequence f g) :
    member ((tZ Z).ev X) (sphereOf P (X.comp (FoldedSequence.dagger X)) .nil) =
      (P.dualOperations Z).ev X :=
  (existsUnique_ev Z X).choose_spec.1 (sphereOf P _ _) (P.evBall X) (P.evBall_isBall X)

theorem member_coev (X : FoldedSequence f g) :
    member ((tZ Z).coev X) (sphereOf P .nil (StepSequence.comp (FoldedSequence.dagger X) X)) =
      (P.dualOperations Z).coev X :=
  (existsUnique_coev Z X).choose_spec.1 (sphereOf P _ _) (P.coevBall X) (P.coevBall_isBall X)

theorem member_triangulator (f : SurfaceWord D.reading.data a b) :
    member ((tZ Z).triangulator f)
        (sphereOf P (FoldedSequence.zorro f) (FoldedSequence.straight f)) =
      (P.dualOperations Z).triangulator f :=
  (existsUnique_triangulator Z f).choose_spec.1 (sphereOf P _ _) (P.triangulatorBall f)
    (P.triangulatorBall_isBall f)

theorem member_cast (e : X = Y) (e' : X' = W) (φ : (tZ Z).Hom₃ X X') :
    member (cast (congrArg₂ (tZ Z).Hom₃ e e') φ) (sphereOf P Y W) =
      cast (congrArg₂ (P.dualOperations Z).Hom₃ e e') (member φ (sphereOf P X X')) := by
  subst e e'
  rfl

end Presentation

/-- The Zorro move: a coevaluation beside `X` followed by an evaluation beside `X` is the identity
of `X`, after reassociating and dropping the identity 2-morphisms. -/
theorem zorro_move (X : FoldedSequence f g)
    (e : StepSequence.comp (StepSequence.comp X (FoldedSequence.dagger X)) X =
      StepSequence.comp X (StepSequence.comp (FoldedSequence.dagger X) X))
    (e₀ : StepSequence.comp X .nil = X) (e₁ : StepSequence.comp .nil X = X) :
    cast (congrArg₂ (tZ Z).Hom₃ e₀ e₁) ((tZ Z).comp₃ ((tZ Z).hcomp₃ ((tZ Z).id₃ X) ((tZ Z).coev X))
      (cast (congrArg₂ (tZ Z).Hom₃ e rfl) ((tZ Z).hcomp₃ ((tZ Z).ev X) ((tZ Z).id₃ X)))) =
        (tZ Z).id₃ X := by
  obtain ⟨P⟩ := nonempty_dualPresentation D.reading
  refine (member_bijective P).1 ?_
  refine (member_cast P e₀ e₁ _).trans (Eq.trans ?_ (member_id₃ P X).symm)
  refine (congrArg (cast _) ?_).trans (DualEvaluationSanity.zorro_move P Z X e e₀ e₁)
  refine (member_comp₃ P _ _).trans ?_
  refine congrArg₂ (fun x y => (P.dualOperations Z).comp₃ x y) ?_ ?_
  · refine (member_hcomp₃ P _ _).trans ?_
    exact congrArg₂ (fun x y => (P.dualOperations Z).hcomp₃ x y) (member_id₃ P X) (member_coev P X)
  · refine (member_cast P e rfl _).trans (congrArg (cast _) ?_)
    refine (member_hcomp₃ P _ _).trans ?_
    exact congrArg₂ (fun x y => (P.dualOperations Z).hcomp₃ x y) (member_ev P X) (member_id₃ P X)

/-- The other Zorro move, of the dagger. -/
theorem zorro_move_dagger (X : FoldedSequence f g)
    (e : StepSequence.comp (FoldedSequence.dagger X)
        (StepSequence.comp X (FoldedSequence.dagger X)) =
      StepSequence.comp (StepSequence.comp (FoldedSequence.dagger X) X) (FoldedSequence.dagger X))
    (e₀ : StepSequence.comp .nil (FoldedSequence.dagger X) = FoldedSequence.dagger X)
    (e₁ : StepSequence.comp (FoldedSequence.dagger X) .nil = FoldedSequence.dagger X) :
    cast (congrArg₂ (tZ Z).Hom₃ e₀ e₁)
      ((tZ Z).comp₃ ((tZ Z).hcomp₃ ((tZ Z).coev X) ((tZ Z).id₃ ((tZ Z).dagger X)))
        (cast (congrArg₂ (tZ Z).Hom₃ e rfl)
          ((tZ Z).hcomp₃ ((tZ Z).id₃ ((tZ Z).dagger X)) ((tZ Z).ev X)))) =
      (tZ Z).id₃ ((tZ Z).dagger X) := by
  obtain ⟨P⟩ := nonempty_dualPresentation D.reading
  refine (member_bijective P).1 ?_
  refine (member_cast P e₀ e₁ _).trans (Eq.trans ?_ (member_id₃ P (FoldedSequence.dagger X)).symm)
  refine (congrArg (cast _) ?_).trans (DualEvaluationSanity.zorro_move_dagger P Z X e e₀ e₁)
  refine (member_comp₃ P _ _).trans ?_
  refine congrArg₂ (fun x y => (P.dualOperations Z).comp₃ x y) ?_ ?_
  · refine (member_hcomp₃ P _ _).trans ?_
    exact congrArg₂ (fun x y => (P.dualOperations Z).hcomp₃ x y) (member_coev P X)
      (member_id₃ P (FoldedSequence.dagger X))
  · refine (member_cast P e rfl _).trans (congrArg (cast _) ?_)
    refine (member_hcomp₃ P _ _).trans ?_
    exact congrArg₂ (fun x y => (P.dualOperations Z).hcomp₃ x y)
      (member_id₃ P (FoldedSequence.dagger X)) (member_ev P X)

/-- The triangulator is invertible: what pulls the Z straight can be undone. -/
theorem triangulator_invertible (f : SurfaceWord D.reading.data a b) :
    ∃ φ : (tZ Z).Hom₃ ((tZ Z).straight f) ((tZ Z).zorro f),
      (tZ Z).comp₃ ((tZ Z).triangulator f) φ = (tZ Z).id₃ ((tZ Z).zorro f) ∧
        (tZ Z).comp₃ φ ((tZ Z).triangulator f) = (tZ Z).id₃ ((tZ Z).straight f) := by
  obtain ⟨P⟩ := nonempty_dualPresentation D.reading
  obtain ⟨x, h, h'⟩ := DualEvaluationSanity.triangulator_invertible P Z f
  obtain ⟨φ, hφ⟩ : ∃ φ : (tZ Z).Hom₃ (FoldedSequence.straight f) (FoldedSequence.zorro f),
      member φ (sphereOf P _ _) = x := (member_bijective P).2 x
  refine ⟨φ, (member_bijective P).1 ?_, (member_bijective P).1 ?_⟩
  · refine (member_comp₃ P _ _).trans (Eq.trans ?_ (member_id₃ P (FoldedSequence.zorro f)).symm)
    exact (congrArg₂ (fun x y => (P.dualOperations Z).comp₃ x y) (member_triangulator P f)
      hφ).trans h
  · refine (member_comp₃ P _ _).trans (Eq.trans ?_ (member_id₃ P (FoldedSequence.straight f)).symm)
    exact (congrArg₂ (fun x y => (P.dualOperations Z).comp₃ x y) hφ
      (member_triangulator P f)).trans h'

/-- In the constant theory evaluation, coevaluation and triangulator are the scalar one, at every
sphere. -/
theorem constant_theory (X : FoldedSequence f g) :
    (∀ r, member ((tZ (ConstantTheory.theory D k)).ev X) r = (1 : k)) ∧
      (∀ r, member ((tZ (ConstantTheory.theory D k)).coev X) r = (1 : k)) ∧
      ∀ r, member ((tZ (ConstantTheory.theory D k)).triangulator f) r = (1 : k) := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
  · obtain ⟨V, hV⟩ := FurtherTheory.BallExistence.arch r.chart
    exact ((existsUnique_ev _ X).choose_spec.1 r V hV).trans (ConstantTheory.map_ε V.toHom)
  · obtain ⟨V, hV⟩ := FurtherTheory.BallExistence.valley r.chart
    exact ((existsUnique_coev _ X).choose_spec.1 r V hV).trans (ConstantTheory.map_ε V.toHom)
  · obtain ⟨V, hV⟩ := FurtherTheory.BallExistence.straightening r.chart
    exact ((existsUnique_triangulator _ f).choose_spec.1 r V hV).trans
      (ConstantTheory.map_ε V.toHom)

/-- Sharp reads a list of surfaces backwards and flips the orientations. It is an involution that
reverses composites and fixes units. -/
theorem sharp_laws (f : SurfaceWord D.reading.data a b) (p : SurfaceWord D.reading.data b c) :
    ((tZ Z).sharp f).letters = (f.letters.map fun x => (x.1, -x.2)).reverse ∧
      (tZ Z).sharp ((tZ Z).sharp f) = f ∧
      (tZ Z).sharp ((tZ Z).comp₁ f p) = (tZ Z).comp₁ ((tZ Z).sharp p) ((tZ Z).sharp f) ∧
      (tZ Z).sharp ((tZ Z).id₁ a) = (tZ Z).id₁ a :=
  ⟨rfl, SurfaceWord.reverse_reverse f, SurfaceWord.reverse_comp f p, rfl⟩

/-- Turning a cell round twice gives it back. The dual of one line is one line with the same label
and the opposite orientation. -/
theorem dagger_laws (X : FoldedSequence f g) (s : Step FoldedLabel f g)
    (l : LineVertex s.src s.tgt) (h : s.gen = .inl (.inl l)) :
    (tZ Z).dagger ((tZ Z).dagger X) = X ∧
      StepSequence.gens (G := FoldedLabel) ((tZ Z).dagger (StepSequence.single s)) =
        [⟨(s.start, s.finish), s.tgt, s.src, .inl (.inr l)⟩] := by
  obtain ⟨P⟩ := nonempty_dualPresentation D.reading
  exact ⟨FoldedSequence.dagger_dagger X, DualEvaluationSanity.dagger_line P Z s l h⟩

/-- The fold of a single surface is one bend, born from the empty word, and its Z has two bends, one
opened and one closed. The triangulator leads from this Z to the identity of the surface. -/
theorem fold_single (x : D.Label 2 × ℤˣ) :
    let w := SurfaceWord.single (D := D.reading.data) x
    (StepSequence.gens (G := FoldedLabel) ((tZ Z).fold w)).map
        (fun e => (e.2.1.letters, e.2.2.1.letters)) = [([], [(x.1, -x.2), x])] ∧
      (StepSequence.gens (G := FoldedLabel) ((tZ Z).zorro w)).map
        (fun e => (e.2.1.letters.length, e.2.2.1.letters.length)) = [(0, 2), (2, 0)] ∧
      HEq ((tZ Z).straight w) ((tZ Z).id₂ w) := by
  obtain ⟨P⟩ := nonempty_dualPresentation D.reading
  exact ⟨rfl, DualEvaluationSanity.zorro_single P Z x, DualEvaluationSanity.straight_heq_id P Z⟩

/-- A 3-morphism between equal cells is an identity if its member at some sphere is. -/
theorem heq_id₃ (P : DualPresentation D.reading) (e : X = X') (φ : (tZ Z).Hom₃ X X')
    (h : HEq (member φ (sphereOf P X X')) ((P.dualOperations Z).id₃ X')) :
    HEq φ ((tZ Z).id₃ X') := by
  subst e
  exact heq_of_eq ((member_bijective P).1 ((eq_of_heq h).trans (member_id₃ P X).symm))

/-- The fold and the triangulator of a unit are identities. In the fold of a composite the fold of
the first factor is born inside that of the second. -/
theorem fold_laws (f : SurfaceWord D.reading.data a b) (p : SurfaceWord D.reading.data b c) :
    (tZ Z).fold ((tZ Z).id₁ a) = (tZ Z).id₂ ((tZ Z).id₁ a) ∧
      HEq ((tZ Z).triangulator ((tZ Z).id₁ a)) ((tZ Z).id₃ ((tZ Z).straight ((tZ Z).id₁ a))) ∧
      HEq ((tZ Z).fold ((tZ Z).comp₁ f p)) ((tZ Z).comp₂ ((tZ Z).fold p)
        ((tZ Z).box₂ ((tZ Z).id₂ ((tZ Z).sharp p))
          ((tZ Z).box₂ ((tZ Z).fold f) ((tZ Z).id₂ p)))) := by
  obtain ⟨P⟩ := nonempty_dualPresentation D.reading
  refine ⟨rfl, heq_id₃ P (DualDiagramSanity.zorro_id a) _ ?_, ?_⟩
  · have h : HEq ((P.dualOperations Z).triangulator (SurfaceWord.id (D := D.reading.data) a))
        ((P.dualOperations Z).id₃ (FoldedSequence.straight (SurfaceWord.id a))) :=
      heq_of_eq (DualEvaluationSanity.triangulator_id P Z a)
    exact (heq_of_eq (member_triangulator P (SurfaceWord.id a))).trans h
  · exact (DualDiagramSanity.coev_comp f p).trans
      (heq_of_eq (congrArg (StepSequence.comp _) (StepSequence.nil_comp _).symm))

section Colours

open ColourModel FurtherTheory.DefectColours StratifiedComplex

/-- In the theory that colours the lines by the elements of a finite set the evaluation of a line is
the canonical pairing of the colours at the two feet of its arch: one if they agree and zero
otherwise. -/
theorem colour_ev_line {Γ : Type} [Inhabited Γ] [Finite Γ] {K : Type} [Field K]
    (P : DualPresentation D.reading) (s : Step FoldedLabel f g) {l : D.Label 1} {σ : ℤˣ}
    (hl : FoldedLabel.glyph s.gen = .line l σ) :
    let X := StepSequence.single (G := FoldedLabel) s
    let S := sphereOf P (X.comp (FoldedSequence.dagger X)) .nil
    ∃ v v' : ℕ, v ≠ v' ∧ (∀ u, IsLow S.obj.complex {u} ↔ u = v ∨ u = v') ∧
      ∀ θ : State S.obj Γ, open Classical in
        coeff (N := S.obj) (member ((tZ (colours D Γ K)).ev X) S) θ =
          if θ.toFun v = θ.toFun v' then 1 else 0 := by
  intro X S
  rw [show member ((tZ (colours D Γ K)).ev X) S = _ from member_ev P X]
  exact DualEvaluationSanity.colour_ev_line P s hl

/-- On the data of three walls around a line such a line occurs: the evaluation has the
coefficient one at some state of the colours `true` and `false` and zero at another. -/
theorem exists_colour_example :
    ∃ (a : ThreeWalls.data.reading.data.D3) (g : SurfaceWord ThreeWalls.data.reading.data a a)
      (X : FoldedSequence (SurfaceWord.id (D := ThreeWalls.data.reading.data) a) g)
      (r : SphereDiagram FoldedLabel.glyph (X.comp (FoldedSequence.dagger X)) .nil)
      (θ θ' : State r.obj Bool),
      let e := member ((tZ (colours ThreeWalls.data Bool ℚ)).ev X) r
      coeff (N := r.obj) e θ = 1 ∧ coeff (N := r.obj) e θ' = 0 := by
  obtain ⟨A, P, a, g, X, θ, θ', h, h'⟩ := DualEvaluationSanity.exists_colour_example
  obtain rfl : A = ThreeWalls.data.reading := by
    obtain ⟨B, hB⟩ := GrayReadingSanity.existsUnique_reading ThreeWalls.data
    exact (hB A).trans (hB _).symm
  refine ⟨a, g, X, sphereOf P _ _, θ, θ', ?_⟩
  rw [member_ev P X]
  exact ⟨h, h'⟩

end Colours

end DefectTQFT.DualCategorySanity

namespace Supplements.DualCategorySanity

open DefectTQFT

universe v u

variable {D : DefectTQFT.DefectData.{u} 3} {k : Type v} [Field k]
  (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Braided]

section Laws

open DualOperationsSanity

variable {a b c : (tZ Z).Obj}

/-- `T_Z` obeys all laws of a linear Gray category with duals. The laws for duals follow one by
one. -/
theorem isLinearGrayCategoryWithDuals : (tZ Z).IsLinearGrayCategoryWithDuals :=
  DefectGray.isLinearGrayCategoryWithDuals_dualOperationsOf
    (fun X => (existsUnique_ev Z X).choose_spec.1) (fun X => (existsUnique_coev Z X).choose_spec.1)
    fun f => (existsUnique_triangulator Z f).choose_spec.1

variable {Z}

/-- The dagger fixes identities, reverses composites and commutes with composing a 2-morphism with
a 1-morphism on either side. -/
theorem dagger_strict {f g h : (tZ Z).Hom₁ a b} (X : (tZ Z).Hom₂ f g) (Y : (tZ Z).Hom₂ g h)
    {p q : (tZ Z).Hom₁ b c} (V : (tZ Z).Hom₂ p q) :
    ((tZ Z).dagger ((tZ Z).id₂ f) = (tZ Z).id₂ f ∧
      (tZ Z).dagger ((tZ Z).comp₂ X Y) = (tZ Z).comp₂ ((tZ Z).dagger Y) ((tZ Z).dagger X)) ∧
      (tZ Z).dagger ((tZ Z).box₂ X ((tZ Z).id₂ p)) =
        (tZ Z).box₂ ((tZ Z).dagger X) ((tZ Z).id₂ p) ∧
      (tZ Z).dagger ((tZ Z).box₂ ((tZ Z).id₂ f) V) =
        (tZ Z).box₂ ((tZ Z).id₂ f) ((tZ Z).dagger V) :=
  ⟨dagger_functorial (isLinearGrayCategoryWithDuals Z) X Y,
    dagger_whiskering (isLinearGrayCategoryWithDuals Z) X V⟩

/-- Every 3-morphism has a dual, to which it leads through the coevaluations, and the dual of the
dual is the 3-morphism itself. -/
theorem dual_dual {f g : (tZ Z).Hom₁ a b} {X Y : (tZ Z).Hom₂ f g} (φ : (tZ Z).Hom₃ X Y) :
    ∃ (ψ : (tZ Z).Hom₃ ((tZ Z).dagger Y) ((tZ Z).dagger X))
      (φ' : (tZ Z).Hom₃ ((tZ Z).dagger ((tZ Z).dagger X)) ((tZ Z).dagger ((tZ Z).dagger Y))),
      HEq φ' φ ∧
      (tZ Z).comp₃ ((tZ Z).coev X) ((tZ Z).hcomp₃ ((tZ Z).id₃ _) φ) =
        (tZ Z).comp₃ ((tZ Z).coev Y) ((tZ Z).hcomp₃ ψ ((tZ Z).id₃ _)) ∧
      (tZ Z).comp₃ ((tZ Z).coev ((tZ Z).dagger Y)) ((tZ Z).hcomp₃ ((tZ Z).id₃ _) ψ) =
        (tZ Z).comp₃ ((tZ Z).coev ((tZ Z).dagger X)) ((tZ Z).hcomp₃ φ' ((tZ Z).id₃ _)) := by
  obtain ⟨hO, h, -⟩ := isLinearGrayCategoryWithDuals_iff_axioms.1 (isLinearGrayCategoryWithDuals Z)
  obtain ⟨ψ, h₁, h₂⟩ := h.slide φ
  exact ⟨ψ, _, (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _), h₁, h₂⟩

/-- The fold of a unit is the identity. The fold of a composite is the fold of the second factor,
followed by that of the first between the second factor and its dual. -/
theorem fold_laws (f : (tZ Z).Hom₁ a b) (g : (tZ Z).Hom₁ b c)
    {X : (tZ Z).Hom₂ ((tZ Z).comp₁ ((tZ Z).sharp g) g)
      ((tZ Z).comp₁ ((tZ Z).sharp g) ((tZ Z).comp₁ ((tZ Z).comp₁ ((tZ Z).sharp f) f) g))}
    (hX : HEq X ((tZ Z).box₂ ((tZ Z).id₂ ((tZ Z).sharp g))
      ((tZ Z).box₂ ((tZ Z).fold f) ((tZ Z).id₂ g)))) :
    HEq ((tZ Z).fold ((tZ Z).id₁ a)) ((tZ Z).id₂ ((tZ Z).id₁ a)) ∧
      HEq ((tZ Z).fold ((tZ Z).comp₁ f g)) ((tZ Z).comp₂ ((tZ Z).fold g) X) :=
  ⟨fold_unit (isLinearGrayCategoryWithDuals Z) a,
    DualOperationsSanity.fold_comp (isLinearGrayCategoryWithDuals Z) f g hX⟩

/-- The triangulator of a unit is the identity. -/
theorem triangulator_unit (a : (tZ Z).Obj) :
    HEq ((tZ Z).triangulator ((tZ Z).id₁ a)) ((tZ Z).id₃ ((tZ Z).id₂ ((tZ Z).id₁ a))) := by
  obtain ⟨_, _, h⟩ := isLinearGrayCategoryWithDuals_iff_axioms.1 (isLinearGrayCategoryWithDuals Z)
  exact h.triangulator_id a

/-- The triangulator of a composite. Let `σ`, `τ` and `ω` be the triangulators of `f`, `g` and
their composite, each leading from a Z to an identity. Exchanging the two inner folds is a
3-morphism `χ` from the Zs of `g` and `f` in a row to the Z of the composite, and `χ` followed by
`ω` is the composite of `τ` and `σ`. -/
theorem triangulator_comp (f : (tZ Z).Hom₁ a b) (g : (tZ Z).Hom₁ b c) :
    let O := tZ Z
    ∃ (S : O.Hom₂ f f) (σ : O.Hom₃ S (O.id₂ f)) (T : O.Hom₂ g g) (τ : O.Hom₃ T (O.id₂ g))
      (W : O.Hom₂ (O.comp₁ f g) (O.comp₁ f g)) (ω : O.Hom₃ W (O.id₂ (O.comp₁ f g)))
      (A : O.Hom₂ (O.comp₁ f g)
        (O.comp₁ (O.comp₁ f (O.comp₁ (O.sharp (O.sharp g)) (O.sharp g))) (O.comp₁ (O.id₁ b) g)))
      (C : O.Hom₂ (O.comp₁ (O.comp₁ f (O.id₁ b)) (O.comp₁ (O.comp₁ (O.sharp f) f) g))
        (O.comp₁ f g))
      (χ : O.Hom₃ (O.comp₂ (O.box₂ (O.id₂ f) T) (O.box₂ S (O.id₂ g))) W),
      (HEq S (O.zorro f) ∧ HEq σ (O.triangulator f)) ∧
      (HEq T (O.zorro g) ∧ HEq τ (O.triangulator g)) ∧
      (HEq W (O.zorro (O.comp₁ f g)) ∧ HEq ω (O.triangulator (O.comp₁ f g))) ∧
      HEq A (O.box₂ (O.id₂ (O.comp₁ f g)) (O.fold g)) ∧
      HEq C (O.box₂ (O.dagger (O.fold (O.sharp f))) (O.id₂ (O.comp₁ f g))) ∧
      HEq χ (O.hcomp₃ (O.id₃ A) (O.hcomp₃ (O.tensorator
        (O.box₂ (O.id₂ f) (O.dagger (O.fold (O.sharp g)))) (O.box₂ (O.fold f) (O.id₂ g)))
          (O.id₃ C))) ∧
      HEq (O.comp₃ χ ω) (O.hcomp₃ (O.box₃ (O.id₃ (O.id₂ f)) τ) (O.box₃ σ (O.id₃ (O.id₂ g)))) :=
  Supplements.DefectGray.triangulator_comp (isLinearGrayCategoryWithDuals Z) f g

/-- The untwisting of a fold. Let `σ` and `τ` be the triangulators of `f` and of its dual, and
`τ'` the dual of `τ`. Exchanging the fold of `f` with itself and closing the inner sides is pulling
a Z in one leg of the fold straight by `σ` and then bending the other leg by `τ'`. -/
theorem untwist (f : (tZ Z).Hom₁ a b) :
    let O := tZ Z
    ∃ (S : O.Hom₂ f f) (σ : O.Hom₃ S (O.id₂ f)) (T : O.Hom₂ (O.sharp f) (O.sharp f))
      (τ : O.Hom₃ T (O.id₂ (O.sharp f))) (τ' : O.Hom₃ (O.id₂ (O.sharp f)) (O.dagger T))
      (C : O.Hom₂ (O.comp₁ (O.comp₁ (O.sharp f) f) (O.comp₁ (O.sharp f) f))
        (O.comp₁ (O.sharp f) f)),
      (HEq S (O.zorro f) ∧ HEq σ (O.triangulator f)) ∧
      (HEq T (O.zorro (O.sharp f)) ∧ HEq τ (O.triangulator (O.sharp f))) ∧
      HEq τ' (O.comp₃ (O.coev T) (O.hcomp₃ (O.id₃ (O.dagger T)) τ)) ∧
      HEq C (O.box₂ (O.id₂ (O.sharp f)) (O.box₂ (O.dagger (O.fold (O.sharp f))) (O.id₂ f))) ∧
      HEq (O.hcomp₃ (O.tensorator (O.fold f) (O.fold f)) (O.id₃ C))
        (O.hcomp₃ (O.id₃ (O.fold f)) (O.comp₃ (O.box₃ (O.id₃ (O.id₂ (O.sharp f))) σ)
          (O.box₃ τ' (O.id₃ (O.id₂ f))))) :=
  DefectGray.untwist (isLinearGrayCategoryWithDuals Z) f

end Laws

section Unfolded

open GrayCategorySanity
open DefectTQFT.GrayCategorySanity (mapGen Line)

variable {a b c : D.reading.data.D3} {f g h : SurfaceWord D.reading.data a b}
  {p q : SurfaceWord D.reading.data b c}

/-- The lines of `T'_Z` among the steps of `T_Z`: a line that points down is a vertex, one that
points up is a vertex turned round. -/
def ofLine {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d}
    (l : Line Set.univ src tgt) : FoldedLabel src tgt :=
  if h : l.1.sign = 1 then .inl (.inr ⟨l.1.label, l.1.fold_eq.trans (if_pos h)⟩)
  else .inl (.inl ⟨l.1.label, l.1.fold_eq.trans (if_neg h)⟩)

theorem glyph_ofLine {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d}
    (l : Line Set.univ src tgt) :
    FoldedLabel.glyph (ofLine l) = LineLabel.glyphOn Set.univ l := by
  obtain ⟨⟨x, σ, h⟩, -⟩ := l
  obtain rfl | rfl := Int.units_eq_one_or σ <;> rfl

theorem range_ofLine {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d}
    (x : FoldedLabel src tgt) : x ∈ Set.range (ofLine (src := src) (tgt := tgt)) ↔ x.isLeft := by
  constructor
  · rintro ⟨⟨⟨x, σ, h⟩, -⟩, rfl⟩
    obtain rfl | rfl := Int.units_eq_one_or σ <;> rfl
  · rintro h
    obtain (v | v) | x := x
    · exact ⟨⟨⟨v.label, -1, v.fold_eq.trans (if_neg (by decide)).symm⟩, trivial⟩, rfl⟩
    · exact ⟨⟨⟨v.label, 1, v.fold_eq⟩, trivial⟩, rfl⟩
    · cases h

theorem ofLine_injective {c d : D.reading.data.D3} {src tgt : SurfaceWord D.reading.data c d} :
    Function.Injective (ofLine (src := src) (tgt := tgt)) := by
  rintro ⟨⟨x, σ, h⟩, _⟩ ⟨⟨y, τ, h'⟩, _⟩ e
  have e' := congrArg (fun x : FoldedLabel src tgt => FoldedLabel.glyph (A := D.reading) x) e
  change FoldedLabel.glyph _ = FoldedLabel.glyph _ at e'
  rw [glyph_ofLine, glyph_ofLine] at e'
  obtain ⟨rfl, rfl⟩ := Mark.line.inj e'
  rfl

/-- A 2-morphism of `T'_Z` is one of `T_Z`. -/
def unfolded (X : StepSequence (Line Set.univ) f g) : FoldedSequence f g :=
  mapGen (G := Line Set.univ) (H := FoldedLabel) ofLine X

theorem unfolded_injective : Function.Injective
    (unfolded : (tPrime (Z := Z)).Hom₂ f g → (tZ Z).Hom₂ f g) :=
  mapGen_injective _ fun h => ofLine_injective h

/-- These are the diagrams without folds. -/
theorem exists_unfolded_eq_iff (W : (tZ Z).Hom₂ f g) :
    (∃ X : (tPrime (Z := Z)).Hom₂ f g, unfolded X = W) ↔
      ∀ t ∈ StepSequence.gens (G := FoldedLabel) W, t.2.2.2.isLeft :=
  (exists_mapGen_eq_iff (G := Line Set.univ) (H := FoldedLabel) _ W).trans <|
    forall₂_congr fun t _ => range_ofLine t.2.2.2

/-- The 3-morphisms of `T_Z` between diagrams without folds are those of `T'_Z`. -/
def unfoldedEquiv {X X' : StepSequence (Line Set.univ) f g} {W W' : FoldedSequence f g}
    (e : unfolded X = W) (e' : unfolded X' = W') :
    threeMorphisms FoldedLabel.glyph Z W W' ≃ₗ[k]
      threeMorphisms (LineLabel.glyphOn Set.univ) Z X X' :=
  mapEquiv (G := Line Set.univ) (H := FoldedLabel) ofLine
    (LineLabel.isLineOrFold_glyphOn Set.univ) FoldedLabel.isLineOrFold_glyph glyph_ofLine Z e e'

/-- As a Gray category `T_Z` extends `T'_Z` by the diagrams with folds: between diagrams without
folds the identities, the three compositions and the tensorators are those of `T'_Z`. -/
theorem unfolded_operations {X X' X₁ : StepSequence (Line Set.univ) f g}
    {Y Y' : StepSequence (Line Set.univ) g h} {V V' : StepSequence (Line Set.univ) p q}
    (φ : (tZ Z).Hom₃ (unfolded X) (unfolded X')) (φ' : (tZ Z).Hom₃ (unfolded X') (unfolded X₁))
    (ψ : (tZ Z).Hom₃ (unfolded Y) (unfolded Y')) (χ : (tZ Z).Hom₃ (unfolded V) (unfolded V')) :
    (unfoldedEquiv Z rfl rfl ((tZ Z).id₃ (unfolded X)) = (tPrime (Z := Z)).id₃ X ∧
      unfoldedEquiv Z rfl rfl ((tZ Z).comp₃ φ φ') =
        (tPrime (Z := Z)).comp₃ (unfoldedEquiv Z rfl rfl φ) (unfoldedEquiv Z rfl rfl φ') ∧
      unfoldedEquiv Z (mapGen_comp _ X Y) (mapGen_comp _ X' Y') ((tZ Z).hcomp₃ φ ψ) =
        (tPrime (Z := Z)).hcomp₃ (unfoldedEquiv Z rfl rfl φ) (unfoldedEquiv Z rfl rfl ψ) ∧
      unfoldedEquiv Z (mapGen_box _ X V) (mapGen_box _ X' V') ((tZ Z).box₃ φ χ) =
        (tPrime (Z := Z)).box₃ (unfoldedEquiv Z rfl rfl φ) (unfoldedEquiv Z rfl rfl χ)) ∧
      unfoldedEquiv Z (mapGen_comp_box _ X .nil .nil V) (mapGen_comp_box _ .nil V X .nil)
          ((tZ Z).tensorator (unfolded X) (unfolded V)) = (tPrime (Z := Z)).tensorator X V :=
  have hγ : (LineLabel.glyphOn (A := D.reading) Set.univ).IsLineOrFold :=
    LineLabel.isLineOrFold_glyphOn Set.univ
  have hη : (FoldedLabel.glyph (A := D.reading)).IsLineOrFold := FoldedLabel.isLineOrFold_glyph
  ⟨mapEquiv_operations ofLine hγ hη glyph_ofLine Z φ φ' ψ χ,
    mapEquiv_tensorator ofLine hγ hη glyph_ofLine Z X V⟩

end Unfolded

end Supplements.DualCategorySanity

end

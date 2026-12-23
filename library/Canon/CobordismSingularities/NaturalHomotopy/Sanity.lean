import Canon.CobordismSingularities.NaturalHomotopy
import Canon.HigherCat.HomotopyClass
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Tests for homotopic maps of diagrams

* Homotopic maps have homotopic components, and over a discrete shape the converse holds: for
  one space the notion is homotopy of maps of simplicial sets.
* It is an equivalence relation kept by composition on either side.
* Example: in the interval the two constant maps from a point are homotopic, in either order.
* Non-example: two maps of parallel pairs whose components are homotopic, one after the other,
  but not naturally: the two ends of an interval that a parallel pair of maps glues only at its
  ends.
-/

namespace CobordismSingularities.NaturalHomotopySanity

universe u v w

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

variable {D : Type w} [Category.{v} D] {A B C : D ⥤ SSet.{u}}

/-- Homotopic maps of diagrams have homotopic components. -/
theorem component {f g : A ⟶ B} (h : AreNaturallyHomotopic f g) (d : D) :
    HigherCat.HomotopyClass.mk (f.app d) = HigherCat.HomotopyClass.mk (g.app d) := by
  induction h with
  | rel f g hfg =>
    obtain ⟨H, -⟩ := hfg
    exact Quot.sound ⟨H d⟩
  | refl f => rfl
  | symm f g _ ih => exact ih.symm
  | trans f g k _ _ ih ih' => exact ih.trans ih'

/-- Homotopy is an equivalence relation. -/
theorem equivalence : Equivalence (AreNaturallyHomotopic (A := A) (B := B)) :=
  Relation.EqvGen.is_equivalence _

/-- For one space the notion is homotopy of maps of simplicial sets. -/
theorem iff_homotopyClass {A B : Discrete PUnit.{1} ⥤ SSet.{u}} (f g : A ⟶ B) :
    AreNaturallyHomotopic f g ↔
      HigherCat.HomotopyClass.mk (f.app ⟨⟨⟩⟩) = HigherCat.HomotopyClass.mk (g.app ⟨⟨⟩⟩) := by
  refine ⟨fun h => component h _, fun h => ?_⟩
  let lift : (A.obj ⟨⟨⟩⟩ ⟶ B.obj ⟨⟨⟩⟩) → (A ⟶ B) := fun a => Discrete.natTrans fun _ => a
  have key : ∀ a b, Relation.EqvGen (fun a b => Nonempty (SSet.Homotopy a b)) a b →
      AreNaturallyHomotopic (lift a) (lift b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨H⟩ := hab
      refine .rel _ _ ⟨fun _ => H, fun d d' e => ?_⟩
      obtain rfl : d = d' := Subsingleton.elim _ _
      obtain rfl : e = 𝟙 d := Subsingleton.elim _ _
      simp only [CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp,
        Category.comp_id]
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'
  have e : ∀ a : A ⟶ B, lift (a.app ⟨⟨⟩⟩) = a := fun a => NatTrans.ext (funext fun ⟨⟨⟩⟩ => rfl)
  have h' := key _ _ (Quot.eqvGen_exact h)
  rwa [e, e] at h'

/-- Composition before homotopic maps keeps them homotopic. -/
theorem precomp (k : C ⟶ A) {f g : A ⟶ B} (h : AreNaturallyHomotopic f g) :
    AreNaturallyHomotopic (k ≫ f) (k ≫ g) := by
  induction h with
  | rel f g hfg =>
    obtain ⟨H, hH⟩ := hfg
    refine .rel _ _ ⟨fun d => HigherCat.homotopyPrecomp (k.app d) (H d), fun d d' a => ?_⟩
    show C.map a ▷ Δ[1] ≫ k.app d' ▷ Δ[1] ≫ (H d').h = (k.app d ▷ Δ[1] ≫ (H d).h) ≫ B.map a
    rw [← comp_whiskerRight_assoc, k.naturality, comp_whiskerRight_assoc, hH, Category.assoc]
  | refl f => exact .refl _
  | symm f g _ ih => exact .symm _ _ ih
  | trans f g l _ _ ih ih' => exact .trans _ _ _ ih ih'

/-! ### The interval -/

/-- The diagram of one space. -/
abbrev single (X : SSet.{u}) : Discrete PUnit.{1} ⥤ SSet.{u} := Discrete.functor fun _ => X

/-- The point `i` of the interval. -/
abbrev endPoint (i : Fin 2) : single Δ[0] ⟶ single.{u} Δ[1] :=
  Discrete.natTrans fun _ => SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)

/-- **Example.**  The two ends of the interval are homotopic maps of the point, in either
order. -/
theorem endPoint_homotopic :
    AreNaturallyHomotopic (endPoint.{u} 1) (endPoint 0) := by
  refine .symm _ _ (.rel _ _ ⟨fun _ =>
    { h := SemiCartesianMonoidalCategory.snd _ _, h₀ := rfl, h₁ := rfl,
      rel := ?_ }, fun d d' a => ?_⟩)
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · obtain rfl : d = d' := Subsingleton.elim _ _
    obtain rfl : a = 𝟙 d := Subsingleton.elim _ _
    simp

/-! ### A parallel pair -/

/-- The simplicial set whose simplices are the Boolean matrices indexed by their vertices. -/
def matrices : SSet.{0} where
  obj m := Fin (m.unop.len + 1) → Fin (m.unop.len + 1) → Bool
  map g := ↾fun x i j => x (g.unop.toOrderHom i) (g.unop.toOrderHom j)

/-- Every simplex of the interval to the zero matrix. -/
def flat : (Δ[1] : SSet.{0}) ⟶ matrices where
  app _ := ↾fun _ _ _ => false
  naturality _ _ _ := rfl

/-- A simplex of the interval to the matrix of the pairs of vertices that it separates. -/
def separated : (Δ[1] : SSet.{0}) ⟶ matrices where
  app _ := ↾fun x i j =>
    decide (SSet.stdSimplex.asOrderHom x i ≠ SSet.stdSimplex.asOrderHom x j)
  naturality _ _ _ := rfl

/-- The point as a parallel pair. -/
abbrev pointPair : WalkingParallelPair ⥤ SSet.{0} := parallelPair (𝟙 Δ[0]) (𝟙 Δ[0])

/-- The interval over the matrices. -/
abbrev intervalPair : WalkingParallelPair ⥤ SSet.{0} := parallelPair flat separated

/-- The end `i` of the interval, as a map of parallel pairs: both maps send it to zero. -/
noncomputable def pairEnd (i : Fin 2) : pointPair ⟶ intervalPair :=
  parallelPairHom _ _ _ _ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
    (SSet.const (fun _ _ => false))
    (by ext m x; rfl)
    (by
      ext m x
      funext a b
      exact (decide_eq_false fun h => h rfl).symm)

/-- The components of the two ends are homotopic. -/
theorem pairEnd_component (d : WalkingParallelPair) :
    HigherCat.HomotopyClass.mk ((pairEnd 0).app d) = HigherCat.HomotopyClass.mk ((pairEnd 1).app d) := by
  cases d
  · refine Quot.sound ⟨{ h := SemiCartesianMonoidalCategory.snd _ _, h₀ := rfl, h₁ := rfl, rel := ?_ }⟩
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · rfl

/-- **Non-example.**  The two ends are not naturally homotopic. -/
theorem not_pairEnd_homotopic : ¬ AreNaturallyHomotopic (pairEnd 0) (pairEnd 1) := by
  let pt : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let place : (pointPair ⟶ intervalPair) → Fin 2 := fun f =>
    SSet.stdSimplex.obj₀Equiv ((f.app WalkingParallelPair.zero).app (op ⦋0⦌) pt)
  have key : ∀ {f g}, AreNaturallyHomotopic f g → place f = place g := by
    intro f g h
    induction h with
    | rel f g hfg =>
      obtain ⟨H, hH⟩ := hfg
      let hz : (Δ[0] ⊗ Δ[1] : SSet.{0}) ⟶ Δ[1] := (H WalkingParallelPair.zero).h
      let q : (Δ[0] ⊗ Δ[1] : SSet.{0}) _⦋1⦌ :=
        (SSet.stdSimplex.const 0 0 _, SSet.stdSimplex.edge 1 0 1 (Fin.zero_le _))
      have h2 : hz ≫ flat = hz ≫ separated :=
        (hH WalkingParallelPairHom.left).symm.trans (hH WalkingParallelPairHom.right)
      have h3 := congrArg (fun t => t 0 1)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h2 (op ⦋1⦌)) q)
      have he : hz.app (op ⦋1⦌) q 0 = hz.app (op ⦋1⦌) q 1 := by
        by_contra hne
        exact Bool.false_ne_true (h3.trans (decide_eq_true hne))
      have hend : ∀ i : Fin 2, hz.app (op ⦋1⦌) q i = hz.app (op ⦋0⦌) (pt, SSet.stdSimplex.obj₀Equiv.symm i) 0 := by
        intro i
        have hn := NatTrans.naturality_apply hz (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op q
        have e : (Δ[0] ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op q =
            (pt, SSet.stdSimplex.obj₀Equiv.symm i) := by
          refine Prod.ext (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)) ?_
          ext j
          fin_cases i <;> fin_cases j <;> rfl
        rw [e] at hn
        exact (congrArg (fun t => t 0) hn).symm
      have g0 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (H WalkingParallelPair.zero).h₀ (op ⦋0⦌)) pt
      have g1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (H WalkingParallelPair.zero).h₁ (op ⦋0⦌)) pt
      exact (congrArg SSet.stdSimplex.obj₀Equiv g0).symm.trans
        ((hend 0).symm.trans (he.trans ((hend 1).trans (congrArg SSet.stdSimplex.obj₀Equiv g1))))
    | refl f => rfl
    | symm f g _ ih => exact ih.symm
    | trans f g k _ _ ih ih' => exact ih.trans ih'
  exact fun h => (show (0 : Fin 2) ≠ 1 by decide) (key h)

end CobordismSingularities.NaturalHomotopySanity

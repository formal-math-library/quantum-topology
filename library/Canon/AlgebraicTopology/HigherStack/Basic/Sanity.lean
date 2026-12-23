import Canon.AlgebraicTopology.HigherStack.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Sheaves.Skyscraper

universe u

open CategoryTheory Limits Opposite Topology TopologicalSpace

namespace HigherStack

open Simplicial

section Helpers

open SSet

/-- The empty simplicial set. -/
abbrev emptySSet : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})

instance (n : SimplexCategoryᵒᵖ) : IsEmpty (emptySSet.{u}.obj n) := ⟨fun x => by simpa using x.2⟩

/-- A simplicial set with no vertices is a Kan complex: a horn has a vertex. -/
theorem kanComplex_of_isEmpty {K : SSet.{u}} (h : IsEmpty (K _⦋0⦌)) : KanComplex K :=
  KanComplex.iff.2 fun n i f _ => isEmptyElim
    ((f (i.succAbove 0) (Fin.succAbove_ne i 0)).app _ (stdSimplex.const n 0 (Opposite.op ⦋0⦌)))

/-- The empty simplicial presheaf. -/
abbrev emptyPresheaf (C : Type u) [SmallCategory C] : SimplicialPresheaf C :=
  (Functor.const Cᵒᵖ).obj emptySSet.{u}

/-- Generalised loops in a subsingleton space are all equal. -/
theorem subsingleton_pi_of_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X]
    (i : ℕ) (x : X) : Subsingleton (π_ i X x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by
    rw [GenLoop.ext p q fun _ => Subsingleton.elim _ _]⟩

/-- In a discrete space every `π_i`, `i ≥ 1`, is trivial: a loop on the connected cube is
constant, and it meets the basepoint on the boundary. -/
theorem subsingleton_pi_of_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (i : ℕ) (hi : 0 < i) (x : X) : Subsingleton (π_ i X x) := by
  have key : ∀ p : GenLoop (Fin i) X x, ∀ t, p t = x := fun p t => by
    have h0 : (fun _ => 0 : Fin i → unitInterval) ∈ Cube.boundary (Fin i) := ⟨⟨0, hi⟩, Or.inl rfl⟩
    refine Eq.trans ?_ (GenLoop.boundary p _ h0)
    exact PreconnectedSpace.constant inferInstance p.1.continuous
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by
    rw [GenLoop.ext p q fun t => (key p t).trans (key q t).symm]⟩

/-- Identities are weak equivalences of simplicial sets. -/
theorem isWeakEquivalence_id (K : SSet.{u}) : SSet.IsWeakEquivalence (𝟙 K) := fun _ _ =>
  ⟨fun g => ⟨g, by simpa using Relation.EqvGen.refl g⟩, fun h h' hh => by simpa using hh⟩

/-- A homotopy `f ≃ g` precomposed with `e` is a homotopy `e ≫ f ≃ e ≫ g`. -/
noncomputable def homotopyPrecomp {X' X Y : SSet.{u}} (e : X' ⟶ X) {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) : SSet.Homotopy (e ≫ f) (e ≫ g) :=
  SSet.RelativeMorphism.Homotopy.precomp H (SSet.RelativeMorphism.botEquiv.symm e)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SSet.IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl _
  · have key : ∀ a b : X ⟶ K,
        Relation.EqvGen (fun a b : X ⟶ K => Nonempty (SSet.Homotopy a b)) a b →
          Relation.EqvGen (fun a b : Y ⟶ K => Nonempty (SSet.Homotopy a b))
            (inv f ≫ a) (inv f ≫ b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact .rel _ _ ⟨homotopyPrecomp (inv f) hab.some⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

end Helpers

/-- The vertices of the simplicial presheaf of a presheaf of sets `P` at `U` are `P(U)`. -/
theorem ofPresheaf_vertices {C : Type u} [SmallCategory C] (P : Cᵒᵖ ⥤ Type u) (U : Cᵒᵖ) :
    Nonempty ((((SimplicialPresheaf.ofPresheaf.obj P).obj U) _⦋0⦌) ≃ P.obj U) :=
  ⟨Equiv.refl _⟩

/-- A presheaf of sets becomes a discrete simplicial presheaf: every simplicial operator acts by
the identity. -/
theorem ofPresheaf_map_eq_id {C : Type u} [SmallCategory C] (P : Cᵒᵖ ⥤ Type u) (U : Cᵒᵖ)
    {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    ((SimplicialPresheaf.ofPresheaf.obj P).obj U).map f = 𝟙 _ :=
  rfl

/-- The vertices of `y(X)` at `U` are the maps `U ⟶ X`. -/
theorem yoneda_vertices {C : Type u} [SmallCategory C] (X U : C) :
    Nonempty ((((SimplicialPresheaf.yoneda.obj X).obj (op U)) _⦋0⦌) ≃ (U ⟶ X)) :=
  ⟨Equiv.refl _⟩

/-- The Yoneda embedding into simplicial presheaves is faithful. -/
theorem yoneda_map_injective {C : Type u} [SmallCategory C] {X Y : C} {f g : X ⟶ Y}
    (h : SimplicialPresheaf.yoneda.map f = SimplicialPresheaf.yoneda.map g) : f = g := by
  have := congrArg (fun φ => (φ.app (op X)).app (op ⦋0⦌) (𝟙 X)) h
  change 𝟙 X ≫ f = 𝟙 X ≫ g at this
  simpa using this

/-- The empty sieve covers `⊥` in the topology of opens. -/
theorem bot_mem_grothendieckTopology (X : TopCat.{u}) :
    (⊥ : Sieve (⊥ : Opens X)) ∈ Opens.grothendieckTopology X ⊥ :=
  fun x hx => absurd hx (by simp)

/-- `Map(Q h_⊥, ∅)` is empty in every degree: `Q h_⊥` has the vertex `(⊥, id, id)` at `⊥`. -/
theorem mapSpace_yoneda_bot_isEmpty (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((SimplicialPresheaf.mapSpace (SimplicialPresheaf.hocolimReplacement
      (yoneda.obj (⊥ : Opens X))) (emptyPresheaf (Opens X))).obj n) := by
  refine ⟨fun φ => ?_⟩
  let v : ((SimplicialPresheaf.hocolimReplacement (yoneda.obj (⊥ : Opens X))).obj (op ⊥))
      _⦋0⦌ := ComposableArrows.mk₀ (Sigma.mk (op (Sigma.mk (op ⊥) (𝟙 ⊥))) (𝟙 ⊥))
  exact IsEmpty.false (α := emptySSet.{u}.obj (op ⦋0⦌))
    ((φ.app (op ⊥)).app (op ⦋0⦌) (v, SSet.stdSimplex.const _ 0 _))

/-- `Q ∅` of the empty sieve has no simplices. -/
theorem hocolimReplacement_bot_isEmpty (X : TopCat.{u}) (V : (Opens X)ᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (((SimplicialPresheaf.hocolimReplacement
      (⊥ : Sieve (⊥ : Opens X)).functor).obj V).obj n) :=
  ⟨fun x => by cases (x.obj 0).1.unop.2.2⟩

/-- The vertex of `Map(Q ∅, ∅)`: the unique map out of the empty presheaf. -/
noncomputable def mapSpaceBotVertex (X : TopCat.{u}) :
    (SimplicialPresheaf.mapSpace (SimplicialPresheaf.hocolimReplacement
      (⊥ : Sieve (⊥ : Opens X)).functor) (emptyPresheaf (Opens X))) _⦋0⦌ where
  app V :=
    { app := fun n => ↾fun x => ((hocolimReplacement_bot_isEmpty X V n).false x.1).elim
      naturality := fun _ _ _ => by
        ext x; exact ((hocolimReplacement_bot_isEmpty X V _).false x.1).elim }
  naturality _ _ _ := by
    ext n x; exact ((hocolimReplacement_bot_isEmpty X _ n).false x.1).elim

/-- The empty simplicial presheaf is not a sheaf of spaces on any space: the empty sieve covers
`⊥`, so descent forces `F(∅)` to be contractible, in particular nonempty. -/
theorem not_isSheafOfSpaces_empty (X : TopCat.{u}) :
    ¬ SimplicialPresheaf.IsSheafOfSpaces (Opens.grothendieckTopology X)
      (emptyPresheaf (Opens X)) := by
  rintro ⟨-, h⟩
  have hw := h ⊥ ⊥ (bot_mem_grothendieckTopology X)
  have hK : SSet.KanComplex emptySSet.{u} := kanComplex_of_isEmpty inferInstance
  obtain ⟨k, -⟩ := (hw emptySSet).1
    { app := fun n => ↾fun x => ((mapSpace_yoneda_bot_isEmpty X n).false x).elim
      naturality := fun _ _ _ => by ext x; exact ((mapSpace_yoneda_bot_isEmpty X _).false x).elim }
  exact IsEmpty.false (α := emptySSet.{u}.obj (op ⦋0⦌)) (k.app _ (mapSpaceBotVertex X))

/-- On a site with no objects every simplicial presheaf is a sheaf of spaces. -/
theorem isSheafOfSpaces_of_isEmpty {C : Type u} [SmallCategory C] [IsEmpty C]
    (J : GrothendieckTopology C) (F : SimplicialPresheaf C) :
    SimplicialPresheaf.IsSheafOfSpaces J F :=
  ⟨fun U => isEmptyElim U.unop, fun U => isEmptyElim U⟩

/-- The empty simplicial presheaf is not an `n`-stack, although it is objectwise `n`-truncated. -/
theorem not_isNStack_empty (n : ℕ∞) (X : TopCat.{u}) :
    ¬ SimplicialPresheaf.IsNStack n (Opens.grothendieckTopology X) (emptyPresheaf (Opens X)) :=
  fun h => not_isSheafOfSpaces_empty X h.1

/-- An `n`-stack is an `m`-stack for `n ≤ m`. -/
theorem IsNStack.mono {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {F : SimplicialPresheaf C} {n m : ℕ∞} (hnm : n ≤ m) (h : SimplicialPresheaf.IsNStack n J F) :
    SimplicialPresheaf.IsNStack m J F :=
  ⟨h.1, fun U i hi x => h.2 U i (lt_of_le_of_lt hnm hi) x⟩

/-- The `∞`-stacks are exactly the sheaves of spaces. -/
theorem isNStack_top_iff {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    (F : SimplicialPresheaf C) :
    SimplicialPresheaf.IsNStack ⊤ J F ↔ SimplicialPresheaf.IsSheafOfSpaces J F :=
  ⟨And.left, fun h => ⟨h, fun _ _ hi => absurd hi not_top_lt⟩⟩

/-- Over the empty space every sheaf of simplicial spaces is a complete Segal sheaf. -/
theorem isCompleteSegal_of_isEmpty {X : TopCat.{u}} [IsEmpty X]
    (W : TopCat.Sheaf (SimplicialObject SSet.{u}) X) : TopCat.Sheaf.IsCompleteSegal W :=
  fun x => isEmptyElim x

section

open MonoidalClosed.FunctorCategory

/-- A weighted limit of an objectwise terminal diagram is terminal. -/
noncomputable def isTerminalWeightedLimObj {ℳ : Type*} [Category ℳ]
    {X : SimplexCategoryᵒᵖ ⥤ ℳ} (hT : ∀ j, IsTerminal (X.obj j)) (W : SimplexCategoryᵒᵖ ⥤ Type)
    [HasWeightedLimit W X] : IsTerminal (W.weightedLimObjObj X) :=
  IsTerminal.ofUniqueHom
    (fun Z ↦ (W.isLimitWeightedLimCone _).lift (fun j _ ↦ (hT j).from Z)
      (fun _ _ _ _ ↦ (hT _).hom_ext _ _))
    (fun _ _ ↦ Functor.weightedLimObjObj.hom_ext (fun _ ↦ (hT _).hom_ext _ _))

/-- A terminal simplicial space is a complete Segal space: its matching maps and its restriction
map along Rezk's `g` are maps between terminal objects. -/
theorem isLocal_completeSegalMap_of_isTerminal {S : SimplicialObject SSet.{u}}
    (hS : IsTerminal S) : SimplicialObject.IsLocal SimplicialObject.completeSegalMap S := by
  have hT : ∀ j, IsTerminal (S.obj j) := fun j =>
    IsTerminal.isTerminalObj ((evaluation _ _).obj j) S hS
  refine ⟨fun _ B i _ ↦ ⟨inferInstance, inferInstance, ?_⟩, ?_⟩
  · intro _ _ _ _
    have := isIso_of_isTerminal (isTerminalWeightedLimObj hT B)
      (isTerminalWeightedLimObj hT _) (Functor.weightedLimFlipObjMap i _)
    infer_instance
  · have hF : ∀ A, IsTerminal (SimplicialObject.functionComplex A S) := fun A =>
      IsTerminal.isTerminalObj ((evaluation _ _).obj (op ⦋0⦌)) _
        (IsTerminal.isTerminalObj (ihom A) S hS)
    have := isIso_of_isTerminal (hF _) (hF _) (SimplicialObject.functionComplex.pre
      SimplicialObject.completeSegalMap S)
    exact isWeakEquivalence_of_isIso _

end

open Classical in
/-- Over any space `X` with a point `p`, the terminal sheaf of simplicial spaces (the skyscraper
sheaf at `p` with value `⊤_`) is a complete Segal sheaf: its stalk at a specialisation of `p` is
isomorphic to `⊤_` and every other stalk is terminal, and a terminal simplicial space is complete
Segal.
Catalogue: ht-def-complete-segal-sheaf. -/
theorem isCompleteSegal_skyscraperSheaf_terminal (X : TopCat.{u}) (p : X) :
    TopCat.Sheaf.IsCompleteSegal
      (skyscraperSheaf (C := SimplicialObject SSet.{u}) p (⊤_ _)) := by
  intro x
  apply isLocal_completeSegalMap_of_isTerminal
  by_cases h : p ⤳ x
  · exact terminalIsTerminal.ofIso (skyscraperPresheafStalkOfSpecializes p _ h).symm
  · exact skyscraperPresheafStalkOfNotSpecializesIsTerminal p _ h

/-- The two-point discrete space is a `0`-type. -/
theorem exists_nType_zero_bool : ∃ Z : Topology.NType.{0} 0, Z.carrier = Bool :=
  ⟨⟨Bool, fun i hi z => subsingleton_pi_of_discrete i hi z⟩, rfl⟩

/-- The empty space is an `n`-type for every `n`. -/
theorem exists_nType_empty (n : ℕ) : ∃ Z : Topology.NType.{0} n, IsEmpty Z.carrier :=
  ⟨⟨Empty, fun _ _ z => isEmptyElim z⟩, inferInstanceAs (IsEmpty Empty)⟩

/-- The map `∅ → *` is `(-1)`-truncated: its homotopy fibre is empty. -/
theorem isTruncated_empty_unit :
    (⟨Empty.elim, continuous_of_discreteTopology⟩ : C(Empty, Unit)).IsTruncated (-1) :=
  fun _ => ⟨fun _ _ p => isEmptyElim p.1.1, fun h => absurd h (by norm_num)⟩

/-- The map `∅ → *` is not `(-2)`-truncated: its homotopy fibre is not contractible. -/
theorem not_isTruncated_empty_unit :
    ¬ (⟨Empty.elim, continuous_of_discreteTopology⟩ : C(Empty, Unit)).IsTruncated (-2) :=
  fun h => by obtain ⟨p⟩ := (h ()).2 le_rfl; exact isEmptyElim p.1.1

/-- The identity of the two-point space is `(-2)`-truncated (every homotopy fibre is a point),
although the two-point space is not `(-2)`-truncated. -/
theorem isTruncated_id_bool : (ContinuousMap.id Bool).IsTruncated (-2) := by
  intro y
  have hsub : Subsingleton {q : Bool × C(unitInterval, Bool) //
      q.2 0 = ContinuousMap.id Bool q.1 ∧ q.2 1 = y} := by
    have hq : ∀ q : {q : Bool × C(unitInterval, Bool) //
        q.2 0 = ContinuousMap.id Bool q.1 ∧ q.2 1 = y}, q.1 = (y, ContinuousMap.const _ y) := by
      rintro ⟨⟨b, γ⟩, h0, h1⟩
      have hc : ∀ t, γ t = y := fun t =>
        (PreconnectedSpace.constant inferInstance γ.continuous (x := t) (y := 1)).trans h1
      have hb : b = y := by simpa using h0.symm.trans (hc 0)
      subst hb
      exact Prod.ext rfl (ContinuousMap.ext hc)
    exact ⟨fun a b => Subtype.ext ((hq a).trans (hq b).symm)⟩
  exact ⟨fun i _ p => subsingleton_pi_of_subsingleton i p,
    fun _ => ⟨⟨(y, ContinuousMap.const _ y), rfl, rfl⟩⟩⟩

end HigherStack

namespace HigherStack

section Circle

open Set Metric Real ContinuousMap unitInterval

/-- `arg (exp (θ i)) = θ` for `θ ∈ (-π, π)`. -/
theorem arg_exp_mul_I_of_mem {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < π) :
    Complex.arg (Complex.exp (θ * Complex.I)) = θ := by
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h₁, by linarith⟩

/-- On the unit circle, `exp (arg y · i) = y`. -/
theorem exp_arg_mul_I_circle (y : Circle) :
    Complex.exp (Complex.arg (y : ℂ) * Complex.I) = y := by
  simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (y : ℂ)

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- For `y ≠ 1` on the circle, `arg (-y) ≠ π`: `-y` avoids the branch cut of `arg`. -/
theorem arg_neg_ne_pi {y : Circle} (hy : y ≠ 1) : Complex.arg (-(y : ℂ)) ≠ π := fun h ↦ hy <| by
  have := exp_arg_mul_I_circle (-y)
  rw [Circle.coe_neg, h, Complex.exp_pi_mul_I] at this
  exact Circle.ext (by simpa using this.symm)

/-- The characteristic map of the 1-cell of `S¹ = e⁰ ∪ e¹`: `x ↦ -exp (π x₀ i)`. -/
noncomputable def circleCellMap : PartialEquiv (Fin 1 → ℝ) Circle where
  toFun x := -Circle.exp (π * x 0)
  invFun y := fun _ ↦ Complex.arg (-(y : ℂ)) / π
  source := ball 0 1
  target := {y | y ≠ 1}
  map_source' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    intro h
    have h' : ((-Circle.exp (π * x 0) : Circle) : ℂ) = 1 := by rw [h]; rfl
    rw [Circle.coe_neg, Circle.coe_exp, neg_eq_iff_eq_neg] at h'
    have := congrArg Complex.arg h'
    rw [arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos]),
      Complex.arg_neg_one] at this
    nlinarith [pi_pos]
  map_target' y hy := by
    rw [mem_ball_fin_one, abs_div, abs_of_pos pi_pos, div_lt_one pi_pos, abs_lt]
    exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) (arg_neg_ne_pi hy)⟩
  left_inv' x hx := by
    rw [mem_ball_fin_one, abs_lt] at hx
    funext i
    rw [Fin.fin_one_eq_zero i, Circle.coe_neg, neg_neg, Circle.coe_exp,
      arg_exp_mul_I_of_mem (by nlinarith [pi_pos]) (by nlinarith [pi_pos])]
    field_simp [pi_ne_zero]
  right_inv' y hy := by
    apply Circle.ext
    rw [Circle.coe_neg, Circle.coe_exp, mul_div_cancel₀ _ pi_ne_zero, neg_eq_iff_eq_neg]
    simpa using exp_arg_mul_I_circle (-y)

/-- The endpoints `±1` of `D¹` go to the 0-cell `1`. -/
theorem circleCellMap_of_abs_eq_one {x : Fin 1 → ℝ} (hx : |x 0| = 1) : circleCellMap x = 1 := by
  apply Circle.ext
  show -Complex.exp (↑(π * x 0) * Complex.I) = 1
  rcases abs_eq (zero_le_one' ℝ) |>.1 hx with h | h <;> rw [h]
  · push_cast
    rw [mul_one, Complex.exp_pi_mul_I, neg_neg]
  · rw [show (↑(π * -1) : ℂ) * Complex.I = -(π * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The unique point of `ℝ⁰` lies in the open unit ball. -/
theorem mem_zero_ball : ![] ∈ ball (0 : Fin 0 → ℝ) 1 := by
  rw [Subsingleton.elim ![] 0]
  exact mem_ball_self zero_lt_one

/-- The unique point of `ℝ⁰` lies in the closed unit ball. -/
theorem mem_zero_closedBall : ![] ∈ closedBall (0 : Fin 0 → ℝ) 1 :=
  ball_subset_closedBall mem_zero_ball

/-- The cells of `S¹ = e⁰ ∪ e¹`: one in dimension `0`, one in dimension `1`, none above. -/
def circleCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps of `S¹ = e⁰ ∪ e¹`: the point `1`, and `circleCellMap`. -/
noncomputable def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, _ => PartialEquiv.single ![] 1
  | 1, _ => circleCellMap
  | _ + 2, i => PEmpty.elim i

/-- The CW structure `S¹ = e⁰ ∪ e¹` on the unit circle (Mathlib's class, without Hausdorff). -/
@[instance_reducible]
noncomputable def circleCWComplex : _root_.Topology.CWComplex (univ : Set Circle) :=
  _root_.Topology.CWComplex.mkFinite univ circleCell circleMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite Unit)
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, _ => by simp [circleMap, ball, Matrix.empty_eq, eq_univ_iff_forall]
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        refine Continuous.continuousOn (continuous_induced_rng.2 ?_)
        show Continuous fun x : Fin 1 → ℝ ↦ -Complex.exp (↑(π * x 0) * Complex.I)
        fun_prop
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, _ => continuousOn_const
      | 1, _ => by
        intro y hy
        have hy : y ≠ 1 := hy
        refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun _ ↦ ?_)
        show ContinuousAt (fun y : Circle ↦ Complex.arg (-(y : ℂ)) / π) y
        refine ContinuousAt.div_const ?_ _
        refine (Complex.continuousAt_arg ?_).comp continuous_subtype_val.neg.continuousAt
        rw [Complex.mem_slitPlane_iff_arg]
        exact ⟨arg_neg_ne_pi hy, neg_ne_zero.2 (Circle.coe_ne_zero y)⟩
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n <;> rcases m with _ | _ | m
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨a, -, rfl⟩ ⟨b, hb, hba⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hba
      · exact PEmpty.elim j
      · rw [Function.onFun, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ ⟨a, -, hab⟩
        have h : circleCellMap b ≠ 1 := circleCellMap.map_source hb
        exact h hab.symm
      · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
      · exact PEmpty.elim j
      all_goals exact PEmpty.elim i)
    (mapsTo_iff_image_subset := fun n i ↦ match n, i with
      | 0, _ => by simp [sphere_eq_empty_of_subsingleton one_ne_zero]
      | 1, _ => by
        intro x hx
        have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
        have h1 : |x 0| = 1 := le_antisymm
          (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
          (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')
        simp only [mem_iUnion, mem_image]
        refine ⟨0, zero_lt_one, (show circleCell 0 from ()), ![], mem_zero_closedBall, ?_⟩
        exact (circleCellMap_of_abs_eq_one h1).symm
      | _ + 2, i => PEmpty.elim i)
    (union' := by
      refine eq_univ_of_forall fun y ↦ ?_
      simp only [mem_iUnion, mem_image]
      by_cases hy : y = 1
      · exact ⟨0, (show circleCell 0 from ()), ![], mem_zero_closedBall, hy.symm⟩
      · exact ⟨1, (show circleCell 1 from ()), circleCellMap.symm y,
          ball_subset_closedBall (circleCellMap.map_target hy), circleCellMap.right_inv hy⟩)

/-- The cube `I^N` is contractible (scale every coordinate down to `0`). -/
instance contractibleSpace_cube (N : Type*) : ContractibleSpace (I^N) :=
  (contractible_iff_id_nullhomotopic _).2 ⟨0, ⟨{
    toFun := fun p j => σ p.1 * p.2 j
    continuous_toFun := by fun_prop
    map_zero_left := fun y => by ext j; simp
    map_one_left := fun y => by ext j; simp }⟩⟩

/-- The unit interval is locally path connected (a convex subset of `ℝ`). -/
instance locallyPathConnectedSpace_unitInterval : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

/-- A lift to `ℝ` of a generalized loop in the circle is constant along any path in the
boundary of the cube. -/
theorem lift_const_on_boundary {N : Type} {x : Circle} (p : GenLoop N Circle x) (F : C(I^N, ℝ))
    (hF : Circle.exp ∘ F = p) (c : C(I, I^N)) (hc : ∀ t, c t ∈ Cube.boundary N) :
    F (c 1) = F (c 0) :=
  Circle.isCoveringMap_exp.const_of_comp (F.comp c).continuous (fun a a' => by
    simp only [ContinuousMap.comp_apply]
    rw [← Function.comp_apply (f := Circle.exp), hF, ← Function.comp_apply (f := Circle.exp), hF,
      GenLoop.boundary p _ (hc a), GenLoop.boundary p _ (hc a')]) 1 0

/-- For `i ≥ 2`, every generalized `i`-loop in the circle is homotopic rel boundary to the
constant loop. -/
theorem circle_genLoop_homotopic_const (i : ℕ) (hi : 1 < i) (x : Circle)
    (p : GenLoop (Fin i) Circle x) : GenLoop.Homotopic p GenLoop.const := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective x
  have h0 : (0 : I^Fin i) ∈ Cube.boundary (Fin i) := ⟨⟨0, by omega⟩, Or.inl rfl⟩
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    p.1 0 e₀ (by rw [he₀]; exact (GenLoop.boundary p 0 h0).symm)
  have hb : ∀ y ∈ Cube.boundary (Fin i), F y = e₀ := by
    rintro y ⟨j, hj⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin i, k ≠ j := by
      by_cases h : j = ⟨0, by omega⟩
      · exact ⟨⟨1, hi⟩, by rw [h]; exact fun h' => by simp [Fin.ext_iff] at h'⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h⟩
    let c₁ : C(I, I^Fin i) :=
      ⟨fun t m => if m = j then y j else σ t * y m, by
        refine continuous_pi fun m => ?_
        split_ifs
        · exact continuous_const
        · fun_prop⟩
    let c₂ : C(I, I^Fin i) :=
      ⟨fun t m => if m = j then σ t * y j else 0, by
        refine continuous_pi fun m => ?_
        split_ifs
        · fun_prop
        · exact continuous_const⟩
    have e₁ := lift_const_on_boundary p F hFp c₁ fun t => ⟨j, by simpa [c₁] using hj⟩
    have e₂ := lift_const_on_boundary p F hFp c₂ fun t => ⟨k, Or.inl (by simp [c₂, hk])⟩
    have hc₁0 : c₁ 0 = y := by ext m; by_cases hm : m = j <;> simp [c₁, hm]
    have hc₁1 : c₁ 1 = c₂ 0 := by ext m; by_cases hm : m = j <;> simp [c₁, c₂, hm]
    have hc₂1 : c₂ 1 = 0 := by ext m; by_cases hm : m = j <;> simp [c₂, hm]
    rw [← hc₁0, ← e₁, hc₁1, ← e₂, hc₂1, hF0]
  have hrel : F.HomotopicRel (ContinuousMap.const _ e₀) (Cube.boundary (Fin i)) :=
    ⟨{ Homotopy.affine F (ContinuousMap.const _ e₀) with
      prop' := fun t y hy => by simp [hb y hy] }⟩
  have := hrel.comp_continuousMap ⟨Circle.exp, Circle.exp.continuous⟩
  unfold GenLoop.Homotopic
  convert this using 1
  · ext y; exact congrArg Subtype.val (congr_fun hFp y).symm
  · ext y; simp [he₀]

/-- For `i ≥ 2`, the homotopy group `πᵢ(S¹, x)` is trivial. -/
theorem subsingleton_homotopyGroup_circle (i : ℕ) (hi : 1 < i) (x : Circle) :
    Subsingleton (π_ i Circle x) := by
  show Subsingleton (Quotient (GenLoop.Homotopic.setoid (Fin i) x))
  exact ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound
    ((circle_genLoop_homotopic_const i hi x p).trans
      (circle_genLoop_homotopic_const i hi x q).symm)⟩

/-- The loop `t ↦ exp (2π t i)` around the circle is not null-homotopic, so `π₁(S¹, 1)` is
nontrivial: its lift to `ℝ` from `0` ends at `2π`, the lift of the constant loop at `0`. -/
theorem not_subsingleton_pi_one_circle : ¬ Subsingleton (π_ 1 Circle 1) := by
  intro hs
  have cov := Circle.isCoveringMap_exp
  let ℓ : GenLoop (Fin 1) Circle 1 :=
    ⟨⟨fun c => Circle.exp (2 * π * (c 0 : ℝ)), by fun_prop⟩, by
      rintro y ⟨i, hi | hi⟩ <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
        simp [hi, Circle.exp_two_pi]⟩
  obtain ⟨H⟩ := Quotient.exact (hs.elim (Quotient.mk' ℓ) (Quotient.mk' GenLoop.const))
  let γ₀ : C(I, Circle) := ⟨fun t => Circle.exp (2 * π * (t : ℝ)), by fun_prop⟩
  have hrel : γ₀.HomotopicRel (ContinuousMap.const I 1) {0, 1} :=
    ⟨{ toFun := fun tx => H (tx.fst, fun _ => tx.snd)
       map_zero_left := fun _ => H.apply_zero _
       map_one_left := fun _ => H.apply_one _
       prop' := fun t y iH => H.prop' _ _ ⟨0, iH⟩ }⟩
  have hlift : ∀ {γ : C(I, Circle)} {g : I → ℝ} (hg : Continuous g)
      (hγ : ∀ t, γ t = Circle.exp (g t)) (h0 : γ 0 = Circle.exp 0) (hg0 : g 0 = 0),
      cov.liftPath γ 0 h0 1 = g 1 := fun {γ} {g} hg hγ h0 hg0 =>
    congrFun (cov.eq_of_comp_eq (cov.liftPath γ 0 h0).continuous hg
      (by rw [cov.liftPath_lifts]; funext t; exact hγ t) 0
      ((cov.liftPath_zero γ 0 h0).trans hg0.symm)) 1
  have h₀ : γ₀ 0 = Circle.exp 0 := by simp [γ₀]
  have h₁ : (ContinuousMap.const I (1 : Circle)) 0 = Circle.exp 0 := by simp
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel 0 h₀ h₁
  rw [hlift (g := fun t : I => 2 * π * (t : ℝ)) (by fun_prop) (fun _ => rfl) h₀ (by simp),
    hlift (g := fun _ : I => (0 : ℝ)) continuous_const (fun _ => by simp) h₁ rfl] at key
  simp [pi_ne_zero] at key

end Circle

/-- The circle `S¹ = e⁰ ∪ e¹` as a `1`-type: a CW complex with `π_i(S¹)` trivial for `i ≥ 2` (Lurie,
Higher topos theory, Preface: an `n`-type; `S¹ = K(ℤ, 1)`, a `K(G, n)` at `n = 1`).
Its `π₁` is nontrivial (`not_subsingleton_pi_one_circleNType`), so it is not a `0`-type. -/
noncomputable def circleNType : Topology.NType.{0} 1 where
  carrier := Circle
  cwComplex := circleCWComplex
  subsingleton_homotopyGroup i hi z := subsingleton_homotopyGroup_circle i hi z

/-- The circle `S¹ = K(ℤ, 1)` is a `1`-type: its `π_i` vanish for `i ≥ 2`, although its `π₁`
does not.
Catalogue: ht-def-n-type. -/
theorem exists_nType_one_circle : ∃ Z : Topology.NType.{0} 1, Z.carrier = Circle :=
  ⟨{ carrier := Circle
     cwComplex := circleCWComplex
     subsingleton_homotopyGroup := fun i hi z => subsingleton_homotopyGroup_circle i hi z }, rfl⟩

/-- `circleNType` is not a `0`-type: its `π₁` is nontrivial.
Catalogue: ht-def-n-type. -/
theorem not_subsingleton_pi_one_circleNType :
    ¬ Subsingleton (π_ 1 circleNType.carrier (1 : Circle)) :=
  not_subsingleton_pi_one_circle

/-- The two-point discrete space `S⁰ = Bool` as a `0`-type (Lurie, Higher topos theory,
Preface: a discrete space is a `0`-type). -/
def boolNType : Topology.NType.{0} 0 :=
  ⟨Bool, fun i hi z => subsingleton_pi_of_discrete i hi z⟩

/-- The carrier of `boolNType` has two points. -/
theorem card_boolNType_carrier : Nat.card boolNType.carrier = 2 := by
  simp [boolNType]

end HigherStack


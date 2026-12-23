/-
Tests for the Feynman state of BF-like theories.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.FieldTheory.BVBFV.ConfigurationIntegral.Sanity
import Canon.FieldTheory.BVBFV.FeynmanData.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.FeynmanStateConverges
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.TameDomination
import Canon.Lemmas.FieldTheory.BVBFV.TopForm
import Canon.Lemmas.Supplements.Dolbeault.WedgeOne
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.IntervalPairs
import Canon.Lemmas.Manifold.LocalCohomology.Duality
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise

/-!
# Tests for `BVBFV.feynmanState`, `BVBFV.IsGraph` and `BVBFV.graphIntegrand`

* without vertices the state is `1` at no variables and `0` at a residual variable alone;
* no graph has an edge from a bulk vertex to itself;
* no edge joins two insertions at one boundary vertex, and a vertex of a single boundary field has one
  half-edge, incoming or outgoing, as in the principal part of the state;
* in dimension one a boundary point of the `A`-part gives `(i/ħ) α(y) χ(y)` times its orientation,
  and the opposite sign when the two odd variables are exchanged;
* an edge from an `A` to a `B` and a residual coordinate at an `A` make graphs; gathering edges
  costs the Koszul sign; in dimension one an edge counts with `-iħ`;
* the propagator is read from the `A`-end of an edge to its `B`-end;
* no edge joins an `A` and a `B` of different components, nor does an `A` carry a residual coordinate
  of another one; two fields do not share a residual coordinate or the end of an edge;
* an odd variable passes the one-forms to its left with a sign;
* on a surface the form of a graph with two vertices, an edge and a residual field is the product of
  the two-forms `c ∧ η` and `c' ∧ α` at its vertices, and at a boundary vertex the propagator is
  pulled back along the boundary map;
* a vertex without fields counts with `(i/ħ) ∫ c`, two of them with half its square: the state
  is the exponential of the connected graphs;
* the state converges on empty manifolds and need not for a singular representative;
* for the forms of a gauge fixing it converges, on every manifold and for every interaction.
-/

namespace BVBFV

noncomputable section

open MeasureTheory Module Set
open scoped Manifold ContDiff

section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)

/-- With no vertices and no variables the only graph is the empty one. -/
theorem isGraph_empty (τ : Fin 0 → V.Monomial)
    (P : HalfEdge V G τ [] → HalfEdge V G τ [] ⊕ Fin ([] : List (G.variables ι).Point).length) :
    IsGraph V G τ [] P := by
  have hh : ∀ h : HalfEdge V G τ [], False := by
    rintro (⟨v, _⟩ | ⟨b, _⟩)
    · exact v.elim0
    · exact Fin.elim0 (show Fin 0 from b)
  exact ⟨fun h => (hh h).elim, fun h => (hh h).elim, fun a => a.elim0⟩

/-- A residual variable alone is carried by no insertion. -/
theorem not_isGraph_residual_alone (τ : Fin 0 → V.Monomial) (inA : Bool) (i : ι) (r : G.Res)
    (c : ℝ)
    (P : HalfEdge V G τ [⟨Sum.inl (inA, i, r), c⟩] →
      HalfEdge V G τ [⟨Sum.inl (inA, i, r), c⟩] ⊕
        Fin ([⟨Sum.inl (inA, i, r), c⟩] : List (G.variables ι).Point).length) :
    ¬ IsGraph V G τ _ P := by
  intro hP
  obtain ⟨h, -, -⟩ := hP.2.2 ⟨0, by simp⟩ rfl
  rcases h with ⟨v, _⟩ | ⟨b, _⟩
  · exact v.elim0
  · exact Fin.elim0 (show Fin 0 from b)

/-- No graph joins two insertions at one bulk vertex. -/
theorem not_isGraph_short_loop {k : ℕ} (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (v : Fin k)
    (p p' : Fin (V.arity (τ v))) (h : P (Sum.inl ⟨v, p⟩) = Sum.inl (Sum.inl ⟨v, p'⟩)) :
    ¬ IsGraph V G τ l P :=
  fun hP => (hP.1 _ _ h).2.2 ⟨v, p⟩ ⟨v, p'⟩ rfl rfl rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions at a boundary vertex are all incoming, or all outgoing: no edge joins two of
them. -/
theorem not_canJoin_boundary {k : ℕ} (τ : Fin k → V.Monomial) (l : List (G.variables ι).Point)
    (b : Fin (boundaryCount G l)) (p q : Fin (blockAt G l b).2.length) :
    ¬ HalfEdge.CanJoin (V := V) (τ := τ) (Sum.inr ⟨b, p⟩) (Sum.inr ⟨b, q⟩) := by
  rintro ⟨⟨i, h, h'⟩ | ⟨i, h, h'⟩, -⟩ <;>
    · unfold HalfEdge.field at h h'
      dsimp only at h h'
      split_ifs at h h'

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The principal part:** a boundary vertex of the variable `𝔸^i` has a single insertion, which is
incoming, and one of `𝔹_i` a single one, which is outgoing. -/
theorem existsUnique_boundary_insertion {k : ℕ} (τ : Fin k → V.Monomial)
    (l : List (G.variables ι).Point) (b : Fin (boundaryCount G l)) {inA : Bool} {i : ι}
    (hb : blockAt G l b = (inA, [i])) :
    ∃! h : HalfEdge V G τ l, (∃ p, h = Sum.inr ⟨b, p⟩) ∧
      h.field = if inA then Sum.inr i else Sum.inl i := by
  have h₁ : (blockAt G l b).2.length = 1 := by rw [hb]; rfl
  refine ⟨Sum.inr ⟨b, ⟨0, by omega⟩⟩, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
  · unfold HalfEdge.field
    dsimp only
    simp [hb]
  · rintro _ ⟨⟨p, rfl⟩, -⟩
    have : p = ⟨0, by omega⟩ := Fin.ext (by omega)
    rw [this]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- The form of the empty graph is the constant one. -/
theorem graphIntegrand_empty (τ : Fin 0 → V.Monomial)
    (P : HalfEdge V G τ [] → HalfEdge V G τ [] ⊕ Fin ([] : List (G.variables ι).Point).length)
    (x : Fin 0 → M) (y : Fin (boundaryCount G ([] : List (G.variables ι).Point)) → N)
    (w : Fin (0 * (n + 1) + boundaryCount G ([] : List (G.variables ι).Point) * n) →
      ConfigurationVector n 0 (boundaryCount G ([] : List (G.variables ι).Point))) :
    graphIntegrand V G τ [] P x y w = 1 := by
  have h1 : graphFactors V G τ [] P x y = [] := rfl
  have h2 : actionOrder V G τ [] (HalfEdge.rank P) = [] := rfl
  rw [graphIntegrand, h1, h2]
  have hw : degreeSum ([] : List (HomForm (ConfigurationVector n 0
      (boundaryCount G ([] : List (G.variables ι).Point))))) =
      0 * (n + 1) + boundaryCount G ([] : List (G.variables ι).Point) * n := by
    simp [degreeSum, boundaryCount, boundaryPositions]
  rw [List.map_nil, wedgeValue, dif_pos hw]
  simp [sortingSign, sortingParity, parameterSign, parameterParity, wedgeList]
  rfl

/-- The state starts with `1`. -/
theorem coeff_zero_feynmanState_nil :
    PowerSeries.coeff 0 (feynmanState V G oM oN []) = 1 := by
  classical
  rw [feynmanState, PowerSeries.coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Fintype.sum_unique]
  have hu : ∀ h : HalfEdge V G (default : Fin 0 → V.Monomial) [], False := by
    rintro (⟨v, _⟩ | ⟨b, _⟩)
    · exact v.elim0
    · exact Fin.elim0 (show Fin 0 from b)
  rw [Finset.sum_eq_single (fun h => (hu h).elim)
    (fun P _ hP => absurd (funext fun h => (hu h).elim) hP)
    (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, isGraph_empty V G _ _⟩) h)]
  unfold graphWeight
  have hi : configurationIntegral oM oN
      (graphIntegrand V G (default : Fin 0 → V.Monomial) [] fun h => (hu h).elim) = 1 :=
    (configurationIntegral_no_points oM oN _).trans (graphIntegrand_empty V G _ _ _ _ _)
  haveI : IsEmpty (HalfEdge V G (default : Fin 0 → V.Monomial) []) := ⟨hu⟩
  haveI : IsEmpty (Fin (boundaryCount G ([] : List (G.variables ι).Point))) :=
    ⟨fun b => Fin.elim0 (show Fin 0 from b)⟩
  have he : edgeCount V G (default : Fin 0 → V.Monomial) [] (fun h => (hu h).elim) = 0 := by
    simp [edgeCount, Finset.univ_eq_empty]
  rw [hi, he]
  simp [hbarMonomial, Finset.univ_eq_empty]

/-- Without vertices a residual variable alone has coefficient zero. -/
theorem coeff_zero_feynmanState_residual (inA : Bool) (i : ι) (r : G.Res) (c : ℝ) :
    PowerSeries.coeff 0 (feynmanState V G oM oN [⟨Sum.inl (inA, i, r), c⟩]) = 0 := by
  classical
  rw [feynmanState, PowerSeries.coeff_mk]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => ?_)
  exact absurd (Finset.mem_filter.1 hP).2 (not_isGraph_residual_alone V G τ inA i r c P)

end

section Point

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- Data on a one-dimensional manifold with a single boundary point, in the `A`-representation,
one residual pair, the constant `χ₀` as representative for `B` and no propagator. -/
def pointData (j : PointManifold → M) (χ₀ : ℝ) : GaugeData 0 M PointManifold where
  incl := j
  aPart := Set.univ
  Res := Unit
  deg _ := 1
  chi _ := fun _ => 0
  chiDual _ := constantForm χ₀
  eta := fun _ => 0

/-- The constant `a` as a boundary field of degree zero. -/
def pointField (j : PointManifold → M) (χ₀ a : ℝ) :
    sideForms 0 PointManifold (pointData j χ₀).aPart 0 :=
  ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0) a, by
    refine ⟨fun x₀ => ?_, fun y hy => absurd (Set.mem_univ y) hy⟩
    have h : Manifold.formInChartB (𝓡 0) x₀ (fun _ : PointManifold =>
        (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0) a :
          EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ)) =
        fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0) a := by
      funext z; ext v; rfl
    rw [h]; exact contDiffOn_const⟩

/-- The boundary variable and the residual variable of the test. -/
def pointVariables (j : PointManifold → M) (χ₀ a c : ℝ) (swap : Bool) :
    List ((pointData j χ₀).variables Unit).Point :=
  let b : ((pointData j χ₀).variables Unit).Point :=
    ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), pointField j χ₀ a⟩
  let r : ((pointData j χ₀).variables Unit).Point := ⟨Sum.inl (false, (), ()), c⟩
  bif swap then [r, b] else [b, r]

/-- The product of two constants. -/
theorem wedgeValue_two_zeroForms {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f g : ℝ)
    (w : Fin 0 → V) :
    wedgeValue
      [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) f⟩ : HomForm V),
        ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) g⟩] w = f * g := by
  rw [wedgeValue, dif_pos (by rfl)]
  erw [Manifold.WedgeAlgebra.wedgeAt_apply]
  simp only [Manifold.WedgeAlgebra.altSum, wedgeList]
  haveI : Unique (Equiv.Perm (Fin (0 + degreeSum
      [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) g⟩ : HomForm V)]))) :=
    ⟨⟨1⟩, fun e => Equiv.ext fun i => (show Fin 0 from i).elim0⟩
  haveI : Unique (Equiv.Perm (Fin (0 + degreeSum ([] : List (HomForm V))))) :=
    ⟨⟨1⟩, fun e => Equiv.ext fun i => (show Fin 0 from i).elim0⟩
  erw [Fintype.sum_unique]
  erw [Manifold.WedgeAlgebra.wedgeAt_apply]
  simp [Manifold.WedgeAlgebra.altSum, degreeSum]
  erw [Fintype.sum_unique]
  show ((Equiv.Perm.sign (1 : Equiv.Perm (Fin 0)) : ℤ) : ℝ) *
    (f * (((Equiv.Perm.sign (1 : Equiv.Perm (Fin 0)) : ℤ) : ℝ) * (g * 1))) = f * g
  simp

/-- The position of the residual variable. -/
def residualPosition (j : PointManifold → M) (χ₀ a c : ℝ) :
    (swap : Bool) → Fin (pointVariables j χ₀ a c swap).length
  | false => ⟨1, Nat.lt_succ_self 1⟩
  | true => ⟨0, Nat.zero_lt_succ 1⟩

/-- There is one graph: the insertion carries the residual variable. -/
theorem isGraph_pointVariables (V : Interaction 0 M Unit) (j : PointManifold → M) (χ₀ a c : ℝ)
    (swap : Bool) (τ : Fin 0 → V.Monomial)
    (P : HalfEdge V (pointData j χ₀) τ (pointVariables j χ₀ a c swap) →
      HalfEdge V (pointData j χ₀) τ (pointVariables j χ₀ a c swap) ⊕
        Fin (pointVariables j χ₀ a c swap).length) :
    IsGraph V (pointData j χ₀) τ (pointVariables j χ₀ a c swap) P ↔
      P = fun _ => Sum.inr (residualPosition j χ₀ a c swap) := by
  have field : ∀ h : HalfEdge V (pointData j χ₀) τ (pointVariables j χ₀ a c swap),
      h.field = Sum.inr () := by
    rintro (⟨v, _⟩ | ⟨b, q⟩)
    · exact v.elim0
    · cases swap <;> obtain rfl : b = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) b _ <;> rfl
  have uniq : ∀ h h' : HalfEdge V (pointData j χ₀) τ (pointVariables j χ₀ a c swap), h = h' := by
    rintro (⟨v, _⟩ | ⟨b, q⟩)
    · exact v.elim0
    rintro (⟨v, _⟩ | ⟨b', q'⟩)
    · exact v.elim0
    cases swap <;>
    · obtain rfl : b = b' := Subsingleton.elim (α := Fin 1) b b'
      obtain rfl : b = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) b _
      obtain rfl : q = q' := Subsingleton.elim (α := Fin 1) q q'
      rfl
  constructor
  · intro hP
    funext h
    cases hh : P h with
    | inl h' =>
        rcases (hP.1 h h' hh).2.1 with ⟨i, h1, -⟩ | ⟨i, -, h2⟩
        · rw [field] at h1; simp at h1
        · rw [field] at h2; simp at h2
    | inr p =>
        obtain ⟨i, r, hi | ⟨-, hr⟩⟩ := hP.2.1 h p hh
        · rw [field] at hi; simp at hi
        · congr 1
          cases swap <;> fin_cases p <;>
            first
              | rfl
              | simp [pointVariables] at hr
  · rintro rfl
    refine ⟨fun h h' e => by simp at e, fun h p e => ?_, fun p hp => ?_⟩
    · obtain rfl : residualPosition j χ₀ a c swap = p := by simpa using e
      refine ⟨(), (), Or.inr ⟨field h, ?_⟩⟩
      cases swap <;> rfl
    · have hp' : residualPosition j χ₀ a c swap = p := by
        cases swap <;> fin_cases p <;>
          first
            | rfl
            | simp [pointVariables, CompositeIndex.block?] at hp
      cases swap
      · exact ⟨Sum.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩, by rw [hp'], fun h _ => uniq _ _⟩
      · exact ⟨Sum.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩, by rw [hp'], fun h _ => uniq _ _⟩

set_option maxHeartbeats 2000000 in
-- unfolding the signs of the concrete graph
/-- The form of that graph: the product of the two values, with the sign of the order of the two
odd variables. -/
theorem graphIntegrand_pointVariables (V : Interaction 0 M Unit) (j : PointManifold → M)
    (χ₀ a c : ℝ) (swap : Bool) (τ : Fin 0 → V.Monomial) (x : Fin 0 → M)
    (y : Fin (boundaryCount (pointData j χ₀) (pointVariables j χ₀ a c swap)) → PointManifold)
    (w : Fin (0 * (0 + 1) + boundaryCount (pointData j χ₀) (pointVariables j χ₀ a c swap) * 0) →
      ConfigurationVector 0 0 (boundaryCount (pointData j χ₀) (pointVariables j χ₀ a c swap))) :
    graphIntegrand V (pointData j χ₀) τ (pointVariables j χ₀ a c swap)
        (fun _ => Sum.inr (residualPosition j χ₀ a c swap)) x y w =
      (bif swap then -1 else 1) * ((a : ℂ) * ((c : ℂ) * (χ₀ : ℂ))) := by
  have s1 : sortingSign [((1 : ℤ), 0), (-1, 1)] = 1 := by decide
  cases swap
  · have e1 : actionOrder V (pointData j χ₀) τ (pointVariables j χ₀ a c false)
        (HalfEdge.rank fun _ => Sum.inr (residualPosition j χ₀ a c false)) =
          [((1 : ℤ), 0), (-1, 1)] := rfl
    have e2 : ∀ f g : ConfigurationVector 0 0 1 [⋀^Fin 0]→L[ℝ] ℝ,
        parameterSign (l := pointVariables j χ₀ a c false) (k := 0)
          [(⟨0, f⟩, some ⟨0, Nat.two_pos⟩), (⟨0, g⟩, some ⟨1, Nat.one_lt_two⟩)] 0 = 1 := fun f g => rfl
    unfold graphIntegrand
    rw [e1, s1]
    rw [show parameterSign (graphFactors V (pointData j χ₀) τ (pointVariables j χ₀ a c false)
        (fun _ => Sum.inr (residualPosition j χ₀ a c false)) x y)
        (0 * (0 + 1) + boundaryCount (pointData j χ₀) (pointVariables j χ₀ a c false) * 0) = 1
      from e2 _ _]
    rw [mul_one, Units.val_one, Int.cast_one, one_mul, cond_false, one_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_inj]
    exact wedgeValue_two_zeroForms a (c * χ₀) _
  · have e1 : actionOrder V (pointData j χ₀) τ (pointVariables j χ₀ a c true)
        (HalfEdge.rank fun _ => Sum.inr (residualPosition j χ₀ a c true)) =
          [((1 : ℤ), 0), (-1, 1)] := rfl
    have e2 : ∀ f g : ConfigurationVector 0 0 1 [⋀^Fin 0]→L[ℝ] ℝ,
        parameterSign (l := pointVariables j χ₀ a c true) (k := 0)
          [(⟨0, f⟩, some ⟨1, Nat.one_lt_two⟩), (⟨0, g⟩, some ⟨0, Nat.two_pos⟩)] 0 = -1 := fun f g => rfl
    unfold graphIntegrand
    rw [e1, s1]
    rw [show parameterSign (graphFactors V (pointData j χ₀) τ (pointVariables j χ₀ a c true)
        (fun _ => Sum.inr (residualPosition j χ₀ a c true)) x y)
        (0 * (0 + 1) + boundaryCount (pointData j χ₀) (pointVariables j χ₀ a c true) * 0) = -1
      from e2 _ _]
    rw [one_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, cond_true,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact congrArg (fun z : ℝ => (-1 : ℂ) * (z : ℂ)) (wedgeValue_two_zeroForms a (c * χ₀) _)

/-- The boundary term `(i/ħ) ∫ α b` at one point, and the sign of exchanging the two variables,
both of odd degree. -/
theorem coeff_zero_feynmanState_point (V : Interaction 0 M Unit)
    (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M) (oN : Manifold.Orientation (𝓡 0) PointManifold)
    (j : PointManifold → M) (χ₀ a c : ℝ) (swap : Bool) :
    PowerSeries.coeff 0
        (feynmanState V (pointData j χ₀) oM oN (pointVariables j χ₀ a c swap)) =
      hbarMonomial ((bif swap then -1 else 1) * Complex.I *
        ((Manifold.frameSign (oN.toFun 0)
          (fun e => (Fin.cast finrank_euclideanSpace_fin e : Fin 0).elim0) : ℂ) *
            ((a : ℂ) * ((c : ℂ) * (χ₀ : ℂ))))) (-1) := by
  classical
  rw [feynmanState, PowerSeries.coeff_mk, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Fintype.sum_unique]
  set τ : Fin 0 → V.Monomial := default with hτ
  have hset : Finset.univ.filter (IsGraph V (pointData j χ₀) τ
      (pointVariables j χ₀ a c swap)) =
      {fun _ => Sum.inr (residualPosition j χ₀ a c swap)} := by
    ext P
    simp [isGraph_pointVariables]
  rw [hset, Finset.sum_singleton]
  unfold graphWeight
  have he : edgeCount V (pointData j χ₀) τ (pointVariables j χ₀ a c swap)
      (fun _ => Sum.inr (residualPosition j χ₀ a c swap)) = 0 := by
    simp [edgeCount]
  rw [he]
  have hb : ∀ b : Fin (boundaryCount (pointData j χ₀) (pointVariables j χ₀ a c swap)),
      blockAt (pointData j χ₀) (pointVariables j χ₀ a c swap) b = (true, [()]) := by
    intro b
    cases swap <;> obtain rfl : b = ⟨0, Nat.one_pos⟩ := Subsingleton.elim (α := Fin 1) b _ <;> rfl
  have hcard : boundaryCount (pointData j χ₀) (pointVariables j χ₀ a c swap) = 1 := by
    cases swap <;> rfl
  simp only [hb, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard,
    List.length_singleton]
  cases swap
  · rw [show configurationIntegral oM oN (graphIntegrand V (pointData j χ₀) τ
        (pointVariables j χ₀ a c false) fun _ => Sum.inr (residualPosition j χ₀ a c false)) = _
      from configurationIntegral_point oM oN _]
    erw [graphIntegrand_pointVariables V j χ₀ a c false τ]
    simp [blockConstant]
  · rw [show configurationIntegral oM oN (graphIntegrand V (pointData j χ₀) τ
        (pointVariables j χ₀ a c true) fun _ => Sum.inr (residualPosition j χ₀ a c true)) = _
      from configurationIntegral_point oM oN _]
    erw [graphIntegrand_pointVariables V j χ₀ a c true τ]
    simp [blockConstant]

end Point

section Rules

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M]

/-- The linear interaction `A`. -/
abbrev linearInteraction (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M] :
    Interaction 0 M Unit where
  Monomial := Unit
  arity _ := 1
  field _ _ := Sum.inl ()
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq _ := by simp [fieldDegree]
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _

/-- The graph on a bulk vertex `A` and a vertex of `[𝔸]`: one edge between them. -/
def oneEdge (j : PointManifold → M) (χ₀ a : ℝ)
    (h : HalfEdge (linearInteraction M) (pointData j χ₀) (fun _ : Fin 1 => ())
      [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), pointField j χ₀ a⟩]) :
    HalfEdge (linearInteraction M) (pointData j χ₀) (fun _ : Fin 1 => ())
      [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), pointField j χ₀ a⟩] ⊕
      Fin ([⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), pointField j χ₀ a⟩] :
        List ((pointData j χ₀).variables Unit).Point).length :=
  match h with
  | Sum.inl _ => Sum.inl (Sum.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩)
  | Sum.inr _ => Sum.inl (Sum.inl ⟨(0 : Fin 1), (0 : Fin 1)⟩)

/-- An `A` at a bulk vertex may be joined to the `B` at a vertex of `[𝔸]`. -/
theorem isGraph_oneEdge (j : PointManifold → M) (χ₀ a : ℝ) :
    IsGraph (linearInteraction M) (pointData j χ₀) _ _ (oneEdge j χ₀ a) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨v, q⟩ | ⟨b, q⟩) h' e
    · obtain rfl : v = 0 := Subsingleton.elim _ _
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl := Sum.inl.inj e
      exact ⟨rfl, Or.inl ⟨(), rfl, rfl⟩, fun g g' _ hg => Sum.inr_ne_inl hg |>.elim⟩
    · obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl := Sum.inl.inj e
      exact ⟨rfl, Or.inr ⟨(), rfl, rfl⟩, fun g g' hg _ => Sum.inr_ne_inl hg |>.elim⟩
  · rintro (h | h) p e <;> exact absurd e Sum.inl_ne_inr
  · intro p hp
    obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact absurd hp (Option.some_ne_none _)

/-- It has one edge. -/
theorem edgeCount_oneEdge (j : PointManifold → M) (χ₀ a : ℝ) :
    edgeCount (linearInteraction M) (pointData j χ₀) _ _ (oneEdge j χ₀ a) = 1 := by
  unfold edgeCount
  rw [Finset.filter_true_of_mem fun h _ => by rcases h with h | h <;> rfl, Finset.card_univ,
    Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  show ((∑ v : Fin 1, Fintype.card (Fin 1)) + ∑ b : Fin 1, _) / 2 = 1
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fintype.card_fin, Fintype.card_fin]
  exact congrArg (fun z : Bool × List Unit => (1 + z.2.length) / 2)
    (show blockAt (pointData j χ₀) _ _ = (true, [()]) from rfl)

/-- A residual coordinate `z` is carried by a field `A`. -/
theorem isGraph_oneLeaf (j : PointManifold → M) (χ₀ c : ℝ) :
    IsGraph (linearInteraction M) (pointData j χ₀) (fun _ : Fin 1 => ())
      [⟨Sum.inl (true, (), ()), c⟩] (fun _ => Sum.inr (0 : Fin 1)) := by
  refine ⟨fun h h' e => by simp at e, fun h p e => ?_, fun p _ => ?_⟩
  · obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rcases h with ⟨v, q⟩ | ⟨b, _⟩
    · exact ⟨(), (), Or.inl ⟨rfl, rfl⟩⟩
    · exact Fin.elim0 (show Fin 0 from b)
  · obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨Sum.inl ⟨(0 : Fin 1), (0 : Fin 1)⟩, rfl, ?_⟩
    rintro (⟨v, q⟩ | ⟨b, _⟩) _
    · obtain rfl : v = 0 := Subsingleton.elim _ _
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · exact Fin.elim0 (show Fin 0 from b)

/-- The monomials `BAA` and `AAB`. -/
abbrev twoCubics (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M] :
    Interaction 0 M Unit where
  Monomial := Bool
  arity _ := 3
  field t := bif t then ![Sum.inl (), Sum.inl (), Sum.inr ()] else ![Sum.inr (), Sum.inl (), Sum.inl ()]
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq t := by cases t <;> simp [fieldDegree, Fin.sum_univ_three]
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _

/-- The monomials at the two vertices. -/
def cubicVertices (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M] :
    Fin 2 → (twoCubics M).Monomial :=
  ![false, true]

/-- A residual variable for `A` and one for `B`. -/
abbrev twoLeaves (j : PointManifold → M) (χ₀ : ℝ) : List ((pointData j χ₀).variables Unit).Point :=
  [⟨Sum.inl (true, (), ()), (1 : ℝ)⟩, ⟨Sum.inl (false, (), ()), (1 : ℝ)⟩]

omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- The two `A` of a vertex `AAB` do not carry one residual variable. -/
theorem not_isGraph_sharedLeaf (j : PointManifold → M) (χ₀ : ℝ) :
    ¬ IsGraph (twoCubics M) (pointData j χ₀) (fun _ : Fin 1 => true) (twoLeaves j χ₀)
      (Sum.elim (fun h => Sum.inr ((![0, 0, 1] : Fin 3 → Fin 2) h.2))
        fun _ => Sum.inr (0 : Fin 2)) := by
  intro h
  obtain ⟨g, -, hg⟩ := h.2.2 (0 : Fin 2) rfl
  have e := (hg (Sum.inl ⟨(0 : Fin 1), (0 : Fin 3)⟩) rfl).trans
    (hg (Sum.inl ⟨(0 : Fin 1), (1 : Fin 3)⟩) rfl).symm
  simp at e

omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- The two `A` of a vertex `AAB` are not both joined to the `B` of another. -/
theorem not_isGraph_sharedEnd (j : PointManifold → M) (χ₀ : ℝ) :
    ¬ IsGraph (twoCubics M) (pointData j χ₀) (fun _ : Fin 2 => true) []
      (Sum.elim (fun h => Sum.inl (Sum.inl ⟨1 - h.1, (![2, 2, 0] : Fin 3 → Fin 3) h.2⟩))
        fun h => Sum.inl (Sum.inr h)) := by
  intro h
  have e := Sum.inl.inj (Sum.inl.inj (h.1 (Sum.inl ⟨(0 : Fin 2), (1 : Fin 3)⟩)
    (Sum.inl ⟨(1 : Fin 2), (2 : Fin 3)⟩) rfl).1)
  simp at e

/-- The first field of `BAA` joined to the first of `AAB`. -/
def cubicPairing (j : PointManifold → M) (χ₀ : ℝ)
    (h : HalfEdge (twoCubics M) (pointData j χ₀) (cubicVertices M) [⟨Sum.inl (true, (), ()), (1 : ℝ)⟩]) :
    HalfEdge (twoCubics M) (pointData j χ₀) (cubicVertices M) [⟨Sum.inl (true, (), ()), (1 : ℝ)⟩] ⊕
      Fin ([⟨Sum.inl (true, (), ()), (1 : ℝ)⟩] : List ((pointData j χ₀).variables Unit).Point).length :=
  if h = Sum.inl ⟨(0 : Fin 2), (0 : Fin 3)⟩ then Sum.inl (Sum.inl ⟨(1 : Fin 2), (0 : Fin 3)⟩)
  else if h = Sum.inl ⟨(1 : Fin 2), (0 : Fin 3)⟩ then Sum.inl (Sum.inl ⟨(0 : Fin 2), (0 : Fin 3)⟩)
  else Sum.inr (0 : Fin 1)

/-- Gathering an edge at its `A`-end, the `A`-end first, moves `B` past three odd fields. -/
theorem sortingSign_cubicPairing (j : PointManifold → M) (χ₀ : ℝ) :
    sortingSign (actionOrder (twoCubics M) (pointData j χ₀) _ _
      (HalfEdge.rank (cubicPairing j χ₀))) = -1 := by
  have e : actionOrder (twoCubics M) (pointData j χ₀) _ _ (HalfEdge.rank (cubicPairing j χ₀)) =
      [((0 : ℤ), 0), (-1, 9), (1, 4), (1, 6), (0, 1), (1, 8), (1, 10), (-1, 12)] := by
    rfl
  rw [e]
  simp [sortingSign, sortingParity]
  rfl

/-- The constants of boundary vertices with two fields in dimension one and with one `A` in
dimension two. -/
theorem blockConstant_values :
    blockConstant 0 true 2 = 1 ∧ blockConstant 1 false 1 = -Complex.I := by
  constructor <;> simp [blockConstant, Complex.I_sq]

/-- The constants of boundary vertices with two fields on a surface. -/
theorem blockConstant_surface :
    blockConstant 1 true 2 = -1 ∧ blockConstant 1 false 2 = -1 := by
  constructor <;> simp [blockConstant, Complex.I_sq]

/-- The linear interaction `A` of one of two components. -/
abbrev componentInteraction (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (0 + 1)) M] : Interaction 0 M Bool where
  Monomial := Unit
  arity _ := 1
  field _ _ := Sum.inl false
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq _ := by simp [fieldDegree]
  isSmooth _ := isSmoothForm_constantForm _
  closed _ := extDeriv_constantForm _

/-- An edge from that vertex to a vertex of `[𝔸]` for the component `i`. -/
def componentEdge (j : PointManifold → M) (χ₀ a : ℝ) (i : Bool)
    (h : HalfEdge (componentInteraction M) (pointData j χ₀) (fun _ : Fin 1 => ())
      [⟨Sum.inr (true, ⟨[i], List.cons_ne_nil _ _⟩, 0), pointField j χ₀ a⟩]) :
    HalfEdge (componentInteraction M) (pointData j χ₀) (fun _ : Fin 1 => ())
      [⟨Sum.inr (true, ⟨[i], List.cons_ne_nil _ _⟩, 0), pointField j χ₀ a⟩] ⊕
      Fin ([⟨Sum.inr (true, ⟨[i], List.cons_ne_nil _ _⟩, 0), pointField j χ₀ a⟩] :
        List ((pointData j χ₀).variables Bool).Point).length :=
  match h with
  | Sum.inl _ => Sum.inl (Sum.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩)
  | Sum.inr _ => Sum.inl (Sum.inl ⟨(0 : Fin 1), (0 : Fin 1)⟩)

omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- The `A` of one component is not joined to the `B` of another. -/
theorem not_isGraph_componentEdge (j : PointManifold → M) (χ₀ a : ℝ) :
    ¬ IsGraph (componentInteraction M) (pointData j χ₀) _ _ (componentEdge j χ₀ a true) := by
  intro h
  rcases (h.1 (Sum.inl ⟨(0 : Fin 1), (0 : Fin 1)⟩) _ rfl).2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, -⟩
  · obtain rfl : false = i := Sum.inl.inj h1
    exact Bool.false_ne_true (Sum.inr.inj (show (Sum.inr true : Bool ⊕ Bool) = _ from h2)).symm
  · exact Sum.inl_ne_inr h1

omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- It does not carry the residual variable of another component. -/
theorem not_isGraph_componentLeaf (j : PointManifold → M) (χ₀ c : ℝ) :
    ¬ IsGraph (componentInteraction M) (pointData j χ₀) (fun _ : Fin 1 => ())
      [⟨Sum.inl (true, true, ()), c⟩] fun _ => Sum.inr (0 : Fin 1) := by
  intro h
  obtain ⟨i, r, ⟨h1, h2⟩ | ⟨h1, -⟩⟩ := h.2.1 (Sum.inl ⟨(0 : Fin 1), (0 : Fin 1)⟩) (0 : Fin 1) rfl
  · obtain rfl : false = i := Sum.inl.inj h1
    exact Bool.false_ne_true (congrArg (fun p => p.2.1) (Sum.inl.inj h2)).symm
  · exact Sum.inl_ne_inr h1

/-- Representatives of residual fields on a manifold of dimension one: the function `f` and the
form `α` for `A`, the function `g` for `B`. -/
def leafData (j : PointManifold → M) (f g : M → ℝ)
    (α : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ) : GaugeData 0 M PointManifold where
  incl := j
  aPart := Set.univ
  Res := Bool
  deg r := bif r then 1 else 0
  chi
    | true => α
    | false => fun x => constantForm (f x) x
  chiDual
    | true => fun x => constantForm (g x) x
    | false => fun _ => 0
  eta := fun _ => 0

/-- The three residual variables. -/
def leafVariables (j : PointManifold → M) (f g : M → ℝ)
    (α : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ) :
    List ((leafData j f g α).variables Unit).Point :=
  [⟨Sum.inl (true, (), false), (1 : ℝ)⟩, ⟨Sum.inl (true, (), true), (1 : ℝ)⟩,
    ⟨Sum.inl (false, (), true), (1 : ℝ)⟩]

/-- The fields of a vertex `AAB` carry the three variables, in order. -/
def leafPairing (j : PointManifold → M) (f g : M → ℝ)
    (α : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ)
    (h : HalfEdge (twoCubics M) (leafData j f g α) (fun _ : Fin 1 => true)
      (leafVariables j f g α)) :
    HalfEdge (twoCubics M) (leafData j f g α) (fun _ : Fin 1 => true) (leafVariables j f g α) ⊕
      Fin (leafVariables j f g α).length :=
  match h with
  | Sum.inl h => Sum.inr (show Fin 3 from h.2)
  | Sum.inr h => (show Fin 0 from h.1).elim0

/-- The product of a form of degree one with functions. -/
theorem wedgeValue_functions_oneForm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b c : V [⋀^Fin 0]→L[ℝ] ℝ) (β : V [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin 1 → V) :
    wedgeValue [(⟨0, a⟩ : HomForm V), ⟨0, b⟩, ⟨1, β⟩, ⟨0, c⟩] w =
      a ![] * (b ![] * (β w * c ![])) := by
  rw [wedgeValue,
    dif_pos (show degreeSum [(⟨0, a⟩ : HomForm V), ⟨0, b⟩, ⟨1, β⟩, ⟨0, c⟩] = 1 from rfl)]
  refine (Manifold.LocalCohomology.wedgeAt_degree_zero a _ _).trans (congrArg (a ![] * ·) ?_)
  refine (Manifold.LocalCohomology.wedgeAt_degree_zero b _ _).trans (congrArg (b ![] * ·) ?_)
  refine (wedgeAt_one_zero_apply β _ _).trans (congrArg₂ (· * ·)
    (congrArg β (funext fun i => congrArg w (Subsingleton.elim _ _))) ?_)
  exact (Manifold.LocalCohomology.wedgeAt_degree_zero c _ _).trans (mul_one _)

omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] in
/-- The last variable is odd and passes the form `α` on its way to the left. -/
theorem graphIntegrand_leafPairing (j : PointManifold → M) (f g : M → ℝ)
    (α : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ) (x : M)
    (v : EuclideanSpace ℝ (Fin (0 + 1))) :
    graphIntegrand (twoCubics M) (leafData j f g α) (fun _ : Fin 1 => true)
        (leafVariables j f g α) (leafPairing j f g α) (fun _ => x) Fin.elim0
        (fun _ => (fun _ => v, Fin.elim0)) =
      -((f x * α x (fun _ => v) * g x : ℝ) : ℂ) := by
  have e1 : actionOrder (twoCubics M) (leafData j f g α) (fun _ : Fin 1 => true)
      (leafVariables j f g α) (HalfEdge.rank (leafPairing j f g α)) =
        [((0 : ℤ), 0), (1, 1), (1, 3), (-1, 5)] := rfl
  have s1 : sortingSign [((0 : ℤ), 0), (1, 1), (1, 3), (-1, 5)] = 1 := by decide
  have e2 : ∀ (a b c : ConfigurationVector 0 1 0 [⋀^Fin 0]→L[ℝ] ℝ)
      (β : ConfigurationVector 0 1 0 [⋀^Fin 1]→L[ℝ] ℝ),
      parameterSign (l := leafVariables j f g α) (k := 1)
        [(⟨0, a⟩, none), (⟨0, b⟩, some (0 : Fin 3)), (⟨1, β⟩, some (1 : Fin 3)),
          (⟨0, c⟩, some (2 : Fin 3))] 1 = -1 := fun a b c β => rfl
  unfold graphIntegrand
  rw [e1, s1]
  rw [show parameterSign (graphFactors (twoCubics M) (leafData j f g α) (fun _ : Fin 1 => true)
      (leafVariables j f g α) (leafPairing j f g α) (fun _ => x) Fin.elim0)
      (1 * (0 + 1) + boundaryCount (leafData j f g α) (leafVariables j f g α) * 0) = -1
    from e2 _ _ _ _]
  rw [one_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_inj,
    Complex.ofReal_inj]
  refine (wedgeValue_functions_oneForm _ _ _ _ _).trans ?_
  show (1 : ℝ) * (1 * f x * (1 * α x (fun _ => v) * (1 * g x))) = f x * α x (fun _ => v) * g x
  ring

end Rules

section TwoPoints

attribute [local instance] pairCharts isManifold_pairCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M] [T2Space M] [CompactSpace M]
  (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M) (oN : Manifold.Orientation (𝓡 0) Bool)

/-- The product of three constants. -/
theorem wedgeValue_three_zeroForms {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g h : V [⋀^Fin 0]→L[ℝ] ℝ) (w : Fin 0 → V) :
    wedgeValue [(⟨0, f⟩ : HomForm V), ⟨0, g⟩, ⟨0, h⟩] w =
      f Fin.elim0 * (g Fin.elim0 * h Fin.elim0) := by
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by decide
  rw [wedgeValue, dif_pos (show degreeSum [(⟨0, f⟩ : HomForm V), ⟨0, g⟩, ⟨0, h⟩] = 0 from rfl)]
  have h0 : ∀ (u : V [⋀^Fin 0]→L[ℝ] ℝ) (v v' : Fin 0 → V), u v = u v' := fun u v v' =>
    congrArg u (funext fun i => i.elim0)
  have key : ∀ (p q : V [⋀^Fin 0]→L[ℝ] ℝ) (v : Fin 0 → V),
      Manifold.wedgeAt p q v = p Fin.elim0 * q Fin.elim0 := by
    intro p q v
    refine (Manifold.WedgeAlgebra.wedgeAt_apply p q v).trans ?_
    show _ • ∑ σ : Equiv.Perm (Fin 0), _ = _
    rw [hp, Finset.sum_singleton]
    simp
    exact congrArg₂ (· * ·) (h0 p _ _) (h0 q _ _)
  show Manifold.wedgeAt f (Manifold.wedgeAt g (Manifold.wedgeAt h
    (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1))) (fun i => w (Fin.cast _ i)) = _
  refine (key f _ _).trans (congrArg (f Fin.elim0 * ·) ((key g _ _).trans
    (congrArg (g Fin.elim0 * ·) ((key h _ _).trans (mul_one _)))))

/-- Data on a one-dimensional manifold with two boundary points, the first in the
`A`-representation, and the constant propagator `1`. -/
def pairData (j : Bool → M) : GaugeData 0 M Bool where
  incl := j
  aPart := {true}
  Res := Unit
  deg _ := 1
  chi _ := fun _ => 0
  chiDual _ := fun _ => 0
  eta _ := (show (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) [⋀^Fin 0]→L[ℝ] ℝ
    from ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1)

/-- The constant `a` at the first point and `b` at the second. -/
def twoPointForm (a b : ℝ) (y : Bool) :
    TangentSpace (𝓡 0) y [⋀^Fin 0]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0) (bif y then a else b)

theorem isSmoothForm_pairForm (a b : ℝ) : Manifold.IsSmoothForm (𝓡 0) (twoPointForm a b) := fun x₀ => by
  have hc : ∀ g : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ, g = fun _ => g 0 :=
    fun g => funext fun z => congrArg g (Subsingleton.elim z 0)
  exact (hc (Manifold.formInChartB (𝓡 0) x₀ _)) ▸ contDiffOn_const

/-- The constant `a` on the first point. -/
def firstField (a : ℝ) : sideForms 0 Bool ({true} : Set Bool) 0 :=
  ⟨twoPointForm a 0, isSmoothForm_pairForm a 0, fun y hy => by
    cases y
    · ext v; rfl
    · exact absurd rfl hy⟩

/-- The constant `b` on the second point. -/
def secondField (b : ℝ) : sideForms 0 Bool ({true} : Set Bool)ᶜ 0 :=
  ⟨twoPointForm 0 b, isSmoothForm_pairForm 0 b, fun y hy => by
    cases y
    · exact absurd (by simp) hy
    · ext v; rfl⟩

/-- A composite field at each point. -/
def pairVariables (j : Bool → M) (a b : ℝ) : List ((pairData j).variables Unit).Point :=
  [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), firstField a⟩,
    ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), secondField b⟩]

/-- The edge between the two boundary vertices. -/
def pairEdge (V : Interaction 0 M Unit) (j : Bool → M) (a b : ℝ) (τ : Fin 0 → V.Monomial)
    (h : HalfEdge V (pairData j) τ (pairVariables j a b)) :
    HalfEdge V (pairData j) τ (pairVariables j a b) ⊕ Fin (pairVariables j a b).length :=
  match h with
  | Sum.inl g => g.1.elim0
  | Sum.inr ⟨c, _⟩ =>
      if (c : ℕ) = 0 then Sum.inl (Sum.inr ⟨(1 : Fin 2), (0 : Fin 1)⟩)
      else Sum.inl (Sum.inr ⟨(0 : Fin 2), (0 : Fin 1)⟩)

set_option maxHeartbeats 2000000 in
-- unfolding the signs of the concrete graph
/-- The form of the edge is the product of the fields at its two ends. -/
theorem graphIntegrand_pairEdge (V : Interaction 0 M Unit) (j : Bool → M) (a b : ℝ)
    (τ : Fin 0 → V.Monomial) (x : Fin 0 → M)
    (y : Fin (boundaryCount (pairData j) (pairVariables j a b)) → Bool)
    (w : Fin (0 * (0 + 1) + boundaryCount (pairData j) (pairVariables j a b) * 0) →
      ConfigurationVector 0 0 (boundaryCount (pairData j) (pairVariables j a b))) :
    graphIntegrand V (pairData j) τ (pairVariables j a b) (pairEdge V j a b τ) x y w =
      (((bif y (⟨0, Nat.two_pos⟩ : Fin 2) then a else 0) *
        (bif y (⟨1, Nat.one_lt_two⟩ : Fin 2) then 0 else b) : ℝ) : ℂ) := by
  have e1 : actionOrder V (pairData j) τ (pairVariables j a b)
      (HalfEdge.rank (pairEdge V j a b τ)) = [((1 : ℤ), 0), (-1, 5), (-1, 1), (1, 4)] := rfl
  have s1 : sortingSign [((1 : ℤ), 0), (-1, 5), (-1, 1), (1, 4)] = 1 := by decide
  have e2 : ∀ f g h : ConfigurationVector 0 0 2 [⋀^Fin 0]→L[ℝ] ℝ,
      parameterSign (l := pairVariables j a b) (k := 0)
        [(⟨0, f⟩, some ⟨0, Nat.two_pos⟩), (⟨0, g⟩, some ⟨1, Nat.one_lt_two⟩), (⟨0, h⟩, none)] 0 = 1 :=
    fun f g h => rfl
  unfold graphIntegrand
  rw [e1, s1]
  rw [show parameterSign (graphFactors V (pairData j) τ (pairVariables j a b)
      (pairEdge V j a b τ) x y) (0 * (0 + 1) + boundaryCount (pairData j) (pairVariables j a b) * 0) = 1
      from e2 _ _ _]
  rw [mul_one, Units.val_one, Int.cast_one, one_mul, Complex.ofReal_inj]
  refine (wedgeValue_three_zeroForms _ _ _ _).trans ?_
  show (bif y (⟨0, Nat.two_pos⟩ : Fin 2) then a else 0) *
    ((bif y (⟨1, Nat.one_lt_two⟩ : Fin 2) then 0 else b) * 1) = _
  rw [mul_one]

set_option maxHeartbeats 2000000 in
-- unfolding the concrete graph
/-- An edge in odd dimension counts with `-iħ`: with the two factors `i/ħ` of its ends the weight
is `(i/ħ)` times the signs of the points and the values of the fields. -/
theorem graphWeight_pairEdge (V : Interaction 0 M Unit) (j : Bool → M) (a b : ℝ)
    (τ : Fin 0 → V.Monomial) :
    graphWeight V (pairData j) oM oN τ (pairVariables j a b) (pairEdge V j a b τ) =
      hbarMonomial (Complex.I *
        ((pairSign oN true : ℂ) * (pairSign oN false : ℂ) * ((a : ℂ) * (b : ℂ)))) (-1) := by
  unfold graphWeight
  have hbc : boundaryCount (pairData j) (pairVariables j a b) = 2 := rfl
  rw [configurationIntegral_eq_pair oM oN hbc, graphIntegrand_pairEdge, graphIntegrand_pairEdge]
  have he : edgeCount V (pairData j) τ (pairVariables j a b) (pairEdge V j a b τ) = 1 := by
    unfold edgeCount
    rw [Finset.filter_true_of_mem fun h _ => ?_, Finset.card_univ, Fintype.card_sum,
      Fintype.card_sigma, Fintype.card_sigma]
    · show (0 + ∑ c : Fin 2, Fintype.card (Fin _)) / 2 = 1
      rw [Fin.sum_univ_two]
      show (0 + (Fintype.card (Fin 1) + Fintype.card (Fin 1))) / 2 = 1
      simp
    · rcases h with ⟨v, _⟩ | ⟨c, _⟩
      · exact v.elim0
      · dsimp only [pairEdge]; split_ifs <;> rfl
  have hp : (∏ c, blockConstant 0 (blockAt (pairData j) (pairVariables j a b) c).1
      (blockAt (pairData j) (pairVariables j a b) c).2.length) = Complex.I * Complex.I := by
    refine (Fin.prod_univ_two (fun c : Fin 2 => blockConstant 0
      (blockAt (pairData j) (pairVariables j a b) c).1
      (blockAt (pairData j) (pairVariables j a b) c).2.length)).trans ?_
    show blockConstant 0 true 1 * blockConstant 0 false 1 = _
    simp [blockConstant]
  have hl : (∑ c, ((blockAt (pairData j) (pairVariables j a b) c).2.length : ℤ)) = 2 :=
    (Fin.sum_univ_two (fun c : Fin 2 =>
      ((blockAt (pairData j) (pairVariables j a b) c).2.length : ℤ))).trans rfl
  rw [he, hp, hl]
  refine congrArg₂ hbarMonomial ?_ rfl
  show Complex.I ^ 0 * (Complex.I * Complex.I) * ((-1) ^ (0 + 1) * Complex.I) ^ 1 *
    (↑(pairSign oN true) * ↑(pairSign oN false) * (((a * b : ℝ) : ℂ) + ((0 * 0 : ℝ) : ℂ))) = _
  push_cast
  linear_combination (-(Complex.I * ((pairSign oN true : ℂ) * (pairSign oN false : ℂ) * ((a : ℂ) * b)))) * Complex.I_sq

/-- The data of `pairData` with the propagator `e`, a function of the points of the `A`-end and the
`B`-end. -/
def edgeData (j : Bool → M) (e : M × M → ℝ) : GaugeData 0 M Bool where
  incl := j
  aPart := {true}
  Res := Unit
  deg _ := 1
  chi _ := fun _ => 0
  chiDual _ := fun _ => 0
  eta p := (show (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) [⋀^Fin 0]→L[ℝ] ℝ
    from ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (e p))

/-- A composite field at each point. -/
def edgeVariables (j : Bool → M) (e : M × M → ℝ) (a b : ℝ) :
    List ((edgeData j e).variables Unit).Point :=
  [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), firstField a⟩,
    ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), secondField b⟩]

/-- The edge between the two boundary vertices. -/
def edgePairing (V : Interaction 0 M Unit) (j : Bool → M) (e : M × M → ℝ) (a b : ℝ)
    (τ : Fin 0 → V.Monomial) (h : HalfEdge V (edgeData j e) τ (edgeVariables j e a b)) :
    HalfEdge V (edgeData j e) τ (edgeVariables j e a b) ⊕ Fin (edgeVariables j e a b).length :=
  match h with
  | Sum.inl g => g.1.elim0
  | Sum.inr ⟨c, _⟩ =>
      if (c : ℕ) = 0 then Sum.inl (Sum.inr ⟨(1 : Fin 2), (0 : Fin 1)⟩)
      else Sum.inl (Sum.inr ⟨(0 : Fin 2), (0 : Fin 1)⟩)

omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- The propagator runs from the `A`-end, here at the vertex of `[𝔹]`, to the `B`-end. -/
theorem graphIntegrand_edgeData (V : Interaction 0 M Unit) (j : Bool → M) (e : M × M → ℝ)
    (a b : ℝ) (τ : Fin 0 → V.Monomial) (x : Fin 0 → M)
    (y : Fin (boundaryCount (edgeData j e) (edgeVariables j e a b)) → Bool)
    (w : Fin (0 * (0 + 1) + boundaryCount (edgeData j e) (edgeVariables j e a b) * 0) →
      ConfigurationVector 0 0 (boundaryCount (edgeData j e) (edgeVariables j e a b))) :
    graphIntegrand V (edgeData j e) τ (edgeVariables j e a b) (edgePairing V j e a b τ) x y w =
      (((bif y (⟨0, Nat.two_pos⟩ : Fin 2) then a else 0) *
        ((bif y (⟨1, Nat.one_lt_two⟩ : Fin 2) then 0 else b) *
          e (j (y (⟨1, Nat.one_lt_two⟩ : Fin 2)), j (y (⟨0, Nat.two_pos⟩ : Fin 2)))) : ℝ) : ℂ) := by
  have e1 : actionOrder V (edgeData j e) τ (edgeVariables j e a b)
      (HalfEdge.rank (edgePairing V j e a b τ)) = [((1 : ℤ), 0), (-1, 5), (-1, 1), (1, 4)] := rfl
  have s1 : sortingSign [((1 : ℤ), 0), (-1, 5), (-1, 1), (1, 4)] = 1 := by decide
  unfold graphIntegrand
  rw [e1, s1]
  have e2 : ∀ f g h : ConfigurationVector 0 0 2 [⋀^Fin 0]→L[ℝ] ℝ,
      parameterSign (W := (edgeData j e).variables Unit) (l := edgeVariables j e a b) (k := 0)
        [(⟨0, f⟩, some ⟨0, Nat.two_pos⟩), (⟨0, g⟩, some ⟨1, Nat.one_lt_two⟩), (⟨0, h⟩, none)] 0 = 1 := by
    intro f g h
    simp [parameterSign, parameterParity, sortingSign, sortingParity]
  rw [show parameterSign (graphFactors V (edgeData j e) τ (edgeVariables j e a b)
      (edgePairing V j e a b τ) x y)
      (0 * (0 + 1) + boundaryCount (edgeData j e) (edgeVariables j e a b) * 0) = 1 from e2 _ _ _]
  rw [mul_one, Units.val_one, Int.cast_one, one_mul, Complex.ofReal_inj]
  exact wedgeValue_three_zeroForms _ _ _ _

end TwoPoints

section Empty

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- On empty manifolds the integrals of every state converge. -/
theorem feynmanStateConverges_of_isEmpty [IsEmpty M] [IsEmpty N] :
    FeynmanStateConverges V G oM oN := by
  intro k τ l P _
  refine ⟨fun x y _ _ _ => ?_, fun c e => ?_⟩
  · obtain ⟨Ω, hΩ⟩ := Supplements.isTopForm_wedgeValue (n := n)
      (fun x y => (graphFactors V G τ l P x y).map Prod.fst) x y
    exact ⟨(((sortingSign (actionOrder V G τ l (HalfEdge.rank P)) *
      parameterSign (graphFactors V G τ l P x y) (k * (n + 1) + boundaryCount G l * n) : ℤˣ) : ℤ) :
        ℂ) • Ω, fun w => congrArg (HMul.hMul _) (hΩ w)⟩
  rcases k with _ | k
  · have : IsEmpty (Fin (boundaryCount G l)) := ⟨fun b => isEmptyElim (e b)⟩
    have : IsFiniteMeasure (volume : Measure ((Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) ×
        (Fin (boundaryCount G l) → EuclideanSpace ℝ (Fin n)))) :=
      ⟨by simp [Measure.volume_eq_prod, ← univ_prod_univ, volume_pi, Measure.pi_univ]⟩
    exact (Integrable.of_finite).integrableOn
  · exact isEmptyElim (c 0)

end Empty

section Vacuum

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N]
  (α : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ)
  (hs : Manifold.IsSmoothForm (𝓡∂ (0 + 1)) α) (hc : Manifold.extDeriv (𝓡∂ (0 + 1)) α = 0)

/-- The interaction of one monomial without fields, on a manifold of dimension one. -/
@[reducible] def vacuum : Interaction 0 M Unit where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 0
  field _ p := p.elim0
  coeffDegree _ := 1
  coeff _ := α
  degree_eq _ := by simp
  isSmooth _ := hs
  closed _ := hc

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (G : GaugeData 0 M N) (oM : Manifold.Orientation (𝓡∂ (0 + 1)) M) (oN : Manifold.Orientation (𝓡 0) N)

/-- The weighted coefficient of `α` in one chart, zero off it. -/
def chartDensity (c : M) : EuclideanSpace ℝ (Fin (0 + 1)) → ℂ :=
  (extChartAt (𝓡∂ (0 + 1)) c).target.indicator fun z =>
    let x := (extChartAt (𝓡∂ (0 + 1)) c).symm z
    let w := fun a => tangentCoordChange (𝓡∂ (0 + 1)) c x x (EuclideanSpace.single a 1)
    ((((Manifold.chartPartition (𝓡∂ (0 + 1)) M).1 c x) *
      Manifold.frameSign (oM.toFun x) fun a =>
        tangentCoordChange (𝓡∂ (0 + 1)) c x x
          (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1) : ℝ) : ℂ) *
      ((α x w : ℝ) : ℂ)

variable {α} in
include hs in
omit [T2Space M] [CompactSpace M] in
/-- A smooth form is continuous in the charts. -/
theorem continuousInCharts_ofReal :
    Manifold.ContinuousInCharts (𝓡∂ (0 + 1)) fun x =>
      Complex.ofRealCLM.compContinuousAlternatingMap (α x) :=
  fun c v => Complex.continuous_ofReal.comp_continuousOn (hs.continuousInCharts _ c v)

include hs in
/-- The weighted coefficient of a smooth form is integrable. -/
theorem integrable_chartDensity (c : M) : Integrable (chartDensity α oM c) := by
  have hm := Manifold.measurableSet_extChartAt_target (𝓡∂ (0 + 1)) c
  refine (integrable_indicator_iff hm).2 ((integrableOn_chartTerm oM
    (continuousInCharts_ofReal hs) c).congr_fun (fun z _ => ?_) hm)
  simp only [chartTerm, stdBasis_apply, Complex.real_smul]
  rfl

/-- Up to two vertices without fields the state has the one graph without edges. -/
theorem coeff_feynmanState_vacuum {k : ℕ} (hk : k ≤ 2) :
    PowerSeries.coeff k (feynmanState (vacuum α hs hc) G oM oN []) =
      hbarMonomial ((k.factorial : ℂ)⁻¹ * Complex.I ^ k * configurationIntegral (m := 0) oM oN
        (fun x _ w => ((wedgeValue ((List.finRange k).map fun v =>
          (⟨1, (show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin 1]→L[ℝ] ℝ from α (x v)).compContinuousLinearMap
            ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))⟩ :
            HomForm (ConfigurationVector 0 k 0))) w : ℝ) : ℂ))) (-(k : ℤ)) := by
  classical
  rw [feynmanState, PowerSeries.coeff_mk, Fintype.sum_unique]
  have hu : ∀ h : HalfEdge (vacuum α hs hc) G (default : Fin k → Unit) [], False := by
    rintro (⟨v, p⟩ | ⟨b, _⟩)
    · exact Fin.elim0 p
    · exact Fin.elim0 (show Fin 0 from b)
  rw [Finset.sum_eq_single (fun h => (hu h).elim)
    (fun P _ hP => absurd (funext fun h => (hu h).elim) hP)
    (fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => (hu h).elim,
      fun h => (hu h).elim, fun a => a.elim0⟩) h)]
  unfold graphWeight
  have : IsEmpty (HalfEdge (vacuum α hs hc) G (default : Fin k → Unit) []) := ⟨hu⟩
  have : IsEmpty (Fin (boundaryCount G ([] : List (G.variables Unit).Point))) :=
    ⟨fun b => Fin.elim0 (show Fin 0 from b)⟩
  have he : edgeCount (vacuum α hs hc) G (default : Fin k → Unit) [] (fun h => (hu h).elim) = 0 := by
    simp [edgeCount, Finset.univ_eq_empty]
  rw [he]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, mul_one, pow_zero,
    Nat.cast_zero, sub_zero, zero_sub]
  unfold hbarMonomial
  rw [← smul_mul_assoc, LaurentPolynomial.smul_eq_C_mul, ← map_mul, ← mul_assoc]
  congr 3
  have hint : ∀ (x : Fin k → M) y w,
      graphIntegrand (vacuum α hs hc) G (default : Fin k → Unit) [] (fun h => (hu h).elim) x y w =
        ((wedgeValue ((List.finRange k).map fun v =>
          (⟨1, (show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin 1]→L[ℝ] ℝ from α (x v)).compContinuousLinearMap
            ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))⟩ :
            HomForm (ConfigurationVector 0 k 0))) w : ℝ) : ℂ) := by
    intro x y w
    interval_cases k <;>
      (refine (congrArg (fun z : ℤˣ => (((z : ℤ) : ℂ)) * _) (show _ = (1 : ℤˣ) from by rfl)).trans ?_
       rw [Units.val_one, Int.cast_one, one_mul]
       rfl)
  exact congrArg (configurationIntegral oM oN) (funext fun x => funext fun y => funext fun w => hint x y w)

/-- The form on the configurations of `k` bulk points. -/
def vacuumForm (k : ℕ) : (Fin k → M) → (Fin 0 → N) →
    (Fin (k * (0 + 1) + 0 * 0) → ConfigurationVector 0 k 0) → ℂ :=
  fun x _ w => ((wedgeValue ((List.finRange k).map fun v =>
          (⟨1, (show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin 1]→L[ℝ] ℝ from α (x v)).compContinuousLinearMap
            ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))⟩ :
            HomForm (ConfigurationVector 0 k 0))) w : ℝ) : ℂ)

/-- The product of two forms of degree one on two vectors. -/
theorem wedgeValue_two_oneForms {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : V [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin 2 → V) :
    wedgeValue [(⟨1, f⟩ : HomForm V), ⟨1, g⟩] w =
      f (fun _ => w 0) * g (fun _ => w 1) - f (fun _ => w 1) * g (fun _ => w 0) := by
  rw [wedgeValue, dif_pos (show degreeSum [(⟨1, f⟩ : HomForm V), ⟨1, g⟩] = 2 from rfl)]
  refine (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans ?_
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hg : ∀ v : Fin 1 → V, wedgeList [(⟨1, g⟩ : HomForm V)] v = g (fun _ => v 0) := by
    intro v
    refine (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans ?_
    show _ • ∑ σ : Equiv.Perm (Fin 1), _ = _
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} from by decide, Finset.sum_singleton]
    simp [degreeSum, wedgeList]
    show (((Equiv.Perm.sign (1 : Equiv.Perm (Fin 1)) : ℤˣ) : ℤ) : ℝ) * (g _ * 1) = g _
    simp
    exact congrArg g (funext fun a => congrArg v (Subsingleton.elim _ _))
  show _ • ∑ σ : Equiv.Perm (Fin 2), _ = _
  rw [hp, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [degreeSum]
  erw [hg, hg, Equiv.Perm.sign_swap (show (0 : Fin 2) ≠ 1 by decide), Equiv.Perm.sign_one]
  have ha : ∀ a : Fin 1, a = 0 := fun a => Subsingleton.elim _ _
  simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul, ← sub_eq_add_neg]
  congr 2 <;> (congr 1; funext a; rw [show a = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]; rfl)

/-- One form of degree one alone. -/
theorem wedgeValue_oneForm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin 1 → V) : wedgeValue [(⟨1, f⟩ : HomForm V)] w = f w := by
  rw [wedgeValue, dif_pos (show degreeSum [(⟨1, f⟩ : HomForm V)] = 1 from rfl)]
  refine (Manifold.WedgeAlgebra.wedgeAt_apply _ _ _).trans ?_
  show _ • ∑ σ : Equiv.Perm (Fin 1), _ = _
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} from by decide, Finset.sum_singleton]
  simp [degreeSum, wedgeList]
  show (((Equiv.Perm.sign (1 : Equiv.Perm (Fin 1)) : ℤˣ) : ℤ) : ℝ) * (f _ * 1) = f _
  simp
  exact congrArg f (funext fun a => congrArg w (Subsingleton.elim _ _))

/-- In a product of charts the coefficient is the product of those of the points. -/
theorem configurationIntegrand_vacuumForm {k : ℕ} (hk : k = 1 ∨ k = 2) (c : Fin k → M)
    (u : ConfigurationVector 0 k 0) (hu : ∀ v, u.1 v ∈ (extChartAt (𝓡∂ (0 + 1)) (c v)).target) :
    configurationIntegrand oM oN (vacuumForm (N := N) α k) c Fin.elim0 u =
      ∏ v, chartDensity α oM (c v) (u.1 v) := by
  simp only [chartDensity, Set.indicator_of_mem (hu _), Finset.prod_mul_distrib]
  unfold configurationIntegrand vacuumForm configurationSign
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib]
  congr 1
  rcases hk with rfl | rfl
  · rw [Fin.prod_univ_one, Complex.ofReal_inj]
    refine (wedgeValue_oneForm _ _).trans (congrArg (α _) (funext fun a => ?_))
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    have e0 : coordinateIndex 0 1 0 0 = Sum.inl (0, 0) := rfl
    set x : Fin 1 → M := fun v => (extChartAt (𝓡∂ (0 + 1)) (c v)).symm (u.1 v)
    set y : Fin 0 → N := fun v => (extChartAt (𝓡 0) (Fin.elim0 v : N)).symm (u.2 v)
    show (configurationFrame (n := 0) c x (Fin.elim0 : Fin 0 → N) y 0).1 0 =
      tangentCoordChange (𝓡∂ (0 + 1)) (c 0) (x 0) (x 0) (EuclideanSpace.single 0 1)
    simp only [configurationFrame, e0, Pi.single_eq_same]
  · rw [Fin.prod_univ_two, ← Complex.ofReal_mul, Complex.ofReal_inj]
    refine (wedgeValue_two_oneForms _ _ _).trans ?_
    have e0 : coordinateIndex 0 2 0 0 = Sum.inl (0, 0) := rfl
    have e1 : coordinateIndex 0 2 0 1 = Sum.inl (1, 0) := rfl
    have hz : ∀ x : M, (α x) (fun _ => 0) = 0 := fun x => (α x).map_coord_zero (0 : Fin 1) rfl
    set x : Fin 2 → M := fun v => (extChartAt (𝓡∂ (0 + 1)) (c v)).symm (u.1 v)
    set y : Fin 0 → N := fun v => (extChartAt (𝓡 0) (Fin.elim0 v : N)).symm (u.2 v)
    show α (x 0) (fun _ => (configurationFrame c x (Fin.elim0 : Fin 0 → N) y 0).1 0) *
        α (x 1) (fun _ => (configurationFrame c x (Fin.elim0 : Fin 0 → N) y 1).1 1) -
      α (x 0) (fun _ => (configurationFrame c x (Fin.elim0 : Fin 0 → N) y 1).1 0) *
        α (x 1) (fun _ => (configurationFrame c x (Fin.elim0 : Fin 0 → N) y 0).1 1) =
      α (x 0) (fun a => tangentCoordChange (𝓡∂ (0 + 1)) (c 0) (x 0) (x 0) (EuclideanSpace.single a 1)) *
        α (x 1) (fun a => tangentCoordChange (𝓡∂ (0 + 1)) (c 1) (x 1) (x 1) (EuclideanSpace.single a 1))
    simp only [configurationFrame, e0, e1, Pi.single_eq_same,
      Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    erw [hz, zero_mul, sub_zero]
    congr 1 <;> (congr 1; funext a; rw [Subsingleton.elim (α := Fin 1) a 0])

/-- A measurable set of pairs of points of the line with at most one second point for each first
one is null. -/
theorem volume_eq_zero_of_subsingleton_sections {D : Set (Fin 2 → EuclideanSpace ℝ (Fin (0 + 1)))}
    (hD : MeasurableSet D)
    (h : ∀ a, {z | ![a, z] ∈ D}.Subsingleton) : volume D = 0 := by
  have hp : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := EuclideanSpace ℝ (Fin (0 + 1)))).symm
      (volume.prod volume) volume :=
    MeasurePreserving.symm MeasurableEquiv.finTwoArrow (volume_preserving_finTwoArrow _)
  rw [← hp.measure_preimage hD.nullMeasurableSet]
  refine (Measure.measure_prod_null
    (hD.preimage (MeasurableEquiv.finTwoArrow (α := EuclideanSpace ℝ (Fin (0 + 1)))).symm.measurable)).2 ?_
  exact Filter.Eventually.of_forall fun a => (Set.Subsingleton.anti (h a) fun z hz => hz).measure_zero _

omit [IsManifold (𝓡∂ (0 + 1)) ∞ M] [IsManifold (𝓡 0) ∞ N] [CompactSpace M] [T2Space N]
  [CompactSpace N] in
/-- Almost all pairs of coordinates give distinct points. -/
theorem configurationTarget_ae {k : ℕ} (hk : k ≤ 2) (c : Fin k → M) :
    configurationTarget (N := N) (n := 0) c (Fin.elim0 : Fin 0 → N) =ᵐ[volume]
      {u : ConfigurationVector 0 k 0 | ∀ v, u.1 v ∈ (extChartAt (𝓡∂ (0 + 1)) (c v)).target} := by
  let φ := fun v => (extChartAt (𝓡∂ (0 + 1)) (c v))
  let A : Set (Fin k → EuclideanSpace ℝ (Fin (0 + 1))) := Set.univ.pi fun v => (φ v).target
  have hA : MeasurableSet A :=
    MeasurableSet.univ_pi fun v => Manifold.measurableSet_extChartAt_target _ (c v)
  let I : Set (Fin k → EuclideanSpace ℝ (Fin (0 + 1))) :=
    {p | p ∈ A ∧ Function.Injective fun v => (φ v).symm (p v)}
  have hI : MeasurableSet I := measurableSet_injective hA _ fun v =>
    (continuousOn_extChartAt_symm (c v)).comp (continuous_apply v).continuousOn
      fun p hp => hp v (Set.mem_univ v)
  have hnull : volume (A \ I) = 0 := by
    rcases Nat.lt_or_ge k 2 with h | h
    · have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.2 (by omega)
      simp [show A \ I = ∅ from Set.eq_empty_iff_forall_notMem.2 fun p hp =>
        hp.2 ⟨hp.1, Function.injective_of_subsingleton _⟩]
    · obtain rfl : k = 2 := le_antisymm hk h
      refine volume_eq_zero_of_subsingleton_sections (hA.diff hI) fun a => ?_
      intro b hb b' hb'
      have key : ∀ z : EuclideanSpace ℝ (Fin (0 + 1)), ![a, z] ∈ A \ I →
          (φ 1).symm z = (φ 0).symm a ∧ z ∈ (φ 1).target := by
        intro z hz
        refine ⟨?_, by simpa using hz.1 1 (Set.mem_univ _)⟩
        by_contra hne
        refine hz.2 ⟨hz.1, fun v w hvw => ?_⟩
        fin_cases v <;> fin_cases w <;> first | rfl | exact absurd (by simpa using hvw) hne |
          exact absurd (by simpa using hvw.symm) hne
      obtain ⟨h1, hb1⟩ := key b (by simpa using hb)
      obtain ⟨h2, hb2⟩ := key b' (by simpa using hb')
      exact (φ 1).symm.injOn hb1 hb2 (h1.trans h2.symm)
  have hpre : volume (Prod.fst ⁻¹' (A \ I) : Set (ConfigurationVector 0 k 0)) = 0 :=
    Measure.quasiMeasurePreserving_fst.preimage_null hnull
  refine (ae_eq_set.2 ⟨?_, ?_⟩)
  · exact measure_mono_null (fun u hu => absurd hu.1.1 hu.2) (measure_empty (μ := volume))
  · refine measure_mono_null ?_ hpre
    intro u hu
    exact ⟨fun v _ => hu.1 v, fun hI' => hu.2 ⟨hu.1, fun v => v.elim0, hI'.2,
      Function.injective_of_subsingleton _⟩⟩

include hs in
/-- The form on the configurations of one or two points is integrable. -/
theorem isConfigurationIntegrable_vacuumForm {k : ℕ} (hk : k = 1 ∨ k = 2) :
    IsConfigurationIntegrable oM oN (vacuumForm (N := N) α k) := by
  refine ⟨(Supplements.isTopForm_wedgeValue _).isConfigurationForm, fun c e => ?_⟩
  obtain rfl : e = Fin.elim0 := Subsingleton.elim _ _
  have h : Integrable (fun u : ConfigurationVector 0 k 0 => ∏ v, chartDensity α oM (c v) (u.1 v)) :=
    (Integrable.fintype_prod fun v => integrable_chartDensity α hs oM (c v)).comp_fst _
  exact h.integrableOn.congr_fun (fun u hu =>
    (configurationIntegrand_vacuumForm α oM oN hk c u hu.1).symm) measurableSet_target

include hs in
/-- The integral over one or two points is the power of that over one chart after another. -/
theorem configurationIntegral_vacuumForm {k : ℕ} (hk : k = 1 ∨ k = 2) :
    configurationIntegral oM oN (vacuumForm (N := N) α k) =
      (∑ᶠ c : M, ∫ z, chartDensity α oM c z) ^ k := by
  classical
  have hfin : (Function.support fun c : M => ∫ z, chartDensity α oM c z).Finite := by
    refine ((Manifold.chartPartition (𝓡∂ (0 + 1)) M).1.locallyFinite.finite_nonempty_of_compact).subset ?_
    intro c hc
    by_contra h
    refine hc (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_))
    have h' := Function.support_eq_empty_iff.1 (Set.not_nonempty_iff_eq_empty.1 h)
    simp [chartDensity, Set.indicator, h']
  refine (if_pos (isConfigurationIntegrable_vacuumForm α hs oM oN hk)).trans ?_
  let e : (Fin k → M) ≃ (Fin k → M) × (Fin 0 → N) :=
    ⟨fun c => (c, Fin.elim0), Prod.fst, fun _ => rfl,
      fun p => Prod.ext rfl (Subsingleton.elim _ _)⟩
  rw [← finsum_comp_equiv e]
  have hint : ∀ c : Fin k → M,
      (∫ u in configurationTarget (N := N) c (Fin.elim0 : Fin 0 → N),
        configurationIntegrand oM oN (vacuumForm (N := N) α k) c Fin.elim0 u) =
      ∏ v, ∫ z, chartDensity α oM (c v) z := by
    intro c
    rw [setIntegral_congr_set (configurationTarget_ae (N := N) (by omega) c)]
    let B : Set (ConfigurationVector 0 k 0) :=
      {u | ∀ v, u.1 v ∈ (extChartAt (𝓡∂ (0 + 1)) (c v)).target}
    have hB : MeasurableSet B := by
      have : B = Prod.fst ⁻¹' (Set.univ.pi fun v => (extChartAt (𝓡∂ (0 + 1)) (c v)).target) := by
        ext u; simp [B]
      rw [this]
      exact (MeasurableSet.univ_pi fun v => Manifold.measurableSet_extChartAt_target _ (c v)).preimage measurable_fst
    rw [setIntegral_congr_fun hB fun u hu => configurationIntegrand_vacuumForm α oM oN hk c u hu,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_]
    · rw [Measure.volume_eq_prod, ← integral_fintype_prod_volume_eq_prod,
        integral_fun_fst (fun x : Fin k → EuclideanSpace ℝ (Fin (0 + 1)) => ∏ v, chartDensity α oM (c v) (x v))]
      rw [show (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin 0))).real Set.univ = 1 by
        simp [Measure.real, volume_pi], one_smul]
    · obtain ⟨v, hv⟩ := not_forall.1 hu
      exact Finset.prod_eq_zero (Finset.mem_univ v) (Set.indicator_of_notMem hv _)
  refine (finsum_congr hint).trans ?_
  rw [finsum_eq_sum_of_support_subset (fun c => ∫ z, chartDensity α oM c z)
      (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ (s := Fintype.piFinset fun _ : Fin k => hfin.toFinset) ?_]
  · rw [Finset.sum_prod_piFinset hfin.toFinset fun _ c => ∫ z, chartDensity α oM c z,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro c hc
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Set.Finite.mem_toFinset]
    exact fun v => fun h => hc (Finset.prod_eq_zero (Finset.mem_univ v) h)

/-- A vertex without fields counts with `i/ħ` times the integral of its coefficient. -/
theorem coeff_one_feynmanState_vacuum :
    PowerSeries.coeff 1 (feynmanState (vacuum α hs hc) G oM oN []) =
      hbarMonomial (Complex.I * Manifold.integral (𝓡∂ (0 + 1)) oM
        (fun x => Complex.ofRealCLM.compContinuousAlternatingMap (α x))) (-1) := by
  rw [coeff_feynmanState_vacuum α hs hc G oM oN (by norm_num : (1 : ℕ) ≤ 2),
    ← configurationIntegral_one_bulk_point oM oN (continuousInCharts_ofReal hs)]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one]
  congr 3
  funext x _ w
  exact congrArg Complex.ofReal (wedgeValue_oneForm _ _)

/-- The state is the exponential: two such vertices give half the square of one. -/
theorem coeff_two_feynmanState_vacuum :
    PowerSeries.coeff 2 (feynmanState (vacuum α hs hc) G oM oN []) =
      (2 : ℂ)⁻¹ • PowerSeries.coeff 1 (feynmanState (vacuum α hs hc) G oM oN []) ^ 2 := by
  have h1 : configurationIntegral oM oN (vacuumForm (N := N) α 1) = _ :=
    configurationIntegral_vacuumForm α hs oM oN (Or.inl rfl)
  have h2 : configurationIntegral oM oN (vacuumForm (N := N) α 2) = _ :=
    configurationIntegral_vacuumForm α hs oM oN (Or.inr rfl)
  unfold vacuumForm at h1 h2
  rw [coeff_feynmanState_vacuum α hs hc G oM oN le_rfl,
    coeff_feynmanState_vacuum α hs hc G oM oN (by norm_num : (1 : ℕ) ≤ 2), h1, h2]
  simp only [hbarMonomial, mul_pow, LaurentPolynomial.T_pow, ← map_pow, ← smul_mul_assoc,
    LaurentPolynomial.smul_eq_C_mul, ← map_mul]
  norm_num [Nat.factorial]
  try ring_nf

end Vacuum

section Singular

attribute [local instance] intervalCharts isManifold_intervalCharts

variable (oM : Manifold.Orientation (𝓡∂ (0 + 1)) (Icc (0 : ℝ) 1))
  (oN : Manifold.Orientation (𝓡 0) PointManifold)

/-- Gauge data on the interval with the representative `dt / t`, which is not smooth at `0`. -/
def singularData : GaugeData 0 (Icc (0 : ℝ) 1) PointManifold where
  incl _ := ⊥
  aPart := Set.univ
  Res := Unit
  deg _ := 1
  chi _ x := (show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin 1]→L[ℝ] ℝ from (x : ℝ)⁻¹ •
    ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin (0 + 1))) ℝ (0 : Fin 1)
      (EuclideanSpace.proj (0 : Fin (0 + 1))))
  chiDual _ := fun _ => 0
  eta := fun _ => 0

/-- The residual variable of the test. -/
def singularVariables : List (singularData.variables Unit).Point :=
  [⟨Sum.inl (true, (), ()), (1 : ℝ)⟩]

/-- The product of a constant with a form of degree one. -/
theorem wedgeValue_const_oneForm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V [⋀^Fin 0]→L[ℝ] ℝ) (f : V [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin 1 → V) :
    wedgeValue [(⟨0, g⟩ : HomForm V), ⟨1, f⟩] w = g Fin.elim0 * f w := by
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
  rw [wedgeValue, dif_pos (show degreeSum [(⟨0, g⟩ : HomForm V), ⟨1, f⟩] = 1 from rfl)]
  show Manifold.wedgeAt g (Manifold.wedgeAt f (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1))
    (fun i => w (Fin.cast _ i)) = _
  rw [Manifold.WedgeAlgebra.wedgeAt_apply]
  show _ • ∑ σ : Equiv.Perm (Fin 1), _ = _
  rw [hp, Finset.sum_singleton]
  simp only [Manifold.WedgeAlgebra.wedgeAt_apply, Manifold.WedgeAlgebra.altSum]
  simp
  exact Or.inl (congrArg g (funext fun i => i.elim0))

/-- With a representative which is not smooth at the boundary a state need not converge. -/
theorem not_feynmanStateConverges_singular :
    ¬ FeynmanStateConverges (linearInteraction (Icc (0 : ℝ) 1)) singularData oM oN := by
  intro h
  let τ : Fin 1 → (linearInteraction (Icc (0 : ℝ) 1)).Monomial := fun _ => ()
  let P : HalfEdge (linearInteraction (Icc (0 : ℝ) 1)) singularData τ singularVariables →
      HalfEdge (linearInteraction (Icc (0 : ℝ) 1)) singularData τ singularVariables ⊕
        Fin singularVariables.length := fun _ => Sum.inr (0 : Fin 1)
  have hP : IsGraph (linearInteraction (Icc (0 : ℝ) 1)) singularData τ singularVariables P := by
    refine ⟨fun a b e => by simp [P] at e, fun a p e => ?_, fun p _ => ?_⟩
    · obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rcases a with ⟨v, q⟩ | ⟨b, _⟩
      · exact ⟨(), (), Or.inl ⟨rfl, rfl⟩⟩
      · exact Fin.elim0 (show Fin 0 from b)
    · obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine ⟨Sum.inl ⟨(0 : Fin 1), (0 : Fin 1)⟩, rfl, fun a _ => ?_⟩
      rcases a with ⟨v, q⟩ | ⟨b, _⟩
      · obtain rfl : v = 0 := Subsingleton.elim _ _
        obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl
      · exact Fin.elim0 (show Fin 0 from b)
  refine not_isConfigurationIntegrable_of_inv_le oM oN
    (F := graphIntegrand (linearInteraction (Icc (0 : ℝ) 1)) singularData τ singularVariables P) ?_ (h 1 τ _ P hP)
  intro c x u hc hx _ hux
  have hs : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {κ : Type} [Fintype κ] [DecidableEq κ]
      (o : _root_.Orientation ℝ V κ) (v : κ → V), |Manifold.frameSign o v| = 1 := by
    intro V _ _ κ _ _ o v
    unfold Manifold.frameSign
    split_ifs <;> simp
  have hu : ∀ (z : ℤˣ), ‖(((z : ℤ)) : ℂ)‖ = 1 := by
    intro z; rcases Int.units_eq_one_or z with rfl | rfl <;> simp
  subst hux
  set x := (extChartAt (𝓡∂ (0 + 1)) c).symm (u.1 0)
  simp only [configurationIntegrand, configurationSign, Fin.prod_univ_one]
  have : IsEmpty (Fin (boundaryCount singularData singularVariables)) :=
    ⟨fun b => (show Fin 0 from b).elim0⟩
  simp only [Finset.univ_eq_empty, Finset.prod_empty]
  simp only [mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  refine le_of_eq (congrArg₂ (· * ·) ((congrArg (_ * ·) (hs _ _)).trans (mul_one _)).symm ?_)
  unfold graphIntegrand
  rw [norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]
  erw [wedgeValue_const_oneForm]
  congr 1
  have ha : achart (EuclideanHalfSpace (0 + 1)) c = achart (EuclideanHalfSpace (0 + 1)) x := by
    apply Subtype.ext
    simp only [coe_achart]
    exact (Icc_chartedSpaceChartAt_of_le_top hc).trans (Icc_chartedSpaceChartAt_of_le_top hx).symm
  have hd : tangentCoordChange (𝓡∂ (0 + 1)) c x x (EuclideanSpace.single 0 1) =
      EuclideanSpace.single 0 1 := by
    rw [show tangentCoordChange (𝓡∂ (0 + 1)) c x x = tangentCoordChange (𝓡∂ (0 + 1)) x x x by
      unfold tangentCoordChange; rw [ha]]
    exact tangentCoordChange_self (mem_extChartAt_source x)
  show (x : ℝ)⁻¹ = 1 * (1 * ((x : ℝ)⁻¹ * ((configurationFrame (n := 0) (fun _ : Fin 1 => c) (fun _ => x)
    (Fin.elim0 : Fin 0 → PointManifold)
    (fun v => (extChartAt (𝓡 0) (v.elim0 : PointManifold)).symm (u.2 v)) 0).1 0) 0))
  unfold configurationFrame
  rw [show coordinateIndex 0 1 0 0 =
    (Sum.inl ((0 : Fin 1), (0 : Fin (0 + 1))) : (Fin 1 × Fin (0 + 1)) ⊕ (Fin 0 × Fin 0)) by decide]
  show (x : ℝ)⁻¹ = 1 * (1 * ((x : ℝ)⁻¹ * ((Pi.single (0 : Fin 1)
    (tangentCoordChange (𝓡∂ (0 + 1)) c x x (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ))) :
    Fin 1 → EuclideanSpace ℝ (Fin (0 + 1))) 0) 0))
  rw [Pi.single_eq_same, hd]
  simp

end Singular

/-- The first of the factors, of degree one, takes each of the arguments in turn. -/
theorem wedgeValue_oneForm_cons {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 1]→L[ℝ] ℝ) (l : List (HomForm V)) {q : ℕ} (w : Fin (q + 1) → V) :
    wedgeValue (⟨1, a⟩ :: l) w =
      ∑ i : Fin (q + 1), (-1) ^ (i : ℕ) * (a ![w i] * wedgeValue l (i.removeNth w)) := by
  by_cases h : degreeSum l = q
  · subst h
    have h1 : degreeSum (⟨1, a⟩ :: l) = degreeSum l + 1 := Nat.add_comm _ _
    rw [wedgeValue, dif_pos h1]
    refine (Supplements.WedgeOne.wedgeAt_one_apply a (wedgeList l) w).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wedgeValue, dif_pos rfl]
    simp
  · have h1 : degreeSum (⟨1, a⟩ :: l) ≠ q + 1 := fun e => h (by
      have : 1 + degreeSum l = q + 1 := e
      omega)
    rw [wedgeValue, dif_neg h1]
    simp [wedgeValue, dif_neg h]

/-- A factor of degree zero multiplies the rest. -/
theorem wedgeValue_zeroForm_cons {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : V [⋀^Fin 0]→L[ℝ] ℝ) (l : List (HomForm V)) {q : ℕ} (w : Fin q → V) :
    wedgeValue (⟨0, a⟩ :: l) w = a ![] * wedgeValue l w := by
  by_cases h : degreeSum l = q
  · subst h
    have h1 : degreeSum (⟨0, a⟩ :: l) = degreeSum l := Nat.zero_add _
    rw [wedgeValue, dif_pos h1, wedgeValue, dif_pos rfl]
    exact Manifold.LocalCohomology.wedgeAt_degree_zero a (wedgeList l) _
  · have h1 : degreeSum (⟨0, a⟩ :: l) ≠ q := fun e => h ((Nat.zero_add _).symm.trans e)
    rw [wedgeValue, dif_neg h1, wedgeValue, dif_neg h, mul_zero]

/-- The value of a form of degree one pulled back along a linear map. -/
theorem compContinuousLinearMap_one {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : F [⋀^Fin 1]→L[ℝ] ℝ) (L : E →L[ℝ] F) (t : E) :
    f.compContinuousLinearMap L ![t] = f ![L t] :=
  congrArg f (funext fun i => by fin_cases i; rfl)

section OneForms

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V [⋀^Fin 1]→L[ℝ] ℝ)
  (l : List (HomForm V)) (x y z : V)

/-- A factor of degree one on two arguments. -/
theorem wedgeValue_oneForm_two :
    wedgeValue (⟨1, a⟩ :: l) ![x, y] = a ![x] * wedgeValue l ![y] - a ![y] * wedgeValue l ![x] := by
  rw [wedgeValue_oneForm_cons, Fin.sum_univ_two,
    show (0 : Fin 2).removeNth ![x, y] = ![y] by funext i; fin_cases i; rfl,
    show (1 : Fin 2).removeNth ![x, y] = ![x] by funext i; fin_cases i; rfl]
  simp [sub_eq_add_neg]

/-- A factor of degree one on three arguments. -/
theorem wedgeValue_oneForm_three : wedgeValue (⟨1, a⟩ :: l) ![x, y, z] =
    a ![x] * wedgeValue l ![y, z] - a ![y] * wedgeValue l ![x, z] + a ![z] * wedgeValue l ![x, y] := by
  rw [wedgeValue_oneForm_cons, Fin.sum_univ_three,
    show (0 : Fin 3).removeNth ![x, y, z] = ![y, z] by funext i; fin_cases i <;> rfl,
    show (1 : Fin 3).removeNth ![x, y, z] = ![x, z] by funext i; fin_cases i <;> rfl,
    show (2 : Fin 3).removeNth ![x, y, z] = ![x, y] by funext i; fin_cases i <;> rfl]
  simp [sub_eq_add_neg]

end OneForms

/-- Four forms of degree one, the first of which sees the first two arguments only and the second
and last the other two. -/
theorem wedgeValue_four_oneForms {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b d e : V [⋀^Fin 1]→L[ℝ] ℝ) (v v' u u' : V) (ha : a ![u] = 0) (ha' : a ![u'] = 0)
    (hb : b ![v] = 0) (hb' : b ![v'] = 0) (he : e ![v] = 0) (he' : e ![v'] = 0) :
    wedgeValue [⟨1, a⟩, ⟨1, b⟩, ⟨1, d⟩, ⟨1, e⟩] ![v, v', u, u'] =
      -((a ![v] * d ![v'] - a ![v'] * d ![v]) * (b ![u] * e ![u'] - b ![u'] * e ![u])) := by
  rw [wedgeValue_oneForm_cons, Fin.sum_univ_four,
    show (0 : Fin 4).removeNth ![v, v', u, u'] = ![v', u, u'] by funext i; fin_cases i <;> rfl,
    show (1 : Fin 4).removeNth ![v, v', u, u'] = ![v, u, u'] by funext i; fin_cases i <;> rfl]
  simp [wedgeValue_oneForm_three, wedgeValue_oneForm_two, wedgeValue_oneForm, ha, ha', hb, hb',
    he, he']
  ring

/-- A form of degree zero and three of degree one, the first and second of which do not see the last
argument. -/
theorem wedgeValue_three_oneForms {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a d e : V [⋀^Fin 1]→L[ℝ] ℝ) (b : V [⋀^Fin 0]→L[ℝ] ℝ) (v v' t : V) (ha : a ![t] = 0)
    (hd : d ![t] = 0) : wedgeValue [⟨1, a⟩, ⟨0, b⟩, ⟨1, d⟩, ⟨1, e⟩] ![v, v', t] =
      (a ![v] * d ![v'] - a ![v'] * d ![v]) * (b ![] * e ![t]) := by
  rw [wedgeValue_oneForm_three]
  simp only [wedgeValue_zeroForm_cons, wedgeValue_oneForm_two, wedgeValue_oneForm, ha, hd]
  ring

section Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (1 + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N]

/-- The monomials `c A` and `c' B A` on a surface, with closed forms `c` and `c'` of degree one. -/
abbrev surfaceInteraction
    (c : Bool → (x : M) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ)
    (hs : ∀ [IsManifold (𝓡∂ (1 + 1)) ∞ M], ∀ t, Manifold.IsSmoothForm (𝓡∂ (1 + 1)) (c t))
    (hc : ∀ [IsManifold (𝓡∂ (1 + 1)) ∞ M], ∀ t, Manifold.extDeriv (𝓡∂ (1 + 1)) (c t) = 0) :
    Interaction 1 M Unit where
  Monomial := Bool
  arity
    | false => 1
    | true => 2
  field
    | false => ![Sum.inl ()]
    | true => ![Sum.inr (), Sum.inl ()]
  coeffDegree _ := 1
  coeff := c
  degree_eq t := by cases t <;> simp [fieldDegree]
  isSmooth := hs
  closed := hc

/-- A propagator `η` on a surface and a residual field of degree one for `A`. -/
def surfaceData (j : N → M)
    (η : (p : M × M) → TangentSpace ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) p [⋀^Fin 1]→L[ℝ] ℝ)
    (α : (x : M) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ) : GaugeData 1 M N where
  incl := j
  aPart := Set.univ
  Res := Unit
  deg _ := 1
  chi _ := α
  chiDual _ := 0
  eta := η


variable
  (c : Bool → (x : M) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ)
  (hs : ∀ [IsManifold (𝓡∂ (1 + 1)) ∞ M], ∀ t, Manifold.IsSmoothForm (𝓡∂ (1 + 1)) (c t))
  (hc : ∀ [IsManifold (𝓡∂ (1 + 1)) ∞ M], ∀ t, Manifold.extDeriv (𝓡∂ (1 + 1)) (c t) = 0)
  (j : N → M)
  (η : (p : M × M) → TangentSpace ((𝓡∂ (1 + 1)).prod (𝓡∂ (1 + 1))) p [⋀^Fin 1]→L[ℝ] ℝ)
  (α : (x : M) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ) (z : ℝ)

/-- The residual variable. -/
def surfaceVariables : List ((surfaceData j η α).variables Unit).Point :=
  [⟨Sum.inl (true, (), ()), z⟩]

/-- The two vertices. -/
def surfaceVertices (v : Fin 2) : (surfaceInteraction c hs hc).Monomial :=
  (![false, true] : Fin 2 → Bool) v

/-- The `A` of the first vertex is joined to the `B` of the second, whose `A` is a leaf. -/
def surfacePairing
    (h : HalfEdge (surfaceInteraction c hs hc) (surfaceData j η α) (surfaceVertices c hs hc)
      (surfaceVariables j η α z)) :
    HalfEdge (surfaceInteraction c hs hc) (surfaceData j η α) (surfaceVertices c hs hc)
      (surfaceVariables j η α z) ⊕ Fin (surfaceVariables j η α z).length :=
  match h with
  | Sum.inl ⟨⟨0, _⟩, _⟩ => Sum.inl (Sum.inl ⟨(1 : Fin 2), (0 : Fin 2)⟩)
  | Sum.inl ⟨⟨1, _⟩, ⟨0, _⟩⟩ => Sum.inl (Sum.inl ⟨(0 : Fin 2), (0 : Fin 1)⟩)
  | Sum.inl ⟨⟨1, _⟩, ⟨_ + 1, _⟩⟩ => Sum.inr (0 : Fin 1)
  | Sum.inl ⟨⟨_ + 2, h⟩, _⟩ => absurd h (by omega)
  | Sum.inr h => (show Fin 0 from h.1).elim0

/-- The edge joins an `A` to a `B`, and the residual variable is carried once. -/
theorem isGraph_surfacePairing :
    IsGraph (surfaceInteraction c hs hc) (surfaceData j η α) _ _
      (surfacePairing c hs hc j η α z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨⟨_ | _ | v, hv⟩, q⟩ | ⟨b, _⟩) h' e
    · obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl := Sum.inl.inj e
      refine ⟨rfl, Or.inl ⟨(), rfl, rfl⟩, ?_⟩
      rintro g g' hg hg'
      obtain rfl := Sum.inl.inj hg
      obtain rfl := Sum.inl.inj hg'
      exact Fin.zero_ne_one
    · obtain ⟨_ | _ | q, hq⟩ := q
      · obtain rfl := Sum.inl.inj e
        refine ⟨rfl, Or.inr ⟨(), rfl, rfl⟩, ?_⟩
        rintro g g' hg hg'
        obtain rfl := Sum.inl.inj hg
        obtain rfl := Sum.inl.inj hg'
        exact Fin.zero_ne_one.symm
      · exact absurd e Sum.inr_ne_inl
      · exact absurd (show q + 2 < 2 from hq) (by omega)
    · omega
    · exact Fin.elim0 (show Fin 0 from b)
  · rintro (⟨⟨_ | _ | v, hv⟩, q⟩ | ⟨b, _⟩) p e
    · exact absurd e Sum.inl_ne_inr
    · obtain ⟨_ | _ | q, hq⟩ := q
      · exact absurd e Sum.inl_ne_inr
      · obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact ⟨(), (), Or.inl ⟨rfl, rfl⟩⟩
      · exact absurd (show q + 2 < 2 from hq) (by omega)
    · omega
    · exact Fin.elim0 (show Fin 0 from b)
  · intro p _
    obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨Sum.inl ⟨(1 : Fin 2), (1 : Fin 2)⟩, rfl, ?_⟩
    rintro (⟨⟨_ | _ | v, hv⟩, q⟩ | ⟨b, _⟩) e
    · exact absurd e Sum.inl_ne_inr
    · obtain ⟨_ | _ | q, hq⟩ := q
      · exact absurd e Sum.inl_ne_inr
      · rfl
      · exact absurd (show q + 2 < 2 from hq) (by omega)
    · omega
    · exact Fin.elim0 (show Fin 0 from b)

/-- **On a surface** the value of that graph is the product of the two-forms at its vertices: the edge
takes the arguments at the first one that the coefficient leaves. -/
theorem graphIntegrand_surfacePairing (x : Fin 2 → M) (v v' u u' : EuclideanSpace ℝ (Fin (1 + 1))) :
    graphIntegrand (surfaceInteraction c hs hc) (surfaceData j η α) (surfaceVertices c hs hc)
        (surfaceVariables j η α z) (surfacePairing c hs hc j η α z) x Fin.elim0
        (show Fin 4 → ConfigurationVector 1 2 0 from
          ![(![v, 0], Fin.elim0), (![v', 0], Fin.elim0), (![0, u], Fin.elim0),
            (![0, u'], Fin.elim0)]) =
      (((c false (x 0) ![v] * η (x 0, x 1) ![(v', 0)] -
          c false (x 0) ![v'] * η (x 0, x 1) ![(v, 0)]) *
        (z * (c true (x 1) ![u] * α (x 1) ![u'] - c true (x 1) ![u'] * α (x 1) ![u])) : ℝ) : ℂ) := by
  have e1 : actionOrder (surfaceInteraction c hs hc) (surfaceData j η α) (surfaceVertices c hs hc)
      (surfaceVariables j η α z) (HalfEdge.rank (surfacePairing c hs hc j η α z)) =
        [((1 : ℤ), 0), (1, 2), (1, 1), (0, 3), (1, 6)] := rfl
  have s1 : sortingSign [((1 : ℤ), 0), (1, 2), (1, 1), (0, 3), (1, 6)] = -1 := by decide
  have e2 : ∀ a b d e : ConfigurationVector 1 2 0 [⋀^Fin 1]→L[ℝ] ℝ,
      parameterSign (l := surfaceVariables j η α z) (k := 2)
        [(⟨1, a⟩, none), (⟨1, b⟩, none), (⟨1, d⟩, none), (⟨1, e⟩, some (0 : Fin 1))] 4 = 1 :=
    fun a b d e => rfl
  unfold graphIntegrand
  rw [e1, s1]
  rw [show parameterSign (graphFactors (surfaceInteraction c hs hc) (surfaceData j η α)
      (surfaceVertices c hs hc) (surfaceVariables j η α z) (surfacePairing c hs hc j η α z) x
      Fin.elim0) (2 * (1 + 1) + boundaryCount (surfaceData j η α) (surfaceVariables j η α z) * 1) = 1
    from e2 _ _ _ _]
  rw [mul_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
    ← Complex.ofReal_neg, Complex.ofReal_inj]
  refine (congrArg Neg.neg (wedgeValue_four_oneForms (V := ConfigurationVector 1 2 0) _ _ _ _ _ _ _ _
    ?_ ?_ ?_ ?_ ?_ ?_)).trans ?_
  · exact (c false (x 0)).map_coord_zero (0 : Fin 1) rfl
  · exact (c false (x 0)).map_coord_zero (0 : Fin 1) rfl
  · exact (c true (x 1)).map_coord_zero (0 : Fin 1) rfl
  · exact (c true (x 1)).map_coord_zero (0 : Fin 1) rfl
  · exact (z • α (x 1)).map_coord_zero (0 : Fin 1) rfl
  · exact (z • α (x 1)).map_coord_zero (0 : Fin 1) rfl
  · rw [neg_neg]
    erw [compContinuousLinearMap_one, compContinuousLinearMap_one, compContinuousLinearMap_one,
      compContinuousLinearMap_one, compContinuousLinearMap_one, compContinuousLinearMap_one,
      compContinuousLinearMap_one, compContinuousLinearMap_one]
    show (c false (x 0) ![v] * η (x 0, x 1) ![(v', 0)] -
      c false (x 0) ![v'] * η (x 0, x 1) ![(v, 0)]) * (c true (x 1) ![u] * (z * α (x 1) ![u']) -
        c true (x 1) ![u'] * (z * α (x 1) ![u])) = _
    ring


variable (β : sideForms 1 N (surfaceData j η α).aPartᶜ 0)

/-- The residual variable and a function on the part of the boundary in the `B`-representation. -/
def sourceVariables : List ((surfaceData j η α).variables Unit).Point :=
  [⟨Sum.inl (true, (), ()), z⟩, ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), β⟩]

/-- The `B` of the vertex `c' B A` is joined to the `A` at the boundary, its `A` is a leaf. -/
def sourcePairing
    (h : HalfEdge (surfaceInteraction c hs hc) (surfaceData j η α) (fun _ : Fin 1 => true)
      (sourceVariables j η α z β)) :
    HalfEdge (surfaceInteraction c hs hc) (surfaceData j η α) (fun _ : Fin 1 => true)
      (sourceVariables j η α z β) ⊕ Fin (sourceVariables j η α z β).length :=
  match h with
  | Sum.inl ⟨_, ⟨0, _⟩⟩ => Sum.inl (Sum.inr ⟨(0 : Fin 1), (0 : Fin 1)⟩)
  | Sum.inl ⟨_, ⟨_ + 1, _⟩⟩ => Sum.inr (0 : Fin 2)
  | Sum.inr _ => Sum.inl (Sum.inl ⟨(0 : Fin 1), (0 : Fin 2)⟩)

/-- The edge joins the `A` at the boundary to the `B` of the vertex. -/
theorem isGraph_sourcePairing :
    IsGraph (surfaceInteraction c hs hc) (surfaceData j η α) _ _
      (sourcePairing c hs hc j η α z β) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨v, _ | _ | q, hq⟩ | ⟨b, q⟩) h' e
    · obtain rfl : v = 0 := Subsingleton.elim _ _
      obtain rfl := Sum.inl.inj e
      exact ⟨rfl, Or.inr ⟨(), rfl, rfl⟩, fun g g' _ hg => Sum.inr_ne_inl hg |>.elim⟩
    · exact absurd e Sum.inr_ne_inl
    · exact absurd (show q + 2 < 2 from hq) (by omega)
    · obtain rfl : b = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : q = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl := Sum.inl.inj e
      exact ⟨rfl, Or.inl ⟨(), rfl, rfl⟩, fun g g' hg _ => Sum.inr_ne_inl hg |>.elim⟩
  · rintro (⟨v, _ | _ | q, hq⟩ | ⟨b, q⟩) p e
    · exact absurd e Sum.inl_ne_inr
    · obtain rfl := Sum.inr.inj e
      exact ⟨(), (), Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd (show q + 2 < 2 from hq) (by omega)
    · exact absurd e Sum.inl_ne_inr
  · intro p hp
    obtain rfl : p = (0 : Fin 2) := by
      obtain ⟨_ | _ | p, hp'⟩ := p
      · rfl
      · exact absurd hp (Option.some_ne_none _)
      · exact absurd (show p + 2 < 2 from hp') (by omega)
    refine ⟨Sum.inl ⟨(0 : Fin 1), (1 : Fin 2)⟩, rfl, ?_⟩
    rintro (⟨v, _ | _ | q, hq⟩ | ⟨b, q⟩) e
    · exact absurd e Sum.inl_ne_inr
    · obtain rfl : v = 0 := Subsingleton.elim _ _
      rfl
    · exact absurd (show q + 2 < 2 from hq) (by omega)
    · exact absurd e Sum.inl_ne_inr

/-- **At the boundary** the propagator is pulled back along the boundary map. -/
theorem graphIntegrand_sourcePairing (x : M) (y : N) (v v' : EuclideanSpace ℝ (Fin (1 + 1)))
    (t : EuclideanSpace ℝ (Fin 1)) :
    graphIntegrand (surfaceInteraction c hs hc) (surfaceData j η α) (fun _ : Fin 1 => true)
        (sourceVariables j η α z β) (sourcePairing c hs hc j η α z β) (fun _ => x) (fun _ => y)
        (show Fin 3 → ConfigurationVector 1 1 1 from
          ![(![v], 0), (![v'], 0), (0, ![t])]) =
      ((z * (c true x ![v] * α x ![v'] - c true x ![v'] * α x ![v]) *
        (β.1 y ![] * η (j y, x) ![(mfderiv (𝓡 1) (𝓡∂ (1 + 1)) j y t, 0)]) : ℝ) : ℂ) := by
  have e1 : actionOrder (surfaceInteraction c hs hc) (surfaceData j η α) (fun _ : Fin 1 => true)
      (sourceVariables j η α z β) (HalfEdge.rank (sourcePairing c hs hc j η α z β)) =
        [((1 : ℤ), 0), (0, 7), (1, 4), (0, 1), (1, 6)] := rfl
  have s1 : sortingSign [((1 : ℤ), 0), (0, 7), (1, 4), (0, 1), (1, 6)] = 1 := by decide
  have e2 : ∀ (a : ConfigurationVector 1 1 1 [⋀^Fin 1]→L[ℝ] ℝ)
      (b : ConfigurationVector 1 1 1 [⋀^Fin 0]→L[ℝ] ℝ)
      (d e : ConfigurationVector 1 1 1 [⋀^Fin 1]→L[ℝ] ℝ),
      parameterSign (l := sourceVariables j η α z β) (k := 1)
        [(⟨1, a⟩, none), (⟨0, b⟩, some (1 : Fin 2)), (⟨1, d⟩, some (0 : Fin 2)), (⟨1, e⟩, none)] 3 =
          1 :=
    fun a b d e => rfl
  unfold graphIntegrand
  rw [e1, s1]
  rw [show parameterSign (graphFactors (surfaceInteraction c hs hc) (surfaceData j η α)
      (fun _ : Fin 1 => true) (sourceVariables j η α z β) (sourcePairing c hs hc j η α z β) (fun _ => x)
      fun _ => y) (1 * (1 + 1) + boundaryCount (surfaceData j η α) (sourceVariables j η α z β) * 1) = 1
    from e2 _ _ _ _]
  rw [mul_one, Units.val_one, Int.cast_one, one_mul, Complex.ofReal_inj]
  refine (wedgeValue_three_oneForms (V := ConfigurationVector 1 1 1) _ _ _ _ _ _ _ ?_ ?_).trans ?_
  · exact (c true x).map_coord_zero (0 : Fin 1) rfl
  · exact (z • α x).map_coord_zero (0 : Fin 1) rfl
  · erw [compContinuousLinearMap_one, compContinuousLinearMap_one, compContinuousLinearMap_one,
      compContinuousLinearMap_one, compContinuousLinearMap_one]
    refine Eq.trans (b := (c true x ![v] * (z * α x ![v']) - c true x ![v'] * (z * α x ![v])) *
      (β.1 y ![] * η (j y, x) ![(mfderiv (𝓡 1) (𝓡∂ (1 + 1)) j y t, 0)])) ?_ (by ring)
    exact congrArg (fun e => (c true x ![v] * (z * α x ![v']) - c true x ![v'] * (z * α x ![v])) *
      (β.1 y e * η (j y, x) ![(mfderiv (𝓡 1) (𝓡∂ (1 + 1)) j y t, 0)])) (Subsingleton.elim _ _)

end Surface

/-- **For the forms of a gauge fixing the state converges**, whatever the interaction, and every
polarised manifold has such forms. -/
theorem feynmanStateConverges_of_gaugeFixing {n : ℕ} (P : PolarisedManifold n) :
    (∀ {ι : Type} (V : Interaction n P.M ι) (gf : GaugeFixing P) (c : ResidualBases gf),
      FeynmanStateConverges V c.gaugeData P.orientation P.boundaryOrientation) ∧
      ∃ gf : GaugeFixing P, Nonempty (ResidualBases gf) :=
  ⟨fun V gf c => feynmanStateConverges_gaugeData P V gf c,
    FeynmanDataSanity.exists_residualBases P⟩

end

end BVBFV

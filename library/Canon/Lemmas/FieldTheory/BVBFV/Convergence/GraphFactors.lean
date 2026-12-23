/-
The integrand of a Feynman graph as a product of forms of points and pairs.
-/
import Canon.FieldTheory.BVBFV.FeynmanData

/-!
# The factors of the integrand of a graph

The integrand of a graph is a constant sign times the wedge product of a fixed list of factors of
three kinds: smooth forms at one point of the manifold, smooth forms at one point of the
boundary, and the propagator at two different points.  A fourth kind, a form of any degree on
two points other than the propagator, serves for the variations of the propagator.

* `BVBFV.PointFactor`: the kinds.
* `BVBFV.exists_graphIntegrand_eq`: the description.
-/

open scoped Manifold ContDiff
open Module Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

variable (n k m M N) in
/-- The kinds of factors of an integrand on configurations: a form at a point of `M`, a form at a
boundary vertex on `N`, the propagator at two points, and a given form at two points. -/
inductive PointFactor
  | point (p : Fin k ⊕ Fin m) (q : ℕ)
      (f : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
  | boundary (b : Fin m) (q : ℕ) (f : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ)
  | edge (p p' : Fin k ⊕ Fin m)
  | pair (p p' : Fin k ⊕ Fin m) (q : ℕ)
      (f : (x : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x [⋀^Fin q]→L[ℝ] ℝ)

/-- The form degree of a factor. -/
def PointFactor.degree : PointFactor n k m M N → ℕ
  | PointFactor.point _ q _ => q
  | PointFactor.boundary _ q _ => q
  | PointFactor.edge _ _ => n
  | PointFactor.pair _ _ q _ => q

/-- The forms of a factor are smooth, those at two points on the two-point configuration space,
and the two points of a factor are different. -/
def PointFactor.IsRegular {P : PolarisedManifold n} : PointFactor n k m P.M P.N → Prop
  | PointFactor.point _ _ f => Manifold.IsSmoothForm (𝓡∂ (n + 1)) f
  | PointFactor.boundary _ _ f => Manifold.IsSmoothForm (𝓡 n) f
  | PointFactor.edge p p' => p ≠ p'
  | PointFactor.pair p p' _ f => p ≠ p' ∧ IsSmoothOnTwoPoints P f

/-- The two points of a factor at two points. -/
def PointFactor.pointPair : PointFactor n k m M N → Option ((Fin k ⊕ Fin m) × (Fin k ⊕ Fin m))
  | PointFactor.point _ _ _ => none
  | PointFactor.boundary _ _ _ => none
  | PointFactor.edge p p' => some (p, p')
  | PointFactor.pair p p' _ _ => some (p, p')

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- The two points of a regular factor differ. -/
theorem PointFactor.ne_of_pointPair {P : PolarisedManifold n} {j : PointFactor n k m P.M P.N}
    (hj : j.IsRegular) {p p' : Fin k ⊕ Fin m} (h : j.pointPair = some (p, p')) : p ≠ p' := by
  cases j with
  | point => simp [pointPair] at h
  | boundary => simp [pointPair] at h
  | edge a b =>
    simp only [pointPair, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ h.2 ▸ hj
  | pair a b q f =>
    simp only [pointPair, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ h.2 ▸ hj.1

/-- The point of a configuration with index `p`. -/
def configurationPoint (incl : N → M) (x : Fin k → M) (y : Fin m → N) : Fin k ⊕ Fin m → M :=
  Sum.elim x fun b => incl (y b)

/-- The differential of the point with index `p`. -/
def configurationPointDeriv (incl : N → M) (y : Fin m → N) :
    Fin k ⊕ Fin m → ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))
  | Sum.inl v => (ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _)
  | Sum.inr b =>
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) incl (y b)).comp
        ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The value of a factor at a configuration. -/
def PointFactor.value (G : GaugeData n M N) (x : Fin k → M) (y : Fin m → N) :
    (s : PointFactor n k m M N) → ConfigurationVector n k m [⋀^Fin s.degree]→L[ℝ] ℝ
  | PointFactor.point p q f =>
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from
        f (configurationPoint G.incl x y p)).compContinuousLinearMap
          (configurationPointDeriv G.incl y p)
  | PointFactor.boundary b q f =>
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from f (y b)).compContinuousLinearMap
        ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))
  | PointFactor.edge p p' =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
        from G.eta (configurationPoint G.incl x y p, configurationPoint G.incl x y p')
        ).compContinuousLinearMap
          ((configurationPointDeriv G.incl y p).prod (configurationPointDeriv G.incl y p'))
  | PointFactor.pair p p' q f =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ
        from f (configurationPoint G.incl x y p, configurationPoint G.incl x y p')
        ).compContinuousLinearMap
          ((configurationPointDeriv G.incl y p).prod (configurationPointDeriv G.incl y p'))

/-- The parameter parity of a list of factors depends on their degrees and positions alone. -/
theorem parameterParity_map {J : Type*} {W : GradedSpace} {l : List W.Point} (L : List J)
    (deg : J → ℕ) (pos : J → Option (Fin l.length))
    (a : ∀ j, ConfigurationVector n k m [⋀^Fin (deg j)]→L[ℝ] ℝ) :
    parameterParity (L.map fun j => ((⟨deg j, a j⟩, pos j) : Factor n k m l.length)) =
      parameterParity (L.map fun j => ((⟨deg j, 0⟩, pos j) : Factor n k m l.length)) := by
  induction L with
  | nil => rfl
  | cons j L ih => simp [parameterParity, ih, Function.comp_def]

/-- The parameter sign of a list of factors depends on their degrees and positions alone. -/
theorem parameterSign_map {J : Type*} {W : GradedSpace} {l : List W.Point} (L : List J)
    (deg : J → ℕ) (pos : J → Option (Fin l.length))
    (a : ∀ j, ConfigurationVector n k m [⋀^Fin (deg j)]→L[ℝ] ℝ) (dim : ℕ) :
    parameterSign (L.map fun j => ((⟨deg j, a j⟩, pos j) : Factor n k m l.length)) dim =
      parameterSign (L.map fun j => ((⟨deg j, 0⟩, pos j) : Factor n k m l.length)) dim := by
  rw [parameterSign, parameterSign, parameterParity_map]
  simp [List.filterMap_map, Function.comp_def]

variable {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The index of the point of an insertion. -/
def HalfEdge.vertex : HalfEdge V G τ l → Fin k ⊕ Fin (boundaryCount G l)
  | Sum.inl h => Sum.inl h.1
  | Sum.inr h => Sum.inr h.1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Two insertions which may be joined lie at different points. -/
theorem HalfEdge.CanJoin.vertex_ne {h h' : HalfEdge V G τ l} (hj : h.CanJoin h') :
    h.vertex ≠ h'.vertex := by
  rcases h with g | ⟨b, j⟩ <;> rcases h' with g' | ⟨b', j'⟩ <;>
    simp only [HalfEdge.vertex, ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      not_false_eq_true]
  · exact hj.2 g g' rfl rfl
  · rintro rfl
    rcases hj.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;>
      simp only [HalfEdge.field] at h1 h2 <;> split at h1 <;> split at h2 <;> simp_all

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem HalfEdge.point_eq (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (h : HalfEdge V G τ l) : h.point x y = configurationPoint G.incl x y h.vertex := by
  rcases h with g | g <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
theorem HalfEdge.pointDeriv_eq (y : Fin (boundaryCount G l) → N) (h : HalfEdge V G τ l) :
    h.pointDeriv y = configurationPointDeriv G.incl y h.vertex := by
  rcases h with g | g <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A pullback of forms is determined by the form and the map. -/
theorem sigma_comp_congr {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : HomForm E} {L L' : V →L[ℝ] E}
    (hab : a = b) (hL : L = L') :
    (⟨a.1, a.2.compContinuousLinearMap L⟩ : HomForm V) =
      ⟨b.1, b.2.compContinuousLinearMap L'⟩ := by
  subst hab hL
  rfl

/-- The residual form of a variable is a smooth form of a fixed degree. -/
theorem exists_residualForm_eq (hchi : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (G.chi r))
    (hdual : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (G.chiDual r)) (a : Fin l.length) :
    ∃ (q : ℕ) (f : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ),
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) f ∧ ∀ x, residualForm a x = ⟨q, f x⟩ := by
  unfold residualForm
  rcases hla : l.get a with ⟨(⟨b, i, r⟩ | s), c⟩
  · cases b
    · exact ⟨_, fun x => (show ℝ from c) • G.chiDual r x, (hdual r).const_smul _, fun x => rfl⟩
    · exact ⟨_, fun x => (show ℝ from c) • G.chi r x, (hchi r).const_smul _, fun x => rfl⟩
  · exact ⟨0, 0, Manifold.isSmoothForm_zero, fun x => rfl⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary form of a variable is a smooth form of a fixed degree. -/
theorem exists_boundaryForm_eq (a : Fin l.length) :
    ∃ (q : ℕ) (f : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ),
      Manifold.IsSmoothForm (𝓡 n) f ∧ ∀ y, boundaryForm a y = ⟨q, f y⟩ := by
  unfold boundaryForm
  rcases hla : l.get a with ⟨s | ⟨inA, I, q⟩, c⟩
  · exact ⟨0, 0, Manifold.isSmoothForm_zero, fun y => rfl⟩
  · exact ⟨q, (show sideForms n N (bif inA then G.aPart else G.aPartᶜ) q from c).1,
      (show sideForms n N (bif inA then G.aPart else G.aPartᶜ) q from c).2.1, fun y => rfl⟩

/-- The integrand of a graph is a constant times the product of a fixed list of regular
factors. -/
theorem exists_graphIntegrand_eq {P₀ : PolarisedManifold n} {V : Interaction n P₀.M ι}
    {G : GaugeData n P₀.M P₀.N} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
    (hchi : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (G.chi r))
    (hdual : ∀ r, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (G.chiDual r))
    (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (hP : IsGraph V G τ l P) :
    ∃ (S : List (PointFactor n k (boundaryCount G l) P₀.M P₀.N)) (ς : ℂ),
      (∀ s ∈ S, s.IsRegular) ∧ ∀ x y w, graphIntegrand V G τ l P x y w =
        ς * (wedgeValue (S.map fun s => (⟨s.degree, s.value G x y⟩ :
          HomForm (ConfigurationVector n k (boundaryCount G l)))) w : ℂ) := by
  classical
  let J := PointFactor n k (boundaryCount G l) P₀.M P₀.N × Option (Fin l.length)
  let F : (Fin k → P₀.M) → (Fin (boundaryCount G l) → P₀.N) → J →
      Factor n k (boundaryCount G l) l.length :=
    fun x y j => (⟨j.1.degree, j.1.value G x y⟩, j.2)
  choose qc fc hfc using fun b : Fin (boundaryCount G l) =>
    exists_boundaryForm_eq (G := G) (l := l) ((boundaryPositions G l).get b)
  choose qr fr hfr using fun a : Fin l.length => exists_residualForm_eq (G := G) hchi hdual a
  have hins : ∀ h : HalfEdge V G τ l, ∃ o : Option J, (∀ j ∈ o, j.1.IsRegular) ∧
      ∀ x y, HalfEdge.factor P x y h = o.map (F x y) := by
    intro h
    rcases hPh : P h with h' | a
    · rcases hf : h.field with i | i
      · refine ⟨some (PointFactor.edge h.vertex h'.vertex, none), ?_, fun x y => ?_⟩
        · intro j hj
          obtain rfl := Option.mem_some_iff.1 hj
          exact ((hP.1 h h' hPh).2).vertex_ne
        · simp only [HalfEdge.factor, hPh, hf, Option.map_some, F]
          rw [HalfEdge.edgeForm, HalfEdge.point_eq, HalfEdge.point_eq, HalfEdge.pointDeriv_eq,
            HalfEdge.pointDeriv_eq]
          rfl
      · exact ⟨none, by simp, fun x y => by simp [HalfEdge.factor, hPh, hf]⟩
    · refine ⟨some (PointFactor.point h.vertex (qr a) (fr a), some a), ?_, fun x y => ?_⟩
      · intro j hj
        obtain rfl := Option.mem_some_iff.1 hj
        exact (hfr a).1
      · simp only [HalfEdge.factor, hPh, Option.map_some, F, Option.some.injEq, Prod.mk.injEq,
          and_true]
        exact sigma_comp_congr (((hfr a).2 (h.point x y)).trans (by rw [HalfEdge.point_eq]))
          (HalfEdge.pointDeriv_eq y h)
  choose o ho hoF using hins
  let S : List J :=
    ((List.finRange k).map fun v =>
        (PointFactor.point (Sum.inl v) (V.coeffDegree (τ v)) (V.coeff (τ v)), none)) ++
      ((List.finRange (boundaryCount G l)).map fun b =>
        (PointFactor.boundary b (qc b) (fc b), some ((boundaryPositions G l).get b))) ++
      (insertionList V G τ l).filterMap o
  have hfac : ∀ x y, graphFactors V G τ l P x y = S.map (F x y) := fun x y => by
    simp only [graphFactors, vertexFactors, S, List.map_append, List.map_map]
    refine congrArg₂ _ (congrArg₂ _ (List.map_congr_left fun v _ => ?_)
      (List.map_congr_left fun b _ => ?_)) ?_
    · rfl
    · refine Prod.ext ?_ rfl
      exact sigma_comp_congr ((hfc b).2 (y b)) rfl
    · rw [List.map_filterMap]
      exact List.filterMap_congr fun h _ => hoF h x y
  refine ⟨S.map Prod.fst,
    (((sortingSign (actionOrder V G τ l (HalfEdge.rank P)) *
      parameterSign (S.map fun j => ((⟨j.1.degree, 0⟩, j.2) :
        Factor n k (boundaryCount G l) l.length))
        (k * (n + 1) + boundaryCount G l * n) : ℤˣ) : ℤ) : ℂ), ?_, fun x y w => ?_⟩
  · intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
    simp only [S, List.mem_append, List.mem_map, List.mem_filterMap] at hj
    rcases hj with (⟨v, -, rfl⟩ | ⟨b, -, rfl⟩) | ⟨h, -, hh⟩
    · exact V.isSmooth (τ v)
    · exact (hfc b).1
    · exact ho h j hh
  · rw [graphIntegrand, hfac, List.map_map, List.map_map]
    simp only [F]
    rw [parameterSign_map S (fun j => j.1.degree) Prod.snd (fun j => j.1.value G x y)]
    rfl

end BVBFV

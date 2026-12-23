/-
The product of the factors of a split graph as the cluster collapses in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Contraction
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.OuterLimit
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.HiddenGraph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The integrand of a split graph at a collapse

As the cluster collapses at an interior point, the product of the factors of a glued graph tends,
on outer vectors followed by the frame of the relative positions, to a fixed linear combination of
the limits of the hidden face integrands of the cluster, with coefficients that depend on the outer
graph alone.

## Main definitions

* `BVBFV.innerFormAt`: the internal factors of a cluster.
* `BVBFV.IsFaceCoefficient`: the combination given by forms on the outer configurations.

## Main results

* `BVBFV.exists_isFaceCoefficient`: there is one.
* `BVBFV.tendsto_signedProduct_cluster`: **the limit.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Coefficients

variable {n j k m D : ℕ}

/-- Passing from outer vectors and relative positions to the point of collapse and relative
positions. -/
def collapseProjection (n j k m : ℕ) :
    (ConfigurationVector n (k + 1) m × ConfigurationVector n j 1) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1 :=
  ((bulkProjection n 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

/-- The numbers `coef` express products with the forms `B` on `v` and the frame by the values of
the other factor on lists of `q` basis vectors and the frame. -/
def IsFaceCoefficient (j : ℕ) (B : List (HomForm (ConfigurationVector n (k + 1) m)))
    (v : Fin D → ConfigurationVector n (k + 1) m) (q : ℕ)
    (coef : (Fin q → Fin (n + 1)) → ℝ) : Prop :=
  ∀ A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1)),
    wedgeValue (B.map (·.comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1))) ++
        A.map (·.comp (collapseProjection n j k m)))
        (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i)) =
      ∑ i, coef i * wedgeValue A
        (Fin.append (fun a => ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a), 0))
          fun a => (0, interiorFrame n j a))

/-- The combination exists. -/
theorem exists_isFaceCoefficient (j : ℕ) (B : List (HomForm (ConfigurationVector n (k + 1) m)))
    (v : Fin D → ConfigurationVector n (k + 1) m) :
    ∃ q coef, IsFaceCoefficient j B v q coef := by
  by_cases h : D < degreeSum B
  · exact ⟨0, fun _ => 0, fun A => by
      rw [wedgeValue_append_frame_eq_zero B _ h]; simp⟩
  have hq : degreeSum B + (D - degreeSum B) = D := by omega
  obtain ⟨coef, hc⟩ := exists_coefficients (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
    (baseProduct (wedgeForm (degreeSum B) B) (bulkProjection n 0) (v ∘ Fin.cast hq))
  refine ⟨_, coef, fun A => ?_⟩
  rw [collapseProjection, wedgeValue_append_frame B A (bulkProjection n 0) hq v (interiorFrame n j)]
  refine (hc (fibreContraction (D - degreeSum B) (interiorFrame n j) A)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [fibreContraction_apply]
  rfl

end Coefficients

section Inner

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {K j o r : ℕ} {l : List (G.variables ι).Point}

/-- The differential of the points of a collapse in the interior. -/
def interiorPointsDeriv {m : ℕ} (x : M) (ε t : ℝ) (u : ConfigurationVector n j 1) :
    (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) →L[ℝ]
      ConfigurationVector n (j + 2) m :=
  (ContinuousLinearMap.pi fun w =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1)
          (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z w) (0, u))).prod 0

variable (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}

/-- The joins inside a cluster as a graph without leaves. -/
def innerTarget (Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)))
    (g : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :
    HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) ⊕
      Fin ([] : List (G.variables ι).Point).length :=
  Sum.inl ((Q g).getD g)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- An internal factor of a cluster, pulled back by `D`. -/
def innerFormAt (Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)))
    (x : Fin (j + 2) → M)
    (D : Y →L[ℝ] ConfigurationVector n (j + 2) (boundaryCount G ([] : List (G.variables ι).Point)))
    (a : GraphSlot V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)) :
    Y [⋀^Fin (slotDegree (innerTarget e Q) a)]→L[ℝ] ℝ :=
  (slotFormAt (innerTarget e Q) x (fun b => b.elim0) a).compContinuousLinearMap D

variable {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The internal factors of a cluster are those at its slots. -/
theorem internalFactors_eq_map_slots (x : Fin (j + 2) → M) :
    internalFactors V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) Q x
        (fun b => b.elim0) =
      (innerFactorSlots e Q).map (slotFactor (innerTarget e Q) x fun b => b.elim0) := by
  simp only [internalFactors, innerFactorSlots, vertexFactors, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) ((List.append_nil _).trans rfl) ?_
  rw [← List.filterMap_eq_map, List.filterMap_filter]
  refine List.filterMap_congr fun g _ => ?_
  cases hg : Q g <;> cases hf : g.field <;>
    simp [slotFactor, slotDegree, slotFormAt, slotPosition, innerTarget, insertionFormAt,
      insertionDegree, HalfEdge.edgeForm, hg]
  erw [hg]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The integrand of a hidden face as a product over the slots. -/
theorem hiddenFaceIntegrand_eq {q : ℕ} (x : M) (ε : ℝ)
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) (u : ConfigurationVector n j 1) :
    hiddenFaceIntegrand V G (fun i => τ (e (Sum.inl i))) Q x ε v t u =
      wedgeValue ((innerFactorSlots e Q).map fun a =>
          (⟨slotDegree (innerTarget e Q) a,
            innerFormAt e Q (interiorPoints x ε t (0, u)) (interiorPointsDeriv x ε t u) a⟩ :
            HomForm (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1)))
        (Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i)) := by
  rw [hiddenFaceIntegrand, internalFactors_eq_map_slots e, List.map_map]
  rfl

variable (l) in
/-- The projection of configurations to those of a cluster. -/
def clusterProjection :
    ConfigurationVector n K (boundaryCount G l) →L[ℝ]
      ConfigurationVector n (j + 2) (boundaryCount G ([] : List (G.variables ι).Point)) :=
  (ContinuousLinearMap.pi fun i => bulkProjection n (e (Sum.inl i))).prod 0

variable (s : {g // Q g = none} ≃ Fin r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **An internal factor of a glued graph.** -/
theorem slotFactor_innerSlot
    {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
      (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}
    (x : Fin K → M) (y : Fin (boundaryCount G l) → N)
    {a : GraphSlot V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point)}
    (ha : a ∈ innerFactorSlots e Q) (D : Y →L[ℝ] ConfigurationVector n K (boundaryCount G l)) :
    (slotFactor (glueGraph e s P') x y (innerSlot e a)).1.comp D =
      ⟨slotDegree (innerTarget e Q) a,
        innerFormAt e Q (fun i => x (e (Sum.inl i))) ((clusterProjection l e).comp D) a⟩ := by
  rcases a with (i | b) | g
  · rfl
  · exact b.elim0
  · simp only [innerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
      and_false, exists_false, false_or, exists_eq_right, List.mem_filter, Bool.and_eq_true] at ha
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 ha.2.1
    show (⟨insertionDegree (glueGraph e s P' (clusterInsertion e g)),
        (insertionFormAt x y (clusterInsertion e g)
          (glueGraph e s P' (clusterInsertion e g))).compContinuousLinearMap D⟩ : HomForm Y) =
      ⟨insertionDegree (innerTarget e Q g),
        (insertionFormAt (fun i => x (e (Sum.inl i))) (fun b : Fin (boundaryCount G ([] : List (G.variables ι).Point)) => b.elim0) g
          (innerTarget e Q g)).compContinuousLinearMap ((clusterProjection l e).comp D)⟩
    rw [glueGraph_internal e s hg, show innerTarget e Q g = Sum.inl g' by simp [innerTarget, hg]]
    rcases g with g | g
    · rcases g' with g' | g'
      · rfl
      · exact g'.1.elim0
    · exact g.1.elim0

end Inner

section Limit

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {K j o r : ℕ}
  {l : List (G.variables ι).Point}
  (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q : HalfEdge V G (fun i => τ (e (Sum.inl i)))
      ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i)))
      ([] : List (G.variables ι).Point))}
  {p : P.M} {ε : ℝ} {u : ConfigurationVector n j 1}

/-- **An internal factor has a limit** at a collapse with distinct relative positions. -/
theorem exists_tendsto_innerFormAt (heta : IsSmoothOnTwoPoints P G.eta)
    (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) (hu : u ∈ interiorDomain ε)
    {a : GraphSlot V G (fun i => τ (e (Sum.inl i)))
      ([] : List (G.variables ι).Point)} (ha : a ∈ innerFactorSlots e Q) :
    ∃ A₀, Tendsto (fun t => innerFormAt e Q (interiorPoints p ε t (0, u))
      (interiorPointsDeriv p ε t u) a) (𝓝[>] 0) (𝓝 A₀) := by
  rcases a with (i | b) | g
  · exact ⟨_, ((tendstoWithDeriv_interiorPoints hp ε u i).tendsto_pullback
      (((V.isSmooth _ p).continuousOn _ (mem_extChartAt_target p)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin p))).congr fun t =>
          ContinuousAlternatingMap.ext fun _ => rfl⟩
  · exact b.elim0
  · simp only [innerFactorSlots, List.mem_append, List.mem_map, Sum.inr.injEq, reduceCtorEq,
      and_false, exists_false, false_or, exists_eq_right, List.mem_filter, Bool.and_eq_true] at ha
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 ha.2.1
    rcases g with ⟨v, i⟩ | g
    swap
    · exact g.1.elim0
    rcases g' with ⟨v', i'⟩ | g'
    swap
    · exact g'.1.elim0
    have hne : v ≠ v' := (hQ _ _ hg).2.2 _ _ rfl rfl
    obtain ⟨α, -, hα⟩ := exists_interiorEdgeLimit P heta hp
    have hgd : (Q (Sum.inl ⟨v, i⟩)).getD (Sum.inl ⟨v, i⟩) = Sum.inl ⟨v', i'⟩ := by rw [hg]; rfl
    refine ⟨(α (interiorRelative ε u v' - interiorRelative ε u v)).compContinuousLinearMap
      (interiorEdgeDeriv v v'), (hα j ε u v v' (hu.ne hne)).congr fun t => ?_⟩
    show _ = ((show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin n]→L[ℝ] ℝ from G.eta (interiorPoints p ε t (0, u) v,
          ((Q (Sum.inl ⟨v, i⟩)).getD (Sum.inl ⟨v, i⟩)).point (interiorPoints p ε t (0, u))
            fun b : Fin (boundaryCount G ([] : List (G.variables ι).Point)) => b.elim0)
        ).compContinuousLinearMap
        ((bulkProjection n v).prod (((Q (Sum.inl ⟨v, i⟩)).getD (Sum.inl ⟨v, i⟩)).pointDeriv
          fun b : Fin (boundaryCount G ([] : List (G.variables ι).Point)) => b.elim0))
      ).compContinuousLinearMap (interiorPointsDeriv p ε t u)
    rw [hgd]
    exact ContinuousAlternatingMap.ext fun _ => rfl

variable (s : {g // Q g = none} ≃ Fin r) {w : Fin r → ι ⊕ ι}
  {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
    (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}
  {x' : Fin (o + 1) → P.M} {y : Fin (boundaryCount G l) → P.N}

/-- **The integrand of a glued graph at a collapse in the interior**: the sign of the outer graph
times that of the cluster times a fixed combination of the hidden face integrands. -/
theorem tendsto_signedProduct_cluster (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta)
    (hres : ∀ a : Fin l.length,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) (residualFieldForm (G := G) (l := l) a))
    (hQ : IsJoining V G _ ([] : List (G.variables ι).Point) Q)
    (hw : ∀ g, w (s g) = g.1.field) (hP' : IsOuterGraph w P')
    (hdeg : ∀ t, G.deg t ≤ n + 1) (hx : Function.Injective x')
    (hy : Function.Injective y) (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i))
    (hu : u ∈ interiorDomain ε) {D : ℕ}
    (v : Fin D → ConfigurationVector n (o + 1) (boundaryCount G l)) (dim : ℕ) {q : ℕ}
    {coef : (Fin q → Fin (n + 1)) → ℝ}
    (hc : IsFaceCoefficient j (outerForms w P' x' y) v q coef) :
    Tendsto (fun t => signValue (sortingSign (actionOrder V G τ l
        (HalfEdge.rank (glueGraph e s P')))) *
      signedProduct (graphFactors V G τ l (glueGraph e s P')
        (interiorClusterPoints e x' ε t u) y) dim
        (interiorClusterDeriv e (x' 0) ε t u ∘
          Fin.append (fun i => (v i, 0)) fun i => (0, interiorFrame n j i))) (𝓝[>] 0)
      (𝓝 (signValue (outerSign e w P' dim * clusterSign e s) *
        ∑ i, coef i * limUnder (𝓝[>] 0) fun t =>
          hiddenFaceIntegrand V G (fun i => τ (e (Sum.inl i))) Q (x' 0) ε
            (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) t u)) := by
  have hA : ∀ a, ∃ A₀, a ∈ innerFactorSlots e Q → Tendsto (fun t =>
      innerFormAt e Q (interiorPoints (x' 0) ε t (0, u))
        (interiorPointsDeriv (x' 0) ε t u) a) (𝓝[>] 0) (𝓝 A₀) := fun a => by
    by_cases ha : a ∈ innerFactorSlots e Q
    · obtain ⟨A₀, hA⟩ := exists_tendsto_innerFormAt e heta hQ (hint 0) hu ha
      exact ⟨A₀, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose A₀ hA using hA
  -- the hidden integrands
  let L₀ : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1)) :=
    (innerFactorSlots e Q).map fun a => ⟨slotDegree (innerTarget e Q) a, A₀ a⟩
  have hhid : ∀ i : Fin q → Fin (n + 1), limUnder (𝓝[>] 0) (fun t =>
      hiddenFaceIntegrand V G (fun i => τ (e (Sum.inl i))) Q (x' 0) ε
        (fun a => (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a)) t u) =
      wedgeValue L₀ (Fin.append
        (fun a => ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis (i a), 0))
          fun a => (0, interiorFrame n j a)) := fun i => by
    refine ((tendsto_wedgeValue_map (innerFactorSlots e Q)
      (fun a ha => tendstoFactor_mk (hA a ha)) _).congr fun t => ?_).limUnder_eq
    exact (hiddenFaceIntegrand_eq e _ _ _ _ _).symm
  simp only [hhid]
  rw [← hc L₀]
  -- the glued product at a scale
  let X := ConfigurationVector n (o + 1) (boundaryCount G l) × ConfigurationVector n j 1
  let Dt : ℝ → X →L[ℝ] ConfigurationVector n K (boundaryCount G l) :=
    fun t => interiorClusterDeriv e (x' 0) ε t u
  let z : ℝ → Fin K → P.M := fun t => interiorClusterPoints e x' ε t u
  have hin : ∀ t v, z t (e (Sum.inl v)) = interiorPoints (x' 0) ε t (0, u) v := fun t v => by
    simp [z, interiorClusterPoints]
  have hout : ∀ t i, z t (e (Sum.inr i)) = x' i.succ := fun t i => by
    simp [z, interiorClusterPoints, Fin.tail]
  have hDin : ∀ t v, (bulkProjection n (e (Sum.inl v))).comp (Dt t) =
      ((bulkProjection n v).comp (interiorPointsDeriv (m := 0) (x' 0) ε t u)).comp
        (collapseProjection n j o _) := fun t v => by
    refine ContinuousLinearMap.ext fun a => ?_
    simp [Dt, interiorClusterDeriv, interiorPointsDeriv, collapseProjection]
    rfl
  have hDout : ∀ t, (outerProjection l e).comp (Dt t) =
      (tailProjection (l := l)).comp (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n j 1)) :=
    fun t => ContinuousLinearMap.ext fun a => by
      refine Prod.ext (funext fun i => ?_) rfl
      simp [Dt, interiorClusterDeriv, outerProjection, tailProjection]
  have hDclu : ∀ t, (clusterProjection l e).comp (Dt t) =
      (interiorPointsDeriv (x' 0) ε t u).comp (collapseProjection n j o _) := fun t =>
    ContinuousLinearMap.ext fun a => Prod.ext
      (funext fun v => DFunLike.congr_fun (hDin t v) a) rfl
  -- the factors
  let q' : OuterSlot V G r (fun i => τ (e (Sum.inr i))) l ⊕
      GraphSlot V G (fun i => τ (e (Sum.inl i)))
        ([] : List (G.variables ι).Point) → ℕ :=
    Sum.elim (outerDegree P') (slotDegree (innerTarget e Q))
  let at' : ℝ → ∀ a, X [⋀^Fin (q' a)]→L[ℝ] ℝ := fun t a => match a with
    | Sum.inl a => outerFormAt P' (fun i => z t (e (Sum.inr i))) y
        ((outerProjection l e).comp (Dt t)) (fun a => (slotInsertion e s a).point (z t) y)
        (fun a => ((slotInsertion e s a).pointDeriv y).comp (Dt t)) a
    | Sum.inr a => (innerFormAt e Q (interiorPoints (x' 0) ε t (0, u))
        (interiorPointsDeriv (x' 0) ε t u) a).compContinuousLinearMap (collapseProjection n j o _)
  let a₀ : ∀ a, X [⋀^Fin (q' a)]→L[ℝ] ℝ := fun a => match a with
    | Sum.inl a => (outerFormAt P' (Fin.tail x') y (tailProjection (l := l)) (outerPoint x' y)
        (outerPointDeriv y) a).compContinuousLinearMap (ContinuousLinearMap.fst ℝ _ _)
    | Sum.inr a => (A₀ a).compContinuousLinearMap (collapseProjection n j o _)
  have hlim : ∀ a ∈ (outerFactorSlots w P').map Sum.inl ++ (innerFactorSlots e Q).map Sum.inr,
      Tendsto (fun t => at' t a) (𝓝[>] 0) (𝓝 (a₀ a)) := by
    intro a ha
    rcases a with a | a
    · refine tendsto_outerFormAt e s hincl heta hres hP' hx hy hint (z := z) hout hDout
        (fun v => ?_) a
      simp only [hin, hDin]
      exact (tendstoWithDeriv_interiorPoints (hint 0) ε u v).comp (collapseProjection n j o _)
    · have ha' : a ∈ innerFactorSlots e Q := by simpa using ha
      exact ((ContinuousAlternatingMap.compContinuousLinearMapCLM
        (collapseProjection n j o _)).continuous.tendsto _).comp (hA a ha')
  have h := (tendsto_wedgeValue_map
    ((outerFactorSlots w P').map Sum.inl ++ (innerFactorSlots e Q).map Sum.inr)
    (f := fun t a => (⟨q' a, at' t a⟩ : HomForm X)) (fun a ha => tendstoFactor_mk (hlim a ha))
      (Fin.append (fun i => (v i, (0 : ConfigurationVector n j 1))) fun i =>
        ((0 : ConfigurationVector n (o + 1) (boundaryCount G l)), interiorFrame n j i))).const_mul
    (signValue (outerSign e w P' dim * clusterSign e s))
  refine Tendsto.congr ?_ (h.trans_eq ?_)
  · intro t
    rw [signedProduct_glueGraph e s hQ hw hP' hdeg]
    congr 1
    rw [← wedgeValue_map_comp, List.map_append, List.map_map, List.map_map, List.map_append,
      List.map_map, List.map_map]
    congr 2
    · refine List.map_congr_left fun a _ => ?_
      exact (slotFactor_outerSlot e s P' _ y (Dt t) a).symm
    · refine List.map_congr_left fun a ha => ?_
      refine ((slotFactor_innerSlot e s _ y ha (Dt t)).trans ?_).symm
      rw [hDclu, funext (hin t)]
      refine Sigma.ext rfl (heq_of_eq ?_)
      exact ContinuousAlternatingMap.ext fun _ => rfl
  · congr 2
    rw [List.map_append, List.map_map, List.map_map, outerForms, List.map_map, List.map_map]
    rfl

end Limit

end BVBFV

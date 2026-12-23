/-
The outer factors of a split graph as the cluster collapses in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.FormLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SplitOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SplitSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterFace
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.GraphFactors
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic

/-!
# The outer factors at a collapse

As a cluster collapses at an interior point, the factors of the outer graph tend to forms on the
outer configurations, with all external insertions of the cluster at the point of collapse.  These
depend on the outer graph alone.

## Main definitions

* `BVBFV.endForm`, `BVBFV.outerFormAt`: the factors for given points and velocities.
* `BVBFV.outerPoint`, `BVBFV.outerPointDeriv`: the points and velocities of the collapsed cluster.
* `BVBFV.outerForms`: the forms on the outer configurations.

## Main results

* `BVBFV.slotFactor_outerSlot`: the outer factors of a glued graph.
* `BVBFV.tendsto_outerFormAt`: **their limit.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

section Forms

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {K j o r : ℕ} {l : List (G.variables ι).Point} {τ' : Fin o → V.Monomial}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The factor at a slot joined as given, for given points and velocities of the slots. -/
def endForm (pt : Fin r ⊕ HalfEdge V G τ' l → M)
    (dv : Fin r ⊕ HalfEdge V G τ' l → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (a : Fin r ⊕ HalfEdge V G τ' l) :
    (q : (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length) →
      X [⋀^Fin (q.elim (fun _ => n) fun c => variableFormDegree G (l.get c).1)]→L[ℝ] ℝ
  | Sum.inl a' =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
        from G.eta (pt a, pt a')).compContinuousLinearMap ((dv a).prod (dv a'))
  | Sum.inr c =>
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (variableFormDegree G (l.get c).1)]→L[ℝ] ℝ from
        residualFieldForm c (pt a)).compContinuousLinearMap (dv a)

/-- The factor at a place of an outer graph, for given configurations of the outer vertices and
given points and velocities of the slots. -/
def outerFormAt (P : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length)
    (x : Fin o → M) (y : Fin (boundaryCount G l) → N)
    (B : X →L[ℝ] ConfigurationVector n o (boundaryCount G l))
    (pt : Fin r ⊕ HalfEdge V G τ' l → M)
    (dv : Fin r ⊕ HalfEdge V G τ' l → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (a : OuterSlot V G r τ' l) → X [⋀^Fin (outerDegree P a)]→L[ℝ] ℝ
  | Sum.inl (Sum.inl i) =>
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (V.coeffDegree (τ' i))]→L[ℝ] ℝ from
        V.coeff (τ' i) (x i)).compContinuousLinearMap ((bulkProjection n i).comp B)
  | Sum.inl (Sum.inr b) =>
      (show EuclideanSpace ℝ (Fin n)
          [⋀^Fin (variableFormDegree G (l.get ((boundaryPositions G l).get b)).1)]→L[ℝ] ℝ from
        boundaryFieldForm b (y b)).compContinuousLinearMap ((boundaryProjection n b).comp B)
  | Sum.inr a => endForm pt dv a (P a)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The factors are natural in the tangent vectors. -/
theorem outerFormAt_comp
    (P : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length)
    (x : Fin o → M) (y : Fin (boundaryCount G l) → N)
    (B : X →L[ℝ] ConfigurationVector n o (boundaryCount G l))
    (pt : Fin r ⊕ HalfEdge V G τ' l → M)
    (dv : Fin r ⊕ HalfEdge V G τ' l → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (L : Y →L[ℝ] X) (a : OuterSlot V G r τ' l) :
    (outerFormAt P x y B pt dv a).compContinuousLinearMap L =
      outerFormAt P x y (B.comp L) pt (fun a => (dv a).comp L) a := by
  rcases a with (i | b) | a
  · exact ContinuousAlternatingMap.ext fun _ => rfl
  · exact ContinuousAlternatingMap.ext fun _ => rfl
  · show (endForm pt dv a (P a)).compContinuousLinearMap L =
      endForm pt (fun a => (dv a).comp L) a (P a)
    generalize P a = q
    rcases q with a' | c <;> exact ContinuousAlternatingMap.ext fun _ => rfl

/-- The projection to the outer vertices of configurations with the point of collapse first. -/
def tailProjection :
    ConfigurationVector n (o + 1) (boundaryCount G l) →L[ℝ]
      ConfigurationVector n o (boundaryCount G l) :=
  (ContinuousLinearMap.pi fun i => bulkProjection n i.succ).prod (ContinuousLinearMap.snd ℝ _ _)

/-- The point of a slot with the cluster at the point of collapse. -/
def outerPoint (x' : Fin (o + 1) → M) (y : Fin (boundaryCount G l) → N) :
    Fin r ⊕ HalfEdge V G τ' l → M :=
  Sum.elim (fun _ => x' 0) fun g => g.point (Fin.tail x') y

/-- The velocity of the point of a slot with the cluster at the point of collapse. -/
def outerPointDeriv (y : Fin (boundaryCount G l) → N) :
    Fin r ⊕ HalfEdge V G τ' l →
      ConfigurationVector n (o + 1) (boundaryCount G l) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  Sum.elim (fun _ => bulkProjection n 0) fun g => (g.pointDeriv y).comp (tailProjection (l := l))

/-- The forms of an outer graph on the outer configurations, in order. -/
def outerForms (w : Fin r → ι ⊕ ι)
    (P : Fin r ⊕ HalfEdge V G τ' l → (Fin r ⊕ HalfEdge V G τ' l) ⊕ Fin l.length)
    (x' : Fin (o + 1) → M) (y : Fin (boundaryCount G l) → N) :
    List (HomForm (ConfigurationVector n (o + 1) (boundaryCount G l))) :=
  (outerFactorSlots w P).map fun a =>
    ⟨outerDegree P a, outerFormAt P (Fin.tail x') y (tailProjection (l := l)) (outerPoint x' y)
      (outerPointDeriv y) a⟩

variable (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}
  (s : {g // Q g = none} ≃ Fin r)

variable (l) in
/-- The projection of configurations to those of the vertices outside the cluster. -/
def outerProjection :
    ConfigurationVector n K (boundaryCount G l) →L[ℝ] ConfigurationVector n o (boundaryCount G l) :=
  (ContinuousLinearMap.pi fun i => bulkProjection n (e (Sum.inr i))).prod
    (ContinuousLinearMap.snd ℝ _ _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **An outer factor of a glued graph.** -/
theorem slotFactor_outerSlot
    (P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
      (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length)
    (x : Fin K → M) (y : Fin (boundaryCount G l) → N)
    (D : X →L[ℝ] ConfigurationVector n K (boundaryCount G l))
    (a : OuterSlot V G r (fun i => τ (e (Sum.inr i))) l) :
    (slotFactor (glueGraph e s P') x y (outerSlot e s a)).1.comp D =
      ⟨outerDegree P' a, outerFormAt P' (fun i => x (e (Sum.inr i))) y
        ((outerProjection l e).comp D) (fun a => (slotInsertion e s a).point x y)
        (fun a => ((slotInsertion e s a).pointDeriv y).comp D) a⟩ := by
  rcases a with (i | b) | a
  · rfl
  · rfl
  · show (⟨insertionDegree (glueGraph e s P' (slotInsertion e s a)),
        (insertionFormAt x y (slotInsertion e s a)
          (glueGraph e s P' (slotInsertion e s a))).compContinuousLinearMap D⟩ : HomForm X) =
      ⟨(P' a).elim (fun _ => n) fun c => variableFormDegree G (l.get c).1,
        endForm (fun a => (slotInsertion e s a).point x y)
          (fun a => ((slotInsertion e s a).pointDeriv y).comp D) a (P' a)⟩
    rw [glueGraph_slotInsertion]
    rcases P' a with a' | c <;> rfl

end Forms

section Limit

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N} {K j o r : ℕ} {l : List (G.variables ι).Point}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : Type*} {f : Filter T}
  (e : Fin (j + 2) ⊕ Fin o ≃ Fin K) {τ : Fin K → V.Monomial}
  {Q : HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G (fun i => τ (e (Sum.inl i))) ([] : List (G.variables ι).Point))}
  (s : {g // Q g = none} ≃ Fin r) {w : Fin r → ι ⊕ ι}
  {P' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l →
    (Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l) ⊕ Fin l.length}
  {x' : Fin (o + 1) → P.M} {y : Fin (boundaryCount G l) → P.N}

/-- Joined slots of an outer graph lie at different points. -/
theorem outerPoint_ne (hincl : G.incl = P.incl) (hP' : IsOuterGraph w P')
    (hx : Function.Injective x') (hy : Function.Injective y)
    (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i))
    {a a' : Fin r ⊕ HalfEdge V G (fun i => τ (e (Sum.inr i))) l}
    (h : P' a = Sum.inl a') : outerPoint x' y a ≠ outerPoint x' y a' := by
  have hib : ∀ i b, x' i ≠ G.incl (y b) := fun i b he =>
    ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hint i)
      (he ▸ hincl ▸ isBoundaryPoint_incl P (y b))
  obtain ⟨-, hf, hne, hv⟩ := hP'.1 a a' h
  rcases a with i | g <;> rcases a' with i' | g'
  · exact fun _ => hne i i' rfl rfl
  · rcases g' with g' | g'
    · exact fun he => Fin.succ_ne_zero _ (hx he).symm
    · exact hib _ _
  · rcases g with g | g
    · exact fun he => Fin.succ_ne_zero _ (hx he)
    · exact (hib _ _).symm
  · have hj : g.CanJoin g' :=
      ⟨hf, fun u u' hu hu' => hv u u' (congrArg Sum.inr hu) (congrArg Sum.inr hu')⟩
    have hvne := hj.vertex_ne
    rcases g with ⟨v, p⟩ | ⟨b, p⟩ <;> rcases g' with ⟨v', p'⟩ | ⟨b', p'⟩
    · exact fun he => hvne (congrArg Sum.inl (Fin.succ_injective _ (hx he)))
    · exact hib _ _
    · exact (hib _ _).symm
    · exact fun he => hvne (congrArg Sum.inr (hy (injective_incl P (hincl ▸ he))))

/-- **The outer factors converge** when the points of the cluster tend with their velocities to
the point of collapse. -/
theorem tendsto_outerFormAt (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hres : ∀ a : Fin l.length,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) (residualFieldForm (G := G) (l := l) a))
    (hP' : IsOuterGraph w P') (hx : Function.Injective x') (hy : Function.Injective y)
    (hint : ∀ i, (𝓡∂ (n + 1)).IsInteriorPoint (x' i))
    {z : T → Fin K → P.M} {D : T → X →L[ℝ] ConfigurationVector n K (boundaryCount G l)}
    {π : X →L[ℝ] ConfigurationVector n (o + 1) (boundaryCount G l)}
    (hout : ∀ t i, z t (e (Sum.inr i)) = x' i.succ)
    (hD : ∀ t, (outerProjection l e).comp (D t) = (tailProjection (l := l)).comp π)
    (hz : ∀ v, TendstoWithDeriv (𝓡∂ (n + 1)) f (fun t => z t (e (Sum.inl v)))
      (fun t => (bulkProjection n (e (Sum.inl v))).comp (D t)) (x' 0)
      ((bulkProjection n 0).comp π))
    (a : OuterSlot V G r (fun i => τ (e (Sum.inr i))) l) :
    Tendsto (fun t => outerFormAt P' (fun i => z t (e (Sum.inr i))) y
        ((outerProjection l e).comp (D t)) (fun a => (slotInsertion e s a).point (z t) y)
        (fun a => ((slotInsertion e s a).pointDeriv y).comp (D t)) a) f
      (𝓝 ((outerFormAt P' (Fin.tail x') y (tailProjection (l := l)) (outerPoint x' y)
        (outerPointDeriv y) a).compContinuousLinearMap π)) := by
  have hzt : ∀ t, (fun i => z t (e (Sum.inr i))) = Fin.tail x' := fun t => funext fun i => hout t i
  rw [outerFormAt_comp]
  simp only [hzt, hD]
  -- points and velocities of the slots
  have hpt : ∀ a, TendstoWithDeriv (𝓡∂ (n + 1)) f (fun t => (slotInsertion e s a).point (z t) y)
      (fun t => ((slotInsertion e s a).pointDeriv y).comp (D t)) (outerPoint x' y a)
      ((outerPointDeriv y a).comp π) := by
    rintro (i | g)
    · rcases hh : (s.symm i).1 with g | g
      · simpa [slotInsertion, hh, clusterInsertion, HalfEdge.point, HalfEdge.pointDeriv,
          outerPoint, outerPointDeriv] using hz g.1
      · exact g.1.elim0
    · refine (tendstoWithDeriv_const _ _).congr (.of_forall fun t => ?_) (.of_forall fun t => ?_)
      · rcases g with g | g
        · exact (hout t g.1).symm
        · rfl
      · refine ContinuousLinearMap.ext fun u => ?_
        have hu := DFunLike.congr_fun (hD t) u
        rcases g with g | g
        · exact (congrFun (congrArg Prod.fst hu) g.1).symm
        · exact congrArg (fun q => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl (y g.1)) q)
            (congrFun (congrArg Prod.snd hu) g.1).symm
  rcases a with (i | b) | a
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · have hq : ∀ q, P' a = q → Tendsto (fun t =>
        endForm (fun a => (slotInsertion e s a).point (z t) y)
          (fun a => ((slotInsertion e s a).pointDeriv y).comp (D t)) a q) f
        (𝓝 (endForm (outerPoint x' y) (fun a => (outerPointDeriv y a).comp π) a q)) := by
      rintro (a' | m) h
      · exact ((hpt a).prodMk (hpt a')).tendsto_pullback
          (heta.contDiffWithinAt _ (outerPoint_ne e hincl hP' hx hy hint h)).continuousWithinAt
      · exact (hpt a).tendsto_pullback ((hres m (outerPoint x' y a)).continuousOn _
          (mem_extChartAt_target _) |>.mono_of_mem_nhdsWithin
            (extChartAt_target_mem_nhdsWithin _))
    exact hq _ rfl

end Limit

end BVBFV

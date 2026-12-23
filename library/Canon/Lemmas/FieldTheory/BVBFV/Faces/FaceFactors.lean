/-
The integrand of a boundary face as a product of forms of collapsing points.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.GraphFactors
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Frame
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Limit
import Canon.Lemmas.FieldTheory.BVBFV.Faces.RelativeDomain

/-!
# The integrand of a boundary face

The internal factors of a subgraph collapsing at one part of the boundary are the forms of a
`BVBFV.FaceGraph`: no edge joins two boundary vertices, as their fields are of one kind.  So the
integrand has a limit at scale zero, the product in the coordinates of a chart along the boundary.
The same holds when each edge carries a form of its own, smooth on the two-point space, as the
variations of a propagator do.

## Main definitions

* `BVBFV.FaceGraph.factorValue`: a factor at a configuration.
* `BVBFV.internalFactorsWith`, `BVBFV.faceIntegrandWith`: the internal factors and the integrand
  of a face with given forms on the edges.

## Main results

* `BVBFV.exists_faceGraph`: the internal factors of a collapsing subgraph.
* `BVBFV.tendsto_faceIntegrandWith`: the limit of the integrand at scale zero.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k' m : ℕ} {P : PolarisedManifold n}

namespace FaceGraph

variable (Γ : FaceGraph k' m P)

/-- A factor at a configuration, for the boundary map `incl`. -/
def factorValue (incl : P.N → P.M) (x : Fin (k' + 1) → P.M) (yb : Fin m → P.N) :
    (j : Γ.Index) → ConfigurationVector n (k' + 1) m [⋀^Fin (Γ.degree j)]→L[ℝ] ℝ
  | Sum.inl v =>
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (Γ.coeffDeg v)]→L[ℝ] ℝ from Γ.coeff v (x v))
        |>.compContinuousLinearMap
          ((ContinuousLinearMap.proj v).comp (ContinuousLinearMap.fst ℝ _ _))
  | Sum.inr (Sum.inl b) =>
      (show EuclideanSpace ℝ (Fin n) [⋀^Fin (Γ.fieldDeg b)]→L[ℝ] ℝ from Γ.field b (yb b))
        |>.compContinuousLinearMap
          ((ContinuousLinearMap.proj b).comp (ContinuousLinearMap.snd ℝ _ _))
  | Sum.inr (Sum.inr e) =>
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ
        from Γ.eta e (configurationPoint incl x yb (Γ.ends e).1,
          configurationPoint incl x yb (Γ.ends e).2))
        |>.compContinuousLinearMap ((configurationPointDeriv incl yb (Γ.ends e).1).prod
          (configurationPointDeriv incl yb (Γ.ends e).2))

/-- Along a collapse the factors are the forms at the moving points. -/
theorem factorValue_comp_collapseDeriv {G : GaugeData n P.M P.N} (hincl : G.incl = P.incl)
    (y : P.N) (t : ℝ) (u : ConfigurationVector n k' m)
    (hb : ∀ b, extChartAt (𝓡 n) y y + t • u.2 b ∈ (extChartAt (𝓡 n) y).target)
    (j : Γ.Index) :
    (Γ.factorValue G.incl (collapsePoints G y t (0, u)).1 (collapsePoints G y t (0, u)).2
        j).compContinuousLinearMap (collapseDeriv G y t (0, u)) =
      Γ.actualForm (fun v w => (collapsePoints G y t w).1 v)
        (fun b w => (collapsePoints G y t w).2 b) j ((0 : EuclideanSpace ℝ (Fin n)), u) := by
  set w : FaceSpace n k' m := ((0 : EuclideanSpace ℝ (Fin n)), u) with hw
  have hg : ∀ b : Fin m, MDifferentiableAt 𝓘(ℝ, FaceSpace n k' m) (𝓡 n)
      (fun z => (collapsePoints G y t z).2 b) w := fun b => by
    have hg' : Differentiable ℝ
        fun z : FaceSpace n k' m => extChartAt (𝓡 n) y y + (z.1 + t • z.2.2 b) :=
      (contDiff_const.add (contDiff_fst.add (((contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) b).comp
        (contDiff_snd.comp contDiff_snd)).const_smul t)) :
          ContDiff ℝ 1 _).differentiable one_ne_zero
    refine (mfderiv_eq_of_eventuallyEq (x₀ := y) (hg' w) ?_ EventuallyEq.rfl).1
    refine (hg' w).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target y).mem_nhds ?_)
    simpa [hw] using hb b
  have hP : ∀ a : FacePoint k' m,
      configurationPoint G.incl (collapsePoints G y t w).1 (collapsePoints G y t w).2 a =
        movingPoint (fun v z => (collapsePoints G y t z).1 v)
          (fun b z => (collapsePoints G y t z).2 b) a w := fun a => by
    rcases a with v | b
    · rfl
    · simp [configurationPoint, movingPoint, hincl]
  have hD : ∀ a : FacePoint k' m,
      (configurationPointDeriv G.incl (collapsePoints G y t w).2 a).comp
          (collapseDeriv G y t w) =
        (show FaceSpace n k' m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv 𝓘(ℝ, FaceSpace n k' m) (𝓡∂ (n + 1))
            (movingPoint (fun v z => (collapsePoints G y t z).1 v)
              (fun b z => (collapsePoints G y t z).2 b) a) w) := fun a => by
    rcases a with v | b
    · rfl
    · have h := mfderiv_comp w (P.smooth_incl.mdifferentiableAt (by simp)) (hg b)
      rw [hincl]
      exact h.symm
  rcases j with v | b | e
  · rfl
  · rfl
  · simp only [factorValue, actualForm, ← hD]
    exact congrArg
      (fun a : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ =>
        a.compContinuousLinearMap
          (((configurationPointDeriv G.incl (collapsePoints G y t w).2 (Γ.ends e).1).comp
              (collapseDeriv G y t w)).prod
            ((configurationPointDeriv G.incl (collapsePoints G y t w).2 (Γ.ends e).2).comp
              (collapseDeriv G y t w))))
      (congrArg (fun p => (show (EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ from Γ.eta e p))
        (Prod.ext (hP (Γ.ends e).1) (hP (Γ.ends e).2)))

end FaceGraph

variable {ι : Type} {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}
  {τ : Fin (k' + 1) → V.Monomial} {S : List (G.variables ι).Point}
  {Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)}

/-- The internal factors with given forms on the edges, each form read at the `A`-end. -/
def internalFactorsWith (η : HalfEdge V G τ S → Σ q, P.PairForm q)
    (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (x : Fin (k' + 1) → P.M)
    (yb : Fin (boundaryCount G S) → P.N) :
    List (Factor n (k' + 1) (boundaryCount G S) S.length) :=
  vertexFactors V G τ S x yb ++
    (insertionList V G τ S).filterMap fun h =>
      match Pj h, h.field with
      | some h', Sum.inl _ => some (⟨(η h).1,
          (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
              [⋀^Fin (η h).1]→L[ℝ] ℝ
            from (η h).2 (h.point x yb, h'.point x yb)).compContinuousLinearMap
            ((h.pointDeriv yb).prod (h'.pointDeriv yb))⟩, none)
      | _, _ => none

/-- The integrand of a boundary face with given forms on the edges. -/
def faceIntegrandWith (η : HalfEdge V G τ S → Σ q, P.PairForm q)
    (Pj : HalfEdge V G τ S → Option (HalfEdge V G τ S)) {q : ℕ} (y : P.N)
    (v : Fin q → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G S)) : ℝ :=
  wedgeValue
    ((internalFactorsWith η Pj (collapsePoints G y t (0, u)).1
        (collapsePoints G y t (0, u)).2).map fun f =>
      (⟨f.1.1, f.1.2.compContinuousLinearMap (collapseDeriv G y t (0, u))⟩ :
        HomForm (EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' (boundaryCount G S))))
    (Fin.append (fun i => (v i, 0)) fun i => (0, relativeFrame i))

/-- The internal factors are those with the propagator on every edge. -/
theorem internalFactorsWith_eta (x : Fin (k' + 1) → P.M) (yb : Fin (boundaryCount G S) → P.N) :
    internalFactorsWith (fun _ => ⟨n, G.eta⟩) Pj x yb = internalFactors V G τ S Pj x yb :=
  congrArg (vertexFactors V G τ S x yb ++ ·) (List.filterMap_congr fun h _ => by
    rcases Pj h with - | h' <;> rcases h.field with i | i <;> rfl)

/-- The integrand of a boundary face is that with the propagator on every edge. -/
theorem faceIntegrandWith_eta {q : ℕ} (y : P.N) (v : Fin q → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G S)) :
    faceIntegrandWith (fun _ => ⟨n, G.eta⟩) Pj y v t u =
      boundaryFaceIntegrand V G S τ Pj y v t u := by
  rw [faceIntegrandWith, internalFactorsWith_eta, boundaryFaceIntegrand]

/-- **The internal factors of a collapsing subgraph**, with forms on the edges smooth on the
two-point space. -/
theorem exists_faceGraph {η : HalfEdge V G τ S → Σ q, P.PairForm q}
    (hη : ∀ h, IsSmoothOnTwoPoints P (η h).2) {inA : Bool}
    (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
    (hPj : IsJoining V G τ S Pj) :
    ∃ (Γ : FaceGraph k' (boundaryCount G S) P) (pos : Γ.Index → Option (Fin S.length)),
      ∀ x yb, internalFactorsWith η Pj x yb =
        Γ.indexList.map fun j => (⟨Γ.degree j, Γ.factorValue G.incl x yb j⟩, pos j) := by
  classical
  choose qc fc hfc using fun b : Fin (boundaryCount G S) =>
    exists_boundaryForm_eq (G := G) (l := S) ((boundaryPositions G S).get b)
  have hblock : ∀ b, (blockAt G S b).1 = inA := fun b => by
    obtain ⟨J, hJ⟩ := hS (S.get ((boundaryPositions G S).get b)) (List.get_mem _ _)
    rw [blockAt, hJ]
    rfl
  let edgeOf : HalfEdge V G τ S → Option (HalfEdge V G τ S × HalfEdge V G τ S) := fun h =>
    match Pj h, h.field with
    | some h', Sum.inl _ => some (h, h')
    | _, _ => none
  set L := (insertionList V G τ S).filterMap edgeOf with hL
  have hjoin : ∀ e : Fin L.length, Pj (L.get e).1 = some (L.get e).2 := by
    intro e
    obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 (List.get_mem L e)
    simp only [edgeOf] at hh
    split at hh
    · rename_i h' i h1 h2
      rw [← Option.some.inj hh]
      exact h1
    · cases hh
  have hbulk : ∀ (e : Fin L.length) (b b' : Fin (boundaryCount G S)),
      ((L.get e).1.vertex, (L.get e).2.vertex) ≠
        ((Sum.inr b, Sum.inr b') : FacePoint k' (boundaryCount G S) × _) := by
    intro e b b' heq
    have hcj := (hPj _ _ (hjoin e)).2.1
    revert heq hcj
    rcases (L.get e).1 with g | g <;> rcases (L.get e).2 with g' | g' <;> intro heq hcj <;>
      simp only [HalfEdge.vertex, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at heq
    rcases hcj with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;>
      simp only [HalfEdge.field, hblock] at h1 h2 <;> cases inA <;>
      simp only [Bool.false_eq_true, if_false, if_true, reduceCtorEq] at h1 h2
  refine ⟨{
    coeffDeg := fun v => V.coeffDegree (τ v)
    coeff := fun v => V.coeff (τ v)
    smooth_coeff := fun v => V.isSmooth (τ v)
    fieldDeg := qc
    field := fc
    smooth_field := fun b => (hfc b).1
    edgeCount := L.length
    ends := fun e => ((L.get e).1.vertex, (L.get e).2.vertex)
    edge_ne := fun e => (hPj _ _ (hjoin e)).2.vertex_ne
    edge_bulk := hbulk
    edgeDeg := fun e => (η (L.get e).1).1
    eta := fun e => (η (L.get e).1).2
    smooth_eta := fun e => hη _ },
    Sum.elim (fun _ => none) (Sum.elim (fun b => some ((boundaryPositions G S).get b))
      fun _ => none), fun x yb => ?_⟩
  simp only [internalFactorsWith, vertexFactors, FaceGraph.indexList, List.map_append,
    List.map_map]
  refine congrArg₂ _ (congrArg₂ _ (List.map_congr_left fun v _ => rfl)
    (List.map_congr_left fun b _ => ?_)) ?_
  · exact Prod.ext (sigma_comp_congr ((hfc b).2 (yb b)) rfl) rfl
  · let pairFactor : HalfEdge V G τ S × HalfEdge V G τ S →
        Factor n (k' + 1) (boundaryCount G S) S.length := fun p =>
      (⟨(η p.1).1,
        (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
            [⋀^Fin (η p.1).1]→L[ℝ] ℝ
          from (η p.1).2 (configurationPoint G.incl x yb p.1.vertex,
            configurationPoint G.incl x yb p.2.vertex)).compContinuousLinearMap
          ((configurationPointDeriv G.incl yb p.1.vertex).prod
            (configurationPointDeriv G.incl yb p.2.vertex))⟩, none)
    trans L.map pairFactor
    · rw [hL, List.map_filterMap]
      refine List.filterMap_congr fun h _ => ?_
      rcases hp : Pj h with - | h' <;> rcases hf : h.field with i | i <;>
        simp only [edgeOf, hp, hf, Option.map_none, Option.map_some, Option.some.injEq,
          pairFactor]
      rw [HalfEdge.pointDeriv_eq, HalfEdge.pointDeriv_eq]
      refine Prod.ext (sigma_comp_congr (a := ⟨(η h).1, (show (EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (η h).1]→L[ℝ] ℝ from
          (η h).2 (h.point x yb, h'.point x yb))⟩) (b := ⟨(η h).1, (show (EuclideanSpace ℝ
          (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (η h).1]→L[ℝ] ℝ from
          (η h).2 (configurationPoint G.incl x yb h.vertex,
            configurationPoint G.incl x yb h'.vertex))⟩) ?_ rfl) rfl
      rw [HalfEdge.point_eq, HalfEdge.point_eq]
    · conv_lhs => rw [← List.map_get_finRange L, List.map_map]
      exact List.map_congr_left fun e _ => rfl

/-- **The limit of the integrand at scale zero**, in the chart at `incl y₀`. -/
theorem tendsto_faceIntegrandWith (hincl : G.incl = P.incl)
    (Γ : FaceGraph k' (boundaryCount G S) P) {η : HalfEdge V G τ S → Σ q, P.PairForm q}
    {pos : Γ.Index → Option (Fin S.length)}
    (hΓ : ∀ x yb, internalFactorsWith η Pj x yb =
      Γ.indexList.map fun j => (⟨Γ.degree j, Γ.factorValue G.incl x yb j⟩, pos j))
    {y₀ y : P.N} (hy : P.incl y ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl y₀)).source)
    {F : ∀ e, NearbyPair n → NearbyPair n [⋀^Fin (Γ.edgeDeg e)]→L[ℝ] ℝ}
    (hF : Γ.IsExtension F y₀)
    {u : ConfigurationVector n k' (boundaryCount G S)}
    (hu : u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G S))
    {fr : Basis (Fin (k' * (n + 1) + boundaryCount G S * n)) ℝ
      (ConfigurationVector n k' (boundaryCount G S))} (hfr : ⇑fr = relativeFrame)
    {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t => faceIntegrandWith η Pj y v t u) (𝓝[>] 0)
      (𝓝 ((relativeLinear k' (boundaryCount G S) (collapseHeight P y₀ y) (boundaryFrame P y₀ y)
          (collapseDrift P y₀ y)).det *
        Γ.product y₀ F (q + (k' * (n + 1) + boundaryCount G S * n))
          (0, (boundaryCoord P y₀ y, collapseAction P y₀ y u))
          (Fin.append (fun i => (0, (boundaryFrame P y₀ y (v i), 0)))
            fun i => (0, (0, fr i))))) := by
  refine (tendsto_collapseProduct hy hincl hu.1 Γ hF (fun e =>
    pointPosition_ne_of_mem_relativeDomain hu (Γ.edge_ne e)) v fr).congr' ?_
  have hb : ∀ b, ∀ᶠ t in 𝓝 (0 : ℝ),
      extChartAt (𝓡 n) y y + t • u.2 b ∈ (extChartAt (𝓡 n) y).target := fun b =>
    (Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 _
      (by simp)).eventually ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
  filter_upwards [nhdsWithin_le_nhds (eventually_all.2 hb)] with t ht
  rw [faceIntegrandWith, hΓ, List.map_map, hfr]
  refine congrArg (fun l => wedgeValue l _) (List.map_congr_left fun j _ => ?_)
  exact congrArg (Sigma.mk (Γ.degree j)) (Γ.factorValue_comp_collapseDeriv hincl y t u ht j).symm

end BVBFV

/-
The factors outside a cluster at the boundary, at scale zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.GraphFactors
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.CollapseLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.NewVertex
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterFace

/-!
# The outer factors of a boundary face

On the outer configurations the external insertions of the cluster lie at the point of collapse,
the first boundary point.  At scale zero the factors of a glued graph outside the cluster are the
factors of the outer graph there: no positive power of the scale survives in them.

## Main definitions

* `BVBFV.collapsedVertex`: the point of a slot of an outer graph.
* `BVBFV.collapsedForm`: its factors on outer configurations.

## Main results

* `BVBFV.ListSplit.tendstoFactor_outerPlaceMap`: the limit of an outer factor.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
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
  {o r : ℕ} {τ' : Fin o → V.Monomial} {R : List (G.variables ι).Point}

/-- The point of a slot among the outer bulk points and the boundary points, the point of collapse
first. -/
def collapsedVertex : Fin r ⊕ HalfEdge V G τ' R → Fin o ⊕ Fin (boundaryCount G R + 1) :=
  Sum.elim (fun _ => Sum.inr 0) fun g => Sum.map id Fin.succ g.vertex

/-- The factor of a joined slot. -/
def collapsedJoinForm (x : Fin o → M) (y : Fin (boundaryCount G R + 1) → N)
    (c : Fin r ⊕ HalfEdge V G τ' R) :
    (Fin r ⊕ HalfEdge V G τ' R) ⊕ Fin R.length →
      HomForm (ConfigurationVector n o (boundaryCount G R + 1))
  | Sum.inl c' => ⟨n,
      (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ
        from G.eta (configurationPoint G.incl x y (collapsedVertex c),
          configurationPoint G.incl x y (collapsedVertex c'))).compContinuousLinearMap
        ((configurationPointDeriv G.incl y (collapsedVertex c)).prod
          (configurationPointDeriv G.incl y (collapsedVertex c')))⟩
  | Sum.inr a => ⟨variableFormDegree G (R.get a).1,
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (variableFormDegree G (R.get a).1)]→L[ℝ] ℝ from
        residualFieldForm a (configurationPoint G.incl x y (collapsedVertex c))
        ).compContinuousLinearMap (configurationPointDeriv G.incl y (collapsedVertex c))⟩

/-- A factor of an outer graph on the outer configurations. -/
def collapsedForm (P' : Fin r ⊕ HalfEdge V G τ' R → (Fin r ⊕ HalfEdge V G τ' R) ⊕ Fin R.length)
    (x : Fin o → M) (y : Fin (boundaryCount G R + 1) → N) :
    OuterSlot V G r τ' R → HomForm (ConfigurationVector n o (boundaryCount G R + 1))
  | Sum.inl (Sum.inl i) => ⟨V.coeffDegree (τ' i),
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (V.coeffDegree (τ' i))]→L[ℝ] ℝ from
        V.coeff (τ' i) (x i)).compContinuousLinearMap (bulkProjection n i)⟩
  | Sum.inl (Sum.inr b) => ⟨variableFormDegree G (R.get ((boundaryPositions G R).get b)).1,
      (show EuclideanSpace ℝ (Fin n)
          [⋀^Fin (variableFormDegree G (R.get ((boundaryPositions G R).get b)).1)]→L[ℝ] ℝ from
        boundaryFieldForm b (y b.succ)).compContinuousLinearMap (boundaryProjection n b.succ)⟩
  | Sum.inr c => collapsedJoinForm x y c (P' c)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The residual form at a position depends on its variable alone. -/
theorem mk_residualFieldForm_congr {l l' : List (G.variables ι).Point} {a : Fin l.length}
    {a' : Fin l'.length} (h : l.get a = l'.get a') (x : M) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (A : X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (⟨variableFormDegree G (l.get a).1,
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (variableFormDegree G (l.get a).1)]→L[ℝ] ℝ from
        residualFieldForm a x).compContinuousLinearMap A⟩ : HomForm X) =
      ⟨variableFormDegree G (l'.get a').1,
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (variableFormDegree G (l'.get a').1)]→L[ℝ] ℝ from
        residualFieldForm a' x).compContinuousLinearMap A⟩ := by
  have hres : residualForm (G := G) a x = residualForm a' x := by unfold residualForm; rw [h]
  by_cases hb : CompositeIndex.block? (l.get a).1 = none
  · have hb' : CompositeIndex.block? (l'.get a').1 = none := h ▸ hb
    simp only [residualFieldForm, dif_pos hb, dif_pos hb']
    rw [mk_castDegree_comp _ (residualForm_degree hb x), mk_castDegree_comp _
      (residualForm_degree hb' x), hres]
  · have hb' : ¬ CompositeIndex.block? (l'.get a').1 = none := h ▸ hb
    simp only [residualFieldForm, dif_neg hb, dif_neg hb']
    rw [h]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The field at a boundary vertex depends on its variable alone. -/
theorem mk_boundaryFieldForm_congr {l l' : List (G.variables ι).Point}
    {b : Fin (boundaryCount G l)} {b' : Fin (boundaryCount G l')}
    (h : l.get ((boundaryPositions G l).get b) = l'.get ((boundaryPositions G l').get b'))
    (y : N) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (⟨variableFormDegree G (l.get ((boundaryPositions G l).get b)).1,
      (show EuclideanSpace ℝ (Fin n)
          [⋀^Fin (variableFormDegree G (l.get ((boundaryPositions G l).get b)).1)]→L[ℝ] ℝ from
        boundaryFieldForm b y).compContinuousLinearMap A⟩ : HomForm X) =
      ⟨variableFormDegree G (l'.get ((boundaryPositions G l').get b')).1,
      (show EuclideanSpace ℝ (Fin n)
          [⋀^Fin (variableFormDegree G (l'.get ((boundaryPositions G l').get b')).1)]→L[ℝ] ℝ from
        boundaryFieldForm b' y).compContinuousLinearMap A⟩ := by
  have hbd : boundaryForm (G := G) ((boundaryPositions G l).get b) y =
      boundaryForm ((boundaryPositions G l').get b') y := by
    unfold boundaryForm; rw [h]
  simp only [boundaryFieldForm]
  rw [mk_castDegree_comp _ (boundaryForm_degree (isSome_block_boundaryPositions b) y),
    mk_castDegree_comp _ (boundaryForm_degree (isSome_block_boundaryPositions b') y), hbd]

end Forms

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}

/-- The differential of a point of a collapse. -/
theorem configurationPointDeriv_comp_collapseDeriv {k' m : ℕ} (hincl : G.incl = P.incl) (y : P.N)
    (t : ℝ) (u : ConfigurationVector n k' m)
    (hb : ∀ b, extChartAt (𝓡 n) y y + t • u.2 b ∈ (extChartAt (𝓡 n) y).target)
    (a : FacePoint k' m) :
    (configurationPointDeriv G.incl (collapsePoints G y t (0, u)).2 a).comp
        (collapseDeriv G y t (0, u)) =
      (show FaceSpace n k' m →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, FaceSpace n k' m) (𝓡∂ (n + 1)) (collapseMap y G t a)
          ((0 : EuclideanSpace ℝ (Fin n)), u)) := by
  rcases a with v | b
  · rfl
  · have hg' : Differentiable ℝ
        fun z : FaceSpace n k' m => extChartAt (𝓡 n) y y + (z.1 + t • z.2.2 b) :=
      (contDiff_const.add (contDiff_fst.add (((contDiff_apply ℝ (EuclideanSpace ℝ (Fin n)) b).comp
        (contDiff_snd.comp contDiff_snd)).const_smul t)) :
          ContDiff ℝ 1 _).differentiable one_ne_zero
    have hg : MDifferentiableAt 𝓘(ℝ, FaceSpace n k' m) (𝓡 n)
        (fun z => (collapsePoints G y t z).2 b) ((0 : EuclideanSpace ℝ (Fin n)), u) := by
      refine (mfderiv_eq_of_eventuallyEq (x₀ := y) (hg' _) ?_ EventuallyEq.rfl).1
      refine (hg' _).continuousAt.preimage_mem_nhds ((isOpen_extChartAt_target y).mem_nhds ?_)
      simpa using hb b
    have h := mfderiv_comp ((0 : EuclideanSpace ℝ (Fin n)), u)
      (P.smooth_incl.mdifferentiableAt (by simp)) hg
    rw [hincl]
    exact h.symm

namespace ListSplit

variable {ι : Type} {V : Interaction n P.M ι} {S R l : List (G.variables ι).Point}
  (L : ListSplit S R l) {k' o K : ℕ} (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K)
  {τ : Fin K → V.Monomial} {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

/-- The vectors of a face by base point and relative positions. -/
def faceProjection :
    (ConfigurationVector n o (boundaryCount G R + 1) ×
        ConfigurationVector n k' (boundaryCount G S)) →L[ℝ]
      FaceSpace n k' (boundaryCount G S) :=
  ((boundaryProjection n (0 : Fin (boundaryCount G R + 1))).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

/-- The cluster in a collapsed configuration. -/
theorem restrict_inner_comp_boundaryClusterDeriv (y : P.N) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G S)) :
    (L.inner.restrict (e ∘ Sum.inl)).comp (boundaryClusterDeriv G e L.vertexEquiv y t u) =
      (collapseDeriv G y t (0, u)).comp (faceProjection (o := o) (S := S) (R := R)) := by
  refine ContinuousLinearMap.ext fun z => Prod.ext (funext fun i => ?_) (funext fun b => ?_) <;>
    simp [VariableEmbedding.restrict, boundaryClusterDeriv, faceProjection,
      vertexEquiv_symm_inner]

/-- The other points in a collapsed configuration. -/
theorem restrict_outer_comp_boundaryClusterDeriv (y : P.N) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G S))
    (z : ConfigurationVector n o (boundaryCount G R + 1) ×
      ConfigurationVector n k' (boundaryCount G S)) :
    L.outer.restrict (e ∘ Sum.inr) (boundaryClusterDeriv G e L.vertexEquiv y t u z) =
      (z.1.1, Fin.tail z.1.2) := by
  refine Prod.ext (funext fun i => ?_) (funext fun b => ?_) <;>
    simp [VariableEmbedding.restrict, boundaryClusterDeriv, vertexEquiv_symm_outer, Fin.tail]

/-- **A slot tends with its differential** to its point of the outer configuration. -/
theorem tendstoWithDeriv_slot (hincl : G.incl = P.incl) (x' : Fin o → P.M)
    (y' : Fin (boundaryCount G R + 1) → P.N) {u : ConfigurationVector n k' (boundaryCount G S)}
    (hu : ∀ v, 0 < u.1 v 0) (c : Fin (externalCount Q) ⊕ L.OuterEdge e τ) :
    TendstoWithDeriv (𝓡∂ (n + 1)) (𝓝[>] (0 : ℝ))
      (fun t => (L.slotInsertion e Q c).point
        (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
        (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2)
      (fun t => ((L.slotInsertion e Q c).pointDeriv
        (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2).comp
          (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u))
      (configurationPoint G.incl x' y' (collapsedVertex c))
      ((configurationPointDeriv G.incl y' (collapsedVertex c)).comp
        (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k' (boundaryCount G S)))) := by
  rcases c with i | g
  · set g := (externalEquiv Q i).1
    have hins : L.slotInsertion e Q (Sum.inl i) = L.inner.insertion (e ∘ Sum.inl) g := rfl
    have hb : ∀ b, ∀ᶠ t in 𝓝 (0 : ℝ),
        extChartAt (𝓡 n) (y' 0) (y' 0) + t • u.2 b ∈ (extChartAt (𝓡 n) (y' 0)).target := fun b =>
      (Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 _
        (by simp)).eventually ((isOpen_extChartAt_target _).mem_nhds (mem_extChartAt_target _))
    have hp : ∀ t,
        ((boundaryClusterPoints G e L.vertexEquiv x' y' t u).1 ∘ (e ∘ Sum.inl) =
          (collapsePoints G (y' 0) t (0, u)).1) ∧
        (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2 ∘ L.inner.vertex =
          (collapsePoints G (y' 0) t (0, u)).2 := fun t =>
      ⟨funext fun v => by simp [boundaryClusterPoints],
        funext fun b => by simp [boundaryClusterPoints, vertexEquiv_symm_inner]⟩
    have hlim := (tendstoWithDeriv_collapse (y := y' 0) hincl hu g.vertex).comp
      (faceProjection (o := o) (S := S) (R := R))
    rw [hincl, show configurationPoint P.incl x' y' (collapsedVertex (Sum.inl i)) =
        P.incl (y' 0) from rfl,
      show (configurationPointDeriv P.incl y' (collapsedVertex (Sum.inl i))).comp
          (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k' (boundaryCount G S))) =
        ((inclDeriv P (y' 0)).comp (ContinuousLinearMap.fst ℝ _ _)).comp
          (faceProjection (o := o) (S := S) (R := R)) from rfl]
    refine hlim.congr (.of_forall fun t => ?_) ?_
    · simp only [hins]
      rw [VariableEmbedding.point_insertion, (hp t).1, (hp t).2, HalfEdge.point_eq]
      rcases hv : g.vertex with v | b
      · rfl
      · simp [configurationPoint, collapseMap, FaceGraph.movingPoint, hincl]
    · filter_upwards [nhdsWithin_le_nhds (eventually_all.2 hb)] with t ht
      rw [hins, VariableEmbedding.pointDeriv_insertion, (hp t).2, ContinuousLinearMap.comp_assoc,
        restrict_inner_comp_boundaryClusterDeriv, ← ContinuousLinearMap.comp_assoc,
        HalfEdge.pointDeriv_eq, configurationPointDeriv_comp_collapseDeriv hincl _ t u ht]
  · have hins : L.slotInsertion e Q (Sum.inr g) = L.outer.insertion (e ∘ Sum.inr) g := rfl
    have hp : ∀ t, (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1 ∘ (e ∘ Sum.inr) = x' ∧
        (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2 ∘ L.outer.vertex = Fin.tail y' :=
      fun t => ⟨funext fun v => by simp [boundaryClusterPoints],
        funext fun b => by simp [boundaryClusterPoints, vertexEquiv_symm_outer]⟩
    refine (tendstoWithDeriv_const _ _).congr (.of_forall fun t => ?_) (.of_forall fun t => ?_)
    · simp only [hins, VariableEmbedding.point_insertion, (hp t).1, (hp t).2]
      rcases g with g | g <;> rfl
    · refine ContinuousLinearMap.ext fun z => ?_
      simp only [hins, VariableEmbedding.pointDeriv_insertion, (hp t).2,
        ContinuousLinearMap.comp_apply, restrict_outer_comp_boundaryClusterDeriv]
      rcases g with g | g <;> rfl

/-- The two ends of a join lie at different points of the outer configuration. -/
theorem collapsedVertex_ne (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P')
    {c c' : Fin (externalCount Q) ⊕ L.OuterEdge e τ} (h : P' c = Sum.inl c') :
    collapsedVertex c ≠ collapsedVertex c' := by
  rcases c with i | g <;> rcases c' with i' | g'
  · exact ((hP'.1 _ _ h).2.2.1 _ _ rfl rfl).elim
  · rcases g' with g' | g' <;> simp [collapsedVertex, HalfEdge.vertex, (Fin.succ_ne_zero _).symm]
  · rcases g with g | g <;> simp [collapsedVertex, HalfEdge.vertex, Fin.succ_ne_zero]
  · have hne := ((L.isGraph_glue e hS hQ hP').1 _ _ (show L.glue e Q P' (L.slotInsertion e Q
        (Sum.inr g)) = Sum.inl (L.slotInsertion e Q (Sum.inr g')) by simp [h])).2.vertex_ne
    rcases g with g | g <;> rcases g' with g' | g' <;>
      simp only [collapsedVertex, Sum.elim_inr, HalfEdge.vertex, Sum.map_inl, Sum.map_inr, id,
        ne_eq, Sum.inl.injEq, Sum.inr.injEq, Fin.succ_inj, reduceCtorEq, not_false_eq_true] at *
    · exact fun he => hne (by simp [slotInsertion, VariableEmbedding.insertion, he])
    · exact fun he => hne (by simp [slotInsertion, VariableEmbedding.insertion, he])

/-- **An outer factor at scale zero** is the factor of the outer graph. -/
theorem tendstoFactor_outerPlaceMap (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hres : ∀ a : Fin R.length,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) (residualFieldForm (G := G) (l := R) a))
    (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome) (hQ : IsJoining V G _ S Q)
    (hP' : IsOuterGraph (externalFields Q) P') (x' : Fin o → P.M)
    (y' : Fin (boundaryCount G R + 1) → P.N)
    (hinj : Function.Injective (configurationPoint G.incl x' y'))
    {u : ConfigurationVector n k' (boundaryCount G S)} (hu : ∀ v, 0 < u.1 v 0)
    (z : OuterSlot V G (externalCount Q) (fun i => τ ((e ∘ Sum.inr) i)) R) :
    TendstoFactor (𝓝[>] (0 : ℝ))
      (fun t => (slotHom (L.glue e Q P')
          (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
          (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2
          (L.outerPlaceMap e Q z)).comp (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u))
      ((collapsedForm P' x' y' z).comp
        (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k' (boundaryCount G S)))) := by
  rcases z with (i | b) | c
  · refine (tendstoFactor_mk tendsto_const_nhds).congr (.of_forall fun t => ?_)
    have hp : (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1 (e (Sum.inr i)) = x' i := by
      simp [boundaryClusterPoints]
    have hd : (bulkProjection n (e (Sum.inr i))).comp
        (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u) =
      (bulkProjection n i).comp (ContinuousLinearMap.fst ℝ _ _) := by
      refine ContinuousLinearMap.ext fun z => ?_
      simp [boundaryClusterDeriv]
    exact sigma_comp_congr (congrArg (fun p : P.M =>
      (⟨V.coeffDegree (τ (e (Sum.inr i))),
        (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (V.coeffDegree (τ (e (Sum.inr i))))]→L[ℝ] ℝ
          from V.coeff (τ (e (Sum.inr i))) p)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))) hp.symm)
      hd.symm
  · refine (tendstoFactor_mk tendsto_const_nhds).congr (.of_forall fun t => ?_)
    have hp : (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2 (L.outer.vertex b) =
        y' b.succ := by
      simp [boundaryClusterPoints, vertexEquiv_symm_outer, Fin.tail]
    have hd : (boundaryProjection n (L.outer.vertex b)).comp
        (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u) =
      (boundaryProjection n b.succ).comp (ContinuousLinearMap.fst ℝ _ _) := by
      refine ContinuousLinearMap.ext fun z => ?_
      simp [boundaryClusterDeriv, vertexEquiv_symm_outer]
    have h := mk_boundaryFieldForm_congr (G := G) (l := l) (l' := R) (b := L.outer.vertex b)
      (b' := b) (by rw [VariableEmbedding.get_vertex, VariableEmbedding.get_position]) (y' b.succ)
      ((boundaryProjection n b.succ).comp (ContinuousLinearMap.fst ℝ
        (ConfigurationVector n o (boundaryCount G R + 1))
        (ConfigurationVector n k' (boundaryCount G S))))
    refine Eq.trans h.symm (sigma_comp_congr (congrArg (fun p : P.N =>
      (⟨variableFormDegree G (l.get ((boundaryPositions G l).get (L.outer.vertex b))).1,
        (show EuclideanSpace ℝ (Fin n)
            [⋀^Fin (variableFormDegree G (l.get ((boundaryPositions G l).get (L.outer.vertex b))).1)]→L[ℝ] ℝ
          from boundaryFieldForm (L.outer.vertex b) p)⟩ : HomForm (EuclideanSpace ℝ (Fin n))))
      hp.symm) hd.symm)
  · have hslot : ∀ (x : Fin K → P.M) (y : Fin (boundaryCount G l) → P.N),
        slotHom (L.glue e Q P') x y (L.outerPlaceMap e Q (Sum.inr c)) =
          ⟨insertionDegree ((P' c).map (L.slotInsertion e Q) L.outer.position),
            insertionFormAt x y (L.slotInsertion e Q c)
              ((P' c).map (L.slotInsertion e Q) L.outer.position)⟩ := fun x y =>
      congrArg (fun q => (⟨insertionDegree q, insertionFormAt x y (L.slotInsertion e Q c) q⟩ :
        HomForm (ConfigurationVector n K (boundaryCount G l)))) (glue_slotInsertion L e c)
    simp only [hslot, collapsedForm]
    have hc := L.tendstoWithDeriv_slot e hincl x' y' hu c
    rcases hPc : P' c with c' | a
    · have h := (hc.prodMk (L.tendstoWithDeriv_slot e hincl x' y' hu c')).tendsto_pullback
        (heta.contDiffWithinAt _ fun he => L.collapsedVertex_ne e P' hS hQ hP' hPc
          (hinj he)).continuousWithinAt
      exact tendstoFactor_mk h
    · have h := hc.tendsto_pullback ((hres a (configurationPoint G.incl x' y' (collapsedVertex c))
        ).continuousOn _ (mem_extChartAt_target _) |>.mono_of_mem_nhdsWithin
          (extChartAt_target_mem_nhdsWithin _))
      refine (tendstoFactor_mk h).congr (.of_forall fun t => ?_)
      exact (mk_residualFieldForm_congr (L.outer.get_position a) _ _).symm

end ListSplit

end BVBFV

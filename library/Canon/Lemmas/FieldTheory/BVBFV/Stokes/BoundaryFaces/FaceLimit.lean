/-
The integrand of a boundary face factorises.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.FaceFactors
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.CollapsedFactors
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.Contraction

/-!
# The limit of a glued product at scale zero

On an outer configuration and relative positions in their domain the product of the factors of a
glued graph tends at scale zero to the product of the factors of the outer graph and a form at the
point of collapse.  The values of this form are the limits of the integrand of the face of the
cluster, whose form is their integral.

## Main results

* `BVBFV.ListSplit.exists_tendsto_glueProduct`: **the limit factorises.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.ListSplit

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {S R l : List (G.variables ι).Point}
  (L : ListSplit S R l) {k' o K : ℕ} (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K)
  {τ : Fin K → V.Monomial} {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

/-- A factor of the cluster in collapsed points is one of the collapsed subgraph. -/
theorem slotHom_innerPlaceMap_comp (x' : Fin o → P.M) (y' : Fin (boundaryCount G R + 1) → P.N)
    (t : ℝ) (u : ConfigurationVector n k' (boundaryCount G S))
    {z : GraphSlot V G (fun i => τ ((e ∘ Sum.inl) i)) S} (hz : z ∈ subgraphFactorSlots Q) :
    (slotHom (L.glue e Q P') (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
        (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2 (L.innerPlaceMap e z)).comp
        (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u) =
      ((subgraphFactor Q (collapsePoints G (y' 0) t (0, u)).1 (collapsePoints G (y' 0) t (0, u)).2
        z).1.comp (collapseDeriv G (y' 0) t (0, u))).comp
          (faceProjection (o := o) (S := S) (R := R)) := by
  set x := (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
  set y := (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2
  set xi := (collapsePoints G (y' 0) t ((0 : EuclideanSpace ℝ (Fin n)), u)).1
  set yi := (collapsePoints G (y' 0) t ((0 : EuclideanSpace ℝ (Fin n)), u)).2
  have hx : x ∘ (e ∘ Sum.inl) = xi := funext fun v => by simp [x, xi, boundaryClusterPoints]
  have hy : y ∘ L.inner.vertex = yi := funext fun b => by
    simp [y, yi, boundaryClusterPoints, vertexEquiv_symm_inner]
  have hd := L.restrict_inner_comp_boundaryClusterDeriv e (y' 0) t u
  rcases z with (i | b) | g
  · refine sigma_comp_congr (a := (⟨V.coeffDegree (τ (e (Sum.inl i))),
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (V.coeffDegree (τ (e (Sum.inl i))))]→L[ℝ] ℝ from
        V.coeff (τ (e (Sum.inl i))) (x (e (Sum.inl i))))⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
      (b := V.coeffAt (τ ((e ∘ Sum.inl) i)) (xi i))
      (L := (bulkProjection n (e (Sum.inl i))).comp
        (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u))
      (L' := (bulkProjection n i).comp ((collapseDeriv G (y' 0) t (0, u)).comp
        (faceProjection (o := o) (S := S) (R := R)))) ?_ ?_
    · rw [← congrFun hx i]; rfl
    · rw [← hd]; rfl
  · have h := mk_castDegree_comp
      (boundaryForm (G := G) ((boundaryPositions G l).get (L.inner.vertex b))
        (y (L.inner.vertex b)))
      (boundaryForm_degree (isSome_block_boundaryPositions (L.inner.vertex b))
        (y (L.inner.vertex b)))
      ((boundaryProjection n (L.inner.vertex b)).comp
        (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u))
    refine Eq.trans h (sigma_comp_congr (b := boundaryForm ((boundaryPositions G S).get b) (yi b))
      (L' := (boundaryProjection n b).comp ((collapseDeriv G (y' 0) t (0, u)).comp
        (faceProjection (o := o) (S := S) (R := R)))) ?_ ?_)
    · rw [← congrFun hy b]
      unfold boundaryForm
      rw [L.inner.get_vertex, L.inner.get_position]
      rfl
    · rw [← hd]; rfl
  · have hh : isInternalHead Q g = true := inr_mem_subgraphFactorSlots.1 hz
    simp only [isInternalHead, Bool.and_eq_true] at hh
    obtain ⟨g', hg⟩ := Option.isSome_iff_exists.1 hh.1
    have hglue : L.glue e Q P' (L.innerInsertion e g) = Sum.inl (L.innerInsertion e g') :=
      glue_internal L e hg
    have h1 : slotHom (L.glue e Q P') x y (L.innerPlaceMap e (Sum.inr g)) =
        ⟨insertionDegree (Sum.inl (L.innerInsertion e g') : HalfEdge V G τ l ⊕ Fin l.length),
          insertionFormAt x y (L.innerInsertion e g) (Sum.inl (L.innerInsertion e g'))⟩ :=
      congrArg (fun q => (⟨insertionDegree q, insertionFormAt x y (L.innerInsertion e g) q⟩ :
        HomForm (ConfigurationVector n K (boundaryCount G l)))) hglue
    rw [h1]
    simp only [subgraphFactor, hg, Option.getD_some]
    refine sigma_comp_congr
      (a := (⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin n]→L[ℝ] ℝ from G.eta ((L.innerInsertion e g).point x y,
          (L.innerInsertion e g').point x y))⟩ :
        HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))))
      (b := (⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin n]→L[ℝ] ℝ from G.eta (g.point xi yi, g'.point xi yi))⟩ :
        HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))))
      (L := (((L.innerInsertion e g).pointDeriv y).prod ((L.innerInsertion e g').pointDeriv y)).comp
        (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u))
      (L' := ((g.pointDeriv yi).prod (g'.pointDeriv yi)).comp
        ((collapseDeriv G (y' 0) t (0, u)).comp (faceProjection (o := o) (S := S) (R := R)))) ?_ ?_
    · have hp : ∀ h : L.InnerEdge e τ, (L.innerInsertion e h).point x y = h.point xi yi := fun h =>
        (VariableEmbedding.point_insertion _ _ h x y).trans (by rw [hx, hy])
      exact congrArg₂ (fun a b : P.M =>
        (⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin n]→L[ℝ] ℝ from G.eta (a, b))⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))))) (hp g) (hp g')
    · simp only [innerInsertion, VariableEmbedding.pointDeriv_insertion, hy]
      rw [← hd]
      rfl

/-- The factors of the outer graph on the outer configurations. -/
abbrev collapsedProduct (x' : Fin o → P.M) (y' : Fin (boundaryCount G R + 1) → P.N) :
    List (HomForm (ConfigurationVector n o (boundaryCount G R + 1))) :=
  (outerFactorSlots (externalFields Q) P').map (collapsedForm P' x' y')

/-- **The limit of the product at scale zero factorises**: the factors of the outer graph times
the form whose values are the limits of the integrand of the collapsed subgraph. -/
theorem exists_tendsto_glueProduct (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta)
    (hres : ∀ a : Fin R.length,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) (residualFieldForm (G := G) (l := R) a)) {inA : Bool}
    (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P') (x' : Fin o → P.M)
    (y' : Fin (boundaryCount G R + 1) → P.N)
    (hinj : Function.Injective (configurationPoint G.incl x' y'))
    {u : ConfigurationVector n k' (boundaryCount G S)}
    (hu : u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G S)) (q : ℕ) :
    ∃ θ : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ,
      (∀ v, θ v = limUnder (𝓝[>] (0 : ℝ)) fun t =>
        boundaryFaceIntegrand V G S (fun i => τ ((e ∘ Sum.inl) i)) Q (y' 0) v t u) ∧
      ∀ {D : ℕ} (w : Fin D → ConfigurationVector n o (boundaryCount G R + 1)),
        (D < degreeSum (L.collapsedProduct e P' x' y') →
          Tendsto (fun t => wedgeValue ((L.glueSlots e P').map
              (slotHom (L.glue e Q P') (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
                (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2))
            (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u ∘
              Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i)))
            (𝓝[>] 0) (𝓝 0)) ∧
        ∀ hq : degreeSum (L.collapsedProduct e P' x' y') + q = D,
          Tendsto (fun t => wedgeValue ((L.glueSlots e P').map
              (slotHom (L.glue e Q P') (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
                (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2))
            (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u ∘
              Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i)))
            (𝓝[>] 0)
            (𝓝 (Manifold.wedgeAt (wedgeForm (degreeSum (L.collapsedProduct e P' x' y'))
                (L.collapsedProduct e P' x' y'))
              (θ.compContinuousLinearMap (boundaryProjection n 0)) (w ∘ Fin.cast hq))) := by
  classical
  set y := y' 0
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph (τ := fun i => τ ((e ∘ Sum.inl) i))
    (η := fun _ => ⟨n, G.eta⟩) (fun _ => heta) hS hQ
  choose F hF using fun g => (Γ.smooth_eta g).2 (P.incl y)
  have hS' : ∀ c, (CompositeIndex.block? (S.get c).1).isSome := fun c => by
    obtain ⟨J, hJ⟩ := hS _ (List.get_mem S c)
    rw [hJ]; rfl
  -- the factors of the subgraph
  have hedge : ∀ g, pointPosition (Γ.ends g).1 u ≠ pointPosition (Γ.ends g).2 u := fun g =>
    pointPosition_ne_of_mem_relativeDomain hu (Γ.edge_ne g)
  have hex : ∀ j, ∃ a₀, Tendsto (fun t => Γ.actualForm
      (fun v z => (collapsePoints G y t z).1 v) (fun b z => (collapsePoints G y t z).2 b) j
      ((0 : EuclideanSpace ℝ (Fin n)), u)) (𝓝[>] 0) (𝓝 a₀) := fun j =>
    exists_tendsto_actualForm hincl hu.1 Γ hF hedge j
  choose a₀ ha₀ using hex
  let A : List (HomForm (FaceSpace n k' (boundaryCount G S))) :=
    Γ.indexList.map fun j => ⟨Γ.degree j, a₀ j⟩
  let At : ℝ → List (HomForm (FaceSpace n k' (boundaryCount G S))) := fun t =>
    (internalFactors V G (fun i => τ ((e ∘ Sum.inl) i)) S Q (collapsePoints G y t (0, u)).1
      (collapsePoints G y t (0, u)).2).map fun f => f.1.comp (collapseDeriv G y t (0, u))
  let ft : ℝ → Γ.Index →
      HomForm (FaceSpace n k' (boundaryCount G S)) := fun t j =>
    HomForm.comp (V := ConfigurationVector n (k' + 1) (boundaryCount G S))
      ⟨Γ.degree j, Γ.factorValue G.incl (collapsePoints G y t (0, u)).1
        (collapsePoints G y t (0, u)).2 j⟩
      (collapseDeriv G y t (0, u))
  have hAt : ∀ t, At t = Γ.indexList.map (ft t) := fun t => by
    simp only [At, ← internalFactorsWith_eta, hΓ, List.map_map]
    rfl
  have hft : ∀ j ∈ Γ.indexList, TendstoFactor (𝓝[>] (0 : ℝ)) (fun t => ft t j)
      ⟨Γ.degree j, a₀ j⟩ := fun j hj => by
    refine (tendstoFactor_mk (ha₀ j)).congr ?_
    have hb : ∀ b, ∀ᶠ t in 𝓝 (0 : ℝ),
        extChartAt (𝓡 n) y y + t • u.2 b ∈ (extChartAt (𝓡 n) y).target := fun b =>
      (Continuous.tendsto' (continuous_const.add (continuous_id.smul continuous_const)) 0 _
        (by simp)).eventually ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))
    filter_upwards [nhdsWithin_le_nhds (eventually_all.2 hb)] with t ht
    exact congrArg (Sigma.mk (Γ.degree j)) (Γ.factorValue_comp_collapseDeriv hincl y t u ht j).symm
  -- the form at the point of collapse
  refine ⟨fibreContraction q relativeFrame A, fun v => ?_, ?_⟩
  · rw [fibreContraction_apply]
    refine (Tendsto.limUnder_eq ?_).symm
    refine (tendsto_wedgeValue_map Γ.indexList hft _).congr' (.of_forall fun t => ?_)
    rw [← hAt]
    rfl
  -- all factors
  let pf := faceProjection (n := n) (G := G) (ι := ι) (k' := k') (o := o) (S := S) (R := R)
  have hsplit : ∀ (D : ℕ) (w : Fin D → ConfigurationVector n o (boundaryCount G R + 1)) t,
      wedgeValue ((L.glueSlots e P').map
          (slotHom (L.glue e Q P') (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
            (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2))
        (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u ∘
          Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i)) =
      wedgeValue (((outerFactorSlots (externalFields Q) P').map Sum.inl ++
          Γ.indexList.map Sum.inr).map (Sum.elim
          (fun z => (slotHom (L.glue e Q P') (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
            (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2 (L.outerPlaceMap e Q z)).comp
              (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u))
          fun j => (ft t j).comp pf))
        (Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i)) := fun D w t => by
    rw [← wedgeValue_map_comp]
    congr 1
    simp only [glueSlots, List.map_append, List.map_map]
    congr 1
    refine Eq.trans ?_ (show (At t).map (fun f => f.comp pf) = _ by rw [hAt, List.map_map]; rfl)
    simp only [At, internalFactors_eq_map, List.map_map]
    exact List.map_congr_left fun z hz => L.slotHom_innerPlaceMap_comp e P' x' y' t u hz
  have hlim : ∀ (D : ℕ) (w : Fin D → ConfigurationVector n o (boundaryCount G R + 1)),
      Tendsto (fun t => wedgeValue ((L.glueSlots e P').map
          (slotHom (L.glue e Q P') (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
            (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2))
        (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u ∘
          Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))) (𝓝[>] 0)
      (𝓝 (wedgeValue ((L.collapsedProduct e P' x' y').map (fun f => f.comp
          (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k' (boundaryCount G S)))) ++
        A.map (fun f => f.comp pf))
        (Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i)))) := fun D w => by
    simp only [hsplit]
    have h := tendsto_wedgeValue_map (l := 𝓝[>] (0 : ℝ))
      ((outerFactorSlots (externalFields Q) P').map Sum.inl ++ Γ.indexList.map Sum.inr)
      (H := Sum.elim (fun z => (collapsedForm P' x' y' z).comp
          (ContinuousLinearMap.fst ℝ _ (ConfigurationVector n k' (boundaryCount G S))))
        fun j => HomForm.comp (V := FaceSpace n k' (boundaryCount G S)) ⟨Γ.degree j, a₀ j⟩ pf)
      (f := fun t => Sum.elim
          (fun z => (slotHom (L.glue e Q P') (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
            (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2 (L.outerPlaceMap e Q z)).comp
              (boundaryClusterDeriv G e L.vertexEquiv (y' 0) t u))
          fun j => (ft t j).comp pf) ?_
      (Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))
    · simpa only [collapsedProduct, A, List.map_append, List.map_map, Function.comp_def,
        Sum.elim_inl, Sum.elim_inr] using h
    rintro (z | j) hj
    · exact L.tendstoFactor_outerPlaceMap e P' hincl heta hres hS' hQ hP' x' y' hinj hu.1 z
    · obtain ⟨d, a, b, h1, h2, h3⟩ := hft j (by simpa using hj)
      refine ⟨d, fun t => (a t).compContinuousLinearMap pf, b.compContinuousLinearMap pf,
        tendsto_compContinuousLinearMap h1 tendsto_const_nhds, ?_, h3.mono fun t ht => ?_⟩
      · exact congrArg (fun f : HomForm _ => f.comp pf) h2
      · exact congrArg (fun f : HomForm _ => f.comp pf) ht
  intro D w
  refine ⟨fun hD => ?_, fun hq => ?_⟩
  · have h0 := wedgeValue_append_frame_eq_zero (U := ConfigurationVector n k' (boundaryCount G S))
      (L.collapsedProduct e P' x' y') (A.map fun f => f.comp pf) hD w relativeFrame
    exact h0 ▸ hlim D w
  · have h0 := wedgeValue_append_frame (U := ConfigurationVector n k' (boundaryCount G S))
      (L.collapsedProduct e P' x' y') A (boundaryProjection n 0) hq w relativeFrame
    exact h0 ▸ hlim D w

end BVBFV.ListSplit

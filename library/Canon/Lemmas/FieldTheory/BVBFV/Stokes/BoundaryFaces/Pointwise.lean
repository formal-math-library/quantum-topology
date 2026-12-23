/-
A boundary face as a product with the form of the collapsed subgraph.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.FaceLimit

/-!
# Boundary faces of glued graphs, pointwise

Where the point of collapse is on the part of the boundary of the cluster's variables, the face of
a glued graph is, up to sign, the product of the factors of the outer graph and the form of the
boundary face of the cluster at that point.

## Main results

* `BVBFV.degreeSum_internalFactors`: the degree of the internal product.
* `BVBFV.ListSplit.boundaryClusterFace_glue`: **the face is the product.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- The product of one form. -/
theorem wedgeForm_singleton {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {q : ℕ}
    (a : W [⋀^Fin q]→L[ℝ] ℝ) : wedgeForm q [(⟨q, a⟩ : HomForm W)] = a := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [wedgeForm_apply, wedgeValue_cons_wedgeForm _ _ (M := 0) rfl (Nat.add_zero _),
    show wedgeForm 0 ([] : List (HomForm W)) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ W (Fin 0) (1 : ℝ) from rfl,
    Manifold.WedgeAlgebra.wedgeAt_comm, Manifold.LocalCohomology.wedgeAt_degree_zero]
  simp only [Nat.mul_zero, pow_zero, one_smul, ContinuousAlternatingMap.constOfIsEmpty_apply,
    one_mul]
  rfl

section Degree

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {S : List (G.variables ι).Point}
  {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The internal edges are counted by their `A`-ends. -/
theorem internalEdgeCount_eq_countP (hQ : IsJoining V G τ S Q) :
    internalEdgeCount V G τ S Q =
      ((insertionList V G τ S).filter (isInternalHead Q)).length := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_insertionList.filter _), internalEdgeCount]
  set A := ((insertionList V G τ S).filter (isInternalHead Q)).toFinset
  have hA : A = Finset.univ.filter fun h => (Q h).isSome ∧ h.field.isLeft = true := by
    ext h; simp [A, mem_insertionList, isInternalHead]
  have hflip : ∀ g g', Q g = some g' → (g'.field.isLeft = true ↔ g.field.isLeft = false) := by
    intro g g' h
    rcases (hQ g g' h).2.1 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ <;> simp [h1, h2]
  have hB : (Finset.univ.filter fun h => (Q h).isSome ∧ h.field.isLeft = false).card = A.card := by
    refine Finset.card_bij (fun g _ => (Q g).getD g) (fun g hg => ?_) (fun g hg g' hg' he => ?_)
      fun g hg => ?_
    · obtain ⟨hs, hl⟩ := (Finset.mem_filter.1 hg).2
      obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 hs
      rw [hA, hg', Option.getD_some, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [(hQ g g' hg').1], (hflip g g' hg').2 hl⟩
    · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hg).2.1
      obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hg').2.1
      simp only [ha, ha', Option.getD_some] at he
      subst he
      exact Option.some.inj ((hQ g a ha).1.symm.trans (hQ g' a ha').1)
    · rw [hA, Finset.mem_filter] at hg
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hg.2.1
      refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [(hQ g a ha).1], ?_⟩,
        by simp [(hQ g a ha).1]⟩
      have := hflip g a ha
      cases hl : a.field.isLeft
      · rfl
      · rw [hl, hg.2.2] at this
        simp at this
  have hsplit : (Finset.univ.filter fun h => (Q h).isSome).card =
      A.card + (Finset.univ.filter fun h => (Q h).isSome ∧ h.field.isLeft = false).card := by
    rw [hA, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun h _ h1 h2 => by
      simp [h1.2] at h2)]
    congr 1
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases h.field.isLeft <;> simp
  rw [hsplit, hB]
  omega

/-- **The degree of the internal product.** -/
theorem degreeSum_internalFactors (hQ : IsJoining V G τ S Q) (x : Fin k → M)
    (y : Fin (boundaryCount G S) → N) :
    degreeSum ((internalFactors V G τ S Q x y).map Prod.fst) = internalDegree V G τ S Q := by
  classical
  rw [internalFactors_eq_map, List.map_map]
  refine (degreeSum_map (subgraphFactorSlots Q) (fun z => (subgraphFactor Q x y z).1.1)
    fun z => (subgraphFactor Q x y z).1.2).trans ?_
  simp only [subgraphFactorSlots, List.map_append, List.map_map, List.sum_append, internalDegree,
    internalEdgeCount_eq_countP hQ, Fin.sum_univ_def]
  congr 1
  · congr 1
    refine congrArg List.sum (List.map_congr_left fun b _ => ?_)
    refine (boundaryForm_degree (isSome_block_boundaryPositions b) (y b)).trans ?_
    have hb := isSome_block_boundaryPositions (G := G) b
    rcases hx : (S.get ((boundaryPositions G S).get b)).1 with z | c
    · rw [hx] at hb; simp [CompositeIndex.block?] at hb
    · rfl
  · refine Eq.trans (congrArg List.sum (List.map_congr_left (g := fun _ => n) fun g _ => rfl)) ?_
    rw [List.map_const', List.sum_replicate, smul_eq_mul]

end Degree

namespace ListSplit

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {S R l : List (G.variables ι).Point}
  (L : ListSplit S R l) {k' o K : ℕ} (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K)
  {τ : Fin K → V.Monomial} {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

/-- The signed product of a glued graph in any degree, its outer factors first. -/
theorem graphSign_mul_wedgeValue_glue (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P')
    (hdeg : ∀ t, G.deg t ≤ n + 1) (x : Fin K → P.M) (y : Fin (boundaryCount G l) → P.N) {N : ℕ}
    (w : Fin N → ConfigurationVector n K (boundaryCount G l)) :
    signValue (graphSign (L.glue e Q P')) *
        wedgeValue ((graphFactors V G τ l (L.glue e Q P') x y).map Prod.fst) w =
      signValue (L.glueSign e P') *
        wedgeValue ((L.glueSlots e P').map (slotHom (L.glue e Q P') x y)) w := by
  have h := graphIntegrand_eq_signedProduct (L.isGraph_glue e hS hQ hP') hdeg (L.glueKey e P')
    (L.glueSlots_perm e P' hQ hP') (L.pairwise_glueKey e P' hQ hP') x y w
    (K * (n + 1) + boundaryCount G l * n)
  rw [graphFactors_eq_map_slots _ (block_eq_none_of_isGraph (L.isGraph_glue e hS hQ hP'))] at h ⊢
  simp only [signedProduct, List.map_map, parameterSign_eq_dataSign] at h
  simp only [graphSign, glueSign, signValue_mul, List.map_map, mul_assoc]
  exact h

/-- **The face of a glued graph is the product** of the factors of the outer graph and the form of
the collapsed cluster at the point of collapse. -/
theorem boundaryClusterFace_glue (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta)
    (hres : ∀ a : Fin R.length,
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) (residualFieldForm (G := G) (l := R) a))
    (hdeg : ∀ t, G.deg t ≤ n + 1) (oN : Manifold.Orientation (𝓡 n) P.N) {inA : Bool}
    (hS : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
    (hQ : IsJoining V G _ S Q) (hP' : IsOuterGraph (externalFields Q) P') (x' : Fin o → P.M)
    (y' : Fin (boundaryCount G R + 1) → P.N) (hy : y' 0 ∈ bif inA then G.aPart else G.aPartᶜ)
    (hinj : Function.Injective (configurationPoint G.incl x' y'))
    (w : Fin (o * (n + 1) + (boundaryCount G R + 1) * n) →
      ConfigurationVector n o (boundaryCount G R + 1)) :
    signValue (graphSign (L.glue e Q P')) * boundaryClusterFace G e L.vertexEquiv oN
        (fun x y => (graphFactors V G τ l (L.glue e Q P') x y).map Prod.fst) x' y' w =
      signValue (L.glueSign e P' * sortingSign (boundaryClusterOrder (n := n) e L.vertexEquiv) *
          (sortingSign (actionOrder V G (fun i => τ ((e ∘ Sum.inl) i)) S
              (collapsedRank V G _ S Q HalfEdge.position)) *
            internalParity V G S (fun i => τ ((e ∘ Sum.inl) i)) Q (y' 0))) *
        wedgeValue (L.collapsedProduct e P' x' y' ++
          [⟨boundaryFaceDegree V G S (fun i => τ ((e ∘ Sum.inl) i)) Q,
            (show EuclideanSpace ℝ (Fin n)
                [⋀^Fin (boundaryFaceDegree V G S (fun i => τ ((e ∘ Sum.inl) i)) Q)]→L[ℝ] ℝ from
              boundaryFaceForm V G S (fun i => τ ((e ∘ Sum.inl) i)) Q oN inA (y' 0)
              ).compContinuousLinearMap (boundaryProjection n 0)⟩]) w := by
  classical
  have hS' : ∀ c, (CompositeIndex.block? (S.get c).1).isSome := fun c => by
    obtain ⟨J, hJ⟩ := hS _ (List.get_mem S c)
    rw [hJ]; rfl
  set τi : Fin (k' + 1) → V.Monomial := fun i => τ ((e ∘ Sum.inl) i)
  set y := y' 0
  set B := L.collapsedProduct e P' x' y'
  set f := k' * (n + 1) + boundaryCount G S * n with hf
  let D := o * (n + 1) + (boundaryCount G R + 1) * n
  set q₀ := boundaryFaceDegree V G S τi Q with hq₀
  set σ : EuclideanSpace ℝ (Fin n) [⋀^Fin q₀]→L[ℝ] ℝ := boundaryFaceForm V G S τi Q oN inA y
  set c : ℝ := signValue (sortingSign (actionOrder V G τi S (collapsedRank V G τi S Q
    HalfEdge.position)) * internalParity V G S τi Q y) with hcdef
  set rs := relativeSign oN y (k' + boundaryCount G S)
  set dom := relativeDomain (n := n) (k' := k') (boundaryCount G S)
  have hm : MeasurableSet dom := isOpen_relativeDomain.measurableSet
  let F : (ConfigurationVector n k' (boundaryCount G S)) → ℝ → ℝ := fun u t =>
    wedgeValue ((L.glueSlots e P').map
        (slotHom (L.glue e Q P') (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
          (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2))
      (boundaryClusterDeriv G e L.vertexEquiv y t u ∘
        Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))
  have hF : ∀ q, ∀ u ∈ dom, ∃ θ : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ,
      (∀ v, θ v = limUnder (𝓝[>] (0 : ℝ)) fun t => boundaryFaceIntegrand V G S τi Q y v t u) ∧
      (D < degreeSum B → Tendsto (F u) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ hq : degreeSum B + q = D, Tendsto (F u) (𝓝[>] 0) (𝓝 (Manifold.wedgeAt
        (wedgeForm (degreeSum B) B) (θ.compContinuousLinearMap (boundaryProjection n 0))
        (w ∘ Fin.cast hq))) := fun q u hu => by
    obtain ⟨θ, h1, h2⟩ := L.exists_tendsto_glueProduct e P' hincl heta hres hS hQ hP' x' y' hinj
      hu q
    exact ⟨θ, h1, (h2 w).1, (h2 w).2⟩
  -- the face
  have hface : signValue (graphSign (L.glue e Q P')) * boundaryClusterFace G e L.vertexEquiv oN
      (fun x y => (graphFactors V G τ l (L.glue e Q P') x y).map Prod.fst) x' y' w =
      signValue (L.glueSign e P') * signValue (sortingSign
        (boundaryClusterOrder (n := n) e L.vertexEquiv)) *
        (rs * ∫ u in dom, limUnder (𝓝[>] 0) (F u)) := by
    have hint : ∀ u ∈ dom, (limUnder (𝓝[>] (0 : ℝ)) fun t => wedgeValue
        ((graphFactors V G τ l (L.glue e Q P')
          (boundaryClusterPoints G e L.vertexEquiv x' y' t u).1
          (boundaryClusterPoints G e L.vertexEquiv x' y' t u).2).map Prod.fst)
        (boundaryClusterDeriv G e L.vertexEquiv y t u ∘
          Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))) =
        signValue (graphSign (L.glue e Q P')) * signValue (L.glueSign e P') *
          limUnder (𝓝[>] 0) (F u) := fun u hu => by
      obtain ⟨θ, -, h0, hq⟩ := hF (D - degreeSum B) u hu
      obtain ⟨lim, hlim⟩ : ∃ lim, Tendsto (F u) (𝓝[>] 0) (𝓝 lim) := by
        rcases lt_or_ge D (degreeSum B) with h | h
        · exact ⟨0, h0 h⟩
        · exact ⟨_, hq (by omega)⟩
      rw [hlim.limUnder_eq]
      refine ((hlim.const_mul _).congr fun t => ?_).limUnder_eq
      rw [mul_assoc, ← L.graphSign_mul_wedgeValue_glue e P' hS' hQ hP' hdeg, ← mul_assoc,
        signValue_mul_self, one_mul]
    unfold boundaryClusterFace
    rw [setIntegral_congr_fun hm hint, integral_const_mul]
    show _ * (signValue _ * rs * _) = _
    linear_combination (signValue (sortingSign (boundaryClusterOrder (n := n) e L.vertexEquiv)) *
      rs * signValue (L.glueSign e P') * (∫ u in dom, limUnder (𝓝[>] 0) (F u))) *
      signValue_mul_self (graphSign (L.glue e Q P'))
  rw [hface, signValue_mul, signValue_mul, mul_assoc, mul_assoc, mul_assoc]
  congr 2
  rw [show signValue (sortingSign (actionOrder V G τi S (collapsedRank V G τi S Q
    HalfEdge.position)) * internalParity V G S τi Q y) = c from rfl]
  -- the form of the face
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph (τ := τi) (η := fun _ => ⟨n, G.eta⟩) (fun _ => heta) hS hQ
  have hσ : f ≤ internalDegree V G τi S Q → ∀ v, c * σ v = rs * ∫ u in dom,
      limUnder (𝓝[>] (0 : ℝ)) fun t => boundaryFaceIntegrand V G S τi Q y v t u := fun hle => by
    obtain ⟨W, -, hW₀, J, -, hJ⟩ := exists_faceIntegral hincl hΓ y q₀
    simp only [faceIntegrandWith_eta] at hJ
    set T := boundaryFrame P y y
    let α : EuclideanSpace ℝ (Fin n) [⋀^Fin q₀]→L[ℝ] ℝ :=
      (c * rs * (SignType.sign T.det : ℝ) ^ (k' + boundaryCount G S)) •
        (J (boundaryCoord P y y)).compContinuousLinearMap T
    have hα : ∀ v, α v = c * rs * ∫ u in dom,
        limUnder (𝓝[>] (0 : ℝ)) fun t => boundaryFaceIntegrand V G S τi Q y v t u := fun v => by
      rw [(hJ y (mem_extChartAt_source _) hW₀ v).2.2, ← mul_assoc (c * rs)]
      rfl
    have hσα : σ = α := by
      show (boundaryFaceForm V G S τi Q oN inA y :
        EuclideanSpace ℝ (Fin n) [⋀^Fin q₀]→L[ℝ] ℝ) = α
      exact (if_pos ⟨hy, hle⟩).trans (formOfValues_eq α hα)
    intro v
    rw [hσα, hα v, ← mul_assoc, ← mul_assoc, hcdef, signValue_mul_self, one_mul]
  by_cases hdg : f ≤ internalDegree V G τi S Q ∧ degreeSum B + q₀ = D
  · obtain ⟨hle, hd⟩ := hdg
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm)
    obtain ⟨co, hco⟩ := exists_coefficients b (baseProduct (wedgeForm (degreeSum B) B)
      (boundaryProjection n (0 : Fin (boundaryCount G R + 1))) (w ∘ Fin.cast hd))
    have hlim : ∀ u ∈ dom, limUnder (𝓝[>] 0) (F u) = ∑ i, co i *
        limUnder (𝓝[>] (0 : ℝ)) fun t => boundaryFaceIntegrand V G S τi Q y (b ∘ i) t u := by
      intro u hu
      obtain ⟨θ, h1, -, h2⟩ := hF q₀ u hu
      rw [(h2 hd).limUnder_eq]
      refine (hco θ).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [h1]
    have hint := fun i => ((boundaryFaceConverges_of_faceGraph hincl hΓ) y q₀
      (b ∘ i)).2
    rw [setIntegral_congr_fun hm hlim, integral_finsetSum _ fun i _ => (hint i).const_mul (co i),
      Finset.mul_sum]
    rw [← wedgeForm_apply]
    have happ : wedgeForm (degreeSum B + q₀)
        (B ++ [(⟨q₀, σ.compContinuousLinearMap (boundaryProjection n 0)⟩ :
          HomForm (ConfigurationVector n o (boundaryCount G R + 1)))]) =
        Manifold.wedgeAt (wedgeForm (degreeSum B) B)
          (σ.compContinuousLinearMap (boundaryProjection n 0)) := by
      rw [wedgeForm_append B _ rfl (by simp [degreeSum]), wedgeForm_singleton]
    rw [wedgeForm_apply, wedgeValue_congr_cast _ hd, ← wedgeForm_apply, happ,
      show Manifold.wedgeAt _ _ _ = _ from hco σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, mul_left_comm c, hσ hle, mul_left_comm rs]
  · -- wrong degree
    have hdegA := fun (u : ConfigurationVector n k' (boundaryCount G S)) (t : ℝ) =>
      degreeSum_internalFactors (τ := τi) hQ (collapsePoints G y t (0, u)).1
        (collapsePoints G y t (0, u)).2
    have hzero : ∀ u ∈ dom, limUnder (𝓝[>] 0) (F u) = 0 := fun u hu => by
      obtain ⟨θ, h1, h0, h2⟩ := hF (D - degreeSum B) u hu
      rcases lt_or_ge D (degreeSum B) with h | h
      · exact (h0 h).limUnder_eq
      · have hne : internalDegree V G τi S Q ≠ (D - degreeSum B) + f := fun he => hdg
          ⟨by omega, by rw [hq₀, boundaryFaceDegree]; omega⟩
        have hθ : θ = 0 := by
          ext v
          rw [h1]
          refine Tendsto.limUnder_eq ((tendsto_const_nhds (x := (0 : ℝ))).congr fun t => ?_)
          symm
          unfold boundaryFaceIntegrand
          refine wedgeValue_of_degreeSum_ne ?_ _
          have hne' := hne
          rw [← hdegA u t, ← degreeSum_map_comp
            (V := ConfigurationVector n (k' + 1) (boundaryCount G S)) _
            (collapseDeriv G y t ((0 : EuclideanSpace ℝ (Fin n)), u)), List.map_map] at hne'
          exact hne'
        rw [(h2 (by omega)).limUnder_eq, hθ]
        exact map_zero (baseProduct (wedgeForm (degreeSum B) B)
          (boundaryProjection n (0 : Fin (boundaryCount G R + 1))) _)
    rw [setIntegral_congr_fun hm hzero, integral_zero, mul_zero]
    by_cases hle : f ≤ internalDegree V G τi S Q
    · have hd : degreeSum B + q₀ ≠ D := fun h => hdg ⟨hle, h⟩
      rw [wedgeValue_of_degreeSum_ne, mul_zero]
      rw [degreeSum_append]
      show degreeSum B + (q₀ + 0) ≠ D
      exact hd
    · have hσ0 : σ = 0 := by
        show (boundaryFaceForm V G S τi Q oN inA y :
          EuclideanSpace ℝ (Fin n) [⋀^Fin q₀]→L[ℝ] ℝ) = 0
        exact if_neg fun h => hle h.2
      have hmem : (⟨q₀, 0⟩ : HomForm (ConfigurationVector n o (boundaryCount G R + 1))) ∈
          B ++ [⟨q₀, σ.compContinuousLinearMap (boundaryProjection n 0)⟩] := by
        rw [hσ0]
        exact List.mem_append_right _ (List.mem_singleton.2 (congrArg (Sigma.mk q₀)
          (ContinuousAlternatingMap.ext fun v => rfl)))
      rw [wedgeValue_eq_zero_of_mem hmem, mul_zero]

end ListSplit

end BVBFV

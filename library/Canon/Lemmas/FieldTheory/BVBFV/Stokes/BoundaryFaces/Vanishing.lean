/-
Boundary faces that vanish: fields off their part, external fields vanishing at the boundary.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GaugeGraphStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.Pointwise

/-!
# Vanishing boundary faces

Only collapsed graphs contribute to the faces at the boundary. A cluster cannot collapse to a
point off the part of one of its boundary fields, and an external insertion whose field vanishes
on the part of the point of collapse kills a factor of the outer graph.

## Main definitions

* `BVBFV.IsBoundaryAdapted`: propagator and representatives vanish on their parts of the boundary.

## Main results

* `BVBFV.isBoundaryAdapted_gaugeData`: a gauge fixing is such.
* `BVBFV.boundaryClusterFace_graphFactors_eq_zero`: a field off its part.
* `BVBFV.ListSplit.exists_collapsedForm_eq_zero`: an external field vanishing at the boundary.
* `BVBFV.ListSplit.boundaryClusterFace_glue_eq_sum`: **the face at any point of collapse.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The propagator vanishes where its first point is on the `A`-part or its second on the
`B`-part, and so do, tangentially, the representatives of the `A`-fields and of the `B`-fields. -/
structure IsBoundaryAdapted (P : PolarisedManifold n) (G : GaugeData n P.M P.N) : Prop where
  /-- The propagator with its first point on the `A`-part. -/
  eta_fst : ∀ z ∈ G.aPart, ∀ x : P.M, P.incl z ≠ x → ∀ (u : Fin n → EuclideanSpace ℝ (Fin n))
    (w : Fin n → EuclideanSpace ℝ (Fin (n + 1))),
    G.eta (P.incl z, x) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0
  /-- The propagator with its second point on the `B`-part. -/
  eta_snd : ∀ z ∉ G.aPart, ∀ x : P.M, x ≠ P.incl z → ∀ (u : Fin n → EuclideanSpace ℝ (Fin n))
    (w : Fin n → EuclideanSpace ℝ (Fin (n + 1))),
    G.eta (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0
  /-- The representatives of the `A`-fields on the `A`-part. -/
  chi_eq_zero : ∀ r, ∀ z ∈ G.aPart, ∀ v : Fin (G.deg r) → EuclideanSpace ℝ (Fin n),
    G.chi r (P.incl z) (fun i => mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (v i)) = 0
  /-- The representatives of the `B`-fields on the `B`-part. -/
  chiDual_eq_zero : ∀ r, ∀ z ∉ G.aPart,
    ∀ v : Fin (n + 1 - G.deg r) → EuclideanSpace ℝ (Fin n),
    G.chiDual r (P.incl z) (fun i => mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (v i)) = 0

/-- The forms of a gauge fixing vanish on their parts of the boundary. -/
theorem isBoundaryAdapted_gaugeData {gf : GaugeFixing P} (c : ResidualBases gf) :
    IsBoundaryAdapted P c.gaugeData where
  eta_fst z hz x hx u w := gf.isPropagator.2.1 z hz x hx u w
  eta_snd z hz x hx u w := gf.isPropagator.2.2.1 z hz x hx u w
  chi_eq_zero r z hz v := by
    have h := DFunLike.congr_fun ((gf.repA _ (c.basisA r.1 r.2)).1.2.2 z hz) v
    exact h
  chiDual_eq_zero r z hz v := by
    have h := DFunLike.congr_fun ((gf.repB _ (c.basisB r.1 r.2)).1.2.2 z hz) v
    exact h

variable {G : GaugeData n P.M P.N} {ι : Type} {V : Interaction n P.M ι}
  {K : ℕ} {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point}

/-- **A face at a point off the part of one of the fields of the cluster vanishes.** -/
theorem boundaryClusterFace_graphFactors_eq_zero (hclopen : IsClopen G.aPart) {k' o m' mOut : ℕ}
    (σ : Fin (k' + 1) ⊕ Fin o ≃ Fin K) (π : Fin m' ⊕ Fin mOut ≃ Fin (boundaryCount G l))
    (oN : Manifold.Orientation (𝓡 n) P.N)
    (Γ : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x' : Fin o → P.M)
    (y' : Fin (mOut + 1) → P.N) {b : Fin m'}
    (hy : y' 0 ∉ bif (blockAt G l (π (Sum.inl b))).1 then G.aPart else G.aPartᶜ)
    (w : Fin (o * (n + 1) + (mOut + 1) * n) → ConfigurationVector n o (mOut + 1)) :
    boundaryClusterFace G σ π oN (fun x y => (graphFactors V G τ l Γ x y).map Prod.fst) x' y' w =
      0 := by
  set s : Set P.N := bif (blockAt G l (π (Sum.inl b))).1 then G.aPart else G.aPartᶜ
  have hs : IsClosed s := by
    simp only [s]
    cases (blockAt G l (π (Sum.inl b))).1
    · exact hclopen.compl.1
    · exact hclopen.1
  have hzero : ∀ u, limUnder (𝓝[>] (0 : ℝ)) (fun t => wedgeValue
      ((graphFactors V G τ l Γ (boundaryClusterPoints G σ π x' y' t u).1
        (boundaryClusterPoints G σ π x' y' t u).2).map Prod.fst)
      (boundaryClusterDeriv G σ π (y' 0) t u ∘
        Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))) = 0 := fun u => by
    refine Tendsto.limUnder_eq ((tendsto_const_nhds (x := (0 : ℝ))).congr' ?_)
    have hlim : Tendsto (fun t => (boundaryClusterPoints G σ π x' y' t u).2 (π (Sum.inl b)))
        (𝓝 (0 : ℝ)) (𝓝 (y' 0)) := by
      simp only [boundaryClusterPoints, comp_apply, Equiv.symm_apply_apply, Sum.elim_inl,
        collapsePoints, collapseBase]
      have h1 : Tendsto (fun t : ℝ => extChartAt (𝓡 n) (y' 0) (y' 0) +
          ((0 : EuclideanSpace ℝ (Fin n)) + t • u.2 b)) (𝓝 0)
          (𝓝 (extChartAt (𝓡 n) (y' 0) (y' 0))) :=
        (continuous_const.add (continuous_const.add
          (continuous_id.smul continuous_const))).tendsto' 0 _ (by simp)
      have h2 := ((continuousAt_extChartAt_symm (I := 𝓡 n) (y' 0)).tendsto).comp h1
      rwa [extChartAt_to_inv] at h2
    filter_upwards [nhdsWithin_le_nhds (hlim.eventually (hs.isOpen_compl.mem_nhds hy))] with t ht
    refine (wedgeValue_eq_zero_of_mem
      (q := variableFormDegree G (l.get ((boundaryPositions G l).get (π (Sum.inl b)))).1) ?_ _).symm
    refine List.mem_map.2 ⟨_, List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.2 ⟨π (Sum.inl b), List.mem_finRange _, rfl⟩)), ?_⟩
    have h := mk_castDegree_comp
      (boundaryForm (G := G) ((boundaryPositions G l).get (π (Sum.inl b)))
        ((boundaryClusterPoints G σ π x' y' t u).2 (π (Sum.inl b))))
      (boundaryForm_degree (isSome_block_boundaryPositions (π (Sum.inl b)))
        ((boundaryClusterPoints G σ π x' y' t u).2 (π (Sum.inl b))))
      ((boundaryProjection n (π (Sum.inl b))) :
        ConfigurationVector n K (boundaryCount G l) →L[ℝ] _)
    refine h.symm.trans ?_
    congr 1
    have h0 := boundaryFieldForm_eq_zero_of_not_mem (G := G) (l := l) (π (Sum.inl b)) ht
    show ContinuousAlternatingMap.compContinuousLinearMap (show EuclideanSpace ℝ (Fin n)
      [⋀^Fin _]→L[ℝ] ℝ from boundaryFieldForm (π (Sum.inl b))
        ((boundaryClusterPoints G σ π x' y' t u).2 (π (Sum.inl b))))
      (boundaryProjection n (π (Sum.inl b))) = 0
    rw [h0]
    ext v
    rfl
  unfold boundaryClusterFace
  simp only [hzero, MeasureTheory.integral_zero, mul_zero]

/-- A residual field vanishing tangentially on its part. -/
theorem residualFieldForm_incl_eq_zero (hB : IsBoundaryAdapted P G) {R : List (G.variables ι).Point}
    (a : Fin R.length) {z : P.N} {inA : Bool} (hz : z ∈ bif inA then G.aPart else G.aPartᶜ)
    {i : ι} {t : G.Res} (ha : (R.get a).1 = Sum.inl (inA, i, t))
    (v : Fin (variableFormDegree G (R.get a).1) → EuclideanSpace ℝ (Fin n)) :
    residualFieldForm (G := G) a (P.incl z)
      (fun j => mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (v j)) = 0 := by
  have hb : CompositeIndex.block? (R.get a).1 = none := by rw [ha]; rfl
  simp only [residualFieldForm, dif_pos hb]
  refine (castDegree_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ _ _).trans ?_
  suffices key : ∀ (f : HomForm (EuclideanSpace ℝ (Fin (n + 1))))
      (hf : f.1 = variableFormDegree G (R.get a).1), f = residualForm (G := G) a (P.incl z) →
      f.2 ((fun j => (show EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (v j))) ∘ Fin.cast hf) = 0 from key _ _ rfl
  intro f hf he
  obtain ⟨j, c, hl⟩ : ∃ j c, R.get a = ⟨j, c⟩ := ⟨_, _, rfl⟩
  obtain rfl : j = Sum.inl (inA, i, t) := (congrArg Sigma.fst hl).symm.trans ha
  unfold residualForm at he
  rw [hl] at he
  cases inA
  · subst he
    exact mul_eq_zero_of_right _ (hB.chiDual_eq_zero t z hz fun j => v (Fin.cast hf j))
  · subst he
    exact mul_eq_zero_of_right _ (hB.chi_eq_zero t z hz fun j => v (Fin.cast hf j))

/-- The propagator pulled back with its first point on the `A`-part. -/
theorem eta_incl_fst_eq_zero (hincl : G.incl = P.incl) (hB : IsBoundaryAdapted P G) {z : P.N}
    (hz : z ∈ G.aPart) {x : P.M} (hne : G.incl z ≠ x) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : E →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ from
      G.eta (G.incl z, x)).compContinuousLinearMap
        (((show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl z).comp A).prod B) = 0 := by
  ext v
  rw [hincl] at hne ⊢
  exact hB.eta_fst z hz x hne (fun j => A (v j)) fun j => B (v j)

/-- The propagator pulled back with its second point on the `B`-part. -/
theorem eta_incl_snd_eq_zero (hincl : G.incl = P.incl) (hB : IsBoundaryAdapted P G) {z : P.N}
    (hz : z ∉ G.aPart) {x : P.M} (hne : x ≠ G.incl z) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] EuclideanSpace ℝ (Fin n))
    (B : E →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ from
      G.eta (x, G.incl z)).compContinuousLinearMap
        (B.prod ((show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl z).comp A)) = 0 := by
  ext v
  rw [hincl] at hne ⊢
  exact hB.eta_snd z hz x hne (fun j => A (v j)) fun j => B (v j)

/-- A residual field pulled back to its part. -/
theorem residualFieldForm_comp_eq_zero (hincl : G.incl = P.incl) (hB : IsBoundaryAdapted P G)
    {R : List (G.variables ι).Point} (a : Fin R.length) {z : P.N} {inA : Bool}
    (hz : z ∈ bif inA then G.aPart else G.aPartᶜ) {i : ι} {t : G.Res}
    (ha : (R.get a).1 = Sum.inl (inA, i, t)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (variableFormDegree G (R.get a).1)]→L[ℝ] ℝ from
      residualFieldForm (G := G) a (G.incl z)).compContinuousLinearMap
        ((show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
          mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl z).comp A) = 0 := by
  ext v
  rw [hincl]
  exact residualFieldForm_incl_eq_zero hB a hz ha fun j => A (v j)

namespace ListSplit

variable {S R : List (G.variables ι).Point} (L : ListSplit S R l) {k' o : ℕ}
  (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K) {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
  (P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
    (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length)

/-- **An external field vanishing at the point of collapse** makes a factor of the outer graph
zero. -/
theorem exists_collapsedForm_eq_zero (hincl : G.incl = P.incl) (hB : IsBoundaryAdapted P G)
    (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome) (hQ : IsJoining V G _ S Q)
    (hP' : IsOuterGraph (externalFields Q) P') (x' : Fin o → P.M)
    (y' : Fin (boundaryCount G R + 1) → P.N)
    (hinj : Injective (configurationPoint G.incl x' y')) {inA : Bool}
    (hy : y' 0 ∈ bif inA then G.aPart else G.aPartᶜ) {i : Fin (externalCount Q)} {a : ι}
    (hi : externalFields Q i = if inA then Sum.inl a else Sum.inr a) :
    ∃ z ∈ outerFactorSlots (externalFields Q) P', ∃ q : ℕ, collapsedForm P' x' y' z = ⟨q, 0⟩ := by
  classical
  have hmem : ∀ c, outerHasFactor (externalFields Q) P' c = true →
      (Sum.inr c : OuterSlot V G (externalCount Q) _ R) ∈
        outerFactorSlots (externalFields Q) P' := fun c hc =>
    List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_filter.2 ⟨mem_outerInsertionList c, hc⟩))
  rcases hP : P' (Sum.inl i) with c' | b
  · have hne : configurationPoint G.incl x' y' (collapsedVertex (Sum.inl i)) ≠
        configurationPoint G.incl x' y' (collapsedVertex c') :=
      fun he => L.collapsedVertex_ne e P' hS hQ hP' hP (hinj he)
    obtain ⟨hback, hf, -⟩ := hP'.1 _ _ hP
    cases inA
    · refine ⟨_, hmem c' ?_, n, ?_⟩
      · rcases hf with ⟨j, h1, h2⟩ | ⟨j, h1, h2⟩
        · simp [slotField, hi] at h1
        · simp [outerHasFactor, h2]
      · simp only [collapsedForm, hback, collapsedJoinForm]
        exact congrArg (Sigma.mk n) (eta_incl_snd_eq_zero hincl hB hy hne.symm _ _)
    · refine ⟨_, hmem (Sum.inl i) (by simp [outerHasFactor, slotField, hi]), n, ?_⟩
      simp only [collapsedForm, hP, collapsedJoinForm]
      exact congrArg (Sigma.mk n) (eta_incl_fst_eq_zero hincl hB hy hne _ _)
  · obtain ⟨j, t, h⟩ := hP'.2.1 _ _ hP
    have hR : (R.get b).1 = Sum.inl (inA, j, t) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases inA <;> simp [slotField, hi] at h1 <;> exact h2
    refine ⟨_, hmem (Sum.inl i) (by simp [outerHasFactor, hP]),
      variableFormDegree G (R.get b).1, ?_⟩
    simp only [collapsedForm, hP, collapsedJoinForm]
    exact congrArg (Sigma.mk _) (residualFieldForm_comp_eq_zero hincl hB b hy hR _)

open Classical in
/-- **The face of a glued graph at any point of collapse**: over the parts of the boundary, the
outer factors times the form of the face, if the cluster is a collapsed graph of that part. -/
theorem boundaryClusterFace_glue_eq_sum (hG : IsStokesGaugeData P G) (hB : IsBoundaryAdapted P G)
    (oN : Manifold.Orientation (𝓡 n) P.N)
    (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome) (hQ : IsJoining V G _ S Q)
    (hP' : IsOuterGraph (externalFields Q) P') (x' : Fin o → P.M)
    (y' : Fin (boundaryCount G R + 1) → P.N)
    (hinj : Injective (configurationPoint G.incl x' y'))
    (w : Fin (o * (n + 1) + (boundaryCount G R + 1) * n) →
      ConfigurationVector n o (boundaryCount G R + 1)) :
    signValue (graphSign (L.glue e Q P')) * boundaryClusterFace G e L.vertexEquiv oN
        (fun x y => (graphFactors V G τ l (L.glue e Q P') x y).map Prod.fst) x' y' w =
      signValue (L.glueSign e P' * sortingSign (boundaryClusterOrder (n := n) e L.vertexEquiv) *
          (sortingSign (actionOrder V G (fun i => τ ((e ∘ Sum.inl) i)) S
              (collapsedRank V G _ S Q HalfEdge.position)) *
            internalParity V G S (fun i => τ ((e ∘ Sum.inl) i)) Q (y' 0))) *
        ∑ inA : Bool,
          if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) ∧
              IsCollapsedGraph V G _ S inA Q then
            wedgeValue (L.collapsedProduct e P' x' y' ++
              [⟨boundaryFaceDegree V G S (fun i => τ ((e ∘ Sum.inl) i)) Q,
                (show EuclideanSpace ℝ (Fin n)
                    [⋀^Fin (boundaryFaceDegree V G S (fun i => τ ((e ∘ Sum.inl) i)) Q)]→L[ℝ] ℝ from
                  boundaryFaceForm V G S (fun i => τ ((e ∘ Sum.inl) i)) Q oN inA (y' 0)
                  ).compContinuousLinearMap (boundaryProjection n 0)⟩]) w
          else 0 := by
  obtain ⟨inA, hy⟩ : ∃ inA : Bool, y' 0 ∈ bif inA then G.aPart else G.aPartᶜ :=
    (Classical.em (y' 0 ∈ G.aPart)).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  have hσ : ∀ inA', inA' ≠ inA →
      boundaryFaceForm V G S (fun i => τ ((e ∘ Sum.inl) i)) Q oN inA' (y' 0) = 0 :=
    fun inA' hne => if_neg fun h => by
      obtain rfl : inA' = !inA := Bool.eq_not.2 hne
      have h' := h.1
      cases inA
      · exact hy h'
      · exact h' hy
  rw [Finset.sum_eq_single inA (fun inA' _ hne => ?_) fun h => absurd (Finset.mem_univ _) h]
  swap
  · split_ifs
    · refine wedgeValue_eq_zero_of_mem (q := boundaryFaceDegree V G S
        (fun i => τ ((e ∘ Sum.inl) i)) Q) ?_ w
      rw [hσ inA' hne]
      exact List.mem_append_right _ (List.mem_singleton.2 (congrArg (Sigma.mk _)
        (ContinuousAlternatingMap.ext fun v => rfl)))
    · rfl
  by_cases hS' : ∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)
  · rw [L.boundaryClusterFace_glue e P' hG.incl_eq hG.smooth_eta
      hG.isSmoothForm_residualFieldForm hG.deg_le oN hS' hQ hP' x' y' hy hinj w]
    congr 1
    split_ifs with hc
    · rfl
    · obtain ⟨h, hh, hf⟩ : ∃ h, Q h = none ∧
          ¬ ∃ i, h.field = if inA then Sum.inr i else Sum.inl i := by
        by_contra hne
        push Not at hne
        exact hc ⟨hS', hQ, hne⟩
      obtain ⟨a, ha⟩ : ∃ a, h.field = if inA then Sum.inl a else Sum.inr a := by
        rcases hfd : h.field with a | a <;> cases inA <;> simp_all
      set i := (externalEquiv Q).symm ⟨h, hh⟩
      have hi : externalFields Q i = if inA then Sum.inl a else Sum.inr a := by
        rw [← ha]
        show ((externalInsertions V G _ S Q).get i).field = _
        rw [← coe_externalEquiv, Equiv.apply_symm_apply]
      obtain ⟨z, hz, q, hzero⟩ := L.exists_collapsedForm_eq_zero e P' hG.incl_eq hB hS hQ hP' x'
        y' hinj hy hi
      exact wedgeValue_eq_zero_of_mem
        (List.mem_append_left _ (List.mem_map.2 ⟨z, hz, hzero⟩)) w
  · rw [if_neg fun h => hS' h.1, mul_zero]
    push Not at hS'
    obtain ⟨x, hx, hne⟩ := hS'
    obtain ⟨c, rfl⟩ := List.mem_iff_get.1 hx
    obtain ⟨b, hb⟩ : ∃ b : Fin (boundaryCount G S), (boundaryPositions G S).get b = c :=
      List.mem_iff_get.1 (List.mem_filter.2 ⟨List.mem_finRange c, hS c⟩)
    have hblock : (blockAt G S b).1 ≠ inA := by
      obtain ⟨⟨iA, J⟩, hJ⟩ := Option.isSome_iff_exists.1 (hS c)
      unfold blockAt
      rw [hb, hJ]
      exact fun he => hne J (he ▸ hJ)
    rw [boundaryClusterFace_graphFactors_eq_zero hG.isClopen_aPart e L.vertexEquiv oN _ x' y'
      (b := b) ?_ w, mul_zero]
    show y' 0 ∉ bif (blockAt G l (L.inner.vertex b)).1 then G.aPart else G.aPartᶜ
    rw [L.inner.blockAt_vertex b]
    cases inA <;> cases hb' : (blockAt G S b).1 <;> simp_all

end ListSplit

end BVBFV

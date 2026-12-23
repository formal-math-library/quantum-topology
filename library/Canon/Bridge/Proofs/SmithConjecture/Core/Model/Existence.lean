/-
The periodic polyhedron of a rotation about a knot.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Setting
import Canon.Bridge.Proofs.SmithConjecture.Core.Model.Extend
import Canon.Bridge.Proofs.SmithConjecture.Core.Model.Prism
import Canon.Lemmas.Knot.Periodic.PrimePeriod
import Canon.Lemmas.Knot.Periodic.RotationFrame
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Existence
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Superlevel

/-!
# The periodic polyhedron of a rotation about a knot

A closed simply connected 3-manifold with a smooth map of prime order fixing exactly a knot, and
turning the discs of a tube of it by a root of unity, is the image of an equivariant complex.  A
symmetric subdivision of it is a periodic polyhedron: a face with fixed vertices is mapped into
the knot, so it is at most an edge.

## Main results

* `SmithConjecture.exists_equivariant_complex`: the equivariant complex onto the manifold.
-/

open Set Function Filter Geometry Metric
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace SmithConjecture

open Canon

/-- A continuous function is not injective on a triangle. -/
theorem not_injOn_of_mem_faces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : SimplicialComplex ℝ E} {s : Finset E} (hs : s ∈ K.faces) (hcard : 2 < s.card) {f : E → ℝ}
    (hf : ContinuousOn f (convexHull ℝ (s : Set E))) : ¬InjOn f (convexHull ℝ (s : Set E)) := by
  classical
  intro hinj
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hcard
  -- no vertex has its value between those of two others
  have key : ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ s, v ≠ u → v ≠ w → f u ≤ f v → f v ≤ f w → False := by
    intro u hu v hv w hw hvu hvw h1 h2
    have hseg : segment ℝ u w ⊆ convexHull ℝ (s : Set E) :=
      (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hw)
    obtain ⟨x, hx, hfx⟩ := (convex_segment u w).isPreconnected.intermediate_value
      (left_mem_segment ℝ u w) (right_mem_segment ℝ u w) (hf.mono hseg) ⟨h1, h2⟩
    obtain rfl := hinj (hseg hx) (subset_convexHull ℝ _ hv) hfx
    have hface : ∀ t : Finset E, t ⊆ s → t.Nonempty → t ∈ K.faces := fun t ↦ K.down_closed hs
    have hmem : x ∈ convexHull ℝ (({x} : Finset E) : Set E) ∩ convexHull ℝ ↑({u, w} : Finset E) :=
      ⟨subset_convexHull ℝ _ (by simp), by simpa [convexHull_pair] using hx⟩
    have := K.inter_subset_convexHull (hface {x} (by simpa using hv) (by simp))
      (hface {u, w} (by simp [Finset.insert_subset_iff, hu, hw]) (by simp)) hmem
    simp [hvu, hvw] at this
  rcases le_total (f a) (f b) with h1 | h1 <;> rcases le_total (f b) (f c) with h2 | h2 <;>
    rcases le_total (f a) (f c) with h3 | h3
  all_goals first
    | exact key a ha b hb c hc hab.symm hbc h1 h2
    | exact key a ha c hc b hb hac.symm hbc.symm h3 h2
    | exact key b hb a ha c hc hab hac h1 h3
    | exact key c hc b hb a ha hbc hab.symm h2 h1
    | exact key b hb c hc a ha hbc.symm hac.symm h2 h3
    | exact key c hc a ha b hb hac hab h3 h1

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : M → M} {p : ℕ}

/-- At a point moved by all proper powers of a periodic map there is a cubical chart with disjoint
translates. -/
theorem exists_freeChart (hg : Continuous g) {z : M} (hz : ∀ i, 0 < i → i < p → g^[i] z ≠ z) :
    ∃ φ : OpenPartialHomeomorph M (Fin 3 → ℝ),
      ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ φ φ.source ∧
        ContMDiffOn 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ φ.symm φ.target ∧
        (∀ i, 0 < i → i < p → Disjoint (g^[i] '' φ.source) φ.source) ∧
        closedBall 0 3 ⊆ φ.target ∧ z ∈ φ.symm '' ball 0 (1 / 2) := by
  classical
  have hex : ∀ i, ∃ V, IsOpen V ∧ z ∈ V ∧ (0 < i → i < p → Disjoint (g^[i] '' V) V) := fun i ↦ by
    by_cases hi : 0 < i ∧ i < p
    · obtain ⟨A, B, hA, hB, hzA, hzB, hAB⟩ := t2_separation (hz i hi.1 hi.2)
      refine ⟨g^[i] ⁻¹' A ∩ B, (hA.preimage (hg.iterate i)).inter hB, ⟨hzA, hzB⟩, fun _ _ ↦ ?_⟩
      exact hAB.mono (image_subset_iff.2 inter_subset_left) inter_subset_right
    · exact ⟨univ, isOpen_univ, mem_univ z, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hi⟩
  choose V hV hzV hVd using hex
  set U := ⋂ i ∈ Finset.range p, V i
  have hU : IsOpen U := isOpen_biInter_finset fun i _ ↦ hV i
  obtain ⟨φ, hφ, hφ', -, hmem, hzero⟩ := exists_cubicalChart (M := M) z
  set ψ := φ.restrOpen U hU
  have hzψ : z ∈ ψ.source := ⟨hmem, mem_iInter₂.2 fun i _ ↦ hzV i⟩
  have hzero' : ψ z = 0 := hzero
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
    (ψ.open_target.mem_nhds (hzero' ▸ ψ.map_source hzψ))
  let S : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) :=
    Homeomorph.smulOfNeZero (3 / r) (div_ne_zero three_ne_zero hr.ne')
  refine ⟨ψ.transHomeomorph S, ?_, ?_, fun i hi hip ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · have hS : ContDiff ℝ ∞ S :=
      show ContDiff ℝ ∞ fun q ↦ (3 / r) • q from contDiff_id.const_smul _
    exact hS.contMDiff.comp_contMDiffOn (hφ.mono inter_subset_left)
  · have hS : ContDiff ℝ ∞ S.symm :=
      show ContDiff ℝ ∞ fun q ↦ (3 / r)⁻¹ • q from contDiff_id.const_smul _
    exact hφ'.comp hS.contMDiff.contMDiffOn fun q hq ↦ hq.1
  · have hsub' : ψ.source ⊆ V i := fun w hw ↦ mem_iInter₂.1 hw.2 i (Finset.mem_range.2 hip)
    exact (hVd i hi hip).mono (image_mono hsub') hsub'
  · refine hsub ?_
    rw [mem_closedBall_zero_iff] at hq
    change (3 / r)⁻¹ • q ∈ closedBall (0 : Fin 3 → ℝ) r
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_div,
      div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hq hr.le
  · refine ⟨0, mem_ball_self (by norm_num), ?_⟩
    change ψ.symm ((3 / r)⁻¹ • (0 : Fin 3 → ℝ)) = z
    rw [smul_zero, ← hzero', ψ.left_inv hzψ]

variable [CompactSpace M] [SimplyConnectedSpace M]

/-- **The periodic polyhedron of a rotation**: a closed simply connected 3-manifold with a map
of prime order fixing exactly a knot is the image of an equivariant complex which is a periodic
polyhedron. -/
theorem exists_equivariant_complex {k : Knot.Link (𝓡 3) M 1} (T : Knot.Tube k) (hp : p.Prime)
    (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hper : g^[p] = id) (hfix : fixedPoints g = k.carrier)
    {ζ : ℂ} (hζ : ζ ^ p = 1) (hT : ∀ t w, g (T 0 (t, w)) = T 0 (t, ζ * w)) :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ)) (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
      (h : (Fin m → ℝ) → M), IsEquivariantComplex K L h g p ∧ IsPeriodicPolyhedron K L p ∧
        h '' K.space = univ := by
  classical
  have hgc := hg.continuous
  have hζ1 : ‖ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hζ hp.pos.ne'
  set C₀ := T 0 '' (univ ×ˢ closedBall (0 : ℂ) (1 / 2))
  have hC₀g : MapsTo g C₀ C₀ := by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(t, ζ * w), ⟨mem_univ _, ?_⟩, (hT t w).symm⟩
    rwa [mem_closedBall_zero_iff, norm_mul, hζ1, one_mul, ← mem_closedBall_zero_iff]
  have hC₀ : IsCompact C₀ := by
    have heq : C₀ = T 0 '' (Icc 0 (2 * Real.pi) ×ˢ closedBall (0 : ℂ) (1 / 2)) := by
      refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
      rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      refine ⟨(toIcoMod Real.two_pi_pos 0 t, w), ⟨?_, hw⟩, ?_⟩
      · have := toIcoMod_mem_Ico Real.two_pi_pos 0 t
        rw [zero_add] at this
        exact ⟨this.1, this.2.le⟩
      · conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t]
        rw [zsmul_eq_mul, T.apply_add_int_mul]
    exact heq ▸ (isCompact_Icc.prod (isCompact_closedBall _ _)).image (T.continuous 0)
  -- free charts off the smaller tube
  set N := T 0 '' (univ ×ˢ ball (0 : ℂ) (1 / 2))
  have hN : IsOpen N := T.isOpenMap 0 _ (isOpen_univ.prod isOpen_ball)
  have hfree : ∀ z ∈ Nᶜ, ∀ i, 0 < i → i < p → g^[i] z ≠ z := fun z hz i hi hip e ↦ by
    have : z ∈ fixedPoints g := by
      rw [← Knot.fixedPoints_iterate_eq hp hper (Nat.not_dvd_of_pos_of_lt hi hip)]
      exact e
    rw [hfix] at this
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 this
    refine hz ⟨(t, 0), ⟨mem_univ _, mem_ball_self (by norm_num)⟩, ?_⟩
    rw [T.core, ← ht, Subsingleton.elim j 0]
  have : Nonempty (OpenPartialHomeomorph M (Fin 3 → ℝ)) := ⟨coordChart (T 0 0)⟩
  choose! φ hφ hφ' hdisj hball hmem using fun z hz ↦ exists_freeChart hgc (hfree z hz)
  obtain ⟨t, htN, ht⟩ := hN.isClosed_compl.isCompact.elim_nhds_subcover
    (fun z ↦ (φ z).symm '' ball 0 (1 / 2)) fun z hz ↦
      ((φ z).symm.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num))).trans (hball z hz))).mem_nhds (hmem z hz)
  have hstep : ∀ s : Finset M, (∀ z ∈ s, z ∈ Nᶜ) → ∃ (m : ℕ)
      (K : SimplicialComplex ℝ (Fin m → ℝ)) (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
      (h : (Fin m → ℝ) → M) (C : Set M), IsEquivariantComplex K L h g p ∧ IsCompact C ∧
        MapsTo g C C ∧ C₀ ⊆ C ∧ (∀ z ∈ s, (φ z).symm '' ball 0 (1 / 2) ⊆ C) ∧
        C ⊆ interior (h '' K.space) := by
    intro s hs
    induction s using Finset.induction with
    | empty =>
      obtain ⟨K, L, h, hK, hKC⟩ := exists_prism T hp.pos hζ hT
      exact ⟨4, K, L, h, C₀, hK, hC₀, hC₀g, subset_rfl, by simp, hKC⟩
    | insert z s _ ih =>
      obtain ⟨m, K, L, h, C, hK, hC, hCg, hC₀C, hsC, hCK⟩ :=
        ih fun w hw ↦ hs w (Finset.mem_insert_of_mem hw)
      have hz : z ∈ Nᶜ := hs z (Finset.mem_insert_self _ _)
      obtain ⟨m', K', L', h', hK', hCK'⟩ := hK.exists_extend hp.pos hper hg hC hCg hCK (hφ z hz)
        (hφ' z hz) (hdisj z hz) (hball z hz)
      set B := (φ z).symm '' closedBall 0 (1 / 2)
      have hB : IsCompact B := (isCompact_closedBall _ _).image_of_continuousOn
        ((φ z).continuousOn_symm.mono
          ((closedBall_subset_closedBall (by norm_num)).trans (hball z hz)))
      refine ⟨m', K', L', h', C ∪ ⋃ j ∈ Finset.range p, g^[j] '' B, hK',
        hC.union ((Finset.range p).isCompact_biUnion fun j _ ↦ hB.image (hgc.iterate j)), ?_,
        hC₀C.trans subset_union_left, ?_, ?_⟩
      · rintro w (hw | hw)
        · exact .inl (hCg hw)
        · obtain ⟨j, -, b, hb, rfl⟩ := mem_iUnion₂.1 hw
          refine .inr (mem_iUnion₂.2 ⟨(j + 1) % p, Finset.mem_range.2 (Nat.mod_lt _ hp.pos), b, hb,
            ?_⟩)
          rw [iterate_eq_of_modEq hper (Nat.mod_mod (j + 1) p), iterate_succ_apply']
      · intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact fun b hb ↦ .inr (mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hp.pos, b,
            image_mono ball_subset_closedBall hb, rfl⟩)
        · exact (hsC w hw).trans subset_union_left
      · exact (union_subset_union_right C (iUnion₂_subset fun j _ ↦
          subset_iUnion (fun j ↦ g^[j] '' B) j)).trans hCK'
  obtain ⟨m, K, L, h, C, hK, -, -, hC₀C, htC, hCK⟩ := hstep t htN
  have huniv : interior (h '' K.space) = univ := eq_univ_of_forall fun z ↦ by
    by_cases hz : z ∈ N
    · exact hCK (hC₀C (image_mono (prod_mono subset_rfl ball_subset_closedBall) hz))
    · obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht hz)
      exact hCK (htC w hw hzw)
  have himg : h '' K.space = univ := univ_subset_iff.1 (huniv ▸ interior_subset)
  have hh := hK.smooth
  -- the space is a simply connected closed manifold
  have := isCompact_iff_compactSpace.1 hh.isCompact_space
  let Φ : K.space ≃ₜ M := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x : K.space ↦ h x) ⟨fun a b e ↦ Subtype.ext (hh.injOn a.2 b.2 e),
      fun z ↦ by
        obtain ⟨x, hx, rfl⟩ := himg.symm.subset (mem_univ z)
        exact ⟨⟨x, hx⟩, rfl⟩⟩) (continuousOn_iff_continuous_domRestrict.1 hh.continuousOn)
  have hsc : SimplyConnectedSpace K.space := Φ.toHomotopyEquiv.simplyConnectedSpace
  -- the angle along the knot, and faces on which it varies little
  let θ : M → ℂ := T.descend fun q ↦ Complex.exp ((q.1 : ℂ) * Complex.I)
  have hθper : ∀ (t : ℝ) (w : ℂ), Complex.exp ((((t + 2 * Real.pi, w) : ℝ × ℂ).1 : ℂ) * Complex.I) =
      Complex.exp (((t, w) : ℝ × ℂ).1 * Complex.I) := fun t w ↦ by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hθ : ∀ q : ℝ × ℂ, θ (T 0 q) = Complex.exp ((q.1 : ℂ) * Complex.I) :=
    T.descend_apply hθper
  have hθc : ∀ z ∈ k.carrier, ContinuousAt θ z := fun z hz ↦ by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hz
    rw [← hs, ← T.core, Subsingleton.elim j 0]
    exact (T.contMDiffAt_descend hθper ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      contDiff_const).cexp.contDiffAt).continuousAt
  have hknot : ∀ z ∈ k.carrier, ‖θ z‖ = 1 ∧ ∀ w ∈ k.carrier, θ w = θ z → w = z := by
    intro z hz
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hz
    rw [← hs, ← T.core, Subsingleton.elim j 0, hθ]
    refine ⟨Complex.norm_exp_ofReal_mul_I s, fun w hw e ↦ ?_⟩
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hw
    rw [← hu, ← T.core, Subsingleton.elim i 0] at e ⊢
    rw [hθ] at e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    refine (T.apply_eq_iff).2 ⟨rfl, rfl, n, ?_⟩
    have h2 : ((u - s : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hn
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
  set F := {x | x ∈ K.space ∧ L x = x}
  have hFk : ∀ x ∈ F, h x ∈ k.carrier := fun x hx ↦ hfix ▸ show g (h x) = h x by
    rw [← hK.comm x hx.1, hx.2]
  have hFc : IsCompact F :=
    hh.isCompact_space.inter_right (isClosed_eq L.continuous continuous_id)
  have hθh : ContinuousOn (θ ∘ h) F := fun x hx ↦
    (hθc _ (hFk x hx)).comp_continuousWithinAt ((hh.continuousOn x hx.1).mono fun y hy ↦ hy.1)
  obtain ⟨δ, hδ, hδθ⟩ := Metric.uniformContinuousOn_iff.1
    (hFc.uniformContinuousOn_of_continuous hθh) 1 one_pos
  obtain ⟨K', hfin, hsd, himg', hrank, -, -, hdia⟩ := exists_symmetric_subdivision hh.finite hp.pos
    hK.iterate_eq hK.mapsTo ∅ (S := ∅) finite_empty (half_pos hδ)
  have hh' := hh.of_isSubdivision hfin hsd
  refine ⟨m, K', L, h, ⟨hh', hsd.space_eq.symm ▸ hK.mapsTo, hK.iterate_eq,
    fun x hx ↦ hK.comm x (hsd.space_eq ▸ hx)⟩,
    ⟨hp, hK.iterate_eq, hfin, fun x hx ↦ ?_, eq_empty_of_forall_notMem fun x hx ↦ ?_, ?_, himg',
      hrank, fun s hs hv ↦ not_lt.1 fun hcard ↦ ?_⟩, by rw [hsd.space_eq, himg]⟩
  · exact hh'.exists_plChart hx (by rw [hsd.space_eq, huniv]; exact mem_univ _)
  · exact hh'.notMem_plBoundary (by rw [hsd.space_eq, huniv]; exact mem_univ _) hx
  · rw [hsd.space_eq]; exact hsc
  -- a fixed face is mapped into the knot, where the angle is injective
  have hsF : convexHull ℝ (s : Set (Fin m → ℝ)) ⊆ F := fun x hx ↦
    ⟨hsd.space_eq ▸ K'.convexHull_subset_space hs hx,
      convexHull_min (t := (LinearMap.eqLocus (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
        LinearMap.id : Set (Fin m → ℝ))) hv (Submodule.convex _) hx⟩
  obtain ⟨a, ha⟩ := K'.nonempty_of_mem_faces hs
  have haF := hsF (subset_convexHull ℝ _ ha)
  set c := conj (θ (h a))
  have hc0 : c ≠ 0 := by
    have := (hknot _ (hFk a haF)).1
    intro h0
    simp [c] at h0
    simp [h0] at this
  refine not_injOn_of_mem_faces hs hcard (f := fun x ↦ (θ (h x) * c).im)
    (Complex.continuous_im.comp_continuousOn ((hθh.mono hsF).mul continuousOn_const))
    fun x hx y hy e ↦ ?_
  have hre : ∀ z ∈ convexHull ℝ (s : Set (Fin m → ℝ)),
      0 < (θ (h z) * c).re ∧ (θ (h z) * c).re ^ 2 + (θ (h z) * c).im ^ 2 = 1 := by
    intro z hz
    have h1 := (hknot _ (hFk z (hsF hz))).1
    have h2 := (hknot _ (hFk a haF)).1
    have h3 : ‖θ (h z) - θ (h a)‖ < 1 := by
      rw [← dist_eq_norm]
      exact hδθ z (hsF hz) a haF ((hdia s hs z hz a (subset_convexHull ℝ _ ha)).trans_lt
        (half_lt_self hδ))
    have e1 : Complex.normSq (θ (h z)) = 1 := by rw [Complex.normSq_eq_norm_sq, h1, one_pow]
    have e2 : Complex.normSq (θ (h a)) = 1 := by rw [Complex.normSq_eq_norm_sq, h2, one_pow]
    have e3 : Complex.normSq (θ (h z) - θ (h a)) < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (θ (h z) - θ (h a))]
    rw [Complex.normSq_sub, e1, e2] at e3
    refine ⟨by linarith, ?_⟩
    have : Complex.normSq (θ (h z) * c) = 1 := by
      rw [Complex.normSq_mul, Complex.normSq_conj, e1, e2, one_mul]
    rw [Complex.normSq_apply] at this
    linarith
  obtain ⟨hx1, hx2⟩ := hre x hx
  obtain ⟨hy1, hy2⟩ := hre y hy
  have he : θ (h x) * c = θ (h y) * c := Complex.ext
    ((pow_left_inj₀ hx1.le hy1.le two_ne_zero).1 (by simp only at e; rw [e] at hx2; linarith)) e
  exact hh.injOn (hsF hx).1 (hsF hy).1
    ((hknot _ (hFk y (hsF hy))).2 _ (hFk x (hsF hx)) (mul_right_cancel₀ hc0 he))

end SmithConjecture

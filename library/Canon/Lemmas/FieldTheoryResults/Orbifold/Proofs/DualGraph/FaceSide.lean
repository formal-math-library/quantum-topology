/-
The side of a surface on which a tetrahedron with a face in the surface lies.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.FaceCalculus
import Canon.Lemmas.Triangulation.CofaceBound

/-!
# The side of a surface on which a tetrahedron lies

A tetrahedron of a `C¹` triangulation has a face in a smooth surface, and an edge of this face is in
the boundary of the surface.  The sign of the tetrahedron says on which side of the surface it lies.

## Main results

* `FieldTheoryResults.Orbifold.Dual.exists_frequently_toSingular`
-/

open Set Filter Function RibbonGraphB
open scoped Topology Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold.Dual

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) M} {ε : T.Simplex 3 → ℤˣ}
  {f : ℝ × ℝ × ℝ → M} {S : Set (ℝ × ℝ × ℝ)}

/-- Points of the closed tetrahedron are limits of inner points. -/
theorem tendsto_openCell {z : ℝ × ℝ × ℝ} (hz : z ∈ closedCell) :
    Tendsto (fun t : ℝ => z + t • (centre - z)) (𝓝[>] 0) (𝓝[openCell] z) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun t : ℝ => z + t • (centre - z) := by fun_prop
    simpa using this.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Ioi 0)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht j
    rw [show z + t • (centre - z) = (1 - t) • z + t • centre by module,
      bary_combination _ _ (sub_add_cancel 1 t)]
    have : 0 < bary centre j := by fin_cases j <;> norm_num [bary_apply, centre]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2.le) (hz j)) (mul_pos ht.1 this)

/-- **The sign of a tetrahedron** is that of the determinant in other coordinates that are positive
in the manifold. -/
theorem det_fderivWithin_pos (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (s : T.Simplex 3) (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f S)
    (hpos : ∀ p ∈ S, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o f p) {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {V : Set (ℝ × ℝ × ℝ)} (hV : IsOpen V)
    (hG : ContDiffOn ℝ 1 G (closedCell ∩ V))
    (hGf : ∀ z ∈ closedCell ∩ V, G z ∈ S ∧ f (G z) = cellPoint T s z) {z : ℝ × ℝ × ℝ}
    (hz : z ∈ closedCell ∩ V) : 0 < ((ε s : ℤ) : ℝ) * (fderivWithin ℝ G closedCell z).det := by
  have hfd : ∀ p ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f p := fun p hp =>
    (hf.contMDiffAt (hS.mem_nhds hp)).mdifferentiableAt (by simp)
  -- inner points
  have key : ∀ z ∈ openCell ∩ V, 0 < ((ε s : ℤ) : ℝ) * (fderivWithin ℝ G closedCell z).det := by
    intro z hz
    have hzn : openCell ∩ V ∈ 𝓝 z := (isOpen_openCell.inter hV).mem_nhds hz
    have hzc : z ∈ closedCell ∩ V := ⟨openCell_subset hz.1, hz.2⟩
    have hc : closedCell ∈ 𝓝 z := mem_of_superset hzn fun x hx => openCell_subset hx.1
    have hGd : DifferentiableAt ℝ G z :=
      (hasFDerivWithinAt_closedCell hV hG hzc).differentiableWithinAt.differentiableAt hc
    rw [fderivWithin_of_mem_nhds hc]
    have h₁ := (preservesAt_cellPoint hT hε s hz.1).congr_of_eventuallyEq
      (eventually_of_mem hzn fun x hx => ((hGf x ⟨openCell_subset hx.1, hx.2⟩).2.symm :
        cellPoint T s x = (f ∘ G) x))
    have hne : spaceOrientation ≠ -spaceOrientation := Module.Ray.ne_neg_self _
    rcases Int.units_eq_one_or (ε s) with h | h
    · rw [if_pos h] at h₁
      rcases (Manifold.exists_linearEquiv_mfderiv_map_eq_iff G z spaceOrientation
        spaceOrientation).1 (Manifold.Orientation.PreservesAt.of_comp_left
          (hpos _ (hGf z hzc).1) h₁ (hfd _ (hGf z hzc).1) hGd.mdifferentiableAt) with h₂ | h₂
      · rw [h, Units.val_one, Int.cast_one, one_mul]
        exact h₂.1
      · exact absurd h₂.2 hne
    · rw [if_neg (by rw [h]; decide)] at h₁
      rcases (Manifold.exists_linearEquiv_mfderiv_map_eq_iff G z (-spaceOrientation)
        spaceOrientation).1 (Manifold.Orientation.PreservesAt.of_comp_left
          (hpos _ (hGf z hzc).1) h₁ (hfd _ (hGf z hzc).1) hGd.mdifferentiableAt) with h₂ | h₂
      · exact absurd h₂.2 hne
      · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos]
        exact h₂.1
  -- the differential is injective
  have hne : (fderivWithin ℝ G closedCell z).det ≠ 0 := fun h => by
    have h₁ := ((hfd _ (hGf z hz).1).hasMFDerivAt.comp_hasMFDerivWithinAt z
      (hasFDerivWithinAt_closedCell hV hG hz).hasMFDerivWithinAt).congr_of_eventuallyEq
        (f₁ := cellPoint T s) (eventually_of_mem (inter_mem_nhdsWithin _ (hV.mem_nhds hz.2))
          fun x hx => (hGf x hx).2.symm) (hGf z hz).2.symm
    have h₂ := (uniqueDiffOn_closedCell z hz.1).uniqueMDiffWithinAt.eq
      (hasMFDerivWithinAt_cellPoint hT s hz.1) h₁
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
    refine hv0 ((bijective_cellFrame hT s hz.1).1 ?_)
    rw [map_zero, h₂]
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (G z)) (show _ = 0 from hv)).trans ?_
    exact map_zero _
  -- limits
  refine lt_of_le_of_ne ?_ (mul_ne_zero (by exact_mod_cast (ε s).ne_zero) hne).symm
  have hlim := ((ContinuousLinearMap.continuous_det.continuousAt.comp_continuousWithinAt
    (continuousWithinAt_fderivWithin hV hG hz)).mono openCell_subset).tendsto.comp
      (tendsto_openCell hz.1)
  refine ge_of_tendsto (hlim.const_mul ((ε s : ℤ) : ℝ)) ?_
  filter_upwards [(tendsto_openCell hz.1).eventually (inter_mem_nhdsWithin openCell
    (hV.mem_nhds hz.2))] with t ht using (key _ ht).le

/-- **The side of a surface on which a tetrahedron lies.**  The map `f` is a positive chart, with
the surface in the plane `1 / 2` at heights between `-1` and `1`.  Near the vertex `σ 0` the face
without the vertex `i` is in the surface, with coordinates `c`, and its edge to `σ 1` is at the
height `ζ`. -/
theorem exists_frequently_toSingular (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) (s : T.Simplex 3) (hS : IsOpen S)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f S) (hinj : InjOn f S)
    (hpos : ∀ p ∈ S, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      o f p) (i : Fin 4) (σ : Equiv.Perm (Fin 3)) {N : Set (stdSimplex ℝ (Fin 3))} (hN : IsOpen N)
    (h₀ : stdSimplex.vertex (σ 0) ∈ N) {c : stdSimplex ℝ (Fin 3) → ℝ × ℝ} {u ζ : ℝ} (hζ : |ζ| = 1)
    (hc : ∀ q ∈ N, (1 / 2, c q) ∈ S ∧ f (1 / 2, c q) = (s.face i).toSingular q ∧ |(c q).2| ≤ 1 ∧
      (q (σ 2) = 0 → (c q).2 = ζ ∧
        (q ≠ stdSimplex.vertex (σ 0) → u * (c q).1 < u * (c (stdSimplex.vertex (σ 0))).1))) :
    ∃ q ∈ N, (∀ j, 0 < q j) ∧ ∃ᶠ y in 𝓝 (stdSimplex.map i.succAbove q), (∀ j, 0 < y j) ∧
      ∃ p ∈ S, |p.2.2| < 1 ∧ f p = s.toSingular y ∧
        0 < (-1) ^ ((i : ℕ) + 1) * (σ.sign : ℤ) * ((ε s : ℤ) : ℝ) * u * ζ * (p.1 - 1 / 2) := by
  have hl : ∀ p ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f p := fun p hp =>
    (hpos p hp).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hS.mem_nhds hp) fun x hx => hf.contMDiffAt (hS.mem_nhds hx))
  have hfS := Manifold.isOpen_image_of_isLocalDiffeomorphAt hS hl
  obtain ⟨V₁, hV₁, hV₁'⟩ := continuousOn_iff'.1 (contMDiffOn_cellPoint hT s).1.continuousOn _ hfS
  obtain ⟨N', hN', rfl⟩ := isOpen_induced_iff.1 hN
  set r : ℝ × ℝ × ℝ → Fin 3 → ℝ := fun z j => bary z (i.succAbove j)
  have hr : Continuous r := continuous_pi fun j => (continuous_apply _).comp continuous_bary
  set G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := invFunOn f S ∘ cellPoint T s
  set V := V₁ ∩ r ⁻¹' N'
  have hV : IsOpen V := hV₁.inter (hN'.preimage hr)
  have hGf : ∀ z ∈ closedCell ∩ V, G z ∈ S ∧ f (G z) = cellPoint T s z := fun z hz => by
    have h : cellPoint T s z ∈ f '' S := (hV₁'.ge ⟨hz.2.1, hz.1⟩).1
    exact ⟨invFunOn_mem h, invFunOn_eq h⟩
  have hG : ContDiffOn ℝ 1 G (closedCell ∩ V) := contMDiffOn_iff_contDiffOn.1 fun z hz => by
    have h := (Manifold.isLocalDiffeomorphAt_invFunOn hS hinj (hGf z hz).1
      (hl _ (hGf z hz).1)).contMDiffAt
    rw [(hGf z hz).2] at h
    exact (h.of_le (by simp)).comp_contMDiffWithinAt z
      (((contMDiffOn_cellPoint hT s).1 z hz.1).mono inter_subset_left)
  -- the face
  have hq : ∀ z (hz : z ∈ closedCell), bary z i = 0 → ∃ q : stdSimplex ℝ (Fin 3), q.1 = r z ∧
      stdSimplex.map i.succAbove q = ⟨bary z, bary_mem_stdSimplex hz⟩ ∧
        cellPoint T s z = (s.face i).toSingular q := fun z hz hi => by
    obtain ⟨q, hqr, hq⟩ : ∃ q : stdSimplex ℝ (Fin 3), q.1 = r z ∧
        stdSimplex.map i.succAbove q = ⟨bary z, bary_mem_stdSimplex hz⟩ := by
      have hb := bary_mem_stdSimplex hz
      have hsum : bary z i + ∑ j, r z j = 1 :=
        (Fin.sum_univ_succAbove (bary z) i).symm.trans hb.2
      rw [hi, zero_add] at hsum
      refine ⟨⟨r z, fun j => hb.1 (i.succAbove j), hsum⟩, rfl, Subtype.ext (funext fun j => ?_)⟩
      change FunOnFinite.linearMap ℝ ℝ i.succAbove (r z) j = bary z j
      rw [FunOnFinite.linearMap_apply_apply]
      rcases i.eq_self_or_eq_succAbove j with hj | ⟨k, hk⟩
      · rw [hj, hi]
        exact Finset.sum_eq_zero fun x hx =>
          (i.succAbove_ne x (Finset.mem_filter.1 hx).2).elim
      · rw [hk]
        exact Finset.sum_eq_single k
          (fun x hx hxk =>
            (hxk (Fin.succAbove_right_injective (Finset.mem_filter.1 hx).2)).elim)
          (fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ k, rfl⟩)).elim)
    refine ⟨q, hqr, hq, ?_⟩
    rw [cellPoint, dif_pos hz, ← hq, s.toSingular_map_succAbove]
  have hface : ∀ z ∈ closedCell ∩ V, ∀ q : stdSimplex ℝ (Fin 3), q.1 = r z →
      cellPoint T s z = (s.face i).toSingular q → q.1 ∈ N' ∧ G z = (1 / 2, c q) := by
    intro z hz q h h'
    have hq : q.1 ∈ N' := h ▸ hz.2.2
    exact ⟨hq, hinj (hGf z hz).1 (hc q hq).1 ((hGf z hz).2.trans (h'.trans (hc q hq).2.1.symm))⟩
  -- the edge
  set a := corner (i.succAbove (σ 0))
  set v := corner (i.succAbove (σ 1)) - a
  have hline : ∀ τ ∈ Icc (0 : ℝ) 1, a + τ • v ∈ closedCell ∧ bary (a + τ • v) i = 0 ∧
      ∀ k, r (a + τ • v) (σ k) = ![1 - τ, τ, 0] k := by
    intro τ hτ
    have hne : ∀ k, i.succAbove k ≠ i := fun k => i.succAbove_ne k
    have h : bary (a + τ • v) i = 0 ∧ ∀ k, r (a + τ • v) (σ k) = ![1 - τ, τ, 0] k := by
      simp only [r, v, a, bary_add_smul, bary_corner, rate_corner_sub]
      refine ⟨by simp [(hne _).symm], fun k => ?_⟩
      fin_cases k <;> simp [σ.injective.eq_iff]
      ring
    refine ⟨fun j => ?_, h⟩
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨k, rfl⟩
    · exact h.1.ge
    · obtain ⟨k, rfl⟩ := σ.surjective k
      refine (show r (a + τ • v) (σ k) = _ from h.2 k).ge.trans' ?_
      fin_cases k <;> simp [hτ.1, hτ.2]
  have ha : a + (0 : ℝ) • v = a := by rw [zero_smul, add_zero]
  obtain ⟨hac, hai, har⟩ := ha ▸ hline 0 ⟨le_rfl, zero_le_one⟩
  have har' : (stdSimplex.vertex (σ 0) : stdSimplex ℝ (Fin 3)).1 = r a := by
    funext k
    obtain ⟨k, rfl⟩ := σ.surjective k
    rw [har]
    fin_cases k <;> simp [σ.injective.eq_iff]
  have haV : a ∈ V := by
    obtain ⟨q, h₁, -, h₂⟩ := hq a hac hai
    obtain rfl : q = stdSimplex.vertex (σ 0) := Subtype.ext (h₁.trans har'.symm)
    refine ⟨(hV₁'.le ⟨⟨_, (hc _ h₀).1, (hc _ h₀).2.1.trans h₂.symm⟩, hac⟩).1, ?_⟩
    rw [mem_preimage, ← har']
    exact h₀
  obtain ⟨τ₁, hτ₁, hτV⟩ : ∃ τ₁ ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Icc 0 τ₁, a + τ • v ∈ V := by
    have hlc : Continuous fun τ : ℝ => a + τ • v := by fun_prop
    obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1
      (hlc.continuousAt.preimage_mem_nhds (x := (0 : ℝ)) (by rw [ha]; exact hV.mem_nhds haV))
    refine ⟨min (ρ / 2) (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩,
      fun τ hτ => h ?_⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg hτ.1]
    exact hτ.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hend : u * (G (a + τ₁ • v)).2.1 < u * (G a).2.1 := by
    obtain ⟨h₁, h₂, h₃⟩ := hline τ₁ ⟨hτ₁.1.le, hτ₁.2.le⟩
    obtain ⟨q, h₄, -, h₅⟩ := hq _ h₁ h₂
    obtain ⟨q', h₄', -, h₅'⟩ := hq a hac hai
    obtain rfl : q' = stdSimplex.vertex (σ 0) := Subtype.ext (h₄'.trans har'.symm)
    obtain ⟨h₆, h₇⟩ := hface _ ⟨h₁, hτV τ₁ ⟨hτ₁.1.le, le_rfl⟩⟩ q h₄ h₅
    rw [h₇, (hface a ⟨hac, haV⟩ _ h₄' h₅').2]
    refine ((hc q h₆).2.2.2 ((congrFun h₄ _).trans (h₃ 2))).2 fun h => ?_
    have := (congrFun h₄ (σ 0)).trans (h₃ 0)
    rw [h, har', har] at this
    simp only [Matrix.cons_val_zero] at this
    linarith [hτ₁.1]
  obtain ⟨z, hz, hzi, hzj, hz3, hfreq⟩ := exists_frequently_side hV hG
    (fun z hz => det_fderivWithin_pos hT hε s hS hf hpos hV hG hGf hz) i σ hζ hτ₁ hτV
    (fun z hz hi => by
      obtain ⟨q, h₁, -, h₂⟩ := hq z hz.1 hi
      obtain ⟨h₃, h₄⟩ := hface z hz q h₁ h₂
      rw [h₄]
      exact ⟨rfl, (hc q h₃).2.2.1, fun h => ((hc q h₃).2.2.2 ((congrFun h₁ _).trans h)).1⟩) hend
  obtain ⟨q, h₁, h₂, h₃⟩ := hq z hz.1 hzi
  refine ⟨q, (hface z hz q h₁ h₃).1, fun j => ?_, ?_⟩
  · exact (hzj _ (i.succAbove_ne j)).trans_eq (congrFun h₁ j).symm
  classical
  set pt : ℝ × ℝ × ℝ → stdSimplex ℝ (Fin 4) := fun z =>
    if h : z ∈ closedCell then ⟨bary z, bary_mem_stdSimplex h⟩ else stdSimplex.vertex 0
  have hpt : ∀ z ∈ closedCell, (pt z).1 = bary z := fun z hz => by
    rw [show pt z = _ from dif_pos hz]
  have hlim : Tendsto pt (𝓝[openCell] z) (𝓝 (stdSimplex.map i.succAbove q)) := by
    rw [h₂]
    refine tendsto_subtype_rng.2 ((continuous_bary.continuousWithinAt (x := z)).tendsto.congr' ?_)
    exact eventually_nhdsWithin_of_forall fun z hz => (hpt z (openCell_subset hz)).symm
  have hev : ∀ᶠ z' in 𝓝[openCell] z, z' ∈ V ∧ |(G z').2.2| < 1 := by
    have hV' : ∀ᶠ z' in 𝓝[openCell] z, z' ∈ V := mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hz.2)
    have h := ((continuousWithinAt_inter (hV.mem_nhds hz.2)).1 (hG.continuousOn z hz)).mono
      openCell_subset
    exact hV'.and ((continuous_abs.continuousAt.comp_continuousWithinAt
      (continuous_snd.snd.continuousAt.comp_continuousWithinAt h)).eventually_lt_const hz3)
  refine hlim.frequently (((frequently_nhdsWithin_iff.2 (hfreq.mono fun _ h =>
    ⟨h.2, h.1⟩)).and_eventually (hev.and self_mem_nhdsWithin)).mono ?_)
  rintro z' ⟨h, ⟨hV', h₃⟩, ho⟩
  have hz' := hGf z' ⟨openCell_subset ho, hV'⟩
  have hp : cellPoint T s z' = s.toSingular (pt z') := by
    rw [cellPoint, dif_pos (openCell_subset ho),
      show pt z' = ⟨bary z', bary_mem_stdSimplex (openCell_subset ho)⟩ from
        Subtype.ext (hpt z' (openCell_subset ho))]
  exact ⟨fun j => (ho j).trans_eq (congrFun (hpt z' (openCell_subset ho)) j).symm, G z', hz'.1, h₃,
    hz'.2.trans hp, h⟩

end FieldTheoryResults.Orbifold.Dual

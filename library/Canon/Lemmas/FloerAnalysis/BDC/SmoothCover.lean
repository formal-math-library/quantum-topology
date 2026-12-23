/-
The double cover of the 3-sphere branched along a link is a smooth oriented manifold.
-/
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.BranchedCover.SqrtCover
import Canon.Lemmas.CassonGordon.BranchedCover.CutOut
import Canon.Lemmas.FloerAnalysis.BDC.CoverUnique
import Canon.Lemmas.Knot.BranchedCoverGroup
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Manifold.SubmersiveLevelSetOrientation

/-!
# A smooth structure on the branched double cover of a link

The product of functions that cut out the components of a link cuts out the link.  Its square
roots over the sphere form a level set of a submersion, hence a closed orientable smooth
manifold, and the projection is a double covering branched along the link.  By uniqueness every
double cover branched along the link is homeomorphic to it.

## Main results

* `FloerAnalysis.BDC.exists_contDiff_zero_iff_mem_carrier`: a function that cuts out a link.
* `FloerAnalysis.BDC.exists_smooth_cover`: the smooth oriented model of a branched double cover.
-/

open Set Metric Module Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

variable {k : ℕ}

/-- **A link is cut out by a function**: a smooth function on `ℝ⁴` that vanishes on the sphere
exactly on the link, is submersive there along the sphere, and near every point of the link is
the complex coordinate of a chart times a function without zeros. -/
theorem exists_contDiff_zero_iff_mem_carrier
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) :
    ∃ g : EuclideanSpace ℝ (Fin 4) → ℂ, ContDiff ℝ ∞ g ∧
      (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, g x = 0 ↔ x ∈ L.carrier) ∧
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ∈ L.carrier →
        (∀ z : ℂ, ∃ v : EuclideanSpace ℝ (Fin 4),
          inner ℝ (x : EuclideanSpace ℝ (Fin 4)) v = 0 ∧ fderiv ℝ g x v = z) ∧
        ∃ (e' : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ℂ × ℝ))
          (G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ), x ∈ e'.source ∧
          ContinuousOn G e'.source ∧ ∀ y ∈ e'.source, G y ≠ 0 ∧ g y = (e' y).1 * G y := by
  classical
  let C : ∀ i, Knot.CutOut (L.component i) := fun i => (Knot.CutOut.nonempty _).some
  refine ⟨fun x => ∏ i, (C i).g x, contDiff_prod fun i _ => (C i).contDiff, fun x => ?_,
    fun x hx => ?_⟩
  · simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, (C _).zero_iff,
      L.carrier_eq_iUnion_component, mem_iUnion]
  rw [L.carrier_eq_iUnion_component, mem_iUnion] at hx
  obtain ⟨j, hj⟩ := hx
  set R : EuclideanSpace ℝ (Fin 4) → ℂ := fun y => ∏ i ∈ Finset.univ.erase j, (C i).g y with hR
  have hg : ∀ y, ∏ i, (C i).g y = (C j).g y * R y := fun y =>
    (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm
  have hRd : ContDiff ℝ ∞ R := contDiff_prod fun i _ => (C i).contDiff
  have hRx : R x ≠ 0 := by
    simp only [hR, Finset.prod_ne_zero_iff, Finset.mem_erase, ne_eq, (C _).zero_iff]
    exact fun i hi hxi =>
      Set.disjoint_left.1 (L.disjoint_carrier_component hi.1) hxi hj
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨v, hv, hvz⟩ := (C j).exists_fderiv_eq hj (z / R x)
    have hd : ∀ {f : EuclideanSpace ℝ (Fin 4) → ℂ}, ContDiff ℝ ∞ f →
        DifferentiableAt ℝ f x := fun hf => hf.differentiable (by simp) _
    refine ⟨v, hv, ?_⟩
    rw [funext hg, fderiv_fun_mul (hd (C j).contDiff) (hd hRd)]
    simp [hvz, ((C j).zero_iff x).2 hj, mul_div_cancel₀ _ hRx]
  · obtain ⟨t, ht⟩ := (C j).exists_eq_core hj
    have hRc : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => R y :=
      hRd.continuous.comp continuous_subtype_val
    refine ⟨((C j).baseChart t).toOpenPartialHomeomorph.restrOpen {y | R y ≠ 0}
      (isOpen_ne_fun hRc continuous_const), fun y => R y / 4, ?_,
      (hRc.div_const 4).continuousOn, fun y hy => ⟨div_ne_zero hy.2 (by norm_num), ?_⟩⟩
    · exact ⟨ht ▸ ((C j).core_mem_baseChart_source t).1, hRx⟩
    · show ∏ i, (C i).g y = ((C j).baseChart t y).1 * (R y / 4)
      rw [hg, (C j).baseChart_fst]
      ring

/-- **A branched double cover is a smooth oriented manifold**: a double cover of the sphere
branched along a link with a component is homeomorphic to a closed connected oriented smooth
manifold. -/
theorem exists_smooth_cover (hk : 1 ≤ k)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    {Y : Type*} [TopologicalSpace Y] {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hπ : IsDoubleBranchedCover π L.carrier) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (_ : Manifold.Orientation (𝓡 3) M), Nonempty (M ≃ₜ Y) := by
  obtain ⟨g, hg, hzero, hloc⟩ := exists_contDiff_zero_iff_mem_carrier L
  let E : EuclideanSpace ℝ (Fin 4) × ℂ → ℝ × ℂ := fun q => (‖q.1‖ ^ 2 - 1, q.2 ^ 2 - g q.1)
  let S : Set (EuclideanSpace ℝ (Fin 4) × ℂ) := {q | E q = 0}
  have hmem : ∀ q, q ∈ S ↔
      q.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ∧ q.2 ^ 2 = g q.1 := fun q => by
    simp only [S, E, mem_ofPred_eq, Prod.mk_eq_zero, sub_eq_zero, mem_sphere_zero_iff_norm]
    rw [pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  have hsub : Manifold.IsSubmersiveLevelSet S E := by
    refine ⟨fun _ => Iff.rfl, ((contDiff_fst.norm_sq ℝ).sub contDiff_const).prodMk
      ((contDiff_snd.pow 2).sub (hg.comp contDiff_fst)), ?_⟩
    rintro ⟨x, w⟩ hq
    obtain ⟨hx, hw⟩ := (hmem _).1 hq
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have h1 : HasFDerivAt E
        (((2 • innerSL ℝ x).comp (ContinuousLinearMap.fst ℝ _ ℂ)).prod
          ((2 * w) • ContinuousLinearMap.snd ℝ _ ℂ -
            (fderiv ℝ g x).comp (ContinuousLinearMap.fst ℝ _ ℂ))) (x, w) := by
      have hB : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) × ℂ => q.2 ^ 2)
          ((2 * w) • ContinuousLinearMap.snd ℝ _ ℂ) (x, w) := by
        have h2 : HasFDerivAt (fun u : ℂ => u ^ 2)
            (((ContinuousLinearMap.toSpanSingleton ℂ (2 * w))).restrictScalars ℝ) w := by
          simpa using (hasDerivAt_pow 2 w).hasFDerivAt.restrictScalars ℝ
        have h3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 4) × ℂ => q.2)
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) ℂ) (x, w) := hasFDerivAt_snd
        refine (h2.comp (x, w) h3).congr_fderiv ?_
        ext v <;> simp [mul_comm]
      exact (((hasFDerivAt_fst (p := (x, w))).norm_sq).sub_const 1).prodMk
        (hB.sub ((hg.differentiable (by simp) x).hasFDerivAt.comp (x, w)
          (hasFDerivAt_fst (p := (x, w)))))
    rw [h1.fderiv]
    rintro ⟨a, z⟩
    by_cases hw0 : w = 0
    · obtain ⟨v, hv, hvz⟩ := (hloc ⟨x, hx⟩ ((hzero _).1 (by rw [← hw]; simp [hw0]))).1
        (-(z + fderiv ℝ g x ((a / 2) • x)))
      refine ⟨((a / 2) • x + v, 0), Prod.ext ?_ ?_⟩
      · simp [inner_add_right, hv, inner_smul_right, hn]
        ring
      · simp [map_add, map_smul, show fderiv ℝ g x v = _ from hvz]
    · refine ⟨((a / 2) • x, (z + fderiv ℝ g x ((a / 2) • x)) / (2 * w)), Prod.ext ?_ ?_⟩
      · simp [hn]
        ring
      · simp [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hw0)]
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4) × ℂ) = 3 + finrank ℝ (ℝ × ℂ) := by
    simp [Complex.finrank_real_complex]
  let _ := hsub.chartedSpace hdim
  have hman : IsManifold (𝓡 3) ∞ S := hsub.isManifold hdim
  obtain ⟨o⟩ := hsub.nonempty_orientation hdim
  have hcompact : CompactSpace S := by
    refine isCompact_iff_compactSpace.1 ?_
    obtain ⟨B, hB⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 4))
      1).exists_bound_of_continuousOn hg.continuous.continuousOn
    refine ((isCompact_sphere 0 1).prod
      (isCompact_closedBall (0 : ℂ) (max 1 B))).of_isClosed_subset
      (isClosed_eq hsub.contDiff.continuous continuous_const) fun q hq => ?_
    obtain ⟨h1, h2⟩ := (hmem q).1 hq
    refine ⟨h1, mem_closedBall_zero_iff.2 ?_⟩
    rcases le_total ‖q.2‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · refine le_trans (le_self_pow₀ h two_ne_zero) (le_trans ?_ (le_max_right _ _))
      rw [← norm_pow, h2]
      exact hB _ h1
  let F : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun y => g y
  have hF : Continuous F := hg.continuous.comp continuous_subtype_val
  have hB : F ⁻¹' {0} = L.carrier := Set.ext fun y => hzero y
  let e : S ≃ₜ {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℂ // F q.1 = q.2 ^ 2} :=
    { toFun := fun q => ⟨(⟨q.1.1, ((hmem _).1 q.2).1⟩, q.1.2), ((hmem _).1 q.2).2.symm⟩
      invFun := fun q => ⟨((q.1.1 : EuclideanSpace ℝ (Fin 4)), q.1.2),
        (hmem _).2 ⟨q.1.1.2, q.2.symm⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hp : IsDoubleBranchedCover
      ((fun y : {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℂ // F q.1 = q.2 ^ 2} => y.1.1) ∘ e)
      L.carrier := by
    rw [← hB]
    exact BranchedCover.isDoubleBranchedCover_comp_homeomorph
      (BranchedCover.isDoubleBranchedCover_sqrt hF fun b hb => (hloc b ((hzero b).1 hb)).2) e
  obtain ⟨φ, -⟩ := exists_homeomorph_of_isDoubleBranchedCover_link hk L hp hπ
  have : PathConnectedSpace ↥(L.carrierᶜ) := L.pathConnectedSpace_complement_sphere
  have : PathConnectedSpace S := BranchedCover.pathConnectedSpace_of_isDoubleBranchedCover hp
    ⟨L ⟨0, hk⟩ 0, mem_iUnion.2 ⟨⟨0, hk⟩, 0, rfl⟩⟩
  exact ⟨S, inferInstance, inferInstance, hcompact, inferInstance, _, hman, o, ⟨φ⟩⟩

end FloerAnalysis.BDC

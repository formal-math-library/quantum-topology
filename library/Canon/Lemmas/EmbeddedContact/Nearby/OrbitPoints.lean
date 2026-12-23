/-
Complex surfaces near a curve meet the cylinders over closed orbits in few points.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Adjunction.Cylinder
import Canon.Lemmas.EmbeddedContact.Adjunction.SameImage
import Canon.Lemmas.EmbeddedContact.Flat.Linearised
import Canon.Lemmas.EmbeddedContact.Nearby.GraphCriterion
import Canon.Lemmas.EmbeddedContact.Nearby.NormalStructure
import Canon.Lemmas.EmbeddedContact.Nearby.SurfaceDisc
import Canon.Lemmas.Manifold3.ReebFlow

/-!
# Complex surfaces and the cylinders over closed orbits

An almost complex structure may differ from the official one off a closed orbit; the cylinder over
the orbit stays complex.  A complex surface meets this cylinder in isolated points or lies in it.
So a surface near a holomorphic curve that is not a cylinder meets it in countably many points.

## Main results

* `EmbeddedContact.HasComplexPlanes.mem_nhds_or_eventually_eq`: the common points are isolated.
* `EmbeddedContact.exists_forall_countable`: the points of a surface on given closed orbits.
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Metric Set
open Function (Injective)
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- A closed part of a connected space that is a neighbourhood of each of its points that is not
isolated is countable, or it is the whole space. -/
theorem countable_of_forall_mem_nhds {D : Type*} [TopologicalSpace D] [SecondCountableTopology D]
    {S Z : Set D} (hS : IsPreconnected S) (hZS : Z ⊆ S) (hZ : closure Z ∩ S ⊆ Z)
    (h : ∀ z ∈ Z, Z ∈ 𝓝 z ∨ ∀ᶠ y in 𝓝 z, y ∈ Z → y = z) (h0 : ¬ S ⊆ Z) : Z.Countable := by
  have h1 (z : D) (hz : z ∈ Z) (h2 : Z ∈ 𝓝 z) : False := by
    refine h0 ((hS.subset_of_closure_inter_subset isOpen_interior
      ⟨z, hZS hz, mem_interior_iff_mem_nhds.2 h2⟩ fun y hy => ?_).trans interior_subset)
    have hyZ : y ∈ Z := hZ ⟨closure_mono interior_subset hy.1, hy.2⟩
    refine mem_interior_iff_mem_nhds.2 ((h y hyZ).elim id fun h3 => ?_)
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 hy.1 _ h3
    exact hx (interior_subset hx') ▸ mem_interior_iff_mem_nhds.1 hx'
  obtain ⟨t, -, ht, htZ⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun z => {z})
    fun z hz => by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((h z hz).resolve_left (h1 z hz))]
        with y hy hy' using hy' hy
  exact ht.mono (by simpa using htZ)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The points near a point of the axis of a tube, and on the axis, have coordinates near those of
the point. -/
theorem Flat.IsContactTube.eventually_exists_axis {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (h : IsContactTube α T ρ Ψ H) (hα : IsContactForm o α) {t₀ : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 t₀) :
    ∀ᶠ x in 𝓝 (Ψ (t₀, 0)), (∃ t, x = Ψ (t, 0)) → ∃ t ∈ U, x = Ψ (t, 0) := by
  have hρ : ∀ᶠ p : ℝ × ℂ in 𝓝 (t₀, 0), ‖p.2‖ < ρ :=
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (h.norm_axis_lt t₀)
  rw [← (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hρ.mono fun _ => h.contMDiffAt)
    (h.bijective_modelDeriv hα t₀)).map_nhds_eq', eventually_map]
  filter_upwards [hρ, continuous_fst.continuousAt.eventually_mem hU] with p hp hpU ⟨t, ht⟩
  have h1 : p.2 = 0 := ((h.eq_iff p (t, 0) hp (h.norm_axis_lt t)).1 ht).1
  exact ⟨p.1, hpU, congrArg Ψ (Prod.ext rfl h1)⟩

/-- The cylinder over a closed orbit is holomorphic for all structures that are official there. -/
theorem Flat.IsContactTube.isHolomorphicMap_axis {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (h : IsContactTube α T ρ Ψ H) (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : ∀ t, X (Ψ (t, 0)) = complexStructure α J (Ψ (t, 0))) :
    IsHolomorphicMap X univ (fun ζ => (ζ.re, Ψ (ζ.im, 0))) ∧
      ∀ ζ, curveDeriv (planeMap ∅ fun ζ => (ζ.re, Ψ (ζ.im, 0))) ζ ≠ 0 := by
  have hγ (t : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t => Ψ (t, 0)) t :=
    (h.contMDiffAt (h.norm_axis_lt t)).comp t
      (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  have h1 (ζ w : ℂ) : curveDeriv (planeMap ∅ fun ζ => (ζ.re, Ψ (ζ.im, 0))) ζ w =
      w.re • (1, 0) + w.im • (0, reebVector α (Ψ (ζ.im, 0))) := by
    let D : ℝ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => Ψ (t, 0)) ζ.im
    have h2 : D 1 = reebVector α (Ψ (ζ.im, 0)) :=
      (Reeb.eq_field hα (h.isReebTrajectory.2 ζ.im)).trans
        (Reeb.eq_field hα (isReebVector_reebVector hα _)).symm
    have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) ((fun t => Ψ (t, 0)) ∘ im) ζ _ :=
      HasMFDerivAt.comp ζ ((hγ ζ.im).mdifferentiableAt (by simp)).hasMFDerivAt
        imCLM.hasFDerivAt.hasMFDerivAt
    have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) re ζ reCLM := reCLM.hasFDerivAt.hasMFDerivAt
    refine Prod.ext ((DFunLike.congr_fun h4.mfderiv w).trans (show w.re = _ by simp))
      ((DFunLike.congr_fun h3.mfderiv w).trans (show D w.im = _ from ?_))
    rw [← h2, Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_zero, zero_add, ← map_smul,
      smul_eq_mul, mul_one]
  refine ⟨⟨fun ζ _ => ?_, fun ζ _ w => ?_⟩, fun ζ h2 => ?_⟩
  · exact (reCLM.contMDiff.contMDiffAt.prodMk ((hγ ζ.im).comp ζ
      imCLM.contMDiff.contMDiffAt)).contMDiffWithinAt
  · have h2 := complexStructure_apply_height (α := α) (J := J) (Ψ (ζ.im, 0))
    have h3 := complexStructure_apply_apply (isStableStructure_of_isContactForm hα hJ)
      (Ψ (ζ.im, 0)) (1, 0)
    rw [h2] at h3
    rw [h1, h1, hX, map_add, map_smul, map_smul, h2, h3]
    simp
  · have h3 := h1 ζ 1
    rw [h2] at h3
    simpa using congrArg Prod.fst h3

/-- **Complex surfaces and the cylinder over a closed orbit.** A common point is isolated, or the
surface lies in the cylinder near it. -/
theorem HasComplexPlanes.mem_nhds_or_eventually_eq {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : IsInvariantStructure X) {w : Parametrisation M} [T1Space w.Domain]
    [IsManifold 𝓘(ℂ) ω w.Domain]
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior)
    (hi : ∀ z ∈ w.interior, Injective (curveDeriv w z)) (hc : HasComplexPlanes X w)
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {T ρ : ℝ} {Ψ : ℝ × ℂ → M}
    {H : ℝ × ℂ → ℝ} (hΨ : IsContactTube α T ρ Ψ H)
    (hXΨ : ∀ t, X (Ψ (t, 0)) = complexStructure α J (Ψ (t, 0))) {y : w.Domain} (hy : y ∈ w.interior)
    {t₀ : ℝ} (ht₀ : (w.map y).2 = Ψ (t₀, 0)) : {z | ∃ t, (w.map z).2 = Ψ (t, 0)} ∈ 𝓝 y ∨
      ∀ᶠ z in 𝓝 y, (∃ t, (w.map z).2 = Ψ (t, 0)) → z = y := by
  obtain ⟨b, hb0, hbm, -, -, -, hbX, -⟩ := hc.exists_disc hX hw hi hy univ_mem
  obtain ⟨h1, h2⟩ := hΨ.isHolomorphicMap_axis hα hJ hXΨ
  have h3 : (w.map ∘ b) 0 = ((w.map y).1, Ψ (t₀, 0)) := by
    rw [Function.comp_apply, hb0, ← ht₀]
  rcases hbX.exists_factor hX isOpen_ball h1 isOpen_univ (mem_ball_self one_pos)
    (mem_univ ⟨(w.map y).1, t₀⟩) h3 (h2 _) with ⟨N, hN, N', hN', h4⟩ | ⟨θ, -, -, h4⟩
  · refine Or.inr ?_
    rw [← hbm, eventually_map]
    have h5 : Tendsto (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) (𝓝 ((w.map y).1, t₀))
        (𝓝 ⟨(w.map y).1, t₀⟩) := equivRealProdCLM.symm.continuous.tendsto _
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (h5 hN')
    have h6 : ContinuousAt (w.map ∘ b) 0 :=
      (hbX.mdifferentiableAt isOpen_ball (mem_ball_self one_pos)).continuousAt
    have h7 : ∀ᶠ ζ in 𝓝 0, (w.map (b ζ)).1 ∈ U := h6.fst.eventually_mem (by
      simpa [hb0] using hU)
    have h8 : Tendsto (fun ζ => (w.map (b ζ)).2) (𝓝 0) (𝓝 (Ψ (t₀, 0))) := by
      simpa [ContinuousAt, hb0, ht₀] using h6.snd
    filter_upwards [hN, h7, h8.eventually (hΨ.eventually_exists_axis hα hV)] with ζ h9 h10 h11 h12
    obtain ⟨t, ht, ht'⟩ := h11 h12
    have h13 : (⟨(w.map (b ζ)).1, t⟩ : ℂ) ∈ N' := hUV (mk_mem_prod h10 ht)
    rw [h4 ζ h9 _ h13 (Prod.ext rfl ht'), hb0]
  · refine Or.inl ?_
    rw [← hbm, mem_map]
    filter_upwards [h4] with ζ h5 using ⟨(θ ζ).im, congrArg Prod.snd h5⟩

variable {v : Parametrisation M} {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {E : TangentBundle (𝓡 3) M → M}
  {ι : Type*} [Finite ι] {τ ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **Complex surfaces near a curve** that is no cylinder meet given closed orbits in countably many
points. -/
theorem exists_forall_countable [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (h0 : ¬ IsOrbitCylinder α v) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i)) :
    ∃ r > 0, ∀ X : M → ℝ × Space →L[ℝ] ℝ × Space, IsInvariantStructure X →
      (∀ i t, X (Ψ i (t, 0)) = complexStructure α J (Ψ i (t, 0))) → ∀ f : v.Domain → ℂ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior → (∀ z ∈ v.interior, ‖f z‖ < r) →
      HasComplexPlanes X (moved E v (frameSection α J v e f ())) →
        {z ∈ v.interior | ∃ i t, ((moved E v (frameSection α J v e f ())).map z).2 =
          Ψ i (t, 0)}.Countable := by
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcov⟩ := exists_isNormalBox hα hn hJ hE hv
  obtain ⟨ψ, k, -, hframe⟩ := hv.exists_isLineFrame
  obtain ⟨hcpt, hT2, hconn, hman, hvs, -⟩ := id hv.isCurve
  have hG {z : v.Domain} (hz : z ∈ v.interior) {c : ℂ} (hc : ‖c‖ < r) :
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun q : v.Domain × ℂ => (constantMove α J E v e q.2).map q.1) (z, c) := by
    obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
    exact contMDiffAt_constantMove hα hJ hvs hframe.isSmoothAlong hz ((hbox j).contMDiffAt hζ hc)
  have hC (i : ι) : range (fun t => Ψ i (t, 0)) ∈ reebOrbits α := by
    obtain ⟨T, -, hT⟩ := Reeb.exists_isReebOrbit hα (hΨ i).isReebTrajectory (hτ i)
      (((hΨ i).eq_iff _ _ ((hΨ i).norm_axis_lt _) ((hΨ i).norm_axis_lt _)).2 ⟨rfl, -1, by simp⟩)
    exact ⟨_, T, hT, rfl⟩
  have hCc (i : ι) : IsClosed (range fun t => Ψ i (t, 0)) :=
    (isCompact_of_mem_reebOrbits hα (hC i)).isClosed
  -- the curve has a point off each orbit
  have hz (i : ι) : ∃ z ∈ v.interior, (v.map z).2 ∉ range fun t => Ψ i (t, 0) := by
    have := Parametrisation.neBot_nhdsNE (D := v.Domain)
    obtain ⟨z, hz⟩ := (eventually_mem_interior (Classical.arbitrary v.Domain)).exists
    by_contra! h1
    obtain ⟨u, hu, hui⟩ := exists_isCurve_cylinder hα hJ (hC i)
    refine h0 ⟨_, hC i, (hv.isCurve.image_eq_of_eventually hα hJ hu hz ?_).trans hui⟩
    filter_upwards [hv.isCurve.isOpen_interior.eventually_mem hz] with y hy
    exact hui ▸ ⟨trivial, h1 y hy⟩
  choose z hzi hz using hz
  obtain ⟨r', hr', hr'z⟩ : ∃ r' > 0, ∀ c : ℂ, ‖c‖ < r' → ∀ i,
      ((constantMove α J E v e c).map (z i)).2 ∉ range fun t => Ψ i (t, 0) := by
    have h1 : ∀ᶠ c in 𝓝 (0 : ℂ), ∀ i,
        ((constantMove α J E v e c).map (z i)).2 ∉ range fun t => Ψ i (t, 0) := by
      refine eventually_all.2 fun i => ?_
      have h2 : ContinuousAt (fun c => ((constantMove α J E v e c).map (z i)).2) 0 :=
        continuous_snd.continuousAt.comp (ContinuousAt.comp (f := fun c : ℂ => (z i, c))
          (hG (hzi i) (by simpa using hr)).continuousAt (by fun_prop))
      refine h2.eventually_mem ((hCc i).isOpen_compl.mem_nhds ?_)
      rw [map_constantMove_zero hE]
      exact hz i
    obtain ⟨r', hr', h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨r', hr', fun c hc => h2 c (by simpa using hc)⟩
  refine ⟨min r r', lt_min hr hr', fun X hX hXΨ f hf hfr hc => ?_⟩
  set w := moved E v (frameSection α J v e f ())
  have hwo : IsOpen v.interior := v.punctures.finite_toSet.isClosed.isOpen_compl
  have hfa {z : v.Domain} (hz : z ∈ v.interior) := hf.contMDiffAt (hwo.mem_nhds hz)
  have hfr' {z : v.Domain} (hz : z ∈ v.interior) := (hfr z hz).trans_le (min_le_left _ _)
  have hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior := fun z hz =>
    (ContMDiffAt.comp (f := fun z => (z, f z)) z (hG hz (hfr' hz))
      (contMDiffAt_id.prodMk (hfa hz))).contMDiffWithinAt
  have hwi (z) (hz : z ∈ w.interior) : Injective (curveDeriv w z) := by
    have h1 (c : ℂ) := curveDeriv_moved (Y := Y) ((hG hz (hfr' hz)).mdifferentiableAt (by simp))
      ((hfa hz).mdifferentiableAt (by simp)) c
    have h2 : (normalDeriv α J E v e Y z (f z)).IsInvertible := by
      obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
      exact (hbox j).isInvertible_normalDeriv hζ (hfr' hz)
    intro a a' h
    rw [← mul_div_cancel₀ a (hv.isSurfaceField.ne_zero _ hz),
      ← mul_div_cancel₀ a' (hv.isSurfaceField.ne_zero _ hz), h1, h1] at h
    exact (div_left_inj' (hv.isSurfaceField.ne_zero _ hz)).1 (congrArg Prod.fst (h2.injective h))
  have h2 : SecondCountableTopology v.Domain := ChartedSpace.secondCountable_of_sigmaCompact ℂ _
  have h3 : {z ∈ v.interior | ∃ i t, (w.map z).2 = Ψ i (t, 0)} =
      ⋃ i, {z ∈ v.interior | ∃ t, (w.map z).2 = Ψ i (t, 0)} := by
    ext z
    simp
  rw [h3]
  refine countable_iUnion fun i => countable_of_forall_mem_nhds
    hv.isCurve.isPreconnected_interior (sep_subset _ _) (fun y hy => ⟨hy.2, ?_⟩) ?_ fun h => ?_
  · by_contra h1
    have h2 : ∀ᶠ y' in 𝓝 y, (w.map y').2 ∉ range fun t => Ψ i (t, 0) :=
      ((hw.contMDiffAt (hwo.mem_nhds hy.2)).continuousAt.snd).eventually_mem
        ((hCc i).isOpen_compl.mem_nhds fun ⟨t, ht⟩ => h1 ⟨t, ht.symm⟩)
    obtain ⟨y', h3, h4⟩ := mem_closure_iff_nhds.1 hy.1 _ h2
    exact h3 (h4.2.imp fun t ht => ht.symm)
  · rintro y ⟨hy, t₀, ht₀⟩
    have : T1Space w.Domain := inferInstanceAs (T1Space v.Domain)
    have : IsManifold 𝓘(ℂ) ω w.Domain := hman
    refine (hc.mem_nhds_or_eventually_eq hX hw hwi hα hJ (hΨ i) (hXΨ i) hy ht₀).imp (fun h1 => ?_)
      fun h1 => h1.mono fun z h2 h3 => h2 h3.2
    filter_upwards [h1, hwo.mem_nhds hy] with z h2 h3 using ⟨h3, h2⟩
  · obtain ⟨-, t, ht⟩ := h (hzi i)
    exact hr'z _ ((hfr _ (hzi i)).trans_le (min_le_right _ _)) i ⟨t, ht.symm⟩

end EmbeddedContact

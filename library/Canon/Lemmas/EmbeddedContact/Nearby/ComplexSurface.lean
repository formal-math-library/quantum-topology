/-
Immersed surfaces with complex tangent planes as curves with multiplicities.
-/
import Canon.Lemmas.EmbeddedContact.Index.Volume
import Canon.Lemmas.EmbeddedContact.Nearby.SurfaceDisc
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DoublePoints
import Canon.Lemmas.RiemannSurface.Trap
import Mathlib.Topology.DerivedSet

/-!
# Complex surfaces

An immersed surface with complex tangent planes that takes some value only once has isolated double
points. For if there are double points near a given one, then the surface covers itself near it, and
such points form an open and closed set. So the surface is a curve with multiplicities, and the
multiplicity is one off a discrete set.

## Main result

* `EmbeddedContact.HasComplexPlanes.isWeightedCurve_ncard`
-/

open FarFloer.Taubes Filter Function Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}

/-- **Immersed complex surfaces** are locally unions of holomorphic discs. -/
theorem HasComplexPlanes.isWeightedCurve_ncard (hX : IsInvariantStructure X)
    {w : Parametrisation M} [CompactSpace w.Domain] [T2Space w.Domain] [ConnectedSpace w.Domain]
    [IsManifold 𝓘(ℂ) ω w.Domain]
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map w.interior)
    (hi : ∀ z ∈ w.interior, Injective (curveDeriv w z)) (hc : HasComplexPlanes X w)
    (hp : ∀ p ∈ w.punctures, Tendsto (fun z => |(w.map z).1|) (𝓝[≠] p) atTop) {z₀ : w.Domain}
    (hz₀ : z₀ ∈ w.interior) (h0 : ∀ z ∈ w.interior, w.map z = w.map z₀ → z = z₀) :
    IsWeightedCurve X univ (fun x => (w.interior ∩ w.map ⁻¹' {x}).ncard) ∧
      (∀ x, (w.interior ∩ w.map ⁻¹' {x}).Finite) ∧
      ∀ z ∈ w.interior, ∀ᶠ z' in 𝓝[≠] z, w.interior ∩ w.map ⁻¹' {w.map z'} = {z'} := by
  have hwo : IsOpen w.interior := w.punctures.finite_toSet.isClosed.isOpen_compl
  have hwa {y : w.Domain} (hy : y ∈ w.interior) := hw.contMDiffAt (hwo.mem_nhds hy)
  have hinj {z : w.Domain} (hz : z ∈ w.interior) :
      ∀ᶠ q in 𝓝 (z, z), w.map q.1 = w.map q.2 → q.1 = q.2 := by
    obtain ⟨U, hU, hUi⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
      ((hwa hz).of_le (by simp)) fun v v' h => hi z hz (by
        have h1 := pairDeriv_eq_mfderiv ((hwa hz).mdifferentiableAt (by simp))
        exact (h1 v).trans (Eq.trans h (h1 v').symm))
    rw [nhds_prod_eq]
    filter_upwards [prod_mem_prod hU hU] with q hq h using hUi hq.1 hq.2 h
  -- pairs of points with the same value
  let E : Set (w.Domain × w.Domain) := {q | q.1 ∈ w.interior ∧ q.2 ∈ w.interior ∧
    w.map q.1 = w.map q.2 ∧ q.1 ≠ q.2}
  have hE {z z' : w.Domain} (hz : z ∈ w.interior) (h : (z, z') ∈ derivedSet E) : (z, z') ∈ E := by
    rw [mem_derivedSet, accPt_iff_frequently] at h
    have h1 : z' ∈ w.interior ∧ w.map z' = w.map z := by
      by_contra h1
      have h2 : ContinuousAt (fun q : w.Domain × w.Domain => (w.map q.1, q.2)) (z, z') :=
        ((hwa hz).continuousAt.comp (f := fun q : w.Domain × w.Domain => q.1)
          continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
      obtain ⟨q, hq, h3⟩ := (h.and_eventually (h2.eventually (Parametrisation.eventually_map_ne
        hw.continuousOn hp fun h2 h3 => h1 ⟨h2, h3⟩))).exists
      exact h3 hq.2.2.1 hq.2.2.2.1.symm
    refine ⟨hz, h1.1, h1.2.symm, fun hzz => ?_⟩
    obtain rfl : z = z' := hzz
    obtain ⟨q, hq, h3⟩ := (h.and_eventually (hinj hz)).exists
    exact hq.2.2.2.2 (h3 hq.2.2.2.1)
  -- those near which there are others
  let F : Set w.Domain := Prod.fst '' derivedSet E
  have hFc : IsClosed F := isClosedMap_fst_of_compactSpace _ (isClosed_derivedSet E)
  have hFo : ∀ z ∈ w.interior, z ∈ F → F ∈ 𝓝 z := by
    rintro z₁ hz ⟨⟨z, z'⟩, hzE, hz1⟩
    obtain rfl : z = z₁ := hz1
    obtain ⟨-, hz', h1, hne⟩ := hE hz hzE
    obtain ⟨b, hb0, hbm, hbc, hbO, hbi, hbX, -⟩ := hc.exists_disc hX hw hi hz (hwo.mem_nhds hz)
    obtain ⟨b', hb0', hbm', hbc', hbO', -, hbX', hb1'⟩ :=
      hc.exists_disc hX hw hi hz' (hwo.mem_nhds hz')
    have hball := mem_ball_self (x := (0 : ℂ)) one_pos
    rcases hbX.exists_factor hX isOpen_ball hbX' isOpen_ball hball hball
      (by simpa only [comp_apply, hb0, hb0'] using h1) (hb1' 0 hball)
      with ⟨N, hN, N', hN', h2⟩ | ⟨θ, hθ, hθ0, h2⟩
    · rw [mem_derivedSet, accPt_iff_frequently] at hzE
      have h3 : (b '' N) ×ˢ (b' '' N') ∈ 𝓝 (z, z') :=
        prod_mem_nhds (hbm ▸ image_mem_map hN) (hbm' ▸ image_mem_map hN')
      have h4 : Tendsto (fun q : w.Domain × w.Domain => (z', q.2)) (𝓝 (z, z')) (𝓝 (z', z')) :=
        (by fun_prop : Continuous fun q : w.Domain × w.Domain => (z', q.2)).tendsto (z, z')
      obtain ⟨⟨_, _⟩, h5, ⟨⟨ζ, hζ, rfl⟩, ⟨ζ', hζ', rfl⟩⟩, h6⟩ :=
        (hzE.and_eventually ((eventually_mem_set.2 h3).and (h4.eventually (hinj hz')))).exists
      obtain rfl := h2 ζ hζ ζ' hζ' h5.2.2.2.1
      refine (h5.1 (Prod.ext hb0 (h6 ?_).symm)).elim
      exact h1.symm.trans ((congrArg w.map hb0).symm.trans h5.2.2.2.1)
    · have hθt : Tendsto θ (𝓝 0) (𝓝 0) := by simpa only [hθ0] using hθ.continuousAt.tendsto
      have h3 : ∀ᶠ ζ in 𝓝 0, ContinuousAt b ζ ∧ ContinuousAt (b' ∘ θ) ζ ∧ ζ ∈ ball (0 : ℂ) 1 ∧
          θ ζ ∈ ball (0 : ℂ) 1 := by
        filter_upwards [ball_mem_nhds 0 one_pos, hθ.eventually_analyticAt,
          hθt (ball_mem_nhds 0 one_pos)] with ζ h3 h4 h5
        exact ⟨hbc.continuousAt (isOpen_ball.mem_nhds h3),
          (hbc'.continuousAt (isOpen_ball.mem_nhds h5)).comp h4.continuousAt, h3, h5⟩
      have h4 : ∀ᶠ ζ in 𝓝 0, (b ζ, b' (θ ζ)) ∈ E := by
        have h4 := (h3.self_of_nhds.1.ne_iff_eventually_ne h3.self_of_nhds.2.1).1
          (by rwa [comp_apply, hθ0, hb0, hb0'])
        filter_upwards [h2, h3, h4] with ζ h5 h6 h7
        exact ⟨hbO h6.2.2.1, hbO' h6.2.2.2, h5, h7⟩
      rw [← hbm, mem_map]
      filter_upwards [h3, h4.eventually_nhds] with ζ h5 h6
      have h7 : Tendsto (fun ζ' => (b ζ', b' (θ ζ'))) (𝓝[≠] ζ) (𝓝[≠] (b ζ, b' (θ ζ))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(h5.1.prodMk h5.2.1).tendsto.mono_left
          nhdsWithin_le_nhds, ?_⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h5.2.2.1),
          self_mem_nhdsWithin] with ζ' h7 h8 h9
        exact h8 (hbi h7 h5.2.2.1 (congrArg Prod.fst h9))
      exact ⟨(b ζ, b' (θ ζ)), accPt_iff_frequently_nhdsNE.2 (h7.frequently
        (eventually_nhdsWithin_of_eventually_nhds h6).frequently), rfl⟩
  have hF : Disjoint w.interior F := by
    refine disjoint_left.2 fun z hz hzF => ?_
    have h1 : IsPreconnected w.interior := by
      rw [Parametrisation.interior, compl_eq_univ_sdiff]
      exact RiemannSurface.Trap.isPreconnected_sdiff_finite isOpen_univ isPreconnected_univ
        w.punctures.finite_toSet
    obtain ⟨⟨_, z'⟩, h2, rfl⟩ := interior_subset (h1.subset_of_closure_inter_subset isOpen_interior
      ⟨z, hz, mem_interior_iff_mem_nhds.2 (hFo z hz hzF)⟩ (fun y hy => mem_interior_iff_mem_nhds.2
        (hFo y hy.2 (closure_minimal interior_subset hFc hy.1))) hz₀)
    obtain ⟨-, h3, h4, h5⟩ := hE hz₀ h2
    exact h5 (h0 z' h3 h4.symm).symm
  refine Parametrisation.isWeightedCurve_ncard hw.continuousOn hp (fun z hz O hO => ?_)
    fun z hz z' hz' h => ?_
  · obtain ⟨b, h1, h2, -, h3, h4, h5, -⟩ := hc.exists_disc hX hw hi hz hO
    exact ⟨b, h1, h2, h3, h4, h5⟩
  · rcases eq_or_ne z z' with rfl | hne
    · exact (hinj hz).mono fun q hq h => Or.inl (hq h)
    · by_contra h1
      refine disjoint_left.1 hF hz ⟨(z, z'), accPt_iff_frequently.2 ?_, rfl⟩
      refine ((not_eventually.1 h1).and_eventually (prod_mem_nhds (hwo.mem_nhds hz)
        (hwo.mem_nhds hz'))).mono fun q hq => ?_
      have h2 := hq.1
      push Not at h2
      exact ⟨h2.2.2, hq.2.1, hq.2.2, h2.1, h2.2.1⟩

end EmbeddedContact

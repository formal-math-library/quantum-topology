import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Ambient
import Canon.Bridge.Proofs.Surface.RelativeRado
import Canon.Lemmas.ComplementaryLemmas.SingleEndPoint
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.Subdomain
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.Proofs.BoundarySmoothing
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.BoundaryCurves
import Canon.Topology.ThreeManifold.Moise.Proofs.Collar.PushFamily

/-!
# Surfaces with boundary have smooth structures

A surface with boundary, compact or not, is a surface without boundary cut along the boundary inside
a collar. The product structure of the collar extends to a smooth structure of the whole, for which
the cut is along a smooth curve.

## Main results

* `TopManifold.exists_circleCoordinate`: a curve without end points has coordinates that differ by
  multiples of a full turn.
* `TopManifold.exists_isManifold_of_surface`: the smooth structure.
-/

open Set Filter Topology TopologicalSpace Canon ShortProofs.TuraevViroExtended
open scoped Manifold ContDiff

/-- A curve without end points has coordinates that differ by multiples of a full turn. -/
theorem TopManifold.exists_circleCoordinate {C : Type*} [TopologicalSpace C] [T2Space C]
    [SecondCountableTopology C] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C] :
    ∃ f : C → Circle, ∀ x, ∃ τ : OpenPartialHomeomorph C ℝ, x ∈ τ.source ∧
      ∀ y ∈ τ.source, Circle.exp (τ y) = f y := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) C
  have key : ∀ K : Set C, K ∈ range connectedComponent → ∃ f : C → Circle, ∀ x ∈ K,
      ∃ τ : OpenPartialHomeomorph C ℝ, x ∈ τ.source ∧ τ.source ⊆ K ∧
        ∀ y ∈ τ.source, Circle.exp (τ y) = f y := by
    rintro _ ⟨x₀, rfl⟩
    let U : Opens C := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
    have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
    obtain ⟨F, hF⟩ : ∃ F : U → Circle, IsLocalHomeomorph F := by
      rcases OpenArc.nonempty_homeomorph_real_or_circle
        (ComplementaryLemmas.EndPoint.exists_isOpenEmbedding_real (S := U)) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact ⟨_, isLocalHomeomorph_circleExp.comp e.isLocalHomeomorph⟩
      · exact ⟨_, e.isLocalHomeomorph⟩
    classical
    refine ⟨fun y => if h : y ∈ U then F ⟨y, h⟩ else 1, fun x hx => ?_⟩
    obtain ⟨e, he, rfl⟩ := hF ⟨x, hx⟩
    obtain ⟨t, ht⟩ := Circle.exp_surjective (e ⟨x, hx⟩)
    obtain ⟨ε, hε, hεe⟩ := isLocalHomeomorph_circleExp t
    let c := U.openPartialHomeomorphSubtypeCoe ⟨⟨x, hx⟩⟩
    have hc : ∀ y (hy : y ∈ U), c.symm y = ⟨y, hy⟩ := fun y hy =>
      c.left_inv (mem_univ (⟨y, hy⟩ : U))
    have hs : ((c.symm.trans e).trans ε.symm).source ⊆ U := fun y hy => by simpa [c] using hy.1.1
    refine ⟨(c.symm.trans e).trans ε.symm, ⟨⟨?_, ?_⟩, ?_⟩, hs, fun y hy => ?_⟩
    · simpa [c] using show x ∈ U from hx
    · exact (congrArg (· ∈ e.source) (hc x hx)).mpr he
    · refine (congrArg (· ∈ ε.target) ((congrArg e (hc x hx)).trans (ht.symm.trans ?_))).mpr
        (ε.map_source hε)
      rw [hεe]
    · refine Eq.trans ?_ (dif_pos (hs hy)).symm
      rw [← hc y (hs hy), hεe]
      exact ε.right_inv hy.2
  choose! g hg using key
  refine ⟨fun y => g (connectedComponent y) y, fun x => ?_⟩
  obtain ⟨τ, hx, hτ, h⟩ := hg _ (mem_range_self x) x mem_connectedComponent
  exact ⟨τ, hx, fun y hy => by rw [h y hy, connectedComponent_eq (hτ hy)]⟩

variable {X : Type*} [TopologicalSpace X]

/-- **Surfaces with boundary are smoothable.** -/
theorem TopManifold.exists_isManifold_of_surface (hX : TopManifold.IsTopologicalManifold 2 X) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) X, IsManifold (𝓡∂ 2) ∞ X := by
  have h := hX.toOther
  have := h.t2Space
  have := h.secondCountable
  have := h.locallyCompactSpace_collarExtension
  have : SecondCountableTopology (OpenCollarExtension 2 X) :=
    IsInducing.subtypeVal.secondCountableTopology
  -- coordinates of the boundary
  have hbd : TopManifold.boundary 2 X = manifoldBoundary 2 X := hX.boundary_eq_other
  choose c hc using fun x : manifoldBoundary 2 X => by
    have := TopManifold.exists_chart_boundary (n := 1) (X := X)
    rw [hbd] at this
    exact this x
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (manifoldBoundary 2 X) :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := fun x => mem_range_self x }
  obtain ⟨f, hf⟩ := exists_circleCoordinate (C := manifoldBoundary 2 X)
  -- charts along the collar
  let χ : OpenPartialHomeomorph (manifoldBoundary 2 X) ℝ → manifoldBoundary 2 X →
      OpenPartialHomeomorph (OpenCollarExtension 2 X) ℂ := fun τ b₀ =>
    ((collarLevel b₀).trans (τ.prod (.refl ℝ))).transHomeomorph
      Complex.equivRealProdCLM.symm.toHomeomorph
  have hχ : ∀ {τ b₀ z}, z ∈ (χ τ b₀).source → ∃ hz : z.1.1 ∈ manifoldBoundary 2 X,
      (⟨_, hz⟩ : manifoldBoundary 2 X) ∈ τ.source ∧ χ τ b₀ z = ⟨τ ⟨_, hz⟩, 1 - z.1.2⟩ := by
    rintro τ b₀ z ⟨h1, h2⟩
    have hz : z.1.1 ∈ manifoldBoundary 2 X := z.2.elim (fun h => absurd h (ne_of_gt h1.1)) And.left
    have h3 : (collarLevel b₀ z).1 = ⟨_, hz⟩ := dif_pos hz
    exact ⟨hz, h3 ▸ h2.1, Complex.ext (congrArg τ h3) rfl⟩
  let P : Set (OpenPartialHomeomorph (OpenCollarExtension 2 X) ℂ) :=
    {e | ∃ τ b₀, (∀ y ∈ τ.source, Circle.exp (τ y) = f y) ∧ e = χ τ b₀}
  have hP : IsSmoothFamily P := by
    refine isSmoothFamily_of_agreesAffinely ?_
    rintro _ ⟨τ, b₀, hτ, rfl⟩ _ ⟨τ', b₀', hτ', rfl⟩ z hz hz'
    refine ⟨.refl ℝ ℂ, χ τ' b₀' z - χ τ b₀ z, ?_⟩
    have hc : Tendsto (fun y => χ τ' b₀' y - χ τ b₀ y - (χ τ' b₀' z - χ τ b₀ z)) (𝓝 z) (𝓝 0) := by
      rw [← sub_self (χ τ' b₀' z - χ τ b₀ z)]
      exact (((χ τ' b₀').continuousAt hz').sub ((χ τ b₀).continuousAt hz)).sub_const _
    filter_upwards [hc.norm.eventually (gt_mem_nhds (norm_zero.trans_lt Real.two_pi_pos)),
      (χ τ b₀).open_source.mem_nhds hz, (χ τ' b₀').open_source.mem_nhds hz'] with y hy h1 h1'
    obtain ⟨hb, hbτ, h2⟩ := hχ h1
    obtain ⟨_, hbτ', h2'⟩ := hχ h1'
    obtain ⟨hb₁, hbτ₁, h3⟩ := hχ hz
    obtain ⟨_, hbτ₁', h3'⟩ := hχ hz'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hτ' _ hbτ').trans (hτ _ hbτ).symm)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 ((hτ' _ hbτ₁').trans (hτ _ hbτ₁).symm)
    rw [h2, h2', h3, h3', hm, hn] at hy ⊢
    have h4 : |((m - n : ℤ) : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      have h5 := (Complex.abs_re_le_norm _).trans_lt hy
      simp only [Complex.sub_re, add_sub_cancel_left, ← sub_mul] at h5
      exact_mod_cast h5
    rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h4
    obtain rfl : m = n := sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast h4))
    exact Complex.ext (by simp) (by simp)
  let C : Set (OpenCollarExtension 2 X) := {z | 1 / 2 ≤ z.1.2 ∧ z.1.2 ≤ 3 / 2}
  have hht : Continuous fun z : OpenCollarExtension 2 X => z.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hC : IsClosed C :=
    (isClosed_le continuous_const hht).inter (isClosed_le hht continuous_const)
  have hCP : ∀ z ∈ C, ∃ e ∈ P, z ∈ e.source := fun z hz => by
    have hzb : z.1.1 ∈ manifoldBoundary 2 X :=
      z.2.elim (fun h => by linarith [hz.1]) And.left
    obtain ⟨τ, hτ, hτf⟩ := hf ⟨_, hzb⟩
    refine ⟨_, ⟨τ, ⟨_, hzb⟩, hτf, rfl⟩, ?_, ?_, mem_univ _⟩
    · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    · show (collarLevel ⟨z.1.1, hzb⟩ z).1 ∈ τ.source
      rwa [show (collarLevel ⟨z.1.1, hzb⟩ z).1 = ⟨_, hzb⟩ from dif_pos hzb]
  obtain ⟨ℬ, hℬ, hcov, hPℬ⟩ :=
    exists_isSmoothFamily_cover_of_isClosed h.hasPlaneCharts_collarExtension hP hC hCP
  obtain ⟨cs, hcs, hℬs⟩ := Manifold3.exists_chartedSpace_of_isSmoothFamily hℬ hcov
  -- the surface with the collar up to height one
  let K : Set (OpenCollarExtension 2 X) := OpenCollarExtension.below 2 fun _ => (1 : ℝ)
  have hK : ∀ z : K, ∃ c : Manifold.SubdomainChart 2 K, (z : OpenCollarExtension 2 X) ∈
      c.toFlat.source := fun z => by
    rcases (show z.1.1.2 ≤ 1 from z.2).lt_or_eq with hz | hz
    · refine Manifold.SubdomainChart.exists_of_mem_interior (mem_interior.2 ⟨{z | z.1.2 < 1},
        fun z hz => le_of_lt (α := ℝ) hz, isOpen_lt hht continuous_const, hz⟩)
    · have hzC : (z : OpenCollarExtension 2 X) ∈ interior C := mem_interior.2
        ⟨{y | 1 / 2 < y.1.2 ∧ y.1.2 < 3 / 2}, fun y hy => ⟨hy.1.le, hy.2.le⟩,
          (isOpen_lt continuous_const hht).inter (isOpen_lt hht continuous_const), by
            rw [mem_ofPred_eq, hz]; norm_num⟩
      obtain ⟨_, ⟨τ, b₀, hτ, rfl⟩, hze⟩ := hCP z (interior_subset hzC)
      have he := hPℬ _ ⟨τ, b₀, hτ, rfl⟩
      refine ⟨⟨((χ τ b₀).restrOpen (interior C) isOpen_interior).transHomeomorph
        imFirstCoord.toHomeomorph, imFirstCoord.contDiff.contMDiff.comp_contMDiffOn (hℬs _ he).1,
        (hℬs _ he).2.comp imFirstCoord.symm.contDiff.contMDiff.contMDiffOn fun y hy => hy,
        fun y hy => ?_⟩, hze, hzC⟩
      obtain ⟨_, _, h1⟩ := hχ hy.1
      show y.1.2 ≤ 1 ↔ 0 ≤ imFirstCoord (χ τ b₀ y) 0
      rw [h1]
      simp
  obtain ⟨g⟩ := OpenCollarExtension.nonempty_homeomorph_below_one h
  let := Manifold.SubdomainChart.chartedSpace hK
  have := Manifold.SubdomainChart.isManifold hK
  exact ⟨g.chartedSpacePullback, g.isManifold_pullback (𝓡∂ 2) ∞⟩

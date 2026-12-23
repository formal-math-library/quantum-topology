/-
The equations of complex surfaces for structures changed in thinner and thinner tubes.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphDifference
import Canon.Lemmas.EmbeddedContact.Nearby.GraphEnd
import Canon.Lemmas.EmbeddedContact.Nearby.HeightWeight
import Canon.Lemmas.EmbeddedContact.Nearby.LinearPart
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution
import Canon.Lemmas.EmbeddedContact.Nearby.OrbitPoints
import Canon.Lemmas.EmbeddedContact.Nearby.ThinTubes
import Canon.Lemmas.EmbeddedContact.Nearby.TubeChange

/-!
# Structures changed in thinner and thinner tubes

Near a regular holomorphic curve the complex surfaces for an invariant almost complex structure are
the solutions of an equation `df(Y) + i df(i Y) = R (z, f, df)`.  If the structure changes only in
thinner and thinner tubes about closed orbits, these equations converge off small sets.

## Main result

* `EmbeddedContact.exists_forall_isThinLimit`: the limit of the equations.
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Metric Set
open MeasureTheory FurtherProofs.InstantonKnot
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- Terms are tame with larger bounds for smaller vectors. -/
theorem IsTameTerm.of_le {M : Type*} {v : Parametrisation M} {Y : v.Domain → ℂ} {K K' ε r r' : ℝ}
    {R : v.Domain → ℂ × ℂ × ℂ → ℂ} (h : IsTameTerm v Y K ε r R) (hK : K ≤ K') (hr : r' ≤ r) :
    IsTameTerm v Y K' ε r' R where
  contMDiffOn := h.contMDiffOn.mono (prod_mono subset_rfl (ball_subset_ball hr))
  norm_fderiv_le z q hz hq := (h.norm_fderiv_le z q hz (hq.trans_le hr)).trans hK
  norm_fderiv_snd_le z q P hz hq := h.norm_fderiv_snd_le z q P hz (hq.trans_le hr)
  norm_sub_le z q q' P hz hq hq' := (h.norm_sub_le z q q' P hz (hq.trans_le hr)
    (hq'.trans_le hr)).trans (by gcongr)
  norm_mfderiv_le z q hz hq := (h.norm_mfderiv_le z q hz (hq.trans_le hr)).imp
    (fun h => h.trans hK) fun h => h.trans hK

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} [CompactSpace v.Domain]
  [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {E : TangentBundle (𝓡 3) M → M} {ι : Type*} [Finite ι]
  {τ ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **Structures changed in thinner and thinner tubes.** -/
theorem exists_forall_isThinLimit [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (h0 : ¬ IsOrbitCylinder α v) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i))
    (hΨJ : ∀ i (t : ℝ) (w : ℂ), J (Ψ i (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I * w))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    {i : v.Domain → ι} {m : v.Domain → ℕ}
    (hi : ∀ p ∈ v.punctures, v.IsEnd α p (σ p) (range fun t => Ψ (i p) (t, 0)) (m p)) :
    ∃ (θ : v.Domain → ℝ) (u : v.Domain → ℝ → ℂ), (∀ p ∈ v.punctures, ContDiff ℝ ∞ (u p) ∧
        Function.Periodic (u p) 1 ∧ (∀ t, ‖u p t‖ = 1) ∧
        IsTubeEnd α J v σ e (Ψ (i p)) (m p * τ (i p)) (θ p) (u p) p ∧
        A p = framedLoop (m p * τ (i p)) (θ p) (u p) (hessian (H (i p)))) ∧
      ∀ C ε : ℝ, 0 < ε → ∃ K r₀ δ₀ : ℝ, 0 < r₀ ∧ 0 < δ₀ ∧ ∀ r ∈ Ioo 0 r₀, ∀ δ₁ ∈ Ioc 0 δ₀,
        ∀ X : M → ℝ × Space →L[ℝ] ℝ × Space, IsInvariantStructure X →
        ∀ η₀ : ℝ, IsTubeChange Ψ C η₀ δ₁ (complexStructure α J) X → ∀ f : v.Domain → ℂ,
        IsTermSolution v Y (graphTerm α J X E v e Y) f →
        (∃ r' < r, ∀ z ∈ v.interior, ‖fieldJet Y f z‖ ≤ r') → ∀ c η : ℝ,
        (∀ p ∈ v.punctures, m p * τ (i p) ≤ c) → ∀ (δ : ℕ → ℝ)
          (X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space), Tendsto δ atTop (𝓝 0) →
        (∀ n, δ n ∈ Ioc 0 δ₁ ∧ IsInvariantStructure (X' n) ∧ IsTubeChange Ψ C η (δ n) X (X' n)) →
          IsThinLimit hv.isSurfaceField (fun p => framedLoop (m p * τ (i p)) (θ p) (u p)
            (normalTerm (tubeStructure X (Ψ (i p))))) K ε r (c * η) (graphTerm α J X E v e Y)
            (fun n => graphTerm α J (X' n) E v e Y) f := by
  have h7 (p : v.Domain) (hp : p ∈ v.punctures) :=
    exists_framedLoop hα hn hJ hE hv hτ hΨ hd hΨJ hp (hi p hp)
  choose! θ u hu hup hu1 hend hA h7 using h7
  refine ⟨θ, u, fun p hp => ⟨hu p hp, hup p hp, hu1 p hp, hend p hp, ?_⟩, fun C ε hε => ?_⟩
  · rw [hA p hp, normalTerm_tubeStructure hα hJ (hΨ (i p)) (hΨJ (i p))]
  obtain ⟨K₅, r₅, δ₅, hr₅, hδ₅, h5⟩ := exists_forall_isTameTerm hα hn hJ hE hv hτ hΨ C hε
  obtain ⟨K₆, r₆, δ₆, c₆, hr₆, hδ₆, hc₆, h6⟩ :=
    exists_forall_norm_graphTerm_sub_le hα hn hJ hE hv hτ hΨ C
  obtain ⟨r₁, hr₁, h1⟩ := exists_forall_countable hα hn hJ hE hv h0 hτ hΨ
  obtain ⟨r₂, hr₂, h2⟩ := exists_hasComplexPlanes_iff hα hn hJ hE hv
  obtain ⟨r₃, n, x₀, κ, Ω, hr₃, hbox, hcov⟩ := exists_isNormalBox hα hn hJ hE hv
  obtain ⟨ψ, k, -, hframe⟩ := hv.exists_isLineFrame
  have hvs := hv.isCurve.2.2.2.2.1
  have hvJ := hv.isCurve.2.2.2.2.2.1
  have hF : ContinuousOn (fun q : v.Domain × ℂ => ((constantMove α J E v e q.2).map q.1).2)
      (v.interior ×ˢ ball 0 r₃) := fun q hq => by
    obtain ⟨j, ζ, hζ, hz⟩ := mem_iUnion.1 (hcov hq.1)
    have h3 := contMDiffAt_constantMove hα hJ hvs hframe.isSmoothAlong hq.1
      (hz ▸ (hbox j).contMDiffAt hζ (mem_ball_zero_iff.1 hq.2))
    exact (continuous_snd.continuousAt.comp h3.continuousAt).continuousWithinAt
  obtain ⟨δ₀, hδ₀, hδ₀5, hδ₀6, hδ₀ρ⟩ : ∃ δ₀ > 0, δ₀ ≤ δ₅ ∧ δ₀ ≤ δ₆ ∧ ∀ i, δ₀ < ρ i := by
    have h3 {a : ℝ} (ha : 0 < a) : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < a :=
      nhdsWithin_le_nhds (Iio_mem_nhds ha)
    have h4 := (((h3 hδ₅).and (h3 hδ₆)).and (eventually_all.2 fun i => h3 (hΨ i).radius_pos)).and
      self_mem_nhdsWithin
    obtain ⟨δ₀, ⟨⟨h5, h6⟩, h7⟩, h8⟩ := h4.exists
    exact ⟨δ₀, h8, h5.le, h6.le, h7⟩
  refine ⟨max K₅ (max K₆ 0), min (min r₅ r₆) (min (min r₁ r₂) r₃), δ₀, by positivity, hδ₀,
    fun r ⟨hr, hr₀⟩ δ₁ ⟨hδ₁, hδ₁₀⟩ X hX η₀ hJX f hf hfr c η hc δ X' hδ hX' => ?_⟩
  simp only [lt_min_iff] at hr₀
  obtain ⟨⟨hr5, hr6⟩, ⟨hr1, hr2⟩, hr3⟩ := hr₀
  have hδ5 : δ₁ ∈ Ioc 0 δ₅ := ⟨hδ₁, hδ₁₀.trans hδ₀5⟩
  have hδ6 : δ₁ ∈ Ioc 0 δ₆ := ⟨hδ₁, hδ₁₀.trans hδ₀6⟩
  have hstable := isStableStructure_of_isContactForm hα hJ
  have hJs : IsInvariantStructure (complexStructure α J) :=
    ⟨hstable.contDiffOn_chartStructure, complexStructure_apply_apply hstable⟩
  obtain ⟨r', hr', hfr'⟩ := hfr
  have hδn (n : ℕ) : 0 < δ n ∧ δ n ≤ δ₁ := (hX' n).1
  refine ⟨(h5 X hX δ₁ hδ5 η₀ hJX).of_le (le_max_left _ _) hr5.le, fun n => ?_, ?_,
    fun p ε' hp hε' => ?_, fun Q ε' hQ hQv hε' => ?_⟩
  · obtain ⟨η', h3⟩ := hJX.trans hΨ hd hX (hX' n).2.1 (hδn n).2 (fun i => hδ₁₀.trans_lt (hδ₀ρ i))
      (hX' n).2.2
    exact (h5 _ (hX' n).2.1 δ₁ hδ5 η' h3).of_le (le_max_left _ _) hr5.le
  · -- the bounds
    set K := max K₆ 0
    have hK : 0 ≤ K := le_max_right _ _
    have hmul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : K₆ * a ≤ K * b :=
      mul_le_mul (le_max_left _ _) hab ha hK
    refine ⟨fun n => K * δ n, fun z => K * heightWeight v c₆ z, by simpa using hδ.const_mul K,
      (memLp_heightWeight hα hn hJ hvs hvJ hv.isSurfaceField (fun p hp => ⟨_, _, hi p hp⟩)
        hc₆).const_mul K, fun p hp => by
        simpa using (tendsto_heightWeight hα hn hJ hvs hvJ (hi p hp) hc₆).const_mul K,
      fun z hz => ?_⟩
    have hw : 0 ≤ heightWeight v c₆ z := (Real.exp_pos _).le
    refine ⟨?_, fun n q hq => ?_⟩
    · have h3 := (h6 _ X hJs hX δ₁ hδ6 δ₁ ⟨hδ₁, le_rfl⟩ 0 η₀ (.inl rfl) hJX z hz 0 (by simpa)).1
      rw [(hasFDerivAt_graphTerm hα hJ hE hv hz).1, sub_zero, norm_zero, zero_add] at h3
      exact h3.trans (hmul (le_min hδ₁.le hw) (min_le_right _ _))
    · obtain ⟨h3, h4, -⟩ := h6 X _ hX (hX' n).2.1 δ₁ hδ6 (δ n) (hδn n) η₀ η (.inr hJX)
        (hX' n).2.2 z hz q (hq.trans hr6)
      have h7 : 0 ≤ min (δ n) (‖q‖ + heightWeight v c₆ z) := le_min (hδn n).1.le (by positivity)
      refine ⟨h3.trans (le_min (hmul h7 (min_le_left _ _)) ((hmul h7 (min_le_right _ _)).trans ?_)),
        fun P => (h4 P).trans ?_⟩
      · rw [mul_add]
        gcongr
        exact le_max_right _ _
      · exact mul_le_mul_of_nonneg_right (hmul (hδn n).1.le le_rfl) (norm_nonneg P)
  · -- the ends
    have hη : 0 ≤ η := by
      have h3 := (hX' 0).2.2.norm_sub_le (i p) (0, 0) 1 (by simpa using (hδn 0).1)
      rw [norm_one, mul_one] at h3
      exact (norm_nonneg _).trans h3
    obtain ⟨κ, hκ, h3⟩ := h7 p hp X hX (hJX.eq_zero (i p)) C (ε' / 2) (half_pos hε')
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hδ.eventually_lt_const hκ)
    refine ⟨κ, hκ, n₀, h3.mono fun z hz q hq => ?_⟩
    have h4 {X'' : M → ℝ × Space →L[ℝ] ℝ × Space} (hX'' : IsInvariantStructure X'') {s : ℝ}
        (hs : s ∈ Ioo 0 κ) (h : X'' = X ∨ IsTubeChange Ψ C η s X X'') (q' : ℂ × ℂ × ℂ) :
        ‖endTurn v p (σ p) (l p) z * fderiv ℝ (graphTerm α J X'' E v e Y z) q q' +
          framedLoop (m p * τ (i p)) (θ p) (u p) (normalTerm (tubeStructure X (Ψ (i p))))
            (endCoordinate v p (σ p) z).im q'.1‖ ≤ c * η * ‖q'.1‖ + ε' * ‖q'‖ := by
      refine (hz X'' hX'' s hs η hη h q hq q'.1 q'.2).trans (add_le_add ?_ ?_)
      · gcongr
        exact hc p hp
      · have h5 := norm_fst_le q'
        have h6 := norm_snd_le q'
        nlinarith
    rintro R'' (rfl | ⟨n, hn, rfl⟩) q'
    · exact h4 hX ⟨half_pos hκ, half_lt_self hκ⟩ (.inl rfl) q'
    · exact h4 (hX' n).2.1 ⟨(hδn n).1, hn₀ n hn⟩ (.inr (hX' n).2.2) q'
  · -- the area of thin tubes
    have hf0 (z : v.Domain) (hz : z ∈ v.interior) : ‖f z‖ ≤ r' :=
      (norm_fst_le (fieldJet Y f z)).trans (hfr' z hz)
    have h3 : {z ∈ v.interior | ∃ i t, ((constantMove α J E v e (f z)).map z).2 =
        Ψ i (t, 0)}.Countable :=
      h1 X hX (fun i t => hJX.eq_zero i t) f hf.contMDiffOn
        (fun z hz => ((hf0 z hz).trans_lt hr').trans hr1) ((h2 X hX.apply_apply f hf.contMDiffOn
          fun z hz => ((hf0 z hz).trans_lt hr').trans hr2).2 hf.operator_eq)
    obtain ⟨κ, hκ, h4⟩ := exists_volume_tubes_le hv.isSurfaceField hτ hΨ hF
      hf.contMDiffOn.continuousOn (fun z hz => ((hf0 z hz).trans_lt hr').trans hr3) h3 hQ hQv hε'
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hδ.eventually_lt_const hκ)
    refine ⟨min κ (r - r'), lt_min hκ (sub_pos.2 hr'), n₀, fun n hn => (measure_mono ?_).trans h4⟩
    rintro z ⟨hz, q, hq, hqR⟩
    refine ⟨hz, q.1, (norm_fst_le (q - fieldJet Y f z)).trans_lt (hq.trans_le (min_le_left _ _)),
      ?_⟩
    by_contra! h5
    have hzi := hQv hz
    have h7 : ‖q‖ < r := by
      have h8 := norm_le_norm_add_norm_sub' q (fieldJet Y f z)
      linarith [hfr' z hzi, hq.trans_le (min_le_right _ _)]
    refine hqR ((h6 X _ hX (hX' n).2.1 δ₁ hδ6 (δ n) (hδn n) η₀ η (.inr hJX)
      (hX' n).2.2 z hzi q (h7.trans hr6)).2.2 fun j => ?_)
    rintro ⟨x, hx, hxz⟩
    exact h5 j ⟨x, le_trans (α := ℝ) hx (hn₀ n hn).le, hxz⟩

end EmbeddedContact

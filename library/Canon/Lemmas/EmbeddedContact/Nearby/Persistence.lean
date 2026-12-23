/-
Near a regular holomorphic curve there is exactly one complex surface for changed structures.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FramedLoop
import Canon.Lemmas.EmbeddedContact.Nearby.GraphLimit
import Canon.Lemmas.EmbeddedContact.Nearby.OfficialSolution
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolutionPersists
import Canon.Lemmas.EmbeddedContact.Nearby.SelfChange

/-!
# Complex surfaces for changed structures

Near a regular holomorphic curve of index one we count the complex surfaces for almost complex
structures that are changed in thin tubes about closed orbits. If each change is small in the sense
that its tubes are thin enough, there is exactly one surface at each step.

## Main result

* `EmbeddedContact.exists_forall_isOnlySolution`: exactly one complex surface.
-/

universe u

open Complex EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Metric Set
open MeasureTheory FurtherProofs.InstantonKnot
open Manifold (IsLocalAddition)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} [CompactSpace v.Domain]
  [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {E : TangentBundle (𝓡 3) M → M} {ι : Type*} [Finite ι]
  {τ ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}

/-- **Exactly one complex surface** near a regular curve of index one, for all structures that are
reached by small changes in thin tubes about the closed orbits. The linearised equations are joined
by regular ones to that of the curve. -/
theorem exists_forall_isOnlySolution [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (h0 : ¬ IsOrbitCylinder α v) (hτ : ∀ i, 0 < τ i)
    (hΨ : ∀ i, IsContactTube α (τ i) (ρ i) (Ψ i) (H i))
    (hΨJ : ∀ i (t : ℝ) (w : ℂ), J (Ψ i (t, 0)) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I * w))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    {i : v.Domain → ι} {m : v.Domain → ℕ}
    (hi : ∀ p ∈ v.punctures, v.IsEnd α p (σ p) (range fun t => Ψ (i p) (t, 0)) (m p))
    {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hB0 : ∀ i t, B i (0, t) = hessian (H i) t)
    (hB' : ∀ i s, IsNondegenerateLoop (τ i) fun t => B i (s, t)) {θ : v.Domain → ℂ}
    (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior)
    (hR : IsRegularTerm hv.isSurfaceField θ fun z =>
      -(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) :
    ∃ (φ : v.Domain → ℝ) (w : v.Domain → ℝ → ℂ), (∀ p ∈ v.punctures, ContDiff ℝ ∞ (w p) ∧
        Function.Periodic (w p) 1 ∧ (∀ t, ‖w p t‖ = 1) ∧
        IsTubeEnd α J v σ e (Ψ (i p)) (m p * τ (i p)) (φ p) (w p) p ∧
        A p = framedLoop (m p * τ (i p)) (φ p) (w p) fun t => B (i p) (0, t)) ∧
      ∀ η₀ > 0, ∃ η₁ ∈ Ioc 0 η₀, ∃ η > 0, ∀ C : ℝ, ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀,
        ∃ P : List ℝ → (M → ℝ × Space →L[ℝ] ℝ × Space) → Prop, P [] (complexStructure α J) ∧
        (∀ L X, P L X → ∃ f,
          IsOnlySolution hv.isSurfaceField θ r (graphTerm α J X E v e Y) f ∧
          (∀ p ∈ v.punctures, Tendsto (fieldJet Y f) (𝓝[≠] p) (𝓝 0)) ∧
          IsRegularChain hv.isSurfaceField θ
            (fun p s => framedLoop (m p * τ (i p)) (φ p) (w p) fun t => B (i p) (s, t)) η₁
            (fun z => -(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) L
            fun z => fderiv ℝ (graphTerm α J X E v e Y z) (fieldJet Y f z)) ∧
        ∀ L X, IsInvariantStructure X → P L X → ∀ s ∈ Icc (0 : ℝ) 1,
          (∀ i t w, (fderiv ℝ (tubeStructure X (Ψ i)) (t, 0) (0, w) (0, 1, 0)).2.2 =
            B i (s, t) w) →
          ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X', IsInvariantStructure X' → IsTubeChange Ψ C η δ X X' →
            P (s :: L) X' := by
  obtain ⟨φ, w, hφ, h26⟩ := exists_forall_isThinLimit hα hn hJ hE hv h0 hτ hΨ hΨJ hd hi
  have hB0' (j : ι) : (fun t => B j (0, t)) = hessian (H j) := funext (hB0 j)
  set S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ := fun p s =>
    framedLoop (m p * τ (i p)) (φ p) (w p) fun t => B (i p) (s, t) with hSdef
  have hSA (p : v.Domain) (hp : p ∈ v.punctures) : S p 0 = A p := by
    rw [(hφ p hp).2.2.2.2, hSdef, ← hB0']
  have hS (p : v.Domain) (hp : p ∈ v.punctures) : Continuous (fun x : ℝ × ℝ => S p x.1 x.2) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsSymmetricLoop (S p s) ∧ IsNondegeneratePotential (S p s) := by
    obtain ⟨hw, hwp, hw1, -⟩ := hφ p hp
    refine ⟨?_, fun s hs => isNondegeneratePotential_framedLoop (hτ (i p)) (hB' (i p) s)
      (hi p hp).1 (φ p) hw hwp hw1⟩
    have h1 : Continuous fun x : ℝ × ℝ => w p x.2 := hw.continuous.comp continuous_snd
    have h2 : Continuous fun x : ℝ × ℝ => B (i p) (x.1, m p * τ (i p) * x.2 + φ p) :=
      (hB (i p)).continuous.comp (by fun_prop)
    have h3 : Continuous fun x : ℝ × ℝ => deriv (w p) x.2 :=
      (hw.continuous_deriv (by simp)).comp continuous_snd
    have h4 : Continuous fun x : ℝ × ℝ => conj (w p x.2) := continuous_conj.comp h1
    have h5 : Continuous fun x : ℝ × ℝ => w p x.2 • ContinuousLinearMap.id ℝ ℂ :=
      h1.smul continuous_const
    have h6 : Continuous fun x : ℝ × ℝ =>
        (I * conj (w p x.2) * deriv (w p) x.2) • ContinuousLinearMap.id ℝ ℂ :=
      ((continuous_const.mul h4).mul h3).smul continuous_const
    exact ((h4.smul (h2.clm_comp h5)).const_smul (m p * τ (i p))).add h6
  refine ⟨φ, w, fun p hp => ?_, fun η₀ hη₀ => ?_⟩
  · rw [hB0']
    exact hφ p hp
  obtain ⟨η₂, ε₂, hη₂, hε₂, h20⟩ :=
    exists_forall_eventually_isOnlySolution hv.isSurfaceField hS hθ hθs
  obtain ⟨η₃, ε₃, hη₃, hε₃, h13⟩ :=
    exists_forall_norm_fieldJet_le_of_isNearlyLinear hv.isSurfaceField hS
  obtain ⟨c, hc, hmc⟩ : ∃ c > 0, ∀ p ∈ v.punctures, m p * τ (i p) ≤ c := by
    obtain ⟨c, hc⟩ := (v.punctures.finite_toSet.image fun p => m p * τ (i p)).bddAbove
    exact ⟨max c 1, by positivity, fun p hp => (hc (mem_image_of_mem _ hp)).trans (le_max_left _ _)⟩
  obtain ⟨η₁, hη₁, hη₁0, hη₁2, hη₁3⟩ : ∃ η₁ > 0, η₁ ≤ η₀ ∧ η₁ ≤ η₂ ∧ η₁ ≤ η₃ :=
    ⟨min η₀ (min η₂ η₃), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨η₁, ⟨hη₁, hη₁0⟩, η₁ / (2 * c), by positivity, fun C => ?_⟩
  obtain ⟨C₁, δ₁, hδ₁, hself⟩ := exists_isTubeChange_self hα hJ hτ hΨ
  obtain ⟨ε, hε, hε2, hε3⟩ : ∃ ε > 0, ε ≤ ε₂ ∧ ε ≤ ε₃ :=
    ⟨min ε₂ ε₃, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K₅, r₅, δ₅, hr₅, hδ₅, h5⟩ :=
    exists_forall_isTameTerm hα hn hJ hE hv hτ hΨ (max C C₁) hε
  obtain ⟨K, r₆, δ₆, hr₆, hδ₆, h26⟩ := h26 (max C C₁) ε hε
  obtain ⟨r₇, hr₇, h23⟩ :=
    exists_forall_isOnlySolution_zero hα hn hJ hE hv hθ hθs hR (half_pos hη₁) hε
  refine ⟨min r₅ (min r₆ r₇), by positivity, fun r ⟨hr, hr₀⟩ => ?_⟩
  obtain ⟨r₁, hr₁, hr₁₀⟩ := exists_between hr₀
  simp only [lt_min_iff] at hr₁₀
  obtain ⟨hr5, hr6, hr7⟩ := hr₁₀
  obtain ⟨δ₀, hδ₀, hδ₀1, hδ₀5, hδ₀6, hδ₀ρ⟩ : ∃ δ₀ > 0, δ₀ ≤ δ₁ ∧ δ₀ ≤ δ₅ ∧ δ₀ ≤ δ₆ ∧
      ∀ i, δ₀ < ρ i := by
    have h3 {a : ℝ} (ha : 0 < a) : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < a :=
      nhdsWithin_le_nhds (Iio_mem_nhds ha)
    obtain ⟨δ₀, ⟨h4, h5, h6⟩, h7, h8⟩ := (((h3 hδ₁).and ((h3 hδ₅).and (h3 hδ₆))).and
      ((eventually_all.2 fun i => h3 (hΨ i).radius_pos).and self_mem_nhdsWithin)).exists
    exact ⟨δ₀, h8, h4.le, h5.le, h6.le, h7⟩
  have hmono {C C' η δ : ℝ} {X X' : M → ℝ × Space →L[ℝ] ℝ × Space} (hC : C ≤ C')
      (h : IsTubeChange Ψ C η δ X X') : IsTubeChange Ψ C' η δ X X' :=
    { h with norm_fderiv_le := fun i p hp => (h.norm_fderiv_le i p hp).trans hC }
  have hstable := isStableStructure_of_isContactForm hα hJ
  have hJs : IsInvariantStructure (complexStructure α J) :=
    ⟨hstable.contDiffOn_chartStructure, complexStructure_apply_apply hstable⟩
  obtain ⟨hsol, -⟩ := h23 r ⟨hr, hr₁.trans hr7⟩
  obtain ⟨-, hlin⟩ := h23 r₁ ⟨hr.trans hr₁, hr7⟩
  refine ⟨fun L X => IsInvariantStructure X ∧
      (∃ η', IsTubeChange Ψ (max C C₁) η' δ₀ (complexStructure α J) X) ∧
      ∃ f, IsOnlySolution hv.isSurfaceField θ r (graphTerm α J X E v e Y) f ∧
        (∃ η' < η₁, ∀ p ∈ v.punctures, ∀ κ > 0, ∃ N ∈ 𝓝[≠] p,
          IsNearlyLinear v σ l (S p) p N r₁ η' ε κ (graphTerm α J X E v e Y)) ∧
        IsRegularChain hv.isSurfaceField θ S η₁
          (fun z => -(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) L
          fun z => fderiv ℝ (graphTerm α J X E v e Y z) (fieldJet Y f z), ?_, ?_, ?_⟩
  · -- the first structure
    refine ⟨hJs, ⟨_, hmono (le_max_right _ _) (hself δ₀ hδ₀1)⟩, 0, hsol,
      ⟨η₁ / 2, half_lt_self hη₁, fun p hp κ hκ => hlin S p hp (hSA p hp) κ hκ⟩, fun z hz => ?_⟩
    have h1 : fieldJet Y 0 z = 0 := by
      have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (0 : v.Domain → ℂ) z = 0 := mfderiv_const
      rw [fieldJet, h2]
      rfl
    exact (congrArg (fderiv ℝ _) h1).trans (hasFDerivAt_graphTerm hα hJ hE hv hz).2.fderiv
  · -- limits at the punctures
    rintro L X ⟨hX, ⟨η', hJX⟩, f, hf, ⟨η'', hη'', hlin⟩, hL⟩
    refine ⟨f, hf, fun p hp => ?_, hL⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine Metric.tendsto_nhds.2 fun κ hκ => ?_
    obtain ⟨κ', hκ', h1⟩ := h13 K₅ r r₁ hr hr₁ (κ / 2) (half_pos hκ)
    obtain ⟨N, hN, h2⟩ := hlin p hp κ' hκ'
    obtain ⟨N', hN', h3⟩ := h1 p hp N hN
    obtain ⟨r', hr', hfr'⟩ := hf.exists_lt
    filter_upwards [hN'] with z hz
    have h4 := h3 _ (((h5 X hX δ₀ ⟨hδ₀, hδ₀5⟩ η' hJX).of_le le_rfl hr5.le).mono hε3)
      (h2.mono (hη''.le.trans hη₁3) hε3 le_rfl) f hf.toIsTermSolution
      (fun z hz => (hfr' z hz).trans hr'.le) z hz
    rw [dist_zero_right, norm_norm]
    exact h4.trans_lt (half_lt_self hκ)
  · -- small changes
    rintro L X hX ⟨-, ⟨η', hJX⟩, f, hf, hlin, hL⟩ s hs hBs
    by_contra hcon
    obtain ⟨δ, hδ, hcon⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 hcon).and_eventually (Ioc_mem_nhdsGT hδ₀))
    simp only [not_forall, exists_prop] at hcon
    choose hX' hδn using hcon
    choose X' hX' hXX' hP using hX'
    have hδ' : Tendsto δ atTop (𝓝 0) := hδ.mono_right nhdsWithin_le_nhds
    have h1 := h26 r₁ ⟨hr.trans hr₁, hr6⟩ δ₀ ⟨hδ₀, hδ₀6⟩ X hX η' hJX f hf.toIsTermSolution
      (hf.exists_lt.imp fun r' h => ⟨h.1.trans hr₁, h.2⟩) c (η₁ / (2 * c)) hmc δ X' hδ'
      fun n => ⟨hδn n, hX' n, hmono (le_max_left _ _) (hXX' n)⟩
    have h2 (j : ι) : normalTerm (tubeStructure X (Ψ j)) = fun t => B j (s, t) :=
      funext fun t => ContinuousLinearMap.ext fun w => hBs j t w
    simp only [h2] at h1
    have h3 : c * (η₁ / (2 * c)) < η₁ := by
      have h4 : c * (η₁ / (2 * c)) = η₁ / 2 := by field_simp
      exact h4.trans_lt (half_lt_self hη₁)
    obtain ⟨n, f', hf', hlin', hseg⟩ := (h20 hε2 h3 hη₁2 hr hr₁ (s := fun _ => s) (fun _ _ => hs)
      h1 hf hlin).exists
    exact hP n ⟨hX' n, hJX.trans hΨ hd hX (hX' n) (hδn n).2 hδ₀ρ (hmono (le_max_left _ _) (hXX' n)),
      f', hf', hlin', _, hL, hs, hseg⟩

end EmbeddedContact

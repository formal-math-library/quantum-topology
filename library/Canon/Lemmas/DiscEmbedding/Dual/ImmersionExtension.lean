/-
Immersed surfaces extending a given germ.
-/
import Canon.Lemmas.DiscEmbedding.ChartPart
import Canon.Lemmas.DiscEmbedding.GeneralPosition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Immersed surfaces extending a given germ

A continuous map of the plane into a manifold of dimension at least four which is a smooth
immersion near a closed set can be changed away from a neighbourhood of that set to a map which is
a smooth immersion near any given compact set.  The change is made in finitely many charts: a
smooth approximation, then a generic linear perturbation.

## Main results

* `DiscEmbedding.exists_immersion_extension`: the immersion;
  `DiscEmbedding.exists_immersion_extension_mapsTo`: keeping also a compact set in an open set.
-/

open Set Function Filter Metric MeasureTheory Module
open scoped Manifold ContDiff Topology Classical

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

variable {O : Set M} {y : M} {g : ℂ → M}

omit [FiniteDimensional ℝ EM] in
/-- A map read as `u` in the chart is smooth where `u` is. -/
private theorem contMDiffAt_of_chart {u : ℂ → EM} {x : ℂ}
    (hg : g =ᶠ[𝓝 x] fun z => (extChartAt I y).symm (u z)) (hu : ContDiffAt ℝ ∞ u x)
    (hx : u x ∈ interior ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' O)) :
    ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g x :=
  (((contMDiffOn_extChartAt_symm y).contMDiffAt (mem_interior_iff_mem_nhds.1
    (interior_mono inter_subset_left hx))).comp x hu.contMDiffAt).congr_of_eventuallyEq hg

/-- The change of `g` which reads in the chart on the closed ball as `u`. -/
private def chartPatch (I : ModelWithCorners ℝ EM HM) (y : M) (g : ℂ → M) (c : ℂ) (R : ℝ)
    (u : ℂ → EM) : ℂ → M :=
  (closedBall c R).piecewise (fun x => (extChartAt I y).symm (u x)) g

variable {c : ℂ} {R : ℝ} {u : ℂ → EM}

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
/-- Where the reading is unchanged the patch is the map. -/
private theorem chartPatch_eq (hg : MapsTo g (closedBall c R) (chartPart I O y)) {x : ℂ}
    (hx : x ∈ closedBall c R → u x = extChartAt I y (g x)) : chartPatch I y g c R u x = g x := by
  by_cases h : x ∈ closedBall c R
  · rw [chartPatch, piecewise_eq_of_mem _ _ _ h, hx h, (extChartAt I y).left_inv (hg h).1]
  · rw [chartPatch, piecewise_eq_of_notMem _ _ _ h]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ EM] in
/-- A patch with small reading: continuous, into `O`, and keeping the other charts. -/
private theorem eventually_patch {ι : Type*} [Finite ι] {W : ι → Set M} {K : ι → Set ℂ}
    (hW : ∀ i, IsOpen (W i)) (hK : ∀ i, IsCompact (K i)) (hgW : ∀ i, MapsTo g (K i) (W i))
    (hg : Continuous g) (hgc : MapsTo g (closedBall c R) (chartPart I O y)) :
    ∃ η > 0, ∀ (u : ℂ → EM) (r : ℝ), r < R → ContinuousOn u (closedBall c R) →
      (∀ x ∈ closedBall c R, dist (u x) (extChartAt I y (g x)) < η) →
      (∀ x ∈ closedBall c R, x ∉ closedBall c r → u x = extChartAt I y (g x)) →
      Continuous (chartPatch I y g c R u) ∧
      (∀ x ∈ closedBall c R,
        u x ∈ interior ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' O)) ∧
      (MapsTo g univ O → MapsTo (chartPatch I y g c R u) univ O) ∧
      ∀ i, MapsTo (chartPatch I y g c R u) (K i) (W i) := by
  set φ := extChartAt I y
  set T := interior (φ.target ∩ φ.symm ⁻¹' O)
  have hφg : ContinuousOn (fun x => φ (g x)) (closedBall c R) :=
    (continuousOn_extChartAt y).comp hg.continuousOn fun x hx => (hgc hx).1
  have hsymm : ∀ e ∈ T, ContinuousAt φ.symm e := fun e he =>
    (continuousOn_extChartAt_symm y).continuousAt
      (mem_interior_iff_mem_nhds.1 (interior_mono inter_subset_left he))
  obtain ⟨η₀, hη₀, hT⟩ := ((isCompact_closedBall c R).image_of_continuousOn
    hφg).exists_thickening_subset_open isOpen_interior (image_subset_iff.2 fun x hx => (hgc hx).2)
  have hi : ∀ i, ∃ η > 0, ∀ x ∈ K i ∩ closedBall c R, ∀ e, dist e (φ (g x)) < η →
      e ∈ T ∧ φ.symm e ∈ W i := by
    intro i
    set S := (fun x => φ (g x)) '' (K i ∩ closedBall c R)
    have hS : IsCompact S :=
      ((hK i).inter_right isClosed_closedBall).image_of_continuousOn (hφg.mono inter_subset_right)
    have hsub : S ⊆ T ∩ φ.symm ⁻¹' W i := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(hgc hx.2).2, by rw [mem_preimage, φ.left_inv (hgc hx.2).1]; exact hgW i hx.1⟩
    obtain ⟨η, hη, hη'⟩ := hS.exists_thickening_subset_open
      (ContinuousOn.isOpen_inter_preimage (fun e he => (hsymm e he).continuousWithinAt)
        isOpen_interior (hW i)) hsub
    exact ⟨η, hη, fun x hx e he => hη' (mem_thickening_iff.2 ⟨_, ⟨x, hx, rfl⟩, he⟩)⟩
  choose η hη hη' using hi
  obtain ⟨η₁, hη₁, hη₁'⟩ : ∃ η₁ > 0, ∀ i, η₁ ≤ η i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min η
      exact ⟨η i, hη i, hi⟩
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun u r hr hu hclose hout => ?_⟩
  have huT : ∀ x ∈ closedBall c R, u x ∈ T := fun x hx =>
    hT (mem_thickening_iff.2 ⟨_, ⟨x, hx, rfl⟩, (hclose x hx).trans_le (min_le_left _ _)⟩)
  refine ⟨?_, huT, fun hgO x _ => ?_, fun i x hx => ?_⟩
  · refine continuous_piecewise (fun x hx => ?_) ?_ hg.continuousOn
    · have hxs : dist x c = R := frontier_closedBall_subset_sphere hx
      have hxb : x ∈ closedBall c R := sphere_subset_closedBall hxs
      show φ.symm (u x) = g x
      rw [hout x hxb (by rw [mem_closedBall, hxs]; linarith), φ.left_inv (hgc hxb).1]
    · rw [isClosed_closedBall.closure_eq]
      exact fun x hx => (hsymm _ (huT x hx)).comp_continuousWithinAt (hu x hx)
  · by_cases h : x ∈ closedBall c R
    · rw [chartPatch, piecewise_eq_of_mem _ _ _ h]; exact (symm_mem_chartPart (huT x h)).2
    · rw [chartPatch, piecewise_eq_of_notMem _ _ _ h]; exact hgO (mem_univ x)
  · by_cases h : x ∈ closedBall c R
    · rw [chartPatch, piecewise_eq_of_mem _ _ _ h]
      exact (hη' i x ⟨hx, h⟩ _
        ((hclose x h).trans_le ((min_le_right _ _).trans (hη₁' i)))).2
    · rw [chartPatch, piecewise_eq_of_notMem _ _ _ h]; exact hgW i hx

omit [FiniteDimensional ℝ EM] in
/-- The patch is as smooth as its reading, and smooth where it is the smooth map. -/
private theorem contMDiffAt_patch {r : ℝ} (hr : r < R)
    (hgc : MapsTo g (closedBall c R) (chartPart I O y)) (hu : ∀ x ∈ closedBall c R,
      u x ∈ interior ((extChartAt I y).target ∩ (extChartAt I y).symm ⁻¹' O))
    (hout : ∀ x ∈ closedBall c R, x ∉ closedBall c r → u x = extChartAt I y (g x)) {x : ℂ}
    (hux : x ∈ closedBall c r → ContDiffAt ℝ ∞ u x)
    (hgx : x ∉ closedBall c r → ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g x) :
    ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (chartPatch I y g c R u) x := by
  by_cases hx : x ∈ closedBall c r
  · have hxR : x ∈ closedBall c R := closedBall_subset_closedBall hr.le hx
    refine contMDiffAt_of_chart (y := y) ?_ (hux hx) (hu x hxR)
    filter_upwards [closedBall_mem_nhds_of_mem
      (show x ∈ ball c R from (mem_closedBall.1 hx).trans_lt hr)] with z hz
    rw [chartPatch, piecewise_eq_of_mem _ _ _ hz]
  · refine (hgx hx).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
    exact chartPatch_eq hgc fun h => hout z h hz

/-- One chart: the map becomes a smooth immersion near a smaller ball, keeping what it was. -/
private theorem exists_step {ι : Type*} [Finite ι] {W : ι → Set M} {K : ι → Set ℂ}
    (hW : ∀ i, IsOpen (W i)) (hK : ∀ i, IsCompact (K i)) (hdim : 4 ≤ finrank ℝ EM)
    (hR : 0 < R) (hg : Continuous g) (hgO : MapsTo g univ O) (hgW : ∀ i, MapsTo g (K i) (W i))
    (hgc : MapsTo g (closedBall c R) (chartPart I O y)) {V : Set ℂ} (hV : IsOpen V)
    (hgV : ∀ x ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g x ∧ Injective (mfderiv 𝓘(ℝ, ℂ) I g x))
    {L : Set ℂ} (hL : IsClosed L) (hLV : L ⊆ V) :
    ∃ (g' : ℂ → M) (V' : Set ℂ), Continuous g' ∧ MapsTo g' univ O ∧
      (∀ i, MapsTo g' (K i) (W i)) ∧ (∀ x ∉ closedBall c R, g' x = g x) ∧ IsOpen V' ∧ L ⊆ V' ∧
      closedBall c (R / 4) ⊆ V' ∧
      ∀ x ∈ V', ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g' x ∧ Injective (mfderiv 𝓘(ℝ, ℂ) I g' x) := by
  obtain ⟨V₁, hV₁, hLV₁, hV₁V⟩ := normal_exists_closure_subset hL hV hLV
  obtain ⟨V₂, hV₂, hLV₂, hV₂V₁⟩ := normal_exists_closure_subset hL hV₁ hLV₁
  set φ := extChartAt I y
  have hgφ : ∀ x ∈ V, g x ∈ φ.source → ContDiffAt ℝ ∞ (fun z => φ (g z)) x := fun x hx hxs => by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hxs)).comp x (hgV x hx).1
  have hφg : ContinuousOn (fun x => φ (g x)) (closedBall c R) :=
    (continuousOn_extChartAt y).comp hg.continuousOn fun x hx => (hgc hx).1
  -- the reading cut off, on all of the plane
  let ρ : ContDiffBump c := ⟨15 / 16 * R, 31 / 32 * R, by positivity, by linarith⟩
  set ũ : ℂ → EM := fun x => ρ x • φ (g x) with hũ
  have hρ0 : ∀ {x}, x ∉ closedBall c (31 / 32 * R) → ∀ᶠ z in 𝓝 x, ũ z = 0 := fun {x} hx => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
    have : ρ z = 0 := ρ.zero_of_le_dist (not_le.1 fun h => hz (mem_closedBall.2 h)).le
    simp [hũ, this]
  have hRsub : ∀ {a : ℝ}, a ≤ R → closedBall c a ⊆ closedBall c R :=
    fun h => closedBall_subset_closedBall h
  have hũc : Continuous ũ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ closedBall c (31 / 32 * R)
    · exact ρ.continuous.continuousAt.smul (hφg.continuousAt (closedBall_mem_nhds_of_mem
        (show x ∈ ball c R from (mem_closedBall.1 hx).trans_lt (by linarith))))
    · exact continuousAt_const.congr ((hρ0 hx).mono fun z hz => hz.symm)
  have hũV : ContDiffOn ℝ ∞ ũ V := fun x hx => ContDiffAt.contDiffWithinAt <| by
    by_cases hx' : x ∈ closedBall c (31 / 32 * R)
    · exact ρ.contDiff.contDiffAt.smul (hgφ x hx (hgc (hRsub (by linarith) hx')).1)
    · exact contDiffAt_const.congr_of_eventuallyEq (hρ0 hx')
  -- a smooth approximation
  obtain ⟨η, hη, hpatch⟩ := eventually_patch hW hK hgW hg hgc
  obtain ⟨w, hw, hwc, hwS, -⟩ := hũc.exists_contDiff_approx_and_eqOn (⊤ : ℕ∞) continuous_const
    (fun _ => hη) isClosed_closure (hV.mem_nhdsSet.2 hV₁V) hũV
  let lam : ContDiffBump c := ⟨3 / 4 * R, 7 / 8 * R, by positivity, by linarith⟩
  have hρ1 : ∀ x ∈ closedBall c (7 / 8 * R), ũ x = φ (g x) := fun x hx => by
    simp only [hũ, ρ.one_of_mem_closedBall
      (closedBall_subset_closedBall (show 7 / 8 * R ≤ 15 / 16 * R by linarith) hx), one_smul]
  set u : ℂ → EM := fun x => φ (g x) + lam x • (w x - φ (g x)) with hu
  have huout : ∀ x ∈ closedBall c R, x ∉ closedBall c (7 / 8 * R) → u x = φ (g x) :=
    fun x _ hx => by
      have : lam x = 0 := lam.zero_of_le_dist (not_le.1 fun h => hx (mem_closedBall.2 h)).le
      simp [hu, this]
  have huclose : ∀ x ∈ closedBall c R, dist (u x) (φ (g x)) < η := fun x hx => by
    by_cases h : x ∈ closedBall c (7 / 8 * R)
    · rw [dist_eq_norm, hu, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg lam.nonneg]
      refine (mul_le_of_le_one_left (norm_nonneg _) lam.le_one).trans_lt ?_
      rw [← hρ1 x h, ← dist_eq_norm]
      exact hwc x
    · rw [huout x hx h, dist_self]; exact hη
  obtain ⟨hg₁c, hu₁T, hg₁O, hg₁W⟩ := hpatch u (7 / 8 * R) (by linarith)
    (hφg.add (lam.continuous.continuousOn.smul (hw.continuous.continuousOn.sub hφg))) huclose huout
  set g₁ := chartPatch I y g c R u
  have hg₁eq : ∀ x ∈ closure V₁, g₁ x = g x := fun x hx => chartPatch_eq hgc fun h => by
    by_cases h' : x ∈ closedBall c (7 / 8 * R)
    · show φ (g x) + lam x • (w x - φ (g x)) = φ (g x)
      rw [hwS hx, hρ1 x h', sub_self, smul_zero, add_zero]
    · exact huout x h h'
  have hu1 : ∀ x ∈ ball c (3 / 4 * R), u =ᶠ[𝓝 x] w := fun x hx => by
    filter_upwards [lam.eventuallyEq_one_of_mem_ball hx] with z hz
    simp only [hu, hz, Pi.one_apply, one_smul, add_sub_cancel]
  have hgc₁ : MapsTo g₁ (closedBall c R) (chartPart I O y) := fun x hx => by
    show chartPatch I y g c R u x ∈ _
    rw [chartPatch, piecewise_eq_of_mem _ _ _ hx]
    exact (symm_mem_chartPart (hu₁T x hx)).1
  have hφg₁ : ∀ x ∈ closedBall c R, φ (g₁ x) = u x := fun x hx => by
    show φ (chartPatch I y g c R u x) = u x
    rw [chartPatch, piecewise_eq_of_mem _ _ _ hx]
    exact φ.right_inv (interior_subset (hu₁T x hx)).1
  have hball : ∀ {x a}, x ∈ closedBall c a → a < R → ball c R ∈ 𝓝 x := fun hx h =>
    isOpen_ball.mem_nhds ((mem_closedBall.1 hx).trans_lt h)
  have hg₁sm : ∀ x ∈ ball c (3 / 4 * R), ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g₁ x := fun x hx => by
    refine contMDiffAt_patch (by linarith) hgc hu₁T huout
      (fun _ => hw.contDiffAt.congr_of_eventuallyEq (hu1 x hx)) fun h => ?_
    exact absurd (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)) h
  have hg₁imm : ∀ x ∈ V₁,
      ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g₁ x ∧ Injective (mfderiv 𝓘(ℝ, ℂ) I g₁ x) := fun x hx => by
    have he : g₁ =ᶠ[𝓝 x] g :=
      eventually_of_mem (hV₁.mem_nhds hx) fun z hz => hg₁eq z (subset_closure hz)
    have hgx := hgV x (hV₁V (subset_closure hx))
    exact ⟨hgx.1.congr_of_eventuallyEq he, by rw [he.mfderiv_eq]; exact hgx.2⟩
  -- a generic linear perturbation
  obtain ⟨η', hη', hpatch'⟩ := eventually_patch hW hK hg₁W hg₁c hgc₁
  let χ : ContDiffBump c := ⟨R / 2, 5 / 8 * R, by positivity, by linarith⟩
  let σ : ContDiffBump c := ⟨21 / 32 * R, 11 / 16 * R, by positivity, by linarith⟩
  set eL : ℂ ≃L[ℝ] (Fin 2 → ℝ) := Complex.basisOneI.equivFunL with heL
  set e : ℂ →L[ℝ] (Fin 2 → ℝ) := (eL : ℂ →L[ℝ] (Fin 2 → ℝ)) with he
  set e' : (Fin 2 → ℝ) →L[ℝ] ℂ := (eL.symm : (Fin 2 → ℝ) →L[ℝ] ℂ) with he'
  have hee : ∀ x, e' (e x) = x := fun x => eL.symm_apply_apply x
  have heinj : Injective e := eL.injective
  set F : (Fin 2 → EM) → ℂ → EM :=
    fun A x => u x + χ x • ∑ j, e x j • A j with hF
  have hFout : ∀ A, ∀ x ∈ closedBall c R, x ∉ closedBall c (5 / 8 * R) → F A x = φ (g₁ x) :=
    fun A x hx h => by
      have : χ x = 0 := χ.zero_of_le_dist (not_le.1 fun h' => h (mem_closedBall.2 h')).le
      simp [hF, this, hφg₁ x hx]
  have hFsm : ∀ A, ∀ x ∈ ball c (3 / 4 * R), ContDiffAt ℝ ∞ (F A) x := fun A x hx =>
    (hw.contDiffAt.congr_of_eventuallyEq (hu1 x hx)).add (χ.contDiff.contDiffAt.smul
      (ContDiffAt.sum fun j _ => ((contDiff_pi.1 e.contDiff j).contDiffAt).smul contDiffAt_const))
  let : MeasurableSpace (Fin 2 → EM) := borel _
  have : BorelSpace (Fin 2 → EM) := ⟨rfl⟩
  -- small perturbations keep the immersion on `closure V₂` and the charts
  have hC : IsCompact (closure V₂ ∩ closedBall c (5 / 8 * R)) :=
    (isCompact_closedBall _ _).inter_left isClosed_closure
  have hsmall₁ : ∀ᶠ A in 𝓝 (0 : Fin 2 → EM),
      ∀ x ∈ closure V₂ ∩ closedBall c (5 / 8 * R), Injective (fderiv ℝ (F A) x) := by
    refine hC.eventually_forall_of_forall_eventually fun x hx => ?_
    have hxb : x ∈ ball c (3 / 4 * R) := (mem_closedBall.1 hx.2).trans_lt (by linarith)
    have hΦ : ContDiffOn ℝ 1 (uncurry F) (univ ×ˢ ball c (3 / 4 * R)) := by
      rintro ⟨A, z⟩ ⟨-, hz⟩
      refine ContDiffAt.contDiffWithinAt ?_
      show ContDiffAt ℝ 1 (fun p : (Fin 2 → EM) × ℂ => u p.2 + χ p.2 • ∑ j, e p.2 j • p.1 j) (A, z)
      exact (((hw.contDiffAt.congr_of_eventuallyEq (hu1 z hz)).of_le (by simp)).comp (A, z)
        contDiffAt_snd).add ((χ.contDiff.contDiffAt.comp (A, z) contDiffAt_snd).smul
          (ContDiffAt.sum fun j _ => ((contDiff_pi.1 e.contDiff j).contDiffAt.comp (A, z)
            contDiffAt_snd).smul ((contDiff_apply ℝ EM j).contDiffAt.comp (A, z) contDiffAt_fst)))
    have hopen : IsOpen ((univ : Set (Fin 2 → EM)) ×ˢ ball c (3 / 4 * R)) :=
      isOpen_univ.prod isOpen_ball
    have hcont : ContinuousAt (fun p : (Fin 2 → EM) × ℂ => fderiv ℝ (F p.1) p.2) (0, x) := by
      refine (((hΦ.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_comp continuousOn_const
        ).continuousAt (hopen.mem_nhds ⟨mem_univ _, hxb⟩)).congr (f :=
        fun p => (fderiv ℝ (uncurry F) p).comp (ContinuousLinearMap.inr ℝ (Fin 2 → EM) ℂ)) ?_
      filter_upwards [hopen.mem_nhds (show ((0 : Fin 2 → EM), x) ∈ _ from ⟨mem_univ _, hxb⟩)]
        with p hp
      exact ((((hΦ.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hp)).hasFDerivAt.comp
        (f := fun z => (p.1, z)) p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv).symm
    have h0 : Injective (fderiv ℝ (F 0) x) := by
      have hF0 : F 0 = u := by ext z; simp [hF]
      rw [hF0, ← injective_mfderiv_iff_chart (g := g₁) (y := y)
        (hgc₁ (hRsub (by linarith) hx.2)).1 (hg₁sm x hxb)
        (eventually_of_mem (hball hx.2 (by linarith)) fun z hz =>
          hφg₁ z (ball_subset_closedBall hz))]
      exact (hg₁imm x (hV₂V₁ hx.1)).2
    exact hcont.eventually_mem (ContinuousLinearMap.isOpen_injective.mem_nhds h0)
  have hsmall₂ : ∀ᶠ A in 𝓝 (0 : Fin 2 → EM),
      ∀ x ∈ closedBall c R, ‖χ x • ∑ j, e x j • A j‖ < η' := by
    refine (isCompact_closedBall c R).eventually_forall_of_forall_eventually fun x _ => ?_
    have hcont : Continuous fun p : (Fin 2 → EM) × ℂ => ‖χ p.2 • ∑ j, e p.2 j • p.1 j‖ :=
      ((χ.continuous.comp continuous_snd).smul (continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp (e.continuous.comp continuous_snd)).smul
          ((continuous_apply j).comp continuous_fst))).norm
    exact hcont.continuousAt.eventually_lt_const (by simpa using hη')
  -- almost every perturbation is an immersion on the small ball
  have hσw : ContDiff ℝ 2 fun p : Fin 2 → ℝ => σ (e' p) • w (e' p) :=
    ((σ.contDiff.smul hw).of_le (WithTop.coe_le_coe.2 le_top)).comp e'.contDiff
  have hae := ae_injective_fderiv_perturb (k := 1) (Measure.addHaar : Measure (Fin 2 → EM))
    hσw (by simpa using hdim)
  obtain ⟨A, ⟨hA₁, hA₂⟩, hA⟩ := mem_closure_iff_nhds.1 ((Measure.dense_of_ae hae) 0) _
    (hsmall₁.and hsmall₂)
  obtain ⟨hg₂c, hu₂T, hg₂O, hg₂W⟩ := hpatch' (F A) (5 / 8 * R) (by linarith)
    (((hφg.add (lam.continuous.continuousOn.smul (hw.continuous.continuousOn.sub hφg)))).add
      (χ.continuous.smul (continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp e.continuous).smul continuous_const)).continuousOn)
    (fun x hx => by
      rw [dist_eq_norm, hφg₁ x hx, hF, add_sub_cancel_left]
      exact hA₂ x hx)
    (hFout A)
  set g₂ := chartPatch I y g₁ c R (F A) with hg₂
  have hsm : ∀ x, x ∈ V₂ ∨ x ∈ ball c (R / 2) → ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g₂ x := fun x hx => by
    refine contMDiffAt_patch (by linarith) hgc₁ hu₂T (hFout A)
      (fun h => hFsm A x ((mem_closedBall.1 h).trans_lt (by linarith))) fun h => ?_
    rcases hx with hx | hx
    · exact (hg₁imm x (hV₂V₁ (subset_closure hx))).1
    · exact absurd (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)) h
  have hread : ∀ x ∈ closedBall c (5 / 8 * R), (g₂ x ∈ φ.source) ∧
      (fun z => φ (g₂ z)) =ᶠ[𝓝 x] F A := fun x hx => by
    refine ⟨?_, eventually_of_mem (hball hx (by linarith)) fun z hz => ?_⟩
    · rw [hg₂, chartPatch, piecewise_eq_of_mem _ _ _ (hRsub (by linarith) hx)]
      exact (symm_mem_chartPart (hu₂T x (hRsub (by linarith) hx))).1.1
    · show φ (g₂ z) = F A z
      rw [hg₂, chartPatch, piecewise_eq_of_mem _ _ _ (ball_subset_closedBall hz)]
      exact φ.right_inv (interior_subset (hu₂T z (ball_subset_closedBall hz))).1
  refine ⟨g₂, V₂ ∪ ball c (R / 2), hg₂c, hg₂O (hg₁O hgO), hg₂W, fun x hx => ?_,
    hV₂.union isOpen_ball, hLV₂.trans subset_union_left,
    (closedBall_subset_ball (by linarith)).trans subset_union_right, fun x hx => ⟨hsm x hx, ?_⟩⟩
  · rw [hg₂, chartPatch, piecewise_eq_of_notMem _ _ _ hx]
    show chartPatch I y g c R u x = g x
    rw [chartPatch, piecewise_eq_of_notMem _ _ _ hx]
  by_cases h : x ∈ ball c (R / 2)
  · have hx' : x ∈ closedBall c (5 / 8 * R) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall h)
    rw [injective_mfderiv_iff_chart (hread x hx').1 (hsm x hx) (hread x hx').2]
    have hloc : F A =ᶠ[𝓝 x] fun z => perturb (fun p => σ (e' p) • w (e' p)) A (e z) := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball h,
        σ.eventuallyEq_one_of_mem_ball (show x ∈ ball c (21 / 32 * R) from
          ball_subset_ball (by linarith) h),
        hu1 x (ball_subset_ball (by linarith) h)] with z h1 h2 h3
      simp only [hF, perturb, hee, h1, h2, h3, Pi.one_apply, one_smul]
    have hd : DifferentiableAt ℝ (perturb (fun p => σ (e' p) • w (e' p)) A) (e x) :=
      (hasFDerivAt_perturb (hσw.differentiable (by simp) _) A).differentiableAt
    rw [hloc.fderiv_eq, show (fun z => perturb (fun p => σ (e' p) • w (e' p)) A (e z)) =
      perturb (fun p => σ (e' p) • w (e' p)) A ∘ e from rfl,
      (hd.hasFDerivAt.comp x e.hasFDerivAt).fderiv]
    exact (hA (e x)).comp heinj
  · have hxV : x ∈ V₂ := hx.resolve_right h
    by_cases h5 : x ∈ closedBall c (5 / 8 * R)
    · rw [injective_mfderiv_iff_chart (hread x h5).1 (hsm x hx) (hread x h5).2]
      exact hA₁ x ⟨subset_closure hxV, h5⟩
    · have he : g₂ =ᶠ[𝓝 x] g₁ :=
        eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds h5) fun z hz =>
          chartPatch_eq hgc₁ fun hzR => hFout A z hzR hz
      rw [he.mfderiv_eq]
      exact (hg₁imm x (hV₂V₁ (subset_closure hxV))).2

/-- **Immersions extending a germ.** A continuous map of the plane into an open set of interior
points of a manifold of dimension at least four, which is a smooth immersion on an open
neighbourhood of a closed set, has a change away from a neighbourhood of that set, still into the
open set, which is a smooth immersion near a given compact set. The change keeps a given compact
set `K₀` in a given open set `W₀`. -/
theorem exists_immersion_extension_mapsTo (hdim : 4 ≤ finrank ℝ EM) {f : ℂ → M} (hf : Continuous f)
    {O : Set M} (hO : IsOpen O) (hOint : O ⊆ I.interior M) (hfO : ∀ x, f x ∈ O)
    {E U : Set ℂ} (hE : IsClosed E) (hU : IsOpen U) (hEU : E ⊆ U)
    (hsm : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ f x ∧ Injective (mfderiv 𝓘(ℝ, ℂ) I f x))
    {K : Set ℂ} (hK : IsCompact K) {K₀ : Set ℂ} (hK₀ : IsCompact K₀) {W₀ : Set M}
    (hW₀ : IsOpen W₀) (hfK₀ : MapsTo f K₀ W₀) :
    ∃ g : ℂ → M, Continuous g ∧ (∀ x, g x ∈ O) ∧ MapsTo g K₀ W₀ ∧ (∀ᶠ x in 𝓝ˢ E, g x = f x) ∧
      ∀ᶠ x in 𝓝ˢ (E ∪ K), ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g x ∧ Injective (mfderiv 𝓘(ℝ, ℂ) I g x) := by
  obtain ⟨U₁, hU₁, hEU₁, hU₁U⟩ := normal_exists_closure_subset hE hU hEU
  obtain ⟨U₂, hU₂, hEU₂, hU₂U₁⟩ := normal_exists_closure_subset hE hU₁ hEU₁
  -- small balls off `closure U₂`, each in one chart
  have hrad : ∀ x ∈ K \ U₁, ∃ R > 0, Disjoint (closedBall x R) (closure U₂) ∧
      MapsTo f (closedBall x R) (chartPart I O (f x)) := fun x hx => by
    have h1 : f ⁻¹' chartPart I O (f x) ∩ (closure U₂)ᶜ ∈ 𝓝 x :=
      inter_mem (hf.continuousAt.preimage_mem_nhds ((isOpen_chartPart O _).mem_nhds
        (mem_chartPart hO (hOint (hfO x)) (hfO x))))
        (isClosed_closure.isOpen_compl.mem_nhds fun h => hx.2 (hU₂U₁ h))
    obtain ⟨R, hR, hsub⟩ := nhds_basis_closedBall.mem_iff.1 h1
    exact ⟨R, hR, disjoint_left.2 fun z hz hz' => (hsub hz).2 hz', fun z hz => (hsub hz).1⟩
  choose! R hR hdis hchart using hrad
  obtain ⟨t, htK, hcov⟩ := (hK.diff hU₁).elim_nhds_subcover (fun x => closedBall x (R x / 4))
    fun x hx => closedBall_mem_nhds x (by linarith [hR x hx])
  suffices h : ∀ s, s ⊆ t → ∃ (g : ℂ → M) (V : Set ℂ), Continuous g ∧ MapsTo g univ O ∧
      (∀ i : t, MapsTo g (closedBall (i : ℂ) (R i)) (chartPart I O (f i))) ∧ MapsTo g K₀ W₀ ∧
      EqOn g f (closure U₂) ∧ IsOpen V ∧
      closure U₁ ∪ (⋃ x ∈ s, closedBall x (R x / 4)) ⊆ V ∧
      ∀ x ∈ V, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g x ∧ Injective (mfderiv 𝓘(ℝ, ℂ) I g x) by
    obtain ⟨g, V, hg, hgO, -, hg₀, hgf, hV, hsub, himm⟩ := h t Subset.rfl
    refine ⟨g, hg, fun x => hgO (mem_univ x), hg₀, ?_,
      eventually_of_mem (hV.mem_nhdsSet.2 ?_) himm⟩
    · exact eventually_of_mem (hU₂.mem_nhdsSet.2 hEU₂) fun x hx => hgf (subset_closure hx)
    · refine union_subset (fun x hx => hsub (.inl (subset_closure (hEU₁ hx)))) fun x hx => ?_
      by_cases h : x ∈ U₁
      · exact hsub (.inl (subset_closure h))
      · exact hsub (.inr (hcov ⟨hx, h⟩))
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact fun _ => ⟨f, U, hf, fun x _ => hfO x, fun i => hchart _ (htK _ i.2), hfK₀,
      fun _ _ => rfl, hU,
      by simpa using hU₁U, hsm⟩
  | insert x s hxs ih =>
    intro hsub
    obtain ⟨g, V, hg, hgO, hgW, hg₀, hgf, hV, hVsub, himm⟩ := ih ((Finset.subset_insert _ _).trans hsub)
    have hxt : x ∈ t := hsub (Finset.mem_insert_self _ _)
    obtain ⟨g', V', hg', hg'O, hg'W, hout, hV', hLV', hball', himm'⟩ := exists_step
      (W := fun o : Option t => o.elim W₀ fun i => chartPart I O (f i))
      (K := fun o : Option t => o.elim K₀ fun i => closedBall (i : ℂ) (R i))
      (Option.rec hW₀ fun i => isOpen_chartPart O _)
      (Option.rec hK₀ fun i => isCompact_closedBall _ _) hdim
      (hR x (htK x hxt)) hg hgO (Option.rec hg₀ fun i => hgW i) (hgW ⟨x, hxt⟩) hV himm
      (isClosed_closure.union (isClosed_biUnion_finset fun z _ => isClosed_closedBall)) hVsub
    refine ⟨g', V', hg', hg'O, fun i => hg'W (some i), hg'W none, fun z hz => ?_, hV', ?_, himm'⟩
    · rw [hout z fun h => (hdis x (htK x hxt)).le_bot ⟨h, hz⟩, hgf hz]
    · rw [Finset.set_biUnion_insert, ← union_assoc, union_comm (closure U₁), union_assoc]
      exact union_subset hball' hLV'

/-- **Immersions extending a germ**, with no constraint. -/
theorem exists_immersion_extension (hdim : 4 ≤ finrank ℝ EM) {f : ℂ → M} (hf : Continuous f)
    {O : Set M} (hO : IsOpen O) (hOint : O ⊆ I.interior M) (hfO : ∀ x, f x ∈ O)
    {E U : Set ℂ} (hE : IsClosed E) (hU : IsOpen U) (hEU : E ⊆ U)
    (hsm : ∀ x ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ f x ∧ Injective (mfderiv 𝓘(ℝ, ℂ) I f x))
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ g : ℂ → M, Continuous g ∧ (∀ x, g x ∈ O) ∧ (∀ᶠ x in 𝓝ˢ E, g x = f x) ∧
      ∀ᶠ x in 𝓝ˢ (E ∪ K), ContMDiffAt 𝓘(ℝ, ℂ) I ∞ g x ∧ Injective (mfderiv 𝓘(ℝ, ℂ) I g x) := by
  obtain ⟨g, hg, hgO, -, h⟩ := exists_immersion_extension_mapsTo hdim hf hO hOint hfO hE hU hEU
    hsm hK isCompact_empty isOpen_empty (mapsTo_empty f ∅)
  exact ⟨g, hg, hgO, h⟩

end DiscEmbedding

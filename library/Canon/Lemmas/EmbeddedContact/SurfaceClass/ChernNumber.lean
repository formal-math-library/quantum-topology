/-
The relative Chern number of a surface depends on its relative class.
-/
import Canon.Lemmas.EmbeddedContact.Index.ChernExists
import Canon.Lemmas.EmbeddedContact.Index.IntersectionFrame
import Canon.Lemmas.EmbeddedContact.Index.Triangular
import Canon.Lemmas.EmbeddedContact.SurfaceClass.Count
import Canon.Lemmas.EmbeddedContact.SurfaceClass.TwoSections

/-!
# Relative Chern numbers and relative classes

The relative Chern number of a surface depends on its class relative to the orbits at the ends and
on these ends only.  The quotient of two sections of the contact planes without common zeros is a
function to the sphere, and the zeros of a combination of them along a surface are the points over
a value of this function.

## Main results

* `EmbeddedContact.HasFamilyClass.relativeChernNumber_eq`: surfaces with the class of a family.
* `EmbeddedContact.HasSameClass.relativeChernNumber_eq`: surfaces with the same class.
-/

open Filter Manifold3 Manifold3.Reeb Metric Set SignedZeros Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {s t : M → E3}

/-- The quotient of two sections of the contact planes without common zeros takes the values in a
bounded closed set at the points of a closed set. -/
theorem isClosed_setOf_sectionRatio_mem (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hs : Continuous fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) M))
    (ht : Continuous fun x => (⟨x, t x⟩ : TangentBundle (𝓡 3) M))
    (hsα : ∀ x, α x (fun _ => s x) = 0) (htα : ∀ x, α x (fun _ => t x) = 0)
    (hst : ∀ x, s x = 0 → t x ≠ 0) {B : Set ℂ} (hB : IsClosed B) (hB' : Bornology.IsBounded B) :
    IsClosed {y | t y ≠ 0 ∧ sectionRatio α J id t s y ∈ B} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
  by_cases h0 : t y = 0
  · have hsy : s y ≠ 0 := fun h => hst y h h0
    obtain ⟨R, hR⟩ := hB'.exists_norm_le
    have h1 : ContinuousAt (fun x => ‖sectionRatio α J id s t x‖ * R) y :=
      (continuousAt_sectionRatio (f := id) hα hJ hs.continuousAt ht.continuousAt (hsα y)
        hsy).norm.mul_const R
    have h2 : ‖sectionRatio α J id s t y‖ * R < 1 := by
      rw [show sectionRatio α J id s t y = 0 from (congrArg (planeCoord (E := E3)
        (Manifold.extDeriv (𝓡 3) α y) (J y) (s y)) h0).trans (map_zero _)]
      simp
    filter_upwards [h1.eventually_lt_const h2, eventually_ne_zero (f := id) hs.continuousAt hsy]
      with x hx hx0 h3
    have h4 := sectionRatio_mul (f := id) hα hJ (htα x) h3.1 (hsα x) hx0 (htα x)
    rw [sectionRatio_self (f := id) hα hJ (htα x) h3.1] at h4
    have h5 := congrArg norm h4
    rw [norm_one, norm_mul] at h5
    nlinarith [hR _ h3.2, norm_nonneg (sectionRatio α J id s t x)]
  · have h1 := continuousAt_sectionRatio (f := id) (w := t) (s := s) hα hJ ht.continuousAt
      hs.continuousAt (htα y) h0
    filter_upwards [h1.eventually (hB.isOpen_compl.mem_nhds fun h => hy ⟨h0, h⟩)] with x hx h2
      using hx h2.2

/-- **Transverse zeros.**  The zeros of a section of the contact planes along a surface, if they are
transverse, make up the relative Chern number in its frame. -/
theorem hasRelativeChernNumber_finsum [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) M))
    (hsα : ∀ x, α x (fun _ => s x) = 0) {u : Parametrisation M} (hu : IsFramedSurface α s u)
    (h : ∀ z ∈ u.interior, s (u.map z).2 = 0 →
      zeroSign α (fun z => (u.map z).2) (fun z => s (u.map z).2) z ≠ 0) :
    HasRelativeChernNumber α s u (∑ᶠ z ∈ {z ∈ u.interior | s (u.map z).2 = 0},
      zeroSign α (fun z => (u.map z).2) (fun z => s (u.map z).2) z) := by
  obtain ⟨hm, _, _, hsm, -⟩ := id hu
  have hs' := hs.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hsm)
  have hfin : {z ∈ u.interior | s (u.map z).2 = 0}.Finite := by
    by_contra hinf
    obtain ⟨z, hz, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (hu.isCompact_zeros hα hs.continuous) Subset.rfl
    refine accPt_iff_frequently_nhdsNE.1 hacc ((eventually_ne_zero_of_zeroSign_ne_zero
      (s := fun z => s (u.map z).2) hα hJ ?_ hz.2 (h z hz.1 hz.2)).mono fun z' h1 h2 => h1 h2.2)
    exact (u.isOpen_interior.eventually_mem hz.1).mono fun z' hz' =>
      hs'.contMDiffAt (u.isOpen_interior.mem_nhds hz')
  refine ⟨hu, fun z => s (u.map z).2, ∅, isCompact_empty, empty_subset _, hs', fun z _ => hsα _,
    fun _ _ => rfl, hfin.toFinset, hfin.coe_toFinset, fun z hz => ?_,
    (finsum_mem_eq_finite_toFinset_sum _ hfin).symm⟩
  have hz' := hfin.mem_toFinset.1 hz
  exact h z hz'.1 hz'.2

/-- The quotient of the section `s - w t` by `t`. -/
theorem sectionRatio_addCombination_neg (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (htα : ∀ x, α x (fun _ => t x) = 0) (w : ℂ) {y : M} (h : t y ≠ 0) :
    sectionRatio α J id t (addCombination J id s (fun _ : Unit => t) fun _ => -w) y =
      sectionRatio α J id t s y - w := by
  rw [sectionRatio_addCombination (f := id) hα hJ (htα y) h fun _ => htα y]
  simp [sectionRatio_self (f := id) hα hJ (htα y) h, sub_eq_add_neg]

/-- The zeros of the section `s - w t` are the points where the quotient of `s` by `t` is `w`. -/
theorem addCombination_eq_zero_iff (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hsα : ∀ x, α x (fun _ => s x) = 0) (htα : ∀ x, α x (fun _ => t x) = 0)
    (hst : ∀ x, s x = 0 → t x ≠ 0) {w : ℂ} {y : M} :
    addCombination J id s (fun _ : Unit => t) (fun _ => -w) y = 0 ↔
      t y ≠ 0 ∧ sectionRatio α J id t s y = w := by
  have h1 (h : t y ≠ 0) := sectionRatio_addCombination_neg (s := s) hα hJ htα w h
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h2 : t y ≠ 0 := fun h0 => hst y (by
      have h3 : (show E3 from J y (0 : E3)) = 0 := map_zero _
      simpa [addCombination, h0, h3] using h) h0
    refine ⟨h2, sub_eq_zero.1 ((h1 h2).symm.trans ?_)⟩
    exact (congrArg (planeCoord (E := E3) (Manifold.extDeriv (𝓡 3) α y) (J y) (t y)) h).trans
      (map_zero _)
  · by_contra h2
    exact sectionRatio_ne_zero (f := id) hα hJ (htα y) h.1 (form_addCombination (f := id) hJ (hsα y)
      (fun _ => htα y) _) h2 ((h1 h.1).trans (sub_eq_zero.2 h.2))

/-- The combination of two smooth sections is smooth. -/
theorem contMDiff_addCombination_id (hJ : IsCompatibleStructure α J)
    (hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) M))
    (ht : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, t x⟩ : TangentBundle (𝓡 3) M)) (w : ℂ) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x =>
      (⟨x, addCombination J id s (fun _ : Unit => t) (fun _ => w) x⟩ : TangentBundle (𝓡 3) M) :=
  fun x => Manifold.contMDiffAt_add_along (hs x) (Manifold.contMDiffAt_sum_along _ contMDiffAt_id
    fun _ _ => Manifold.contMDiffAt_add_along (Manifold.contMDiffAt_smul_along contMDiffAt_const
      (ht x)) (Manifold.contMDiffAt_smul_along contMDiffAt_const
        (IsSmoothEndomorphism.contMDiffAt_along hJ.1 (ht x))))

/-- The zeros of the section `s - w t` along a surface, if they are transverse, make up the relative
Chern number in its frame: they are the points over `w` for the quotient of `s` by `t`. -/
theorem hasRelativeChernNumber_count [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, s x⟩ : TangentBundle (𝓡 3) M))
    (ht : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, t x⟩ : TangentBundle (𝓡 3) M))
    (hsα : ∀ x, α x (fun _ => s x) = 0) (htα : ∀ x, α x (fun _ => t x) = 0)
    (hst : ∀ x, s x = 0 → t x ≠ 0) {w : ℂ} {u : Parametrisation M}
    (hu : IsFramedSurface α (addCombination J id s (fun _ : Unit => t) fun _ => -w) u)
    (hw : ∀ x ∈ u.interior, (u.map x).2 ∈ {y | t y ≠ 0} →
      sectionRatio α J id t s (u.map x).2 = w → jacobianSign (fun x => chartAt ℂ x)
        (fun x => sectionRatio α J id t s (u.map x).2 - w) x ≠ 0) :
    HasRelativeChernNumber α (addCombination J id s (fun _ : Unit => t) fun _ => -w) u
      (count (fun x => chartAt ℂ x) (fun x => sectionRatio α J id t s (u.map x).2 - w)
        {x ∈ u.interior | (u.map x).2 ∈ {y | t y ≠ 0}}) := by
  set σ : M → E3 := addCombination J id s (fun _ : Unit => t) fun _ => -w with hσ
  have h0 (y : M) : σ y = 0 ↔ t y ≠ 0 ∧ sectionRatio α J id t s y = w :=
    addCombination_eq_zero_iff hα hJ hsα htα hst
  have hσs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, σ x⟩ : TangentBundle (𝓡 3) M) :=
    contMDiff_addCombination_id hJ hs ht (-w)
  have hσα (x : M) : α x (fun _ => σ x) = 0 :=
    form_addCombination (f := id) hJ (hsα x) (fun _ => htα x) _
  obtain ⟨-, _, _, -⟩ := id hu
  have hU := u.isOpen_interior
  have hsign (z) (hz : z ∈ u.interior) (hz0 : σ (u.map z).2 = 0) :
      zeroSign α (fun z => (u.map z).2) (fun z => σ (u.map z).2) z =
        jacobianSign (fun x => chartAt ℂ x)
          (fun x => sectionRatio α J id t s (u.map x).2 - w) z := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun z => (u.map z).2) z :=
      (contMDiff_snd.comp_contMDiffOn hu.2.2.2.1).contMDiffAt (hU.mem_nhds hz)
    obtain ⟨L, hL, hLs⟩ := exists_hasFDerivAt_sectionRatio (f := fun z => (u.map z).2)
      (w := fun z => t (u.map z).2) (s := fun z => σ (u.map z).2) hα hJ
      ((ht _).continuousAt.comp (f := fun z => (u.map z).2) h1.continuousAt) (htα _)
        ((h0 _).1 hz0).1 ((hσs _).comp z h1) hz0
    rw [← hLs, jacobianSign, ← hL.fderiv]
    refine congrArg (fun A : ℂ →L[ℝ] ℂ => (SignType.sign A.det : ℤ)) (EventuallyEq.fderiv_eq
      (eventuallyEq_comp_symm (f := sectionRatio α J (fun z => (u.map z).2)
        (fun z => t (u.map z).2) fun z => σ (u.map z).2) (mem_chart_source ℂ z) ?_))
    filter_upwards [h1.continuousAt.eventually (eventually_ne_zero (f := id) (ht _).continuousAt
      ((h0 _).1 hz0).1)] with x hx using sectionRatio_addCombination_neg hα hJ htα w hx
  convert hasRelativeChernNumber_finsum hα hJ hσs hσα hu fun z hz hz0 => ?_ using 1
  · refine finsum_mem_congr (ext fun z => ?_) fun z hz => (hsign z hz.1 hz.2).symm
    rw [mem_inter_iff, mem_preimage, mem_singleton_iff, sub_eq_zero]
    exact ⟨fun h => ⟨h.1.1, (h0 _).2 ⟨h.1.2, h.2⟩⟩, fun h =>
      ⟨⟨h.1, ((h0 _).1 h.2).1⟩, ((h0 _).1 h.2).2⟩⟩
  · rw [hsign z hz hz0]
    exact hw z hz ((h0 _).1 hz0).1 ((h0 _).1 hz0).2

/-- **Relative Chern numbers depend on the relative class** and on the ends only: the number of a
surface with the class of a family of surfaces with multiplicities is the sum of their numbers. -/
theorem HasFamilyClass.relativeChernNumber_eq [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) E3 ∞ e univ)
    {K : Type*} [Fintype K] {u : Parametrisation M} {v : K → Parametrisation M} {d : K → ℕ}
    {A : Finset (Set M)} (hA : ∀ C ∈ A, C ∈ reebOrbits α) (h : HasFamilyClass (⋃ C ∈ A, C) u v d)
    {P N : K → Set M →₀ ℕ} (hu : u.HasEnds α (∑ k, d k • P k) (∑ k, d k • N k))
    (hv : ∀ k, (v k).HasEnds α (P k) (N k)) (hPA : ∀ k, (P k).support ∪ (N k).support ⊆ A)
    {ψ : (x : M) → TangentSpace (𝓡 3) x} {c : ℤ} {c' : K → ℤ} (hc : HasRelativeChernNumber α ψ u c)
    (hc' : ∀ k, HasRelativeChernNumber α ψ (v k) (c' k)) : c = ∑ k, d k * c' k := by
  obtain ⟨J, hJ⟩ := GaugeAnalysis.exists_isCompatibleStructure hα
  obtain ⟨s, t, hs, ht, hsα, htα, hsA, hst⟩ := exists_two_sections hα he A.countable_toSet hA
  have hL : IsCompact (⋃ C ∈ A, C) :=
    A.isCompact_biUnion fun C hC => isCompact_of_mem_reebOrbits hα (hA C hC)
  let η : M → ℂ := sectionRatio α J id t s
  have hη (y) (hy : t y ≠ 0) : ContinuousAt η y :=
    continuousAt_sectionRatio (f := id) hα hJ (ht y).continuousAt (hs y).continuousAt (htα y) hy
  have hN : IsOpen {y | t y ≠ 0} := isOpen_iff_mem_nhds.2 fun y hy =>
    eventually_ne_zero (f := id) (ht y).continuousAt hy
  have hK (w : ℂ) (r : ℝ) : IsCompact {y ∈ {y | t y ≠ 0} | η y ∈ closedBall w r} :=
    (isClosed_setOf_sectionRatio_mem hα hJ hs.continuous ht.continuous hsα htα hst
      isClosed_closedBall isBounded_closedBall).isCompact
  obtain ⟨r, hr, hrL⟩ : ∃ r > 0, ∀ y ∈ ⋃ C ∈ A, C, t y ≠ 0 → 2 * r < ‖η y‖ := by
    obtain ⟨a, ha, h1⟩ := (hL.inter (hK 0 1)).exists_forall_le' (f := fun y => ‖η y‖) (a := 0)
      (fun y hy => (hη y hy.2.1).norm.continuousWithinAt) fun y hy => by
        obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.1 hy.1
        exact norm_pos_iff.2 (sectionRatio_ne_zero (f := id) hα hJ (htα y) hy.2.1 (hsα y)
          (hsA C hC y hyC))
    refine ⟨min a 1 / 3, by positivity, fun y hy hty => ?_⟩
    rcases le_or_gt ‖η y‖ 1 with h2 | h2
    · linarith [h1 y ⟨hy, hty, by simpa using h2⟩, min_le_left a 1]
    · linarith [min_le_right a 1]
  have hKL {w : ℂ} (hw : w ∈ closedBall 0 r) :
      {y ∈ {y | t y ≠ 0} | η y ∈ closedBall w r} ⊆ (⋃ C ∈ A, C)ᶜ := fun y hy hyL => by
    have h1 := norm_sub_norm_le (η y) w
    linarith [hrL y hyL hy.1, mem_closedBall_iff_norm.1 hy.2, mem_closedBall_zero_iff.1 hw]
  have hsm {w : Parametrisation M} (hw : IsFramedSurface α ψ w) (x) (hx : x ∈ w.interior)
      (hxN : t (w.map x).2 ≠ 0) : SmoothAt (fun x => chartAt ℂ x) (fun x => η (w.map x).2) x := by
    obtain ⟨_, _, _, h1, -⟩ := hw
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ (fun x => (w.map x).2) x :=
      (contMDiff_snd.comp_contMDiffOn h1).contMDiffAt (w.isOpen_interior.mem_nhds hx)
    exact contDiffAt_comp_chartAt_symm (contMDiffWithinAt_univ.1 (contMDiffWithinAt_planeCoord
      (f := fun x => (w.map x).2) hα hJ ((ht _).comp x h2).contMDiffWithinAt
        ((hs _).comp x h2).contMDiffWithinAt (htα _) hxN))
  obtain ⟨hu1, hu2, hu3, hus, -⟩ := id hc.1
  choose hv1 hv2 hv3 hvs _ using fun k => (hc' k).1
  obtain ⟨_, _, f, g, _, _, _, hf, hg, -⟩ := id h
  have h0 : (0 : ℂ) ∈ closedBall 0 r := mem_closedBall_self hr.le
  obtain ⟨w, hwr, hwu, hwv⟩ := (MeasureTheory.Measure.dense_of_ae
    ((ae_regular_surface (hK 0 r) (hKL h0) (fun x hx hxN _ => hsm hc.1 x hx hxN) hf).and
      (MeasureTheory.ae_all_iff.2 fun k => ae_regular_surface (hK 0 r) (hKL h0)
        (fun x hx hxN _ => hsm (hc' k).1 x hx hxN) (hg k)))).inter_open_nonempty
    (ball 0 r) isOpen_ball ⟨0, mem_ball_self hr⟩
  have hwr' := ball_subset_closedBall hwr
  let σ : M → E3 := addCombination J id s (fun _ : Unit => t) fun _ => -w
  have hσ0 (y) (hy : y ∈ ⋃ C ∈ A, C) : σ y ≠ 0 := fun h1 => by
    obtain ⟨h2, h3⟩ := (addCombination_eq_zero_iff hα hJ hsα htα hst).1 h1
    exact hKL hwr' ⟨h2, h3 ▸ mem_closedBall_self hr.le⟩ hy
  have hσs := contMDiff_addCombination_id hJ hs ht (-w)
  have hσα (y : M) : α y (fun _ => σ y) = 0 :=
    form_addCombination (f := id) hJ (hsα y) (fun _ => htα y) _
  have hfr {w : Parametrisation M} {P N : Set M →₀ ℕ} (hw : IsFramedSurface α ψ w)
      (hE : w.HasEnds α P N) (hPN : P.support ∪ N.support ⊆ A) : IsFramedSurface α σ w := by
    obtain ⟨h1, h2, h3, h4, -⟩ := hw
    obtain ⟨τ, C, k, hC, rfl, rfl⟩ := hE
    exact ⟨h1, h2, h3, h4, fun p hp => ⟨τ p, C p, k p, hC p hp, fun y hy => ⟨hσα y, hσ0 y
      (mem_biUnion (hPN (mem_support_union hp (hC p hp).1)) hy)⟩, fun y _ => (hσs y).continuousAt⟩⟩
  have hPA' : (∑ k, d k • P k).support ∪ (∑ k, d k • N k).support ⊆ A :=
    Finset.union_subset (Finsupp.support_finsetSum.trans (Finset.biUnion_subset.2 fun k _ =>
      Finsupp.support_smul.trans (Finset.union_subset_left (hPA k))))
        (Finsupp.support_finsetSum.trans (Finset.biUnion_subset.2 fun k _ =>
          Finsupp.support_smul.trans (Finset.union_subset_right (hPA k))))
  choose! d' hd' using fun C (hC : C ∈ A) (hψ : IsFrameOn α ψ C ∧
      ∀ y ∈ C, ContinuousAt (fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M)) y) =>
    exists_hasTurns hα hJ (hA C hC) hψ.1 (ψ' := σ)
      (fun y hy => ⟨hσα y, hσ0 y (mem_biUnion hC hy)⟩)
      (fun y hy => (hψ.2 y hy).continuousWithinAt) hσs.continuous.continuousOn
  have key {w : Parametrisation M} {P N : Set M →₀ ℕ} {c a : ℤ}
      (hw : HasRelativeChernNumber α ψ w c) (hw' : HasRelativeChernNumber α σ w a)
      (hE : w.HasEnds α P N) (hPN : P.support ∪ N.support ⊆ A) :
      a = c + ∑ C ∈ A, ((P C : ℤ) - N C) * d' C := by
    rw [hw.eq_add hα hJ hw' hE fun C hC => hd' C (hPN hC) ?_]
    · congr 1
      refine Finset.sum_subset hPN fun C _ hC => ?_
      rw [Finset.notMem_union, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hC
      simp [hC]
    · obtain ⟨τ, C', k, hC', rfl, rfl⟩ := hE
      obtain ⟨p, hp, rfl⟩ := exists_eq_of_mem_support_union hC
      obtain ⟨_, _, _, h1, h2, h3⟩ := hw.1.2.2.2.2 p hp
      obtain ⟨-, rfl, -⟩ := (hC' p hp).unique h1
      exact ⟨h2, h3⟩
  have h1 := key hc (hasRelativeChernNumber_count hα hJ hs ht hsα htα hst (hfr hc.1 hu hPA')
    (hwu hwr')) hu hPA'
  have h2 (k) := key (hc' k) (hasRelativeChernNumber_count hα hJ hs ht hsα htα hst
    (hfr (hc' k).1 (hv k) (hPA k)) (hwv k hwr')) (hv k) (hPA k)
  have h3 := h1.symm.trans ((h.count_eq hN (fun y hy => (hη y hy).continuousWithinAt) hr (hK w r)
    (hKL hwr') hus.continuousOn (fun k => (hvs k).continuousOn)
      (fun x hx hxN _ => hsm hc.1 x hx hxN) (fun k x hx hxN _ => hsm (hc' k).1 x hx hxN)
        (hwu hwr') fun k => hwv k hwr').trans
          (Finset.sum_congr rfl fun k _ => congrArg _ (h2 k)))
  have h4 : ∑ C ∈ A, (((∑ k, d k • P k) C : ℤ) - (∑ k, d k • N k) C) * d' C =
      ∑ k, d k * ∑ C ∈ A, ((P k C : ℤ) - N k C) * d' C := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    simp [Finsupp.finsetSum_apply, sub_mul, mul_sub, Finset.sum_mul, mul_assoc]
  simp only [h4, mul_add, Finset.sum_add_distrib] at h3
  exact add_right_cancel h3

/-- Surfaces with the same relative class and the same ends have the same relative Chern number. -/
theorem HasSameClass.relativeChernNumber_eq [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) E3 ∞ e univ)
    {u v : Parametrisation M} {A : Finset (Set M)} (hA : ∀ C ∈ A, C ∈ reebOrbits α)
    (h : HasSameClass (⋃ C ∈ A, C) u v) {P N : Set M →₀ ℕ} (hu : u.HasEnds α P N)
    (hv : v.HasEnds α P N) (hPA : P.support ∪ N.support ⊆ A)
    {ψ : (x : M) → TangentSpace (𝓡 3) x} {c c' : ℤ} (hc : HasRelativeChernNumber α ψ u c)
    (hc' : HasRelativeChernNumber α ψ v c') : c = c' := by
  simpa using (hasFamilyClass_const_iff.2 h).relativeChernNumber_eq hα he hA (P := fun _ => P)
    (N := fun _ => N) (by simpa using hu) (fun _ => hv) (fun _ => hPA) hc fun _ => hc'

end EmbeddedContact

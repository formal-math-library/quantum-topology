/-
Relative intersection numbers with translates.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Basic
import Canon.Lemmas.EmbeddedContact.Ends.HasDecay
import Canon.Lemmas.EmbeddedContact.Translation
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Translates of punctured surfaces

The relative intersection number of two punctured surfaces does not change when one of them is moved
along the line.

## Main results

* `EmbeddedContact.HasRelativeIntersection.shift_right`: the invariance.
* `EmbeddedContact.IsGraphEnd.shift`: the end of a translate.
-/

open Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {ψ : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M} {q : ℤ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The limits at a puncture do not change when a family is moved along the line. -/
theorem TendsToEnd.add {D : Type*} [TopologicalSpace D] {F : ℝ → D → ℝ × M} {p : D} {σ : ℤˣ}
    {C : Set M} (h : TendsToEnd F p σ C) (c : ℝ) :
    TendsToEnd (fun t z => ((F t z).1 + t * c, (F t z).2)) p σ C where
  height R := by
    filter_upwards [h.height (R + |c|)] with z hz t ht
    have h1 := hz t ht
    have h2 : |((σ : ℤ) : ℝ) * (t * c)| ≤ |c| := by
      have h3 : |((σ : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
      rw [abs_mul, h3, one_mul, abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg c) ht.2
    have h4 := neg_abs_le (((σ : ℤ) : ℝ) * (t * c))
    simp only [mul_add]
    linarith
  near hN := h.near hN

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A translate has the same limits at a puncture. -/
theorem TendsToEnd.shift {p : v.Domain} {σ : ℤˣ} {C : Set M}
    (h : TendsToEnd (fun _ => v.map) p σ C) (c : ℝ) :
    TendsToEnd (fun _ => (v.shift c).map) (D := v.Domain) p σ C where
  height R := by
    filter_upwards [(h.add c).height R] with z hz t _
    simpa [Parametrisation.shift] using hz 1 (right_mem_Icc.2 zero_le_one)
  near hN := h.near hN

/-- **Translates**: the relative intersection number does not change when one surface is moved along
the line. -/
theorem HasRelativeIntersection.shift_right [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (h : HasRelativeIntersection α ψ u v q) (c : ℝ) :
    HasRelativeIntersection α ψ u (v.shift c) q := by
  obtain ⟨hu, hv, P, hP, hP0, hPd, hev⟩ := h
  have hM : IsMotion P ψ := ⟨hP, hP0, hPd⟩
  obtain ⟨σ, C, hC⟩ := hu.exists_ends hα
  obtain ⟨σ', C', hC'⟩ := hv.exists_ends hα
  obtain ⟨hu1, hu2, hu3, hus, -⟩ := id hu
  obtain ⟨hv1, hv2, hv3, hvs, -⟩ := id hv
  have hv1' : IsManifold 𝓘(ℂ) ω (v.shift c).Domain := hv1
  have hv2' : CompactSpace (v.shift c).Domain := hv2
  have hv3' : T2Space (v.shift c).Domain := hv3
  have hvs' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (v.shift c).map (v.shift c).interior :=
    (hv.shift c).2.2.2.1
  have hoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ u.punctures, ∀ p' ∈ v.punctures, ∀ x ∈ C' p',
      P ε x ∉ C p :=
    (Finset.eventually_all _).2 fun p hp => (Finset.eventually_all _).2 fun p' hp' =>
      hM.eventually_notMem hα (hC p hp).2.1 (hC' p' hp').2.1 (hC' p' hp').2.2
  refine ⟨hu, hv.shift c, P, hP, hP0, hPd, ?_⟩
  filter_upwards [hev, hoff] with ε ⟨g, S, hg, hS, hS0, hq⟩ hε
  have hPs : ContMDiff (𝓡 3) (𝓡 3) ∞ (P ε) := hP.comp (contMDiff_const.prodMk contMDiff_id)
  have hCs : ∀ p ∈ (v.shift c).punctures,
      TendsToEnd (fun _ => (v.shift c).map) p (σ' p) (C' p) ∧ IsCompact (C' p) := fun p hp =>
    ⟨(hC' p hp).1.1.shift c, (hC' p hp).1.2⟩
  obtain ⟨g', S', hg', hS', hS0'⟩ := exists_isPushed hα hus hvs' (fun p hp => (hC p hp).1) hCs hPs
    fun p hp p' hp' _ => hε p hp p' hp'
  refine ⟨g', S', hg', hS', hS0', ?_⟩
  have h1 := hg.hasIntersectionNumber (fun p hp => (hC p hp).1) (fun p hp => (hC' p hp).1) hus
    hPs.continuous (fun p hp p' hp' _ => hε p hp p' hp') hS hS0
  have h2 : HasIntersectionNumber α (D' := v.Domain) (u.interior ×ˢ v.interior) u.map
      (fun w => ((v.map w).1 + c, P ε (v.map w).2))
      (∑ r ∈ S', intersectionSign α u.map g' r.1 r.2) :=
    hg'.hasIntersectionNumber (fun p hp => (hC p hp).1) hCs hus hPs.continuous
      (fun p hp p' hp' _ => hε p hp p' hp') hS' hS0'
  let H : ℝ → v.Domain → ℝ × M := fun t w => ((v.map w).1 + t * c, P ε (v.map w).2)
  have h3 : HasIntersectionNumber α (u.interior ×ˢ v.interior) u.map (H 0)
      (∑ r ∈ S, intersectionSign α u.map g r.1 r.2) :=
    h1.congr (fun _ _ => rfl) fun r _ => by simp [H, Parametrisation.moved]
  have hvc : ContinuousOn (fun r : ℝ × v.Domain => v.map r.2) (Icc 0 1 ×ˢ v.interior) :=
    hvs.continuousOn.comp continuousOn_snd fun r hr => hr.2
  have hHc : ContinuousOn (fun r : ℝ × v.Domain => H r.1 r.2) (Icc 0 1 ×ˢ v.interior) :=
    (hvc.fst.add (by fun_prop)).prodMk (hPs.continuous.comp_continuousOn hvc.snd)
  have h4 := h3.of_tendsToEnd (G := fun _ => u.map) (H := H)
    (hus.continuousOn.comp continuousOn_snd fun r hr => hr.2) hHc
    (fun p hp => (hC p hp).1) (σ' := σ')
    (C' := fun p => (fun r : ℝ × M => P ε r.2) '' (Icc 0 1 ×ˢ C' p)) (fun p hp =>
      ⟨((hC' p hp).1.1.add c).map (Q := fun _ => P ε) (hPs.continuous.comp continuous_snd),
        (isCompact_Icc.prod (hC' p hp).1.2).image (hPs.continuous.comp continuous_snd)⟩)
    fun p hp p' hp' hσ => disjoint_left.2 (by
      rintro _ hx ⟨y, hy, rfl⟩
      exact hε p hp p' hp' y.2 hy.2 hx)
  have h5 : H 1 = fun w => ((v.map w).1 + c, P ε (v.map w).2) := funext fun w => by simp [H]
  rw [h5] at h4
  rw [← hq]
  exact HasIntersectionNumber.unique hα he (u.isOpen_interior.prod v.isOpen_interior)
    ((hus.continuousOn.comp continuousOn_fst fun r hr => hr.1).prodMk
      (((hvs.continuousOn.fst.add continuousOn_const).prodMk
        (hPs.continuous.comp_continuousOn hvs.continuousOn.snd)).comp continuousOn_snd
          fun r hr => hr.2)) h2 h4

section Ends

variable {T s₀ δ : ℝ} {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {p : u.Domain}
  {σ : ℤˣ} {a : ℕ} {h : ℝ × ℝ → ℂ} {w : ℝ × ℝ → ℝ × ℝ × ℂ}

/-- A half-cylinder may be moved along the line. -/
theorem Ends.IsHalfCylinder.add (hw : Ends.IsHalfCylinder K s₀ w) (c : ℝ) :
    Ends.IsHalfCylinder K s₀ fun z => w z + (c, 0, 0) where
  contDiffOn := hw.contDiffOn.add contDiffOn_const
  holomorphic z hz := by
    simpa [fderiv_add_const, Prod.mk_zero_zero] using hw.holomorphic z hz
  map_add_one s t hs := by
    rw [hw.map_add_one s t hs]
    abel
  tendsto := by simpa using hw.tendsto

/-- The sheet of a half-cylinder that is moved along the line. -/
theorem Ends.IsSheet.add (hh : Ends.IsSheet w h) (c : ℝ) :
    Ends.IsSheet (fun z => w z + (c, 0, 0)) fun y => h (y.1 - c, y.2) := by
  obtain ⟨⟨r, hr⟩, h1, h2⟩ := hh
  refine ⟨⟨r + c, fun x τ hx => hr (x - c) τ (lt_sub_iff_add_lt.2 hx)⟩, ?_, fun s₀ => ?_⟩
  · filter_upwards [h1] with z hz
    simpa using hz
  · have h3 : Tendsto (fun y : ℝ × ℝ => (y.1 - c, y.2)) (comap Prod.fst atTop)
        (comap Prod.fst atTop) :=
      tendsto_comap_iff.2 ((tendsto_atTop_add_const_right _ (-c) tendsto_comap).congr fun y => rfl)
    filter_upwards [h3.eventually (h2 s₀)] with y ⟨z, hz, hzy⟩
    exact ⟨z, hz, by simp [hzy]⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- **The end of a translate** is the graph of the function moved along the line. -/
theorem IsGraphEnd.shift (hT : T ≠ 0) (hu : IsGraphEnd T Ψ K u p σ a h) (c : ℝ) :
    IsGraphEnd T Ψ K (u.shift c) p σ a fun y => h (y.1 - (σ : ℤ) * c / (a * T), y.2) := by
  obtain ⟨ha, ⟨δ, hδ, hd⟩, s₀, t₀, w, hw, hh, hm⟩ := hu
  refine ⟨ha, ⟨δ, hδ, hd.comp (ψ := fun y => (y.1 - (σ : ℤ) * c / (a * T), y.2))
    ((Ends.hasDecay_const (-((σ : ℤ) * c / (a * T)), (0 : ℝ))).congr (.of_forall fun y => ?_))⟩,
    s₀, t₀, _, hw.add ((σ : ℤ) * c / (a * T)), hh.add _, fun z hz => ?_⟩
  · ext <;> simp
  · have h1 := hm z hz
    have h2 : (a : ℝ) ≠ 0 := by positivity
    have h3 : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    refine Prod.ext ?_ ?_
    · refine (congrArg (·.1 + c) h1).trans ?_
      simp only [Prod.fst_add]
      field_simp
      linear_combination (-c) * h3
    · refine (congrArg Prod.snd h1).trans ?_
      simp [Prod.mk_zero_zero]

end Ends

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A translate of a cylinder is the cylinder. -/
theorem image_shift_eq {S : Set M} (h : v.image = univ ×ˢ S) (c : ℝ) :
    (v.shift c).image = univ ×ˢ S := by
  rw [image_shift, h]
  ext q
  exact ⟨fun ⟨r, hr, hq⟩ => hq ▸ ⟨mem_univ _, hr.2⟩, fun hq => ⟨(q.1 - c, q.2), ⟨mem_univ _, hq.2⟩,
    Prod.ext (sub_add_cancel _ _) rfl⟩⟩

end EmbeddedContact

/-
Planar models of edges from atlases of star charts.
-/
import Canon.Lemmas.ComplementaryLemmas.Clasper.CrossingSign
import Canon.Lemmas.ComplementaryLemmas.Clasper.EdgeRegion
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Every edge between two disk-leaves has a planar model

Two disk-leaves of a clasper in `ℝ × ℂ` and an edge that joins them form a surface which is
parametrised, through the two star charts, by two standard discs joined by the standard band.

## Main results

* `ComplementaryLemmas.Clasper.turnOver`: the half turn about the real axis, which preserves the domain of
  the star chart of a disk-leaf.
* `ComplementaryLemmas.Clasper.mem_stdOverlap_of_mem`: the domains of the star charts at the two ends of an
  edge overlap only in the box around the band.
* `ComplementaryLemmas.Clasper.exists_isPlanarModel_of_isAtlas`: **the planar model** of two disk-leaves
  joined by an edge.
-/

namespace ComplementaryLemmas.Clasper

open Set _root_.Clasper
open scoped Manifold ContDiff Topology

/-- The half turn of `ℝ × ℂ` about the real axis. -/
def turnOver (p : ℝ × ℂ) : ℝ × ℂ := (-p.1, (starRingEnd ℂ) p.2)

/-- The symmetry of the band that turns it over is the half turn about the real axis, followed by
the symmetry that does not. -/
theorem stdFlip_true (p : ℝ × ℂ) : stdFlip true p = stdFlip false (turnOver p) := by
  simp [stdFlip, turnOver]

/-- The half turn about the real axis is an involution. -/
theorem turnOver_turnOver (p : ℝ × ℂ) : turnOver (turnOver p) = p := by
  simp [turnOver]

/-- The half turn about the real axis preserves the domain of the star chart of a disk-leaf. -/
theorem turnOver_mem_diskLeafDomain {p : ℝ × ℂ} (h : p ∈ diskLeafDomain) :
    turnOver p ∈ diskLeafDomain := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · refine Or.inl ⟨?_, ?_⟩
    · show |(-p.1)| < 1
      rwa [abs_neg]
    · show ‖(starRingEnd ℂ) p.2‖ < 3
      rwa [Complex.norm_conj]
  · refine Or.inr ⟨?_, ?_, ?_, ?_⟩
    · show |(-p.1)| < 1
      rwa [abs_neg]
    · show 0 < ((starRingEnd ℂ) p.2).re
      rwa [Complex.conj_re]
    · show ((starRingEnd ℂ) p.2).re < 7 / 2
      rwa [Complex.conj_re]
    · show |((starRingEnd ℂ) p.2).im| < 11 / 5
      rwa [Complex.conj_im, abs_neg]

/-- The half turn about the real axis preserves the box around the band. -/
theorem turnOver_mem_stdOverlap {p : ℝ × ℂ} (h : p ∈ stdOverlap) : turnOver p ∈ stdOverlap := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show |(-p.1)| < 1
    rwa [abs_neg]
  · show 17 / 10 < ((starRingEnd ℂ) p.2).re
    rwa [Complex.conj_re]
  · show ((starRingEnd ℂ) p.2).re < 7 / 2
    rwa [Complex.conj_re]
  · show |((starRingEnd ℂ) p.2).im| < 11 / 5
    rwa [Complex.conj_im, abs_neg]

/-- The domains of the star charts at the two ends of an edge overlap only in the box around the
band. -/
theorem mem_stdOverlap_of_mem (b : Bool) {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain)
    (hp' : stdFlip b p ∈ diskLeafDomain) : p ∈ stdOverlap := by
  cases b
  · exact mem_stdOverlap_of_stdFlip_mem hp hp'
  · rw [stdFlip_true] at hp'
    have := turnOver_mem_stdOverlap
      (mem_stdOverlap_of_stdFlip_mem (turnOver_mem_diskLeafDomain hp) hp')
    rwa [turnOver_turnOver] at this

/-- The box around the band lies in the domain of the star chart of a disk-leaf. -/
theorem stdOverlap_subset_diskLeafDomain : stdOverlap ⊆ diskLeafDomain := fun _ hp =>
  Or.inr ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩

/-- The symmetries of the band preserve the box around it. -/
theorem stdFlip_mem_stdOverlap (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdOverlap) :
    stdFlip b p ∈ stdOverlap := by
  have key : ∀ p ∈ stdOverlap, stdFlip false p ∈ stdOverlap := by
    rintro p ⟨h1, h2, h3, h4⟩
    rw [stdFlip_false]
    have hre : (26 / 5 - p.2 : ℂ).re = 26 / 5 - p.2.re := by simp
    have him : (26 / 5 - p.2 : ℂ).im = -p.2.im := by simp
    refine ⟨h1, ?_, ?_, ?_⟩
    · show 17 / 10 < (26 / 5 - p.2).re
      rw [hre]
      linarith
    · show (26 / 5 - p.2).re < 7 / 2
      rw [hre]
      linarith
    · show |(26 / 5 - p.2).im| < 11 / 5
      rwa [him, abs_neg]
  cases b
  · exact key p hp
  · rw [stdFlip_true]
    exact key _ (turnOver_mem_stdOverlap hp)

/-- The symmetries of the band are smooth. -/
theorem contDiff_stdFlip (b : Bool) : ContDiff ℝ ∞ (stdFlip b) := by
  have h : ContDiff ℝ ∞ (stdFlip false) := contMDiff_stdFlip_false.contDiff
  cases b
  · exact h
  · have e : stdFlip true = stdFlip false ∘ turnOver := funext stdFlip_true
    rw [e]
    exact h.comp (contDiff_fst.neg.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd))

/-- The half turn about the real axis maps the standard disc onto itself. -/
theorem turnOver_mem_stdDisc {q : ℝ × ℂ} (hq : q ∈ stdDisc) : turnOver q ∈ stdDisc := by
  obtain ⟨h0, hn, hk⟩ := hq
  refine ⟨by show -q.1 = 0; rw [h0, neg_zero], by
    show ‖(starRingEnd ℂ) q.2‖ ≤ 29 / 10; rwa [Complex.norm_conj], fun k => ?_⟩
  have e0 := hk 0
  have e1 := hk 1
  have e2 := hk 2
  simp only [slotDir_one_eq, slotDir_two_eq, slotDir_zero, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, map_one, Complex.one_re, Complex.one_im] at e0 e1 e2
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  all_goals
    simp only [turnOver, slotDir_one_eq, slotDir_two_eq, slotDir_zero, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, map_one, Complex.one_re, Complex.one_im]
    linarith

/-- The second disc at the other end of the band is the same for both symmetries of the band. -/
theorem stdFlip_image_stdDisc (b : Bool) : stdFlip b '' stdDisc = stdFlip false '' stdDisc := by
  cases b
  · rfl
  · have e : stdFlip true = stdFlip false ∘ turnOver := funext stdFlip_true
    rw [e, image_comp]
    congr 1
    refine Subset.antisymm ?_ fun q hq => ⟨_, turnOver_mem_stdDisc hq, turnOver_turnOver q⟩
    rintro _ ⟨q, hq, rfl⟩
    exact turnOver_mem_stdDisc hq

/-- The standard disc lies in the domain of the star chart of a disk-leaf. -/
theorem stdDisc_subset_diskLeafDomain : stdDisc ⊆ diskLeafDomain := fun p hp =>
  Or.inl ⟨by rw [hp.1]; norm_num, lt_of_le_of_lt hp.2.1 (by norm_num)⟩

/-- The standard band lies in the box around it. -/
theorem stdBand_subset_stdOverlap : stdBand ⊆ stdOverlap := fun p hp =>
  ⟨by rw [hp.1]; norm_num, by linarith [hp.2.1], by linarith [hp.2.2.1],
    lt_of_le_of_lt hp.2.2.2 (by norm_num)⟩

variable {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)} {γ : Set (ℝ × ℂ)} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set (ℝ × ℂ)} {diskLeaf : Fin nd → Set (ℝ × ℂ)} {node : Fin nn → Set (ℝ × ℂ)}
  {edge : Fin ne → Set (ℝ × ℂ)} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → ℝ × ℂ}

/-- **The planar model of an edge.**  Two disk-leaves of a clasper in `ℝ × ℂ` joined by an edge form
a surface which is parametrised by the region of an edge: through the star chart of the first
disk-leaf on its side of the midpoint of the band, and through the star chart of the second one,
after the symmetry of the band, on the other side. -/
theorem exists_isPlanarModel_of_isAtlas (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {e : Fin ne} {a b : Fin nd} (ha : ends (Sum.inr (Sum.inl a)) = (e, false))
    (hb : ends (Sum.inr (Sum.inl b)) = (e, true)) :
    ∃ (Φ : ℂ → ℝ × ℂ) (Ψ : ℝ × ℂ → ℂ),
      IsPlanarModel (diskLeaf a ∪ diskLeaf b ∪ edge e) edgeRegion Φ Ψ := by
  obtain ⟨hsm, hor, -, hdl, -, hed, hlaw, -⟩ := h
  set A : ℝ × ℂ → ℝ × ℂ := χ (Sum.inr (Sum.inl a)) with hA
  set B : ℝ × ℂ → ℝ × ℂ := χ (Sum.inr (Sum.inl b)) with hB
  set t := twist e with ht
  have hab : a ≠ b := by
    rintro rfl
    rw [ha] at hb
    simp at hb
  have hslot : ∀ q : ℝ × ℂ, slotRot 0 q = q := fun q => by
    refine Prod.ext rfl ?_
    show slotDir 0 * q.2 = q.2
    rw [slotDir_zero, one_mul]
  -- the two charts agree over the band
  have hov : ∀ q ∈ stdOverlap, A q = B (stdFlip t q) := fun q hq => by
    refine (hlaw (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b)) q (stdFlip t q)
      (stdOverlap_subset_diskLeafDomain hq)
      (stdOverlap_subset_diskLeafDomain (stdFlip_mem_stdOverlap t hq))).2 (Or.inr ?_)
    refine ⟨Sum.inr (Sum.inl a), Sum.inr (Sum.inl b), by simpa using hab, by rw [ha, hb], rfl, rfl,
      q, hq, (hslot q).symm, ?_⟩
    rw [ha]
    exact (hslot _).symm
  -- each chart is injective, and they meet over the band only
  have hinj : ∀ c : Fin nd, InjOn (χ (Sum.inr (Sum.inl c))) diskLeafDomain := by
    intro c p hp p' hp' hpp'
    rcases (hlaw (Sum.inr (Sum.inl c)) (Sum.inr (Sum.inl c)) p p' hp hp').1 hpp' with ⟨-, e⟩ | ⟨x, y, hxy, -, hx, hy, -⟩
    · exact e
    · exfalso
      refine hxy ?_
      rcases x with x | x | x <;> rcases y with y | y | y <;> simp [endConstituent] at hx hy ⊢
      rw [hx, hy]
  have hmeet : ∀ p ∈ diskLeafDomain, ∀ p' ∈ diskLeafDomain, A p = B p' → p' = stdFlip t p := by
    intro p hp p' hp' hpp'
    rcases (hlaw (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl b)) p p' hp hp').1 hpp' with ⟨e, -⟩ | ⟨x, y, hxy, -, hx, hy, q, hq, hpq, hpq'⟩
    · exact absurd (Sum.inl_injective (Sum.inr_injective e)) hab
    · have ex : x = Sum.inr (Sum.inl a) := by
        rcases x with x | x | x <;> simp [endConstituent] at hx ⊢
        exact hx
      have ey : y = Sum.inr (Sum.inl b) := by
        rcases y with y | y | y <;> simp [endConstituent] at hy ⊢
        exact hy
      subst ex ey
      have e1 : p = q := hpq.trans (hslot q)
      have e2 : p' = stdFlip (twist (ends (Sum.inr (Sum.inl a))).1) q := hpq'.trans (hslot _)
      rw [ha] at e2
      rw [e2, e1]
  -- the chart of the whole edge
  set Θ : ℝ × ℂ → ℝ × ℂ := fun p => open Classical in
    if p ∈ diskLeafDomain then A p else B (stdFlip t p) with hΘ
  set W : Set (ℝ × ℂ) := diskLeafDomain ∪ stdFlip t ⁻¹' diskLeafDomain with hW
  have hΘA : ∀ p ∈ diskLeafDomain, Θ p = A p := fun p hp => if_pos hp
  have hΘB : ∀ p ∈ stdFlip t ⁻¹' diskLeafDomain, Θ p = B (stdFlip t p) := fun p hp => by
    by_cases hpD : p ∈ diskLeafDomain
    · rw [hΘA p hpD]
      exact hov p (mem_stdOverlap_of_mem t hpD hp)
    · exact if_neg hpD
  have hWo : IsOpen (stdFlip t ⁻¹' diskLeafDomain) :=
    isOpen_diskLeafDomain.preimage (contDiff_stdFlip t).continuous
  have hAs : ContDiffOn ℝ ∞ A diskLeafDomain := contMDiffOn_iff_contDiffOn.1 (hsm _)
  have hBs : ContDiffOn ℝ ∞ B diskLeafDomain := contMDiffOn_iff_contDiffOn.1 (hsm _)
  have hΘs : ContDiffOn ℝ ∞ Θ W := by
    rintro p (hp | hp)
    · refine ((hAs.contDiffAt (isOpen_diskLeafDomain.mem_nhds hp)).congr_of_eventuallyEq
        ?_).contDiffWithinAt
      filter_upwards [isOpen_diskLeafDomain.mem_nhds hp] with q hq using hΘA q hq
    · refine (((hBs.contDiffAt (isOpen_diskLeafDomain.mem_nhds hp)).comp p
        (contDiff_stdFlip t).contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hWo.mem_nhds hp] with q hq using hΘB q hq
  have hbij : ∀ c : Fin nd, ∀ p ∈ diskLeafDomain,
      Function.Bijective (fderiv ℝ (χ (Sum.inr (Sum.inl c))) p) := by
    intro c p hp
    obtain ⟨L, hL, -⟩ := (hor (Sum.inr (Sum.inl c)) p hp).2
    have e : ⇑(fderiv ℝ (χ (Sum.inr (Sum.inl c))) p) = L := funext fun v => by
      rw [← mfderiv_eq_fderiv]
      exact (hL v).symm
    rw [e]
    exact L.bijective
  have hΘb : ∀ p ∈ W, Function.Bijective (fderiv ℝ Θ p) := by
    rintro p (hp | hp)
    · have e : fderiv ℝ Θ p = fderiv ℝ A p := Filter.EventuallyEq.fderiv_eq (by
        filter_upwards [isOpen_diskLeafDomain.mem_nhds hp] with q hq using hΘA q hq)
      rw [e]
      exact hbij a p hp
    · have e : fderiv ℝ Θ p = (fderiv ℝ B (stdFlip t p)).comp (fderiv ℝ (stdFlip t) p) := by
        have e1 : fderiv ℝ Θ p = fderiv ℝ (fun q => B (stdFlip t q)) p :=
          Filter.EventuallyEq.fderiv_eq (by
            filter_upwards [hWo.mem_nhds hp] with q hq using hΘB q hq)
        rw [e1]
        exact fderiv_comp p ((hBs.contDiffAt (isOpen_diskLeafDomain.mem_nhds hp)).differentiableAt
          (by simp)) ((contDiff_stdFlip t).differentiable (by simp) p)
      have hfl : Function.Bijective (fderiv ℝ (stdFlip t) p) := by
        have h1 : ∀ q, (fderiv ℝ (stdFlip t) (stdFlip t q)).comp (fderiv ℝ (stdFlip t) q) =
            ContinuousLinearMap.id ℝ (ℝ × ℂ) := by
          intro q
          have h2 := ((contDiff_stdFlip t).differentiable (by simp) (stdFlip t q)).hasFDerivAt.comp q
            ((contDiff_stdFlip t).differentiable (by simp) q).hasFDerivAt
          have h3 : stdFlip t ∘ stdFlip t = id := funext (stdFlip_stdFlip t)
          rw [h3] at h2
          exact h2.unique (hasFDerivAt_id q)
        have hi : Function.Injective (fderiv ℝ (stdFlip t) p) := by
          intro v w hvw
          have h2 := congrArg (fun L : (ℝ × ℂ) →L[ℝ] ℝ × ℂ => L v) (h1 p)
          have h3 := congrArg (fun L : (ℝ × ℂ) →L[ℝ] ℝ × ℂ => L w) (h1 p)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2 h3
          rw [← h2, ← h3, hvw]
        exact ⟨hi, LinearMap.injective_iff_surjective.1
          (show Function.Injective (fderiv ℝ (stdFlip t) p : (ℝ × ℂ) →ₗ[ℝ] ℝ × ℂ) from hi)⟩
      rw [e, ContinuousLinearMap.coe_comp]
      exact (hbij b _ hp).comp hfl
  have hΘi : InjOn Θ W := by
    have hAB : ∀ p ∈ diskLeafDomain, ∀ p' ∈ stdFlip t ⁻¹' diskLeafDomain, Θ p = Θ p' → p = p' := by
      intro p hp p' hp' hpp'
      rw [hΘA p hp, hΘB p' hp'] at hpp'
      have := congrArg (stdFlip t) (hmeet p hp _ hp' hpp')
      rw [stdFlip_stdFlip, stdFlip_stdFlip] at this
      exact this.symm
    rintro p (hp | hp) p' (hp' | hp') hpp'
    · rw [hΘA p hp, hΘA p' hp'] at hpp'
      exact hinj a hp hp' hpp'
    · exact hAB p hp p' hp' hpp'
    · exact (hAB p' hp' p hp hpp'.symm).symm
    · rw [hΘB p hp, hΘB p' hp'] at hpp'
      have := congrArg (stdFlip t) (hinj b hp hp' hpp')
      rwa [stdFlip_stdFlip, stdFlip_stdFlip] at this
  have hWopen : IsOpen W := isOpen_diskLeafDomain.union hWo
  obtain ⟨-, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hWopen hΘs hΘi hΘb
  -- the surface is the image of the region of an edge
  have hregion : ∀ z ∈ edgeRegion, ((0 : ℝ), z) ∈ W := by
    rintro z ((hz | hz) | hz)
    · exact Or.inl (stdDisc_subset_diskLeafDomain hz)
    · rw [← stdFlip_image_stdDisc t] at hz
      obtain ⟨q, hq, hqz⟩ := hz
      refine Or.inr ?_
      rw [mem_preimage, ← hqz, stdFlip_stdFlip]
      exact stdDisc_subset_diskLeafDomain hq
    · exact Or.inl (stdOverlap_subset_diskLeafDomain (stdBand_subset_stdOverlap hz))
  have hS : (fun z : ℂ => Θ (0, z)) '' edgeRegion = diskLeaf a ∪ diskLeaf b ∪ edge e := by
    have hE : edge e = A '' stdBand := by
      have h1 := hed (Sum.inr (Sum.inl a))
      rw [ha] at h1
      have h2 : slotRot (endSlot (Sum.inr (Sum.inl a) : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)) ''
          stdBand = stdBand := by
        conv_rhs => rw [← image_id stdBand]
        exact image_congr fun q _ => hslot q
      rw [h2] at h1
      exact h1
    rw [hdl a, hdl b, hE]
    ext x
    constructor
    · rintro ⟨z, (hz | hz) | hz, rfl⟩
      · exact Or.inl (Or.inl ⟨_, hz, (hΘA _ (stdDisc_subset_diskLeafDomain hz)).symm⟩)
      · rw [← stdFlip_image_stdDisc t] at hz
        obtain ⟨q, hq, hqz⟩ := hz
        refine Or.inl (Or.inr ⟨q, hq, ?_⟩)
        show B q = Θ (0, z)
        rw [← hqz, hΘB (stdFlip t q) (by
          rw [mem_preimage, stdFlip_stdFlip]; exact stdDisc_subset_diskLeafDomain hq),
          stdFlip_stdFlip]
      · exact Or.inr ⟨_, hz, (hΘA _ (stdOverlap_subset_diskLeafDomain
          (stdBand_subset_stdOverlap hz))).symm⟩
    · have h0 : ∀ q : ℝ × ℂ, q.1 = 0 → ((0 : ℝ), q.2) = q := fun q hq => Prod.ext hq.symm rfl
      rintro ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
      · refine ⟨q.2, Or.inl (Or.inl (by rwa [h0 q hq.1])), ?_⟩
        show Θ (0, q.2) = A q
        rw [h0 q hq.1, hΘA q (stdDisc_subset_diskLeafDomain hq)]
      · have hq0 : (stdFlip t q).1 = 0 := by
          cases t <;> simp [stdFlip, hq.1]
        refine ⟨(stdFlip t q).2, Or.inl (Or.inr ?_), ?_⟩
        · rw [h0 _ hq0, ← stdFlip_image_stdDisc t]
          exact mem_image_of_mem _ hq
        · show Θ (0, (stdFlip t q).2) = B q
          rw [h0 _ hq0, hΘB (stdFlip t q) (by
            rw [mem_preimage, stdFlip_stdFlip]; exact stdDisc_subset_diskLeafDomain hq),
            stdFlip_stdFlip]
      · refine ⟨q.2, Or.inr (by rwa [h0 q hq.1]), ?_⟩
        show Θ (0, q.2) = A q
        rw [h0 q hq.1, hΘA q (stdOverlap_subset_diskLeafDomain (stdBand_subset_stdOverlap hq))]
  have hleft : ∀ z ∈ edgeRegion, Function.invFunOn Θ W (Θ (0, z)) = (0, z) := fun z hz =>
    hΘi (Function.invFunOn_mem ⟨_, hregion z hz, rfl⟩) (hregion z hz)
      (Function.invFunOn_eq ⟨_, hregion z hz, rfl⟩)
  refine ⟨fun z => Θ (0, z), fun x => (Function.invFunOn Θ W x).2, ?_, ?_, ?_, ?_,
    isPreconnected_interior_edgeRegion⟩
  · exact hΘs.comp (contDiff_const.prodMk contDiff_id).contDiffOn hregion
  · refine contDiff_snd.comp_contDiffOn (hinv.mono ?_)
    rw [← hS]
    rintro _ ⟨z, hz, rfl⟩
    exact mem_image_of_mem _ (hregion z hz)
  · intro z hz
    refine ⟨hS ▸ mem_image_of_mem _ hz, ?_⟩
    show (Function.invFunOn Θ W (Θ (0, z))).2 = z
    rw [hleft z hz]
  · intro x hx
    rw [← hS] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    show (Function.invFunOn Θ W (Θ (0, z))).2 ∈ edgeRegion ∧
      Θ (0, (Function.invFunOn Θ W (Θ (0, z))).2) = Θ (0, z)
    rw [hleft z hz]
    exact ⟨hz, rfl⟩

end ComplementaryLemmas.Clasper

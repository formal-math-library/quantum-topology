/-
Signed counts of orbits on the zero set of a regular family with a group of symmetries.
-/
import Canon.Lemmas.Analysis.OrientedZeroCount.LevelCurve
import Canon.Lemmas.Topology.OrientedCurveCount.Sum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Separation.Hausdorff

/-!
# Signed counts of orbits

Let a group `G` act by differentiable maps on a Banach space, let `S` be an invariant set whose
orbit space is a curve near each point, through slices, and let an invariant field of functionals
`Ω` orient the slices.  If `τ` is an invariant function for which the part over `[a, b]` is
compact modulo `G`, the orbits over `a` and over `b` have the same signed number, the sign being
that of the derivative of `τ` along the oriented slice.

## Main definitions and results

* `OrientedZeroCount.IsOrientedSlice S Ω z γ c δ N P`: an oriented slice at `z`.
* `OrientedZeroCount.exists_isOrientedSlice`: slices from regular equations.
* `OrientedZeroCount.sum_sign_eq`: the signed counts agree.
-/

open Set Filter Topology Module
open scoped ContDiff

namespace OrientedZeroCount

variable {G X : Type*} [Group G] [NormedAddCommGroup X] [NormedSpace ℝ X] [MulAction G X]

/-- An oriented slice of the invariant set `S` at `z`: a curve `γ` in `S` through `z` with
coordinate `c`, positive for `Ω`, and a retraction `P` along the orbits of a neighbourhood `N`
of `z` in `S` to the curve, which respects `Ω` and is constant on orbits. -/
structure IsOrientedSlice (S : SubMulAction G X) (Ω : X → X →L[ℝ] ℝ) (z : X) (γ : ℝ → X)
    (c : X → ℝ) (δ : ℝ) (N : Set X) (P : X → X) : Prop where
  pos : 0 < δ
  isOpen : IsOpen N
  centre : γ 0 = z
  mem : ∀ s ∈ Ioo (-δ) δ, γ s ∈ S ∧ γ s ∈ N ∧ P (γ s) = γ s ∧ c (γ s) = s
  velocity : ∀ s ∈ Ioo (-δ) δ, DifferentiableAt ℝ γ s ∧ 0 < Ω (γ s) (deriv γ s)
  retraction : ∀ y ∈ N, y ∈ S → c (P y) ∈ Ioo (-δ) δ ∧ γ (c (P y)) = P y ∧
    (∃ g : G, g • y = P y) ∧ DifferentiableAt ℝ P y ∧ DifferentiableAt ℝ c (P y) ∧
    ∀ w, Ω (P y) (fderiv ℝ P y w) = Ω y w
  orbit : ∀ y ∈ N, ∀ y' ∈ N, y ∈ S → y' ∈ S → (∃ g : G, g • y = y') → P y = P y'

/-- **Slices from regular equations.**  Let `F` vanish at `z` with onto derivative and kernel a
line on which the auxiliary functional `Ω₀ z` is non-zero, `Ω₀` being continuous at `z` and
positive on the kernels near `z` only where `Ω` is.  Let the zeros of `F` in the open set `N` lie
in `S` and be fixed by `P`, and let `P` carry the points of `S` in `N` along their orbits to
zeros of `F`.  Then there is an oriented slice at `z` whose velocities lie in the kernels. -/
theorem exists_isOrientedSlice [CompleteSpace X] {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [CompleteSpace Y] {S : SubMulAction G X} {Ω Ω₀ : X → X →L[ℝ] ℝ} {N : Set X}
    (hN : IsOpen N) {F : X → Y} (hF : ContDiffOn ℝ 1 F N) {z : X} (hz : z ∈ N) (hz0 : F z = 0)
    (hsurj : Function.Surjective (fderiv ℝ F z)) (hker : finrank ℝ (fderiv ℝ F z).ker = 1)
    (hΩ : ContinuousAt Ω₀ z) (hΩker : ∀ k, fderiv ℝ F z k = 0 → k ≠ 0 → Ω₀ z k ≠ 0)
    (hΩ₀ : ∀ y ∈ N, F y = 0 → ∀ k, fderiv ℝ F y k = 0 → 0 < Ω₀ y k → 0 < Ω y k) {P : X → X}
    (hP : DifferentiableOn ℝ P N) (hfix : ∀ y ∈ N, F y = 0 → y ∈ S ∧ P y = y)
    (hret : ∀ y ∈ N, y ∈ S → F (P y) = 0 ∧ (∃ g : G, g • y = P y) ∧
      ∀ w, Ω (P y) (fderiv ℝ P y w) = Ω y w)
    (horb : ∀ y ∈ N, ∀ y' ∈ N, y ∈ S → y' ∈ S → (∃ g : G, g • y = y') → P y = P y') :
    ∃ (γ : ℝ → X) (c : X → ℝ) (δ : ℝ) (N' : Set X), IsOrientedSlice S Ω z γ c δ N' P ∧
      z ∈ N' ∧ HasDerivAt γ (deriv γ 0) 0 ∧ fderiv ℝ F z (deriv γ 0) = 0 ∧
      0 < Ω z (deriv γ 0) := by
  obtain ⟨γ, c, δ, V, hδ, hV, hzV, hVN, hγ0, hγ, hc, hmem, hzero⟩ :=
    exists_levelCurve hN hF hz hz0 hsurj hker hΩ hΩker
  have hzS := (hfix z hz hz0).1
  have hPz : P z = z := (hfix z hz hz0).2
  have hγd : ∀ s ∈ Ioo (-δ) δ, DifferentiableAt ℝ γ s := fun s hs =>
    (hγ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt one_ne_zero
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  set N₁ : Set X := N ∩ P ⁻¹' V with hN₁
  have hN₁o : IsOpen N₁ := hP.continuousOn.isOpen_inter_preimage hN hV
  have hγN₁ : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ N₁ :=
    (hγd 0 h0).continuousAt.preimage_mem_nhds
      (hN₁o.mem_nhds (hγ0.symm ▸ ⟨hz, by simpa [hPz] using hzV⟩))
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem hγN₁ (isOpen_Ioo.mem_nhds h0))
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hcP : ContinuousOn (c ∘ P) N₁ :=
    hc.continuousOn.comp (hP.continuousOn.mono inter_subset_left) fun y hy => hy.2
  refine ⟨γ, c, δ', N₁ ∩ (c ∘ P) ⁻¹' Ioo (-δ') δ', ⟨hδ',
    hcP.isOpen_inter_preimage hN₁o isOpen_Ioo, hγ0, fun s hs => ?_,
    fun s hs => ⟨hγd s (hball hs).2, ?_⟩, fun y hy hyS => ?_,
    fun y hy y' hy' => horb y hy.1.1 y' hy'.1.1⟩, ?_, (hγd 0 h0).hasDerivAt, ?_, ?_⟩
  · obtain ⟨hV', hF', hc', -⟩ := hmem s (hball hs).2
    obtain ⟨hS', hfix'⟩ := hfix _ (hVN hV') hF'
    exact ⟨hS', ⟨(hball hs).1, by simpa [hfix', hc'] using hs⟩, hfix', hc'⟩
  · obtain ⟨hV', hF', -, hpos, hker'⟩ := hmem s (hball hs).2
    exact hΩ₀ _ (hVN hV') hF' _ hker' hpos
  · obtain ⟨⟨hyN, hyV⟩, hyc⟩ := hy
    obtain ⟨hFy, hg, hD⟩ := hret y hyN hyS
    exact ⟨hyc, (hzero _ hyV hFy).2, hg, hP.differentiableAt (hN.mem_nhds hyN),
      (hc.contDiffAt (hV.mem_nhds hyV)).differentiableAt one_ne_zero, hD⟩
  · refine ⟨⟨hz, by simpa [hPz] using hzV⟩, ?_⟩
    have := (hmem 0 h0).2.2.1
    rw [hγ0] at this
    simp [hPz, this, hδ']
  · simpa [hγ0] using (hmem 0 h0).2.2.2.2
  · obtain ⟨hV', hF', -, hpos, hker'⟩ := hmem 0 h0
    simpa [hγ0] using hΩ₀ _ (hVN hV') hF' _ hker' hpos

/-- A map with positive derivative at `s` carries the right neighbourhoods of `s` to right
neighbourhoods, and the left ones to left ones. -/
theorem tendsto_nhdsGT_and_nhdsLT_of_hasDerivAt_pos {h : ℝ → ℝ} {s d : ℝ} (hh : HasDerivAt h d s)
    (hd : 0 < d) :
    Tendsto h (𝓝[>] s) (𝓝[>] (h s)) ∧ Tendsto h (𝓝[<] s) (𝓝[<] (h s)) := by
  have hev := (hasDerivAt_iff_tendsto_slope.1 hh).eventually (Ioi_mem_nhds hd)
  rw [← nhdsLT_sup_nhdsGT, eventually_sup] at hev
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩,
    tendsto_nhdsWithin_iff.2 ⟨hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩⟩
  · filter_upwards [hev.2, self_mem_nhdsWithin] with u hu hus
    rw [slope_def_field] at hu
    exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hus)).1 hu)
  · filter_upwards [hev.1, self_mem_nhdsWithin] with u hu hus
    rw [slope_def_field] at hu
    rcases div_pos_iff.1 hu with h' | h'
    · linarith [h'.2, show u < s from hus]
    · exact show h u < h s by linarith [h'.1]

section Count

variable {S : SubMulAction G X} {Ω : X → X →L[ℝ] ℝ}

/-- The space of orbits in the invariant set `S`. -/
abbrev OrbitSpace (S : SubMulAction G X) : Type _ := Quotient (MulAction.orbitRel G S)

/-- The orbit of a point of `S`. -/
abbrev orbitClass (x : S) : OrbitSpace S := Quotient.mk (MulAction.orbitRel G S) x

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem quotientMk_eq_iff {x y : S} : orbitClass x = orbitClass y ↔ ∃ g : G, g • (x : X) = y := by
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [← hg, SubMulAction.val_smul, inv_smul_smul]⟩
  · rintro ⟨g, hg⟩
    exact ⟨g⁻¹, Subtype.ext (by rw [SubMulAction.val_smul, ← hg, inv_smul_smul])⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem orbitClass_out (ζ : OrbitSpace S) : orbitClass ζ.out = ζ :=
  Quotient.out_eq ζ

variable [ContinuousConstSMul G X]

omit [NormedSpace ℝ X] in

theorem continuousConstSMul_subMulAction (S : SubMulAction G X) : ContinuousConstSMul G S :=
  ⟨fun g => continuous_induced_rng.2 ((continuous_const_smul g).comp continuous_subtype_val)⟩

omit [NormedSpace ℝ X] in
theorem isOpenQuotientMap_quotientMk : IsOpenQuotientMap (orbitClass (S := S)) :=
  haveI := continuousConstSMul_subMulAction S
  MulAction.isOpenQuotientMap_quotientMk

/-- The chart of the orbit space given by an oriented slice. -/
theorem IsOrientedSlice.exists_chart {z : X} {γ : ℝ → X} {c : X → ℝ} {δ : ℝ} {N : Set X}
    {P : X → X} (h : IsOrientedSlice S Ω z γ c δ N P) :
    ∃ φ : OpenPartialHomeomorph ℝ (OrbitSpace S), φ.source = Ioo (-δ) δ ∧
      (∀ s, ∀ hs : s ∈ Ioo (-δ) δ, φ s = orbitClass ⟨γ s, (h.mem s hs).1⟩) ∧
      ∀ y : S, (y : X) ∈ N → orbitClass y ∈ φ.target ∧ φ.symm (orbitClass y) = c (P y) := by
  classical
  set f : ℝ → OrbitSpace S := fun s =>
    if hs : s ∈ Ioo (-δ) δ then orbitClass ⟨γ s, (h.mem s hs).1⟩
    else orbitClass ⟨γ 0, (h.mem 0 ⟨by linarith [h.pos], h.pos⟩).1⟩ with hf
  have hfs : ∀ s (hs : s ∈ Ioo (-δ) δ), f s = orbitClass ⟨γ s, (h.mem s hs).1⟩ :=
    fun s hs => dif_pos hs
  have hfP : ∀ y : S, (y : X) ∈ N → c (P y) ∈ Ioo (-δ) δ ∧ f (c (P y)) = orbitClass y := by
    intro y hy
    obtain ⟨hI, hγc, ⟨g, hg⟩, -⟩ := h.retraction y hy y.2
    refine ⟨hI, ?_⟩
    rw [hfs _ hI, quotientMk_eq_iff]
    exact ⟨g⁻¹, show g⁻¹ • γ (c (P y)) = (y : X) by rw [hγc, ← hg, inv_smul_smul]⟩
  have hinj : InjOn f (Ioo (-δ) δ) := by
    intro s hs t ht hst
    rw [hfs s hs, hfs t ht, quotientMk_eq_iff] at hst
    obtain ⟨hsS, hsN, hsP, hsc⟩ := h.mem s hs
    obtain ⟨htS, htN, htP, htc⟩ := h.mem t ht
    have := h.orbit _ hsN _ htN hsS htS hst
    rw [hsP, htP] at this
    rw [← hsc, ← htc, this]
  set e := hinj.toPartialEquiv f (Ioo (-δ) δ)
  have hNS : IsOpen ((Subtype.val : S → X) ⁻¹' N) := h.isOpen.preimage continuous_subtype_val
  have htarget : e.target = orbitClass '' (Subtype.val ⁻¹' N) := by
    ext ζ
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨γ s, (h.mem s hs).1⟩, (h.mem s hs).2.1, (hfs s hs).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, (hfP y hy).1, (hfP y hy).2⟩
  have hsymm : ∀ y : S, (y : X) ∈ N → e.symm (orbitClass y) = c (P y) := fun y hy => by
    rw [← (hfP y hy).2]
    exact e.left_inv (hfP y hy).1
  have hopen : IsOpen e.target := htarget ▸ isOpenQuotientMap_quotientMk.isOpenMap _ hNS
  have hcont : ContinuousOn f (Ioo (-δ) δ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Ioo (-δ) δ).domRestrict f =
        orbitClass ∘ fun s : Ioo (-δ) δ => (⟨γ s, (h.mem s s.2).1⟩ : S) :=
      funext fun s => hfs s s.2
    rw [this]
    have hγ : Continuous fun s : Ioo (-δ) δ => γ s := continuous_iff_continuousAt.2 fun s =>
      ((h.velocity s.1 s.2).1.continuousAt).comp continuous_subtype_val.continuousAt
    exact isOpenQuotientMap_quotientMk.continuous.comp (hγ.subtype_mk _)
  have hcont' : ContinuousOn e.symm e.target := by
    intro ζ hζ
    obtain ⟨y, hy, rfl⟩ := htarget ▸ hζ
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← isOpenQuotientMap_quotientMk.map_nhds_eq, tendsto_map'_iff]
    obtain ⟨-, -, -, hPd, hcd, -⟩ := h.retraction y hy y.2
    have hlim : Tendsto (fun w : S => c (P w)) (𝓝 y) (𝓝 (c (P y))) :=
      (hcd.continuousAt.comp hPd.continuousAt).tendsto.comp continuous_subtype_val.continuousAt
    rw [hsymm y hy]
    exact hlim.congr' ((eventually_of_mem (hNS.mem_nhds hy) fun w hw => (hsymm w hw).symm))
  exact ⟨⟨⟨e, hcont, hcont'⟩, isOpen_Ioo, hopen⟩, rfl, hfs,
    fun y hy => ⟨htarget ▸ mem_image_of_mem _ hy, hsymm y hy⟩⟩

variable (hsmul : ∀ (g : G) (y : X), DifferentiableAt ℝ (fun x => g • x) y)
  (hΩ : ∀ (g : G), ∀ y ∈ S, ∀ w, Ω (g • y) (fderiv ℝ (fun x => g • x) y w) = Ω y w)

omit [ContinuousConstSMul G X] in
include hsmul hΩ in
/-- Two oriented slices through one orbit orient it the same way. -/
theorem IsOrientedSlice.transition {z z' : X} {γ γ' : ℝ → X} {c c' : X → ℝ} {δ δ' : ℝ}
    {N N' : Set X} {P P' : X → X} (h : IsOrientedSlice S Ω z γ c δ N P)
    (h' : IsOrientedSlice S Ω z' γ' c' δ' N' P') {φ φ' : OpenPartialHomeomorph ℝ (OrbitSpace S)}
    (hφ : ∀ s, ∀ hs : s ∈ Ioo (-δ) δ, φ s = orbitClass ⟨γ s, (h.mem s hs).1⟩)
    (hφ' : ∀ s, ∀ hs : s ∈ Ioo (-δ') δ', φ' s = orbitClass ⟨γ' s, (h'.mem s hs).1⟩)
    (hsymm : ∀ y : S, (y : X) ∈ N' → orbitClass y ∈ φ'.target ∧ φ'.symm (orbitClass y) = c' (P' y))
    {s s' : ℝ} (hs : s ∈ Ioo (-δ) δ) (hs' : s' ∈ Ioo (-δ') δ') (he : φ s = φ' s') :
    map φ (𝓝[>] s) ≤ map φ' (𝓝[>] s') ∧ map φ (𝓝[<] s) ≤ map φ' (𝓝[<] s') := by
  rw [hφ s hs, hφ' s' hs', quotientMk_eq_iff] at he
  obtain ⟨g, hg⟩ := he
  replace hg : g • γ s = γ' s' := hg
  obtain ⟨hsS', hsN', hsP', hsc'⟩ := h'.mem s' hs'
  obtain ⟨hγd, hpos⟩ := h.velocity s hs
  obtain ⟨-, -, -, hP'd, hc'd, hΩP⟩ := h'.retraction _ hsN' hsS'
  set η : ℝ → X := fun u => P' (g • γ u) with hηdef
  have hηd : HasDerivAt η (fderiv ℝ P' (γ' s') (fderiv ℝ (fun x => g • x) (γ s) (deriv γ s))) s :=
    hP'd.hasFDerivAt.comp_hasDerivAt_of_eq s
      ((hsmul g _).hasFDerivAt.comp_hasDerivAt s hγd.hasDerivAt) hg.symm
  have hηs : η s = γ' s' := by simp only [hηdef, hg, hsP']
  set hmap : ℝ → ℝ := fun u => c' (η u)
  have hhd : HasDerivAt hmap (fderiv ℝ c' (γ' s')
      (fderiv ℝ P' (γ' s') (fderiv ℝ (fun x => g • x) (γ s) (deriv γ s)))) s :=
    (hsP' ▸ hc'd).hasFDerivAt.comp_hasDerivAt_of_eq s hηd hηs.symm
  have hhs : hmap s = s' := by simp only [hmap, hηs, hsc']
  set d := fderiv ℝ c' (γ' s')
    (fderiv ℝ P' (γ' s') (fderiv ℝ (fun x => g • x) (γ s) (deriv γ s)))
  -- near `s` the curve `η` runs along `γ'`
  have hev : ∀ᶠ u in 𝓝 s, u ∈ Ioo (-δ) δ ∧ g • γ u ∈ N' :=
    (isOpen_Ioo.eventually_mem hs).and
      ((((hsmul g (γ s)).continuousAt.comp hγd.continuousAt)).preimage_mem_nhds
        (h'.isOpen.mem_nhds (by simpa [hg] using hsN')))
  have hrun : ∀ᶠ u in 𝓝 s, γ' (hmap u) = η u ∧ φ u = φ' (hmap u) := by
    filter_upwards [hev] with u hu
    have huS : g • γ u ∈ S := S.smul_mem g (h.mem u hu.1).1
    obtain ⟨hI, hγc, -⟩ := h'.retraction _ hu.2 huS
    refine ⟨hγc, ?_⟩
    obtain ⟨ht, hy⟩ := hsymm ⟨_, huS⟩ hu.2
    have hq : orbitClass ⟨γ u, (h.mem u hu.1).1⟩ = orbitClass ⟨g • γ u, huS⟩ :=
      quotientMk_eq_iff.2 ⟨g, rfl⟩
    rw [hφ u hu.1, hq, ← φ'.right_inv ht, hy]
  have heq : d • deriv γ' s' =
      fderiv ℝ P' (γ' s') (fderiv ℝ (fun x => g • x) (γ s) (deriv γ s)) :=
    ((h'.velocity s' hs').1.hasDerivAt.scomp_of_eq s hhd hhs.symm).unique
      (hηd.congr_of_eventuallyEq (hrun.mono fun u hu => hu.1))
  have hd : 0 < d := by
    have h1 := congrArg (Ω (γ' s')) heq
    rw [map_smul, smul_eq_mul] at h1
    have h2 := hΩP (fderiv ℝ (fun x => g • x) (γ s) (deriv γ s))
    rw [hsP'] at h2
    have h3 := hΩ g _ (h.mem s hs).1 (deriv γ s)
    rw [hg] at h3
    rw [h2, h3] at h1
    exact (mul_pos_iff_of_pos_right (h'.velocity s' hs').2).1 (by rw [h1]; exact hpos)
  obtain ⟨hR, hL⟩ := tendsto_nhdsGT_and_nhdsLT_of_hasDerivAt_pos hhd hd
  rw [hhs] at hR hL
  have hev' : ∀ l ≤ 𝓝 s, map φ l = map φ' (map hmap l) := fun l hl => by
    rw [map_map]
    exact map_congr ((hrun.mono fun u hu => hu.2).filter_mono hl)
  exact ⟨(hev' _ nhdsWithin_le_nhds).le.trans (map_mono hR),
    (hev' _ nhdsWithin_le_nhds).le.trans (map_mono hL)⟩

include hsmul hΩ in
/-- **Signed counts of orbits.**  Let every point of the invariant set `S` have an oriented
slice, let the orbit space be Hausdorff, and let `τ` be continuous, invariant and with compact
fundamental piece over `[a, b]`.  If at the points over the ends `τ` has non-zero derivative
along the slice, with sign `ε`, then finite sets of representatives of the orbits over `a` and
over `b` have the same sum of signs. -/
theorem sum_sign_eq {τ : X → ℝ} (hτc : Continuous τ) (hτ : ∀ (g : G), ∀ y ∈ S, τ (g • y) = τ y)
    (hclosed : IsClosed {p : S × S | ∃ g : G, g • (p.1 : X) = p.2}) {a b : ℝ} (hab : a < b)
    {K : Set X} (hKS : K ⊆ S) (hK : IsCompact K)
    (hcov : ∀ y ∈ S, τ y ∈ Icc a b → ∃ g : G, g • y ∈ K) {ε : X → ℤ}
    (hslice : ∀ z ∈ S, ∃ (γ : ℝ → X) (c : X → ℝ) (δ : ℝ) (N : Set X) (P : X → X),
      IsOrientedSlice S Ω z γ c δ N P ∧ z ∈ N ∧
        (τ z = a ∨ τ z = b → (ε z = 1 ∨ ε z = -1) ∧
          ∃ d : ℝ, HasDerivAt (τ ∘ γ) d 0 ∧ 0 < (ε z : ℝ) * d))
    {Ra Rb : Finset X} (hRa : ∀ r ∈ Ra, r ∈ S ∧ τ r = a) (hRb : ∀ r ∈ Rb, r ∈ S ∧ τ r = b)
    (hRa' : ∀ y ∈ S, τ y = a → ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r)
    (hRb' : ∀ y ∈ S, τ y = b → ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) :
    ∑ r ∈ Ra, ε r = ∑ r ∈ Rb, ε r := by
  classical
  choose γ c δ N P hsl hzN hend using hslice
  choose φ hsrc hφ hsymm using fun z hz => (hsl z hz).exists_chart
  have h0 : ∀ z hz, (0 : ℝ) ∈ Ioo (-δ z hz) (δ z hz) := fun z hz =>
    ⟨by linarith [(hsl z hz).pos], (hsl z hz).pos⟩
  have hcentre : ∀ z : S, φ z z.2 0 = orbitClass z := fun z => by
    rw [hφ z z.2 0 (h0 z z.2)]
    exact congrArg orbitClass (Subtype.ext (hsl z z.2).centre)
  -- the one sided filters
  set L : OrbitSpace S → Filter (OrbitSpace S) :=
    fun ζ => map (φ ζ.out ζ.out.2) (𝓝[<] 0) with hLdef
  set R : OrbitSpace S → Filter (OrbitSpace S) :=
    fun ζ => map (φ ζ.out ζ.out.2) (𝓝[>] 0) with hRdef
  have hLR : ∀ z (hz : z ∈ S), ∀ s ∈ Ioo (-δ z hz) (δ z hz),
      map (φ z hz) (𝓝[<] s) = L (φ z hz s) ∧ map (φ z hz) (𝓝[>] s) = R (φ z hz s) := by
    intro z hz s hs
    set ζ := φ z hz s with hζdef
    have hζ : φ z hz s = φ ζ.out ζ.out.2 0 := by
      rw [hcentre, orbitClass_out]
    have h1 := (hsl z hz).transition hsmul hΩ (hsl _ ζ.out.2) (hφ z hz) (hφ _ _) (hsymm _ _) hs
      (h0 _ ζ.out.2) hζ
    have h2 := (hsl _ ζ.out.2).transition hsmul hΩ (hsl z hz) (hφ _ _) (hφ z hz) (hsymm _ _)
      (h0 _ ζ.out.2) hs hζ.symm
    exact ⟨le_antisymm h1.2 h2.2, le_antisymm h1.1 h2.1⟩
  have hcurve : Topology.IsOrientedCurve L R := fun ζ => by
    refine ⟨φ ζ.out ζ.out.2, ?_, fun s hs => hLR _ _ s (hsrc ζ.out ζ.out.2 ▸ hs)⟩
    have h := (φ ζ.out ζ.out.2).map_source (x := 0) (by rw [hsrc]; exact h0 _ _)
    rwa [hcentre, orbitClass_out] at h
  have : T2Space (OrbitSpace S) := by
    refine (t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_quotientMk).2 ?_
    simpa only [quotientMk_eq_iff] using hclosed
  -- the function and the signs on the orbit space
  set T : OrbitSpace S → ℝ := Quotient.lift (fun y : S => τ y) fun x y hxy => by
    obtain ⟨g, hg⟩ := quotientMk_eq_iff.1 (Quotient.sound hxy)
    rw [← hg, hτ g x x.2]
  have hT : ∀ y : S, T (orbitClass y) = τ y := fun _ => rfl
  have hTc : Continuous T := (hτc.comp continuous_subtype_val).quotient_lift _
  have hsigns : ∀ y : S, τ y = a ∨ τ y = b →
      (ε y = 1 ∧ (∀ᶠ w in L (orbitClass y), T w < τ y) ∧ ∀ᶠ w in R (orbitClass y), τ y < T w) ∨
        (ε y = -1 ∧ (∀ᶠ w in L (orbitClass y), τ y < T w) ∧
          ∀ᶠ w in R (orbitClass y), T w < τ y) := by
    intro y hy
    obtain ⟨hε, d, hd, hdε⟩ := hend y y.2 hy
    obtain ⟨h1, h2⟩ := hLR y y.2 0 (h0 y y.2)
    rw [hcentre] at h1 h2
    rw [← h1, ← h2]
    simp only [eventually_map]
    have hγ0 : τ (γ y y.2 0) = τ y := by rw [(hsl y y.2).centre]
    have hTγ : ∀ᶠ u in 𝓝 (0 : ℝ), T (φ y y.2 u) = (τ ∘ γ y y.2) u := by
      filter_upwards [isOpen_Ioo.mem_nhds (h0 y y.2)] with u hu
      rw [hφ y y.2 u hu, hT]
      rfl
    rcases hε with hε | hε <;> rw [hε] at hdε <;> push_cast at hdε
    · obtain ⟨hR', hL'⟩ := tendsto_nhdsGT_and_nhdsLT_of_hasDerivAt_pos hd (by linarith)
      rw [Function.comp_apply, hγ0] at hR' hL'
      refine Or.inl ⟨hε, ?_, ?_⟩
      · filter_upwards [hL'.eventually self_mem_nhdsWithin, hTγ.filter_mono nhdsWithin_le_nhds]
          with u hu hu' using hu'.symm ▸ hu
      · filter_upwards [hR'.eventually self_mem_nhdsWithin, hTγ.filter_mono nhdsWithin_le_nhds]
          with u hu hu' using hu'.symm ▸ hu
    · obtain ⟨hR', hL'⟩ := tendsto_nhdsGT_and_nhdsLT_of_hasDerivAt_pos hd.neg (by linarith)
      simp only [Pi.neg_apply, Function.comp_apply, hγ0] at hR' hL'
      refine Or.inr ⟨hε, ?_, ?_⟩
      · filter_upwards [hL'.eventually self_mem_nhdsWithin, hTγ.filter_mono nhdsWithin_le_nhds]
          with u hu hu'
        rw [hu']
        exact neg_lt_neg_iff.1 hu
      · filter_upwards [hR'.eventually self_mem_nhdsWithin, hTγ.filter_mono nhdsWithin_le_nhds]
          with u hu hu'
        rw [hu']
        exact neg_lt_neg_iff.1 hu
  set εQ : OrbitSpace S → ℤ := fun ζ => ε (ζ.out : X)
  have hεQ : ∀ y : S, τ y = a ∨ τ y = b → εQ (orbitClass y) = ε y := by
    intro y hy
    have hy' : τ ((orbitClass y).out : X) = τ y := by rw [← hT, ← hT, orbitClass_out]
    have hout := hsigns (orbitClass y).out (by rwa [hy'])
    rw [orbitClass_out, hy'] at hout
    have hne := hcurve.neBot (orbitClass y)
    rcases hsigns y hy with ⟨e, hl, -⟩ | ⟨e, hl, -⟩ <;>
      rcases hout with ⟨e', hl', -⟩ | ⟨e', hl', -⟩
    · exact e'.trans e.symm
    · exact absurd (hl.and hl') fun h => by
        have := hne.1
        obtain ⟨w, hw, hw'⟩ := h.exists
        exact lt_asymm hw hw'
    · exact absurd (hl.and hl') fun h => by
        have := hne.1
        obtain ⟨w, hw, hw'⟩ := h.exists
        exact lt_asymm hw hw'
    · exact e'.trans e.symm
  have hC : IsCompact (T ⁻¹' Icc a b) := by
    have hK' : IsCompact ((Subtype.val : S → X) ⁻¹' K) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by
        intro x hx
        exact ⟨⟨x, hKS hx⟩, rfl⟩)
    refine (hK'.image isOpenQuotientMap_quotientMk.continuous).of_isClosed_subset
      (isClosed_Icc.preimage hTc) fun ζ hζ => ?_
    obtain ⟨y, rfl⟩ := isOpenQuotientMap_quotientMk.surjective ζ
    obtain ⟨g, hg⟩ := hcov y y.2 hζ
    exact ⟨⟨g • (y : X), S.smul_mem g y.2⟩, hg, (quotientMk_eq_iff.2 ⟨g, rfl⟩).symm⟩
  obtain ⟨hfa, hfb, hsum⟩ := hcurve.finsum_mem_fibre_eq hTc hab hC (ε := εQ) fun ζ hζ => by
    obtain ⟨y, rfl⟩ := isOpenQuotientMap_quotientMk.surjective ζ
    rw [hεQ y hζ]
    exact hsigns y hζ
  -- the representatives list the fibres
  have hlist : ∀ (R₀ : Finset X) (v : ℝ), (v = a ∨ v = b) → (∀ r ∈ R₀, r ∈ S ∧ τ r = v) →
      (∀ y ∈ S, τ y = v → ∃! r, r ∈ R₀ ∧ ∃ g : G, g • y = r) →
      ∑ᶠ ζ ∈ T ⁻¹' {v}, εQ ζ = ∑ r ∈ R₀, ε r := by
    intro R₀ v hv hR hR'
    rw [← Finset.sum_attach]
    set f : R₀ → (OrbitSpace S) := fun r => orbitClass ⟨r, (hR r r.2).1⟩
    have hf : Function.Injective f := by
      intro r r' h
      obtain ⟨g, hg⟩ := quotientMk_eq_iff.1 h
      obtain ⟨w, -, huniq⟩ := hR' r (hR r r.2).1 (hR r r.2).2
      exact Subtype.ext ((huniq r ⟨r.2, 1, one_smul _ _⟩).trans
        (huniq r' ⟨r'.2, g, hg⟩).symm)
    have hrange : T ⁻¹' {v} = range f := by
      ext ζ
      constructor
      · intro hζ
        obtain ⟨y, rfl⟩ := isOpenQuotientMap_quotientMk.surjective ζ
        obtain ⟨r, ⟨hr, g, hg⟩, -⟩ := hR' y y.2 hζ
        exact ⟨⟨r, hr⟩, (quotientMk_eq_iff.2 ⟨g, hg⟩).symm⟩
      · rintro ⟨r, rfl⟩
        exact (hR r r.2).2
    rw [hrange, finsum_mem_range hf, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun r _ =>
      hεQ ⟨r, (hR r r.2).1⟩ (by rw [(hR r r.2).2]; exact hv)
  rw [← hlist Ra a (Or.inl rfl) hRa hRa', ← hlist Rb b (Or.inr rfl) hRb hRb']
  exact hsum

end Count

end OrientedZeroCount

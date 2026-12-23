/-
Caps in the hole of a rooted picture slide off its column, towards Habiro's Theorem 5.12 on pure
braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.ChartExists
import Canon.Bridge.Proofs.Clasper.RootedSlab.PictureExists
import Canon.Bridge.Proofs.Clasper.PureBraid.TangleMotion
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Plug
import Canon.Lemmas.Clasper.RootedSlab.ExchangeIsotopy
import Canon.Lemmas.Clasper.RootedSlab.FamilyIsotopy
import Canon.Lemmas.Clasper.RootedSlab.BallChart
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.AmbientMotion
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze

/-!
# Caps slide off the column of a rooted picture

If nothing passes the hole of the root, the surgery map of a rooted picture moves the lines over
the band as an isotopy does.  A configuration that can be pushed out of the hole along vertical
lines, as caps over segments of the hole can, is therefore carried by the surgery map to an
isotopic one.

## Main results

* `Clasper.RootedSlab.IsRootPicture.exists_isotopy_lines`: the lines over the band points.
* `Clasper.RootedSlab.IsRootPicture.exists_isotopy_free`: configurations off the hole.
* `Clasper.RootedSlab.IsRootPicture.exists_isotopy_top`, `exists_isotopy_bot`: configurations
  that slide off the column downwards or upwards.
* `Clasper.RootedSlab.IsRootPicture.isIsotopic_of_caps_top`, `isIsotopic_of_caps_bot`: the same
  for tangles.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Clasper.RootedSlab

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The strip of the band is open. -/
theorem isOpen_band : IsOpen band :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const))

/-- The strip of the band is star-shaped about `2`. -/
theorem starConvex_band : StarConvex ℝ (2 : ℂ) band := by
  refine Convex.starConvex (fun x hx y hy a b ha hb hab => ?_) ⟨by norm_num, by norm_num, by simp⟩
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · simpa using (convex_Ioi (17 / 10 : ℝ)) x1 y1 ha hb hab
  · simpa using (convex_Iio (7 / 2 : ℝ)) x2 y2 ha hb hab
  · have := (convex_Ioo (-(11 / 5 : ℝ)) (11 / 5)) (abs_lt.1 x3) (abs_lt.1 y3) ha hb hab
    simpa [abs_lt] using this

namespace ProductChart

variable (Θ : ProductChart)

/-- The heights of the open slab form an open interval around those of the column. -/
theorem exists_height_image : ∃ lo hi : ℝ, lo < -(95 / 100) ∧ 95 / 100 < hi ∧
    Θ.height '' Ioo 0 1 = Ioo lo hi := by
  obtain ⟨a, ha, ha'⟩ := Θ.covers (-(95 / 100)) (by norm_num)
  obtain ⟨b, hb, hb'⟩ := Θ.covers (95 / 100) (by norm_num)
  rcases Θ.height.continuous.strictMono_of_inj Θ.height.injective with hm | hm
  · refine ⟨Θ.height 0, Θ.height 1, ha' ▸ hm ha.1, hb' ▸ hm hb.2,
      Subset.antisymm (image_subset_iff.2 fun t ht => ⟨hm ht.1, hm ht.2⟩) fun s hs => ?_⟩
    obtain ⟨t, rfl⟩ := Θ.height.surjective s
    exact ⟨t, ⟨hm.lt_iff_lt.1 hs.1, hm.lt_iff_lt.1 hs.2⟩, rfl⟩
  · refine ⟨Θ.height 1, Θ.height 0, ha' ▸ hm ha.2, hb' ▸ hm hb.1,
      Subset.antisymm (image_subset_iff.2 fun t ht => ⟨hm ht.2, hm ht.1⟩) fun s hs => ?_⟩
    obtain ⟨t, rfl⟩ := Θ.height.surjective s
    exact ⟨t, ⟨hm.lt_iff_gt.1 hs.2, hm.lt_iff_gt.1 hs.1⟩, rfl⟩

end ProductChart

namespace IsRootPicture

variable {ι : Type*} {k : ℕ} {τ : ι → ℝ × ℂ → ℝ × ℂ} {r : ι} {Z : Set ℂ}
  {f : ℝ × ℂ → ℝ × ℂ}

/-- With the hole unused, the surgery map moves the lines over the band points as an isotopy
does. -/
theorem exists_isotopy_lines (h : IsRootPicture k τ r Z f) (Θ : ProductChart) {n : ℕ}
    {p : Fin n → ℂ} (hp : ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i) (hr : range p = Z) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      ∀ ζ ∈ Z, ∀ s, ψ.toFun 1 (s, ζ) = f (s, ζ) := by
  obtain ⟨ν, S, hf, hS⟩ := h.exchange
  obtain ⟨X, hX⟩ := exists_map_eq Θ hf hS hp fun i s =>
    h.notMem_tubeCores (.inl (.inl (hr ▸ mem_range_self i))) s
  have hpic : IsPicture Θ f p X := by
    refine ⟨hp, fun i => ?_⟩
    simp only [image_image, hX, Canon.SlabTangle.straight_toFun]
    exact image_congr fun t _ => by simp [ProductChart.map, hp]
  obtain ⟨ψ₀, hψ₀, hψX⟩ := Canon.SlabTangle.IsIsotopic.exists_supportedIsotopy
    (.symm _ _ (h.isotopic Θ n p X (hr.le.trans subset_union_left) hr.ge hpic))
  obtain ⟨ψ, -, hψ, -⟩ := ψ₀.exists_push (I := 𝓘(ℝ, ℝ × ℂ)) (j := Θ.map) (O := univ)
    isOpen_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
    Θ.contDiff_map.contMDiff.contMDiffOn Θ.map_injective.injOn
    (fun x _ => by
      rw [mfderiv_eq_fderiv]
      have hd := ((Θ.contDiff_inv.differentiable (by simp)) _).hasFDerivAt.comp x
        ((Θ.contDiff_map.differentiable (by simp)) x).hasFDerivAt
      have hd' := ((Θ.contDiff_map.differentiable (by simp)) _).hasFDerivAt.comp (Θ.map x)
        ((Θ.contDiff_inv.differentiable (by simp)) (Θ.map x)).hasFDerivAt
      rw [show Θ.inv ∘ Θ.map = id from funext Θ.inv_map] at hd
      rw [show Θ.map ∘ Θ.inv = id from funext Θ.map_inv, Θ.inv_map] at hd'
      have e := hd.unique (hasFDerivAt_id x)
      have e' := hd'.unique (hasFDerivAt_id _)
      exact bijective_iff_has_inverse.2
        ⟨fderiv ℝ Θ.inv (Θ.map x), fun v => congrArg (fun L : V →L[ℝ] V => L v) e,
          fun v => congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ × ℂ => L v) e'⟩)
    (subset_univ _)
  refine ⟨ψ, fun ζ hζ s => ?_⟩
  obtain ⟨i, rfl⟩ := hr.symm ▸ hζ
  obtain ⟨t, rfl⟩ := Θ.height.surjective s
  have hst : Θ.map ((Canon.SlabTangle.straight n 0).toFun i t) = (Θ.height t, p i) := by
    simp [ProductChart.map, hp]
  change ψ.toFun 1 (Θ.height t, p i) = f (Θ.height t, p i)
  rw [← hst, hψ 1 _ (mem_univ _)]
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · rw [hψX i t ht, hX, hst]
  · rw [ψ₀.fixed 1 _ fun hm => ht (Ioo_subset_Icc_self (by simpa using (hψ₀ hm).1)), hst]
    refine (hf.apply_of_notMem _ fun hm => ht ?_).symm
    obtain ⟨z, hz, hzt⟩ := Θ.covers _ (hS hm).1.le
    exact Θ.height.injective hzt ▸ Ioo_subset_Icc_self hz

/-- A compact configuration that meets the column in lines over the band points only is carried
by the surgery map as by an isotopy supported between the heights of the column. -/
theorem exists_isotopy_free (h : IsRootPicture k τ r Z f) (Θ : ProductChart) {n : ℕ}
    {p : Fin n → ℂ} (hp : ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i) (hr : range p = Z)
    {L : Set (ℝ × ℂ)} (hL : IsCompact L)
    (hfree : ∀ x ∈ L, |x.1| ≤ 95 / 100 → (‖x.2 - 1‖ ≤ 21 / 10 ∨ x.2 ∈ band) → x.2 ∈ Z) :
    ∃ φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      φ.support ⊆ Ioo (-(95 / 100)) (95 / 100) ×ˢ univ ∧ ∀ x ∈ L, φ.toFun 1 x = f x := by
  obtain ⟨ν, S, hf, hS⟩ := h.exchange
  -- a disc a little larger than that of the root
  obtain ⟨ρ, hρ, hfar⟩ : ∃ ρ : ℝ, 21 / 10 < ρ ∧
      ∀ x ∈ L, |x.1| ≤ 95 / 100 → x.2 ∉ band → ρ ≤ ‖x.2 - 1‖ := by
    set A := L ∩ ({x | |x.1| ≤ 95 / 100} ∩ {x | x.2 ∉ band})
    have hA : IsCompact A := hL.inter_right ((isClosed_le continuous_fst.abs continuous_const).inter
      (isOpen_band.preimage continuous_snd).isClosed_compl)
    rcases A.eq_empty_or_nonempty with he | hne
    · exact ⟨3, by norm_num, fun x hx h1 h2 =>
        ((eq_empty_iff_forall_notMem.1 he) x ⟨hx, h1, h2⟩).elim⟩
    obtain ⟨a, ⟨ha, ha1, ha2⟩, hmin⟩ := hA.exists_isMinOn hne
      (f := fun x : ℝ × ℂ => ‖x.2 - 1‖) (by fun_prop)
    exact ⟨_, not_le.1 fun hle => ha2 (h.subset_band (hfree a ha ha1 (.inl hle))),
      fun x hx h1 h2 => hmin ⟨hx, h1, h2⟩⟩
  set W : Set ℂ := ball 1 ρ ∪ band
  have hW : IsOpen W := isOpen_ball.union isOpen_band
  have h2W : (2 : ℂ) ∈ ball (1 : ℂ) ρ := by
    rw [mem_ball_iff_norm]
    norm_num
    linarith
  set A : Set ℂ := Prod.snd '' S ∪ Z
  obtain ⟨R, hR, hRi, hRd, hRW, hRA⟩ := exists_planeSqueeze_starConvex (A := A) hW
    (((convex_ball _ _).starConvex h2W).union starConvex_band) (.inl h2W)
    ((hf.isCompact.image continuous_snd).union h.finite.isCompact)
    (union_subset (by
        rintro _ ⟨q, hq, rfl⟩
        exact (hS hq).2.imp (fun hn => by rw [mem_ball_iff_norm]; linarith) id)
      (h.subset_band.trans subset_union_right))
  obtain ⟨b, hb0, hb, hSb⟩ : ∃ b, 0 ≤ b ∧ b < 95 / 100 ∧ ∀ q ∈ S, |q.1| ≤ b := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, by norm_num, by simp [he]⟩
    obtain ⟨a, ha, hmax⟩ := hf.isCompact.exists_isMaxOn hne
      (f := fun q : ℝ × ℂ => |q.1|) (by fun_prop)
    exact ⟨_, abs_nonneg _, (hS ha).1, fun q hq => hmax hq⟩
  obtain ⟨σ, hσ, hσd, hσr, hσb⟩ := Canon.SlabTangle.exists_interval_squeeze
    (neg_lt_neg hb) (by linarith) hb
  set κ : ℝ × ℂ → ℝ × ℂ := Prod.map σ R
  have hκi : Injective κ := (strictMono_of_deriv_pos hσd).injective.prodMap hRi
  have hκS : ∀ q ∈ S, κ q = q := fun q hq =>
    Prod.ext (hσb _ (abs_le.1 (hSb q hq))) (hRA (.inl (mem_image_of_mem _ hq)))
  obtain ⟨ψ, hψ⟩ := h.exists_isotopy_lines Θ hp hr
  obtain ⟨φ, hφs, hφ, -⟩ := ψ.exists_push (I := 𝓘(ℝ, ℝ × ℂ)) (j := κ) (O := univ) isOpen_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint)
    (hσ.prodMap hR).contMDiff.contMDiffOn hκi.injOn
    (fun x _ => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      (smoothPosAt_productMap hσ (hσd _) hR (hRd _)).preservesAt) (subset_univ _)
  refine ⟨φ, hφs ▸ ?_, fun x hx => ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨hσr _, mem_univ _⟩
  by_cases hxκ : x ∈ range κ
  · obtain ⟨⟨s, ζ⟩, rfl⟩ := hxκ
    have hs : |σ s| ≤ 95 / 100 := abs_le.2 ⟨(hσr s).1.le, (hσr s).2.le⟩
    have hζ' : R ζ ∈ Z := by
      by_cases hb' : R ζ ∈ band
      · exact hfree _ hx hs (.inr hb')
      · have : ρ ≤ ‖R ζ - 1‖ := hfar _ hx hs hb'
        rcases hRW (mem_range_self ζ) with h' | h'
        · rw [mem_ball_iff_norm] at h'
          linarith
        · exact absurd h' hb'
    have hζ : ζ ∈ Z := by
      exact hRi (hRA (.inr hζ')) ▸ hζ'
    have hcore := h.notMem_tubeCores (.inl (.inl hζ)) s
    rw [hφ 1 _ (mem_univ _), hψ ζ hζ s]
    by_cases hm : (s, ζ) ∈ S
    · rw [hκS _ hm, hκS _ (apply_mem_of_mem hf hcore hm)]
    · rw [hf.apply_of_notMem _ hm, hf.apply_of_notMem _ fun hm' =>
        hm (by rwa [hκi (hκS _ hm')] at hm')]
  · rw [φ.fixed 1 x fun hm => hxκ (image_subset_range _ _ (hφs ▸ hm)),
      hf.apply_of_notMem x fun hm => hxκ ⟨x, hκS x hm⟩]

/-- A configuration is pushed out of the hole along vertical lines by an increasing map of the
heights; then the surgery map carries it as an isotopy does. -/
theorem exists_isotopy_push (h : IsRootPicture k τ r Z f) (Θ : ProductChart) {n : ℕ}
    {p : Fin n → ℂ} (hp : ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i) (hr : range p = Z)
    {K : Set ℂ} (hK : IsCompact K) (hKh : K ⊆ interior hole) {L : Set (ℝ × ℂ)} (hL : IsCompact L)
    (hcol : ∀ x ∈ L, |x.1| ≤ 95 / 100 → (‖x.2 - 1‖ ≤ 21 / 10 ∨ x.2 ∈ band) → x.2 ∈ Z ∪ K)
    {lo hi l u : ℝ} (hlo : lo < -(95 / 100)) (hhi : 95 / 100 < hi) (hl : lo < l) (hu : u < hi)
    {sq : ℝ → ℝ} (hsq : ContDiff ℝ ∞ sq) (hsqd : ∀ t, 0 < deriv sq t)
    (hfix : ∀ t, t ∉ Ioo l u → sq t = t)
    (hkey : ∀ x ∈ L, x.2 ∈ interior hole → ∀ s ∈ Icc (0 : ℝ) 1, (x.2 ∈ K → s = 1) →
      95 / 100 < |x.1 + s * (sq x.1 - x.1)|) :
    ∃ φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      φ.support ⊆ Ioo lo hi ×ˢ univ ∧ ∀ x ∈ L, φ.toFun 1 x = f x := by
  obtain ⟨ν, S, hf, hS⟩ := h.exchange
  obtain ⟨C, hC, hKC, hCh⟩ := exists_compact_between hK isOpen_interior hKh
  obtain ⟨χ, hχ0, hχ1, hχr⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℂ)
    isOpen_interior.isClosed_compl hK.isClosed (disjoint_left.2 fun x hx hxK => hx (hKC hxK))
  have hχ : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contMDiff.contDiff
  have hslope : ∀ t (w : ℂ), -1 < deriv (fun v => χ w * (sq v - v)) t := fun t w => by
    have hd : HasDerivAt (fun v => χ w * (sq v - v)) (χ w * (deriv sq t - 1)) t :=
      ((hsq.differentiable (by simp) t).hasDerivAt.sub (hasDerivAt_id t)).const_mul _
    rw [hd.deriv]
    rcases (hχr w).1.eq_or_lt with e | e
    · rw [← e, zero_mul]
      norm_num
    · nlinarith [(hχr w).2, mul_pos e (hsqd t)]
  have hout : ∀ q ∉ Icc l u ×ˢ C, χ q.2 * (sq q.1 - q.1) = 0 := fun q hq => by
    by_cases hc : q.2 ∈ C
    · rw [hfix _ fun hm => hq ⟨Ioo_subset_Icc_self hm, hc⟩, sub_self, mul_zero]
    · rw [show χ q.2 = 0 from hχ0 fun hi => hc (interior_subset hi), zero_mul]
  obtain ⟨ψ, hψs, hψ⟩ := SupportedIsotopy.exists_vertical (g := fun q => χ q.2 * (sq q.1 - q.1))
    ((hχ.comp contDiff_snd).mul ((hsq.comp contDiff_fst).sub contDiff_fst))
    (isCompact_Icc.prod hC) hout hslope
  have hψ1 : ∀ q, ψ.toFun 1 q = (q.1 + χ q.2 * (sq q.1 - q.1), q.2) := fun q => by
    rw [hψ, Real.smoothTransition.one, one_mul]
  have hdisj : Disjoint ψ.support (GraphClasper.tubeCores τ) := by
    rw [hψs, disjoint_left]
    rintro q ⟨-, hq⟩
    exact h.notMem_tubeCores (.inl (.inr (interior_subset (hCh hq)))) q.1
  have hcore : ∀ x ∈ L, x ∉ GraphClasper.tubeCores τ := fun x hx hc => by
    have hx' := hS (hf.cores_subset hc)
    rcases hcol x hx hx'.1.le hx'.2 with hZ | hxK
    · exact h.notMem_tubeCores (.inl (.inl hZ)) x.1 hc
    · exact h.notMem_tubeCores (.inl (.inr (interior_subset (hKh hxK)))) x.1 hc
  obtain ⟨ψf, hψfs, hψf⟩ := hf.exists_isotopy ψ hdisj
  obtain ⟨φ, hφs, hφ⟩ := h.exists_isotopy_free Θ hp hr
    (hL.image (ψ.contMDiff 1).continuous) (by
      rintro _ ⟨x, hx, rfl⟩ h1 h2
      rw [hψ1] at h1 h2 ⊢
      by_cases hc : x.2 ∈ interior hole
      · exact absurd h1 (not_le.2 (hkey x hx hc _ (hχr x.2) fun hxK => hχ1 hxK))
      · have hχx : χ x.2 = 0 := hχ0 fun hi => hc (hCh (interior_subset hi))
        simp only [hχx, zero_mul, add_zero] at h1
        exact (hcol x hx h1 h2).resolve_right fun hxK => hc (hKh hxK))
  refine ⟨(ψ.trans φ).trans ψf.symm, ?_, fun x hx => ?_⟩
  · simp only [SupportedIsotopy.trans_support, SupportedIsotopy.symm_support, hψfs, hψs]
    refine union_subset (union_subset ?_ (hφs.trans ?_)) ?_
    · exact prod_mono (fun t ht => ⟨hl.trans_le ht.1, ht.2.trans_lt hu⟩) (subset_univ _)
    · exact prod_mono (Ioo_subset_Ioo hlo.le hhi.le) Subset.rfl
    · rintro _ ⟨q, hq, rfl⟩
      by_cases hm : q ∈ S
      · obtain ⟨h1, h2⟩ := abs_lt.1 (hS (apply_mem_of_mem hf
          (disjoint_left.1 hdisj (hψs ▸ hq)) hm)).1
        exact ⟨⟨hlo.trans h1, h2.trans hhi⟩, mem_univ _⟩
      · rw [hf.apply_of_notMem _ hm]
        exact ⟨⟨hl.trans_le hq.1.1, hq.1.2.trans_lt hu⟩, mem_univ _⟩
  · simp only [SupportedIsotopy.trans_toFun, SupportedIsotopy.symm_toFun]
    rw [hφ _ (mem_image_of_mem _ hx), ← hψf 1 x (hcore x hx), ψf.left_inv]

/-- Whatever lies over the hole above the bottom of the column slides off it downwards: the
surgery map carries the configuration as an isotopy does. -/
theorem exists_isotopy_top (h : IsRootPicture k τ r Z f) (Θ : ProductChart) {n : ℕ}
    {p : Fin n → ℂ} (hp : ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i) (hr : range p = Z)
    {K : Set ℂ} (hK : IsCompact K) (hKh : K ⊆ interior hole) {L : Set (ℝ × ℂ)} (hL : IsCompact L)
    (hcol : ∀ x ∈ L, |x.1| ≤ 95 / 100 → (‖x.2 - 1‖ ≤ 21 / 10 ∨ x.2 ∈ band) → x.2 ∈ Z ∪ K)
    {lo hi : ℝ} (hlo : lo < -(95 / 100)) (hhi : 95 / 100 < hi)
    (htop : ∀ x ∈ L, x.2 ∈ interior hole → -(95 / 100) ≤ x.1 → x.2 ∈ K ∧ x.1 < hi) :
    ∃ φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      φ.support ⊆ Ioo lo hi ×ˢ univ ∧ ∀ x ∈ L, φ.toFun 1 x = f x := by
  set M := Prod.fst '' (L ∩ ({x | -(95 / 100) ≤ x.1} ∩ {x | x.2 ∈ K})) ∪ {95 / 100}
  have hM : IsCompact M := ((hL.inter_right ((isClosed_le continuous_const continuous_fst).inter
    (hK.isClosed.preimage continuous_snd))).image continuous_fst).union isCompact_singleton
  obtain ⟨b, hbM, hb⟩ := hM.exists_isGreatest ⟨_, .inr rfl⟩
  have hbhi : b < hi := by
    rcases hbM with ⟨x, ⟨hx, h1, h2⟩, rfl⟩ | rfl
    · exact (htop x hx (hKh h2) h1).2
    · exact hhi
  have hb95 : 95 / 100 ≤ b := hb (.inr rfl)
  set a := (lo + -(95 / 100)) / 2 with ha
  obtain ⟨sq, hsq, hsqd, hfix, hsqb⟩ := Canon.exists_increasing_squeeze
    (l := (lo + a) / 2) (l' := a) (m := a) (r' := b) (r := (b + hi) / 2)
    (δ := (-(95 / 100) - a) / 2) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
  have hbelow : ∀ t, t ≤ b → sq t < -(95 / 100) := fun t ht => by
    have h1 := (strictMono_of_deriv_pos hsqd).monotone ht
    have h2 := abs_lt.1 (hsqb b ⟨by linarith, le_rfl⟩)
    linarith
  refine h.exists_isotopy_push Θ hp hr hK hKh hL hcol hlo hhi (l := (lo + a) / 2)
    (u := (b + hi) / 2) (by linarith) (by linarith) hsq hsqd hfix fun x hx hc s hs hsK =>
      lt_abs.2 (.inr ?_)
  by_cases h95 : -(95 / 100) ≤ x.1
  · obtain ⟨hxK, -⟩ := htop x hx hc h95
    have := hbelow x.1 (hb (.inl ⟨x, ⟨hx, h95, hxK⟩, rfl⟩))
    rw [hsK hxK]
    linarith
  · have h2 := hbelow x.1 (by linarith)
    rcases le_total (sq x.1) x.1 with hle | hle <;> nlinarith [hs.1, hs.2]

/-- Whatever lies over the hole below the top of the column slides off it upwards: the surgery
map carries the configuration as an isotopy does. -/
theorem exists_isotopy_bot (h : IsRootPicture k τ r Z f) (Θ : ProductChart) {n : ℕ}
    {p : Fin n → ℂ} (hp : ∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i) (hr : range p = Z)
    {K : Set ℂ} (hK : IsCompact K) (hKh : K ⊆ interior hole) {L : Set (ℝ × ℂ)} (hL : IsCompact L)
    (hcol : ∀ x ∈ L, |x.1| ≤ 95 / 100 → (‖x.2 - 1‖ ≤ 21 / 10 ∨ x.2 ∈ band) → x.2 ∈ Z ∪ K)
    {lo hi : ℝ} (hlo : lo < -(95 / 100)) (hhi : 95 / 100 < hi)
    (hbot : ∀ x ∈ L, x.2 ∈ interior hole → x.1 ≤ 95 / 100 → x.2 ∈ K ∧ lo < x.1) :
    ∃ φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ),
      φ.support ⊆ Ioo lo hi ×ˢ univ ∧ ∀ x ∈ L, φ.toFun 1 x = f x := by
  set M := Prod.fst '' (L ∩ ({x | x.1 ≤ 95 / 100} ∩ {x | x.2 ∈ K})) ∪ {-(95 / 100)}
  have hM : IsCompact M := ((hL.inter_right ((isClosed_le continuous_fst continuous_const).inter
    (hK.isClosed.preimage continuous_snd))).image continuous_fst).union isCompact_singleton
  obtain ⟨b, hbM, hb⟩ := hM.exists_isLeast ⟨_, .inr rfl⟩
  have hblo : lo < b := by
    rcases hbM with ⟨x, ⟨hx, h1, h2⟩, rfl⟩ | rfl
    · exact (hbot x hx (hKh h2) h1).2
    · exact hlo
  have hb95 : b ≤ -(95 / 100) := hb (.inr rfl)
  set a := (hi + 95 / 100) / 2 with ha
  obtain ⟨sq, hsq, hsqd, hfix, hsqb⟩ := Canon.exists_increasing_squeeze
    (l := (lo + b) / 2) (l' := b) (m := a) (r' := a) (r := (a + hi) / 2)
    (δ := (a - 95 / 100) / 2) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
  have habove : ∀ t, b ≤ t → 95 / 100 < sq t := fun t ht => by
    have h1 := (strictMono_of_deriv_pos hsqd).monotone ht
    have h2 := abs_lt.1 (hsqb b ⟨le_rfl, by linarith⟩)
    linarith
  refine h.exists_isotopy_push Θ hp hr hK hKh hL hcol hlo hhi (l := (lo + b) / 2)
    (u := (a + hi) / 2) (by linarith) (by linarith) hsq hsqd hfix fun x hx hc s hs hsK =>
      lt_abs.2 (.inl ?_)
  by_cases h95 : x.1 ≤ 95 / 100
  · obtain ⟨hxK, -⟩ := hbot x hx hc h95
    have := habove x.1 (hb (.inl ⟨x, ⟨hx, h95, hxK⟩, rfl⟩))
    rw [hsK hxK]
    linarith
  · have h2 := habove x.1 (by linarith)
    rcases le_total (sq x.1) x.1 with hle | hle <;> nlinarith [hs.1, hs.2]

/-- An isotopy supported in the open slab of a product chart moves a tangle to an isotopic
one. -/
theorem _root_.Clasper.RootedSlab.exists_moved_map (Θ : ProductChart)
    (φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))
    (hφ : φ.support ⊆ (Θ.height '' Ioo 0 1) ×ˢ univ) {n : ℕ} (Y : Canon.SlabTangle n 0) :
    ∃ Y' : Canon.SlabTangle n 0,
      (∀ i t, Θ.map (Y'.toFun i t) = φ.toFun 1 (Θ.map (Y.toFun i t))) ∧ Y.IsIsotopic Y' := by
  have hs : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => φ.toFun q.1 q.2 := by
    have h := φ.contMDiff_toFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  have hsi : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => φ.invFun q.1 q.2 := by
    have h := φ.contMDiff_invFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  let Φ : Canon.AmbientIsotopy :=
    { toFun := fun u x => Θ.inv (φ.toFun u (Θ.map x))
      invFun := fun u x => Θ.inv (φ.invFun u (Θ.map x))
      smooth := Θ.contDiff_inv.comp (hs.comp (contDiff_fst.prodMk
        (Θ.contDiff_map.comp contDiff_snd)))
      smooth_inv := Θ.contDiff_inv.comp (hsi.comp (contDiff_fst.prodMk
        (Θ.contDiff_map.comp contDiff_snd)))
      left_inv := fun u x => by rw [Θ.map_inv, φ.left_inv, Θ.inv_map]
      right_inv := fun u x => by rw [Θ.map_inv, φ.right_inv, Θ.inv_map]
      map_zero := fun x => by rw [φ.map_zero, Θ.inv_map] }
  obtain ⟨Y', hY', hYY'⟩ := Canon.SlabTangle.exists_moved Φ
    (φ.isCompact_support.image Θ.contDiff_inv.continuous) (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨z, hz, hzq⟩ := (hφ hq).1
      refine ⟨?_, fun ⟨j, _⟩ => j.elim0⟩
      simpa [ProductChart.inv, ← hzq] using hz)
    (fun u y hy => by
      show Θ.inv _ = y
      rw [φ.fixed u _ fun hm => hy ⟨_, hm, Θ.inv_map y⟩, Θ.inv_map]) Y
  exact ⟨Y', fun i t => by rw [hY']; exact Θ.map_inv _, hYY'⟩

/-- A tangle on which a surgery map acts as an isotopy supported in the open slab is isotopic to
its image. -/
theorem _root_.Clasper.RootedSlab.isIsotopic_of_isotopy {g : ℝ × ℂ → ℝ × ℂ} (Θ : ProductChart)
    {n : ℕ} {X Y : Canon.SlabTangle n 0}
    (φ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))
    (hφ : φ.support ⊆ (Θ.height '' Ioo 0 1) ×ˢ univ)
    (heq : ∀ x ∈ Θ.map '' Y.image, φ.toFun 1 x = g x)
    (hX : ∀ i, Θ.map '' (X.toFun i '' Icc 0 1) = g '' (Θ.map '' (Y.toFun i '' Icc 0 1))) :
    X.IsIsotopic Y := by
  obtain ⟨Y', hY', hYY'⟩ := exists_moved_map Θ φ hφ Y
  refine .trans _ _ _ (Canon.SlabTangle.isIsotopic_of_image_eq fun i => ?_) (.symm _ _ hYY')
  apply Θ.map_injective.image_injective
  rw [hX i]
  simp only [image_image, hY']
  exact image_congr fun t ht => heq _ ⟨_, mem_iUnion.2 ⟨i, t, ht, rfl⟩, rfl⟩

/-- The image of a tangle in a product chart is compact. -/
theorem _root_.Clasper.RootedSlab.isCompact_map_image (Θ : ProductChart) {n : ℕ}
    (Y : Canon.SlabTangle n 0) : IsCompact (Θ.map '' Y.image) :=
  (isCompact_iUnion fun i => isCompact_Icc.image (Y.smooth i).continuous).image
    Θ.contDiff_map.continuous

/-- **Caps slide down through the column.**  If all that a tangle has over the hole of the root,
from the bottom of the column upwards, lies over a compact part of the hole and short of the
upper face, the surgery map carries the tangle to an isotopic one. -/
theorem isIsotopic_of_caps_top (h : IsRootPicture k τ r Z f) (Θ : ProductChart)
    {K : Set ℂ} (hK : IsCompact K) (hKh : K ⊆ interior hole) {n : ℕ} {X Y : Canon.SlabTangle n 0}
    (hcol : ∀ x ∈ Θ.map '' Y.image, |x.1| ≤ 95 / 100 → (‖x.2 - 1‖ ≤ 21 / 10 ∨ x.2 ∈ band) →
      x.2 ∈ Z ∪ K)
    (htop : ∀ x ∈ Θ.map '' Y.image, x.2 ∈ interior hole → -(95 / 100) ≤ x.1 →
      x.2 ∈ K ∧ x.1 ∈ Θ.height '' Ioo 0 1)
    (hX : ∀ i, Θ.map '' (X.toFun i '' Icc 0 1) = f '' (Θ.map '' (Y.toFun i '' Icc 0 1))) :
    X.IsIsotopic Y := by
  obtain ⟨m, p, hr⟩ := h.finite.fin_embedding
  obtain ⟨Θ₀, -, hp⟩ := exists_productChart Θ.height Θ.covers p.injective
  obtain ⟨lo, hi, hlo, hhi, himg⟩ := Θ.exists_height_image
  rw [himg] at htop
  obtain ⟨φ, hφs, hφ⟩ := h.exists_isotopy_top Θ₀ hp hr hK hKh (isCompact_map_image Θ Y) hcol
    hlo hhi fun x hx h1 h2 => ⟨(htop x hx h1 h2).1, (htop x hx h1 h2).2.2⟩
  exact isIsotopic_of_isotopy Θ φ (himg ▸ hφs) hφ hX

/-- **Caps slide up through the column.**  If all that a tangle has over the hole of the root,
from the top of the column downwards, lies over a compact part of the hole and short of the lower
face, the surgery map carries the tangle to an isotopic one. -/
theorem isIsotopic_of_caps_bot (h : IsRootPicture k τ r Z f) (Θ : ProductChart)
    {K : Set ℂ} (hK : IsCompact K) (hKh : K ⊆ interior hole) {n : ℕ} {X Y : Canon.SlabTangle n 0}
    (hcol : ∀ x ∈ Θ.map '' Y.image, |x.1| ≤ 95 / 100 → (‖x.2 - 1‖ ≤ 21 / 10 ∨ x.2 ∈ band) →
      x.2 ∈ Z ∪ K)
    (hbot : ∀ x ∈ Θ.map '' Y.image, x.2 ∈ interior hole → x.1 ≤ 95 / 100 →
      x.2 ∈ K ∧ x.1 ∈ Θ.height '' Ioo 0 1)
    (hX : ∀ i, Θ.map '' (X.toFun i '' Icc 0 1) = f '' (Θ.map '' (Y.toFun i '' Icc 0 1))) :
    X.IsIsotopic Y := by
  obtain ⟨m, p, hr⟩ := h.finite.fin_embedding
  obtain ⟨Θ₀, -, hp⟩ := exists_productChart Θ.height Θ.covers p.injective
  obtain ⟨lo, hi, hlo, hhi, himg⟩ := Θ.exists_height_image
  rw [himg] at hbot
  obtain ⟨φ, hφs, hφ⟩ := h.exists_isotopy_bot Θ₀ hp hr hK hKh (isCompact_map_image Θ Y) hcol
    hlo hhi fun x hx h1 h2 => ⟨(hbot x hx h1 h2).1, (hbot x hx h1 h2).2.1⟩
  exact isIsotopic_of_isotopy Θ φ (himg ▸ hφs) hφ hX

end IsRootPicture

end Clasper.RootedSlab

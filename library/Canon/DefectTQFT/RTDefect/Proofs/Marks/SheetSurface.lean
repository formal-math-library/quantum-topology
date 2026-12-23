/-
The smooth surface of a wall which is cut off a little inside the ends.
-/
import Canon.DefectTQFT.Proofs.RTDefect.WallSurface
import Canon.DefectTQFT.RTDefect.Proofs.Marks.BandStructure
import Canon.DefectTQFT.RTDefect.Proofs.Marks.WallBand
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.Manifold.SupportedExtension

/-!
# The surface of the sheets

A wall cut off at a small depth is a compact smooth surface with boundary at that depth, which
near it is coordinatised by the depth and the circles.

## Main definitions and results

* `FieldTheoryResults.RTDefect.depthShift d u`: the depth `d` further inside.
* `FieldTheoryResults.RTDefect.IsEndFlat.exists_sheetSurface`: the surface.
-/

open Set Filter Function Topology TopologicalSpace BordismB DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- The depth `d` further inside. -/
def depthShift (d : ℝ) (u : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  Manifold.halfLineMk (Manifold.halfLineCoord u + d)

/-- The coordinate of a shifted depth. -/
theorem halfLineCoord_depthShift {d : ℝ} (hd : 0 ≤ d) (u : EuclideanHalfSpace 1) :
    Manifold.halfLineCoord (depthShift d u) = Manifold.halfLineCoord u + d :=
  Manifold.halfLineCoord_mk_of_nonneg (add_nonneg (Manifold.halfLineCoord_nonneg u) hd)

/-- A parameter of the depths between `ε / 5` and `3 ε / 4` which is `ε / 4` at zero. -/
private def depthParam (ε r : ℝ) : ℝ :=
  ε / 5 + 11 * ε / 20 * (Real.exp r / (10 + Real.exp r))

/-- The parameter of a depth. -/
private theorem exists_depthParam {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ (depthParam ε) ∧ StrictMono (depthParam ε) ∧
      depthParam ε 0 = ε / 4 ∧ (∀ r, depthParam ε r ∈ Ioo (ε / 5) (3 * ε / 4)) ∧
      ContDiffOn ℝ ∞ τ (Ioo (ε / 5) (3 * ε / 4)) ∧ (∀ r, τ (depthParam ε r) = r) ∧
      (∀ u ∈ Ioo (ε / 5) (3 * ε / 4), depthParam ε (τ u) = u) ∧
      IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (depthParam ε) := by
  have hpos : ∀ r : ℝ, 0 < 10 + Real.exp r := fun r => by positivity
  have hsm : ContDiff ℝ ∞ (depthParam ε) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.div
      (contDiff_const.add Real.contDiff_exp) fun r => (hpos r).ne'))
  have hd : ∀ r, HasDerivAt (depthParam ε)
      (11 * ε / 20 * (10 * Real.exp r / (10 + Real.exp r) ^ 2)) r := fun r => by
    have h := ((Real.hasDerivAt_exp r).div ((Real.hasDerivAt_exp r).const_add 10) (hpos r).ne')
    exact (((h.const_mul (11 * ε / 20)).const_add (ε / 5))).congr_deriv (by ring)
  have hd' : ∀ r, 0 < deriv (depthParam ε) r := fun r => by rw [(hd r).deriv]; positivity
  have hmem : ∀ r, depthParam ε r ∈ Ioo (ε / 5) (3 * ε / 4) := fun r => by
    have h1 : 0 < Real.exp r / (10 + Real.exp r) := div_pos (Real.exp_pos r) (hpos r)
    have h2 : Real.exp r / (10 + Real.exp r) < 1 := (div_lt_one (hpos r)).2 (by linarith)
    constructor <;> simp only [depthParam] <;> nlinarith
  obtain ⟨hopen, τ, hτ, hτd⟩ := SmoothReparam.exists_contDiffOn_leftInverse hsm hd'
  have hsurj : ∀ u ∈ Ioo (ε / 5) (3 * ε / 4), ∃ r, depthParam ε r = u := fun u hu => by
    set w := (u - ε / 5) / (11 * ε / 20) with hw
    have h0 : 0 < w := div_pos (by linarith [hu.1]) (by positivity)
    have h1 : w < 1 := (div_lt_one (by positivity)).2 (by linarith [hu.2])
    refine ⟨Real.log (10 * w / (1 - w)), ?_⟩
    have : 0 < 1 - w := by linarith
    have h3 : Real.exp (Real.log (10 * w / (1 - w))) / (10 + Real.exp (Real.log (10 * w / (1 - w))))
        = w := by
      rw [Real.exp_log (by positivity)]
      field_simp
      ring
    rw [depthParam, h3, hw]
    field_simp
    ring
  have hr : range (depthParam ε) = Ioo (ε / 5) (3 * ε / 4) :=
    Subset.antisymm (range_subset_iff.2 hmem) hsurj
  rw [hr] at hopen hτ
  refine ⟨τ, hsm, strictMono_of_deriv_pos hd', ?_, hmem, hτ, hτd, fun u hu => ?_, fun r => ?_⟩
  · simp [depthParam]; ring
  · obtain ⟨r, rfl⟩ := hsurj u hu
    rw [hτd]
  · let Φ : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ :=
      { toFun := depthParam ε
        invFun := τ
        source := univ
        target := Ioo (ε / 5) (3 * ε / 4)
        map_source' := fun x _ => hmem x
        map_target' := fun _ _ => mem_univ _
        left_inv' := fun x _ => hτd x
        right_inv' := fun u hu => by
          obtain ⟨x, rfl⟩ := hsurj u hu
          rw [hτd]
        open_source := isOpen_univ
        open_target := isOpen_Ioo
        contMDiffOn_toFun := hsm.contMDiff.contMDiffOn
        contMDiffOn_invFun := hτ.contMDiffOn }
    exact Φ.isLocalDiffeomorphAt _ _ _ (mem_univ r)

variable {M N : ClosedOrientedManifold 2} {ι ι' : Type*} {V : BordismB M N}
  {e : ι → Circle × ℝ → M.carrier} {e' : ι' → Circle × ℝ → N.carrier}
  [Finite ι] [Finite ι'] [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace ι']
  [DiscreteTopology ι'] {S F : Set V.carrier} {ε : ℝ}

/-- **The surface of the sheets**: the wall cut off at the depth `ε / 4` is a compact smooth
surface with boundary at that depth, coordinatised near it by the depth and the circles. -/
theorem IsEndFlat.exists_sheetSurface (h : IsEndFlat V e e' S F ε)
    (hb : IsOpenEmbedding (endBand V e e')) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : T2Space L) (_ : CompactSpace L)
      (_ : ChartedSpace (EuclideanHalfSpace 2) L) (_ : IsManifold (𝓡∂ 2) ∞ L)
      (v : L → V.carrier), IsEmbedding v ∧ range v = S \ endZone V (Iio (ε / 4)) ∧
      (∀ (i : ι ⊕ ι') (g : EuclideanHalfSpace 1 × Circle → L) (q : EuclideanHalfSpace 1 × Circle),
        Manifold.halfLineCoord q.1 < ε / 2 →
        (∀ᶠ p in 𝓝 q, v (g p) = endBand V e e' (depthShift (ε / 4) p.1, (i, p.2), 0)) →
        IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ g q) ∧
      ∀ x, x ∈ (𝓡∂ 2).boundary L ↔ v x ∈ endZone V {ε / 4} := by
  classical
  have hε := h.pos
  let X := ↥(S \ endZone V (Icc 0 (ε / 6)))
  have hXopen : IsOpen ((Subtype.val : S → V.carrier) ⁻¹' (endZone V (Icc 0 (ε / 6)))ᶜ) :=
    (isClosed_endZone isClosed_Icc fun _ h' => h'.2).isOpen_compl.preimage continuous_subtype_val
  let inc : X → S := fun x => ⟨x.1, x.2.1⟩
  have hince : IsOpenEmbedding inc := by
    refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
    convert hXopen using 1
    ext x
    exact ⟨by rintro ⟨y, rfl⟩; exact y.2.2, fun hx => ⟨⟨x.1, x.2, hx⟩, rfl⟩⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 h.isClosed.isCompact
  have : LocallyCompactSpace X := hince.locallyCompactSpace
  have hX : Canon.HasPlaneCharts X := fun x => by
    have hx : (x : V.carrier) ∈ (𝓡∂ (2 + 1)).interior V.carrier := by
      rw [← ModelWithCorners.compl_boundary, mem_compl_iff, boundary_eq_endZone]
      exact fun h' => x.2.2 (endZone_mono (singleton_subset_iff.2
        (show (0 : ℝ) ∈ Icc 0 (ε / 6) from ⟨le_rfl, by linarith⟩)) h')
    obtain ⟨φ, hφ, hφS⟩ := h.exists_chart _ x.2.1 hx
    obtain ⟨c, hc⟩ := hφS.exists_chart (x := inc x) hφ
    have : Nonempty X := ⟨x⟩
    exact ⟨(hince.toOpenPartialHomeomorph inc).trans (c.trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph),
      by simpa using hc⟩
  -- the bands, by the depth
  let cl : ℝ → Icc (11 * ε / 60) (9 * ε / 10) := projIcc _ _ (by linarith)
  have hcl : ∀ r, Manifold.halfLineCoord (Manifold.halfLineMk (cl r : ℝ)) = cl r := fun r =>
    Manifold.halfLineCoord_mk_of_nonneg (by linarith [(cl r).2.1])
  have hcl' : ∀ r, r ∈ Icc (11 * ε / 60) (9 * ε / 10) → (cl r : ℝ) = r := fun r hr =>
    congrArg Subtype.val (projIcc_of_mem (by linarith) hr)
  let eX : ((ι ⊕ ι') × Circle) × ℝ → X := fun q =>
    ⟨endBand V e e' (Manifold.halfLineMk (cl q.2 : ℝ), q.1, 0),
      (h.endBand_mem_iff _ (by rw [hcl]; linarith [(cl q.2).2.2])).2 rfl, fun h' => by
        rw [endBand_mem_endZone, hcl] at h'
        linarith [(cl q.2).2.1, h'.2]⟩
  have hmidX : ∀ x : X, ∀ A ⊆ Iio ε, (x : V.carrier) ∈ endZone V A →
      ∃ w, ∃ u ∈ A, 0 ≤ u ∧ (x : V.carrier) = endBand V e e' (Manifold.halfLineMk u, w, 0) :=
    fun x A hA hx => by
      obtain ⟨⟨u, w, r⟩, hq⟩ := h.exists_endBand _ x.2.1 (endZone_mono hA hx)
      rw [← hq, endBand_mem_endZone] at hx
      obtain rfl : r = 0 := (h.endBand_mem_iff _ (hA hx)).1 (hq ▸ x.2.1)
      exact ⟨w, _, hx, Manifold.halfLineCoord_nonneg u, by rw [Manifold.halfLineMk_coord, hq]⟩
  have heX : IsOpenEmbedding fun q : ((ι ⊕ ι') × Circle) × Ioo (11 * ε / 60) (9 * ε / 10) =>
      eX (q.1, (q.2 : ℝ)) := by
    have hc : ∀ r : Ioo (11 * ε / 60) (9 * ε / 10), (cl r : ℝ) = r := fun r =>
      hcl' r (Ioo_subset_Icc_self r.2)
    let re : ((ι ⊕ ι') × Circle) × Ioo (11 * ε / 60) (9 * ε / 10) ≃ₜ
        Ioo (11 * ε / 60) (9 * ε / 10) × ((ι ⊕ ι') × Circle) := Homeomorph.prodComm _ _
    have hv : IsEmbedding ((Subtype.val : X → V.carrier) ∘
        fun q : ((ι ⊕ ι') × Circle) × Ioo (11 * ε / 60) (9 * ε / 10) => eX (q.1, (q.2 : ℝ))) := by
      have hh := hb.isEmbedding.comp (((isOpenEmbedding_halfLineMk
        (a := 11 * ε / 60) (b := 9 * ε / 10) (by linarith)).isEmbedding.prodMap
        (isEmbedding_prodMkLeft (0 : ℝ))).comp re.isEmbedding)
      convert hh using 1
      funext q
      simp [eX, re, hc, Prod.map]
    refine ⟨IsEmbedding.of_comp ((IsEmbedding.subtypeVal.isInducing.continuous_iff).2 hv.continuous)
      continuous_subtype_val hv, ?_⟩
    convert (isOpen_endZone isOpen_Ioo).preimage
      (continuous_subtype_val : Continuous (Subtype.val : X → V.carrier)) using 1
    · ext x
      constructor
      · rintro ⟨q, rfl⟩
        show endBand V e e' _ ∈ endZone V (Ioo (11 * ε / 60) (9 * ε / 10))
        rw [endBand_mem_endZone, hcl, hc]
        exact q.2.2
      · intro hx
        obtain ⟨w, u, hu, -, hq⟩ := hmidX x _ (fun t ht => by
          show t < ε; linarith [ht.2]) hx
        exact ⟨(w, ⟨u, hu⟩), Subtype.ext (by rw [hq]; simp [eX, hcl' u (Ioo_subset_Icc_self hu)])⟩
  -- the smooth structure
  let W : Opens X := ⟨Subtype.val ⁻¹' (endZone V (Icc 0 (ε / 5)))ᶜ,
    (isClosed_endZone isClosed_Icc fun _ h' => h'.2).isOpen_compl.preimage continuous_subtype_val⟩
  have hK : IsCompact (Subtype.val ⁻¹' (S \ endZone V (Iio (3 * ε / 4))) : Set X) :=
    IsInducing.subtypeVal.isCompact_preimage'
      (h.isClosed.sdiff (isOpen_endZone isOpen_Iio)).isCompact fun x hx => by
        rw [Subtype.range_coe]
        exact ⟨hx.1, fun h' => hx.2 (endZone_mono (fun t ht => show t < _ by linarith [ht.2]) h')⟩
  have hW : (W : Set X) ⊆ eX '' (univ ×ˢ Icc (ε / 5) (3 * ε / 4)) ∪
      Subtype.val ⁻¹' (S \ endZone V (Iio (3 * ε / 4))) := fun x hx => by
    by_cases hx' : (x : V.carrier) ∈ endZone V (Iio (3 * ε / 4))
    · obtain ⟨w, u, hu, hu0, hq⟩ := hmidX x _ (fun t ht => by
        show t < ε; linarith [show t < 3 * ε / 4 from ht]) hx'
      have hu5 : ε / 5 ≤ u := le_of_not_gt fun hlt => hx (by
        rw [hq, endBand_mem_endZone, Manifold.halfLineCoord_mk_of_nonneg hu0]
        exact ⟨hu0, hlt.le⟩)
      have hu' : u < 3 * ε / 4 := hu
      exact .inl ⟨(w, u), ⟨mem_univ _, hu5, hu'.le⟩, Subtype.ext (by
        rw [hq]; simp [eX, hcl' u ⟨by linarith, by linarith⟩])⟩
    · exact .inr ⟨x.2.1, hx'⟩
  obtain ⟨cs, hM, hband⟩ := exists_isManifold_bands hX eX heX
    (a := ε / 5) (b := 3 * ε / 4) (by linarith) (by linarith) hK hW
  obtain ⟨τ, hd, hdm, hd0, hdI, hτ, hτd, hdτ, hdloc⟩ := exists_depthParam hε
  have hdcl : ∀ r, (cl (depthParam ε r) : ℝ) = depthParam ε r := fun r =>
    hcl' _ ⟨by linarith [(hdI r).1], by linarith [(hdI r).2]⟩
  let e₂ : ((ι ⊕ ι') × Circle) × ℝ → W := fun q => ⟨eX (q.1, depthParam ε q.2), by
    show endBand V e e' _ ∉ endZone V (Icc 0 (ε / 5))
    rw [endBand_mem_endZone, hcl, hdcl]
    exact fun h' => absurd h'.2 (hdI q.2).1.not_ge⟩
  have he₂v : ∀ q A, (e₂ q).1.1 ∈ endZone V A ↔ depthParam ε q.2 ∈ A := fun q A => by
    show endBand V e e' _ ∈ _ ↔ _
    rw [endBand_mem_endZone, hcl, hdcl]
  have he₂ : ∀ i z r, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞
      (fun p : Circle × ℝ => e₂ ((i, p.1), p.2)) (z, r) := fun i z r =>
    hband i _ (depthParam ε) z r (hdloc r) (Ioo_subset_Icc_self (hdI r))
      (Eventually.of_forall fun _ => rfl)
  let L : Set W := {x | x.1.1 ∉ endZone V (Iio (ε / 4))}
  have hL : ∀ q, e₂ q ∈ L ↔ 0 ≤ q.2 := fun q => by
    show ¬ _ ↔ _
    rw [he₂v, mem_Iio, not_lt, ← hd0]
    exact hdm.le_iff_le
  have hvW : Continuous fun x : W => x.1.1 := continuous_subtype_val.comp continuous_subtype_val
  have hwall : ∀ x : W, x.1.1 ∈ endZone V {ε / 4} → ∃ w, e₂ (w, 0) = x := fun x hx => by
    obtain ⟨w, u, rfl, -, hq⟩ := hmidX x.1 _ (singleton_subset_iff.2
      (show ε / 4 ∈ Iio ε by simp; linarith)) hx
    exact ⟨w, Subtype.ext (Subtype.ext (by
      rw [hq]; simp [e₂, eX, hd0, hcl' (ε / 4) ⟨by linarith, by linarith⟩]))⟩
  have hint : ∀ x ∈ L, x ∈ interior L ↔ x.1.1 ∉ endZone V {ε / 4} := by
    intro x hx
    refine ⟨fun hi hz => ?_, fun hz => mem_interior.2
      ⟨(fun x : W => x.1.1) ⁻¹' (endZone V (Icc 0 (ε / 4)))ᶜ, fun y hy => ?_,
        (isClosed_endZone isClosed_Icc fun _ h' => h'.2).isOpen_compl.preimage hvW, ?_⟩⟩
    · obtain ⟨w, rfl⟩ := hwall x hz
      have hc : Continuous fun r => e₂ (w, r) :=
        ((he₂ w.1 w.2 · |>.contMDiffAt.continuousAt.comp
          (Continuous.prodMk_right w.2).continuousAt) |> continuous_iff_continuousAt.2)
      obtain ⟨r, hr, hr0⟩ := ((((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
        ).eventually_mem (mem_interior_iff_mem_nhds.1 hi)).and self_mem_nhdsWithin).exists
      exact absurd ((hL _).1 hr) (not_le.2 hr0)
    · exact fun h' => hy (by
        rcases h' with ⟨p, hp, e'⟩ | ⟨p, hp, e'⟩
        · exact .inl ⟨p, ⟨Manifold.halfLineCoord_nonneg _, le_of_lt hp⟩, e'⟩
        · exact .inr ⟨p, ⟨Manifold.halfLineCoord_nonneg _, le_of_lt hp⟩, e'⟩)
    · intro h'
      rcases h' with ⟨p, hp, e'⟩ | ⟨p, hp, e'⟩
      · rcases hp.2.lt_or_eq with hlt | heq
        · exact hx (.inl ⟨p, hlt, e'⟩)
        · exact hz (.inl ⟨p, heq, e'⟩)
      · rcases hp.2.lt_or_eq with hlt | heq
        · exact hx (.inr ⟨p, hlt, e'⟩)
        · exact hz (.inr ⟨p, heq, e'⟩)
  obtain ⟨csL, hML, hval, -, hintL, hret⟩ := exists_isManifold_half_annuli (e := e₂)
    (fun i z => he₂ i z 0) hL fun y hy => by
      by_cases hz : y.1.1 ∈ endZone V {ε / 4}
      · exact .inr (hwall y hz)
      · exact .inl ((hint y hy).2 hz)
  let v : L → V.carrier := fun x => x.1.1.1
  have hv : IsEmbedding v :=
    IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
  have hvr : range v = S \ endZone V (Iio (ε / 4)) := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.1.1.2.1, y.2⟩
    · have hbelow : ∀ {b}, b < ε / 4 → x ∉ endZone V (Icc 0 b) := fun hb' h' =>
        hx.2 (endZone_mono (fun t ht => show t < _ by linarith [ht.2]) h')
      exact ⟨⟨⟨⟨x, hx.1, hbelow (by linarith)⟩, hbelow (by linarith)⟩, hx.2⟩, rfl⟩
  have hcomp : CompactSpace L := by
    refine ⟨hv.isCompact_iff.2 ?_⟩
    rw [image_univ, hvr]
    exact (h.isClosed.sdiff (isOpen_endZone isOpen_Iio)).isCompact
  refine ⟨L, inferInstance, inferInstance, hcomp, csL, hML, v, hv, hvr,
    fun i g q hq hg => ?_, fun x => ?_⟩
  · -- the coordinates by the depth and the circle
    let O : Set (EuclideanHalfSpace 1 × Circle) := {p | Manifold.halfLineCoord p.1 < ε / 2}
    have hO : IsOpen O :=
      isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
    let f : Circle × ℝ → W := fun p => e₂ ((i, p.1), p.2)
    have hfd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ f := fun p => he₂ i p.1 p.2
    have hfi : Injective f := fun p p' hpp => by
      have h1 : (eX ((i, p.1), depthParam ε p.2)).1 = (eX ((i, p'.1), depthParam ε p'.2)).1 :=
        congrArg (fun x : W => x.1.1) hpp
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hb.injective h1)
      have h4 : p.1 = p'.1 := congrArg Prod.snd (Prod.ext_iff.1 h3).1
      refine Prod.ext h4 (hdm.injective ?_)
      have h5 := congrArg Manifold.halfLineCoord h2
      rwa [hcl, hcl, hdcl, hdcl] at h5
    have hfe : IsOpenEmbedding f := .of_continuous_injective_isOpenMap hfd.contMDiff.continuous hfi
      hfd.isLocalHomeomorph.isOpenMap
    have hinv : ContMDiffOn (𝓡 2) ((𝓡 1).prod 𝓘(ℝ)) ∞ (invFun f) (range f) :=
      Manifold.contMDiffOn_invFun_of_isOpenEmbedding hfe hfd.contMDiff fun p =>
        ((hfd p).mfderivToContinuousLinearEquiv (by simp)).bijective
    have hτO : ∀ p ∈ O, Manifold.halfLineCoord p.1 + ε / 4 ∈ Ioo (ε / 5) (3 * ε / 4) :=
      fun p (hp : Manifold.halfLineCoord p.1 < ε / 2) =>
        ⟨by linarith [Manifold.halfLineCoord_nonneg p.1], by linarith⟩
    let η₀ : EuclideanHalfSpace 1 × Circle → W := fun p =>
      f (p.2, τ (Manifold.halfLineCoord p.1 + ε / 4))
    have hη₀L : ∀ p ∈ O, η₀ p ∈ L := fun p hp => by
      refine (hL _).2 (hdm.le_iff_le.1 ?_)
      rw [hd0, hdτ _ (hτO p hp)]
      linarith [Manifold.halfLineCoord_nonneg p.1]
    let ret : W → L := fun y => if hy : y ∈ L then ⟨y, hy⟩ else g q
    have hretv : ∀ y : L, ret y = y := fun y => dif_pos y.2
    let back : L → EuclideanHalfSpace 1 × Circle := fun y =>
      (Manifold.halfLineMk (depthParam ε (invFun f y.1).2 - ε / 4), (invFun f y.1).1)
    have hleft : ∀ p ∈ O, back (ret (η₀ p)) = p := fun p hp => by
      have : ((ret (η₀ p)) : W) = η₀ p := congrArg Subtype.val (dif_pos (hη₀L p hp))
      show (Manifold.halfLineMk _, _) = p
      rw [this, leftInverse_invFun hfi, hdτ _ (hτO p hp), add_sub_cancel_right,
        Manifold.halfLineMk_coord]
    have hback : ∀ y : L, y.1 ∈ range f → back y ∈ O ∧ ret (η₀ (back y)) = y := fun y ⟨p, hp⟩ => by
      have hp0 : 0 ≤ p.2 := (hL ((i, p.1), p.2)).1 (by
        show f p ∈ L
        rw [hp]; exact y.2)
      have hd4 : ε / 4 ≤ depthParam ε p.2 := hd0 ▸ hdm.monotone hp0
      have hc : Manifold.halfLineCoord (back y).1 = depthParam ε p.2 - ε / 4 := by
        show Manifold.halfLineCoord (Manifold.halfLineMk _) = _
        rw [← hp, leftInverse_invFun hfi, Manifold.halfLineCoord_mk_of_nonneg (by linarith)]
      have hzp : (back y).2 = p.1 := by
        show (invFun f y.1).1 = p.1
        rw [← hp, leftInverse_invFun hfi]
      refine ⟨show Manifold.halfLineCoord (back y).1 < ε / 2 by rw [hc]; linarith [(hdI p.2).2], ?_⟩
      have : η₀ (back y) = y.1 := by
        show f ((back y).2, τ (Manifold.halfLineCoord (back y).1 + ε / 4)) = _
        rw [hc, hzp, sub_add_cancel, hτd, Prod.mk.eta, hp]
      rw [this, hretv]
    let Φ : PartialDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) (EuclideanHalfSpace 1 × Circle) L ∞ :=
      { toFun := ret ∘ η₀
        invFun := back
        source := O
        target := Subtype.val ⁻¹' range f
        map_source' := fun p hp => by
          show ((ret (η₀ p)) : W) ∈ range f
          rw [show ((ret (η₀ p)) : W) = η₀ p from congrArg Subtype.val (dif_pos (hη₀L p hp))]
          exact mem_range_self _
        map_target' := fun y hy => (hback y hy).1
        left_inv' := hleft
        right_inv' := fun y hy => (hback y hy).2
        open_source := hO
        open_target := hfe.isOpen_range.preimage continuous_subtype_val
        contMDiffOn_toFun := by
          refine (hret ret hretv).comp (hfd.contMDiff.comp_contMDiffOn (contMDiffOn_snd.prodMk ?_))
            fun p hp => hη₀L p hp
          exact hτ.contMDiffOn.comp
            ((Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).add contMDiff_const).contMDiffOn
            fun p hp => hτO p hp
        contMDiffOn_invFun := by
          have hk : ContMDiffOn (𝓡∂ 2) ((𝓡 1).prod 𝓘(ℝ)) ∞ (fun y : L => invFun f y.1)
              (Subtype.val ⁻¹' range f) := hinv.comp hval.contMDiffOn fun y hy => hy
          refine ContMDiffOn.prodMk ?_ (contMDiff_fst.comp_contMDiffOn hk)
          rw [Manifold.contMDiffOn_iff_halfLineCoord_comp]
          have h1 : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞
              (fun y : L => depthParam ε (invFun f y.1).2 - ε / 4) (Subtype.val ⁻¹' range f) :=
            ((hd.sub contDiff_const).contMDiff.comp contMDiff_snd).comp_contMDiffOn hk
          refine h1.congr fun y hy => ?_
          obtain ⟨p, hp⟩ := hy
          refine Manifold.halfLineCoord_mk_of_nonneg (sub_nonneg.2 ?_)
          rw [← hp, leftInverse_invFun hfi]
          exact hd0 ▸ hdm.monotone ((hL ((i, p.1), p.2)).1 (by show f p ∈ L; rw [hp]; exact y.2)) }
    refine (Φ.isLocalDiffeomorphAt _ _ _ (show q ∈ Φ.source from hq)).congr_of_eventuallyEq ?_
    filter_upwards [hg, hO.mem_nhds hq] with p hp hpO
    refine hv.injective (hp.trans ?_)
    show _ = ((ret (η₀ p)) : W).1.1
    rw [show ((ret (η₀ p)) : W) = η₀ p from congrArg Subtype.val (dif_pos (hη₀L p hpO))]
    show _ = endBand V e e' (Manifold.halfLineMk _, _, 0)
    rw [hdcl, hdτ _ (hτO p hpO)]
    rfl
  · rw [← ModelWithCorners.compl_interior, mem_compl_iff]
    show ¬ (𝓡∂ 2).IsInteriorPoint x ↔ _
    rw [hintL, hint _ x.2, not_not]

end FieldTheoryResults.RTDefect

end

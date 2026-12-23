/-
The standard graph clasper with one edge: two discs joined by the standard band, for any set in
standard position.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.ClaspSurgery
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The standard graph clasper with one edge

The simplest graph clasper with an edge lives in the standard model `ℝ × ℂ` itself: its two
disk-leaves are the standard disc and the image of the standard disc under the half turn about
the vertical axis through the midpoint of the standard band, and its edge is the standard band.
The charts are the identity and the half turn, so the band has no half twist.

## Main definitions and results

* `Clasper.stdOr`: the standard orientation of `ℝ × ℂ`.
* `Clasper.exChart`, `Clasper.exEnds`, `Clasper.isAtlas_example`: the atlas.
* `Clasper.edgeTree γ hγ`: the graph clasper, for a set `γ` which meets each of the two chart
  domains in the vertical segments over finitely many points near the centre;
  `Clasper.stdTree` is the case of the two lines `Clasper.stdLines` over the two centres.
* `Clasper.edgeTree_carrier`, `Clasper.isTree_edgeTree`, `Clasper.isStrict_edgeTree`,
  `Clasper.isSimple_edgeTree`: it is a strict tree clasper, simple if `γ` crosses each disk-leaf
  once, at its centre.
* `Clasper.isSurgeryTube_edgeTree`, `Clasper.exists_isSurgeryMap_edgeTree`: its framed link is
  the clasp of two standard solid tori, and it is tame.
-/

namespace Clasper

open scoped Manifold ContDiff

/-! ### The standard model -/

/-- Slot `0` points in the direction `1`. -/
theorem slotDir_zero : slotDir 0 = 1 := by
  simp [slotDir]

/-- The directions of the slots have norm one. -/
theorem norm_slotDir (k : Fin 3) : ‖slotDir k‖ = 1 := by
  unfold slotDir
  exact Complex.norm_exp_ofReal_mul_I _

/-- The rotation to slot `0` is the identity. -/
theorem slotRot_zero (p : ℝ × ℂ) : slotRot 0 p = p := by
  simp [slotRot, slotDir_zero]

/-- A point `r` of the real axis with `0 ≤ r ≤ 2` lies in the standard disc. -/
theorem mem_stdDisc_of_real {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2) : ((0 : ℝ), (r : ℂ)) ∈ stdDisc := by
  refine ⟨rfl, ?_, fun k => ?_⟩
  · show ‖(r : ℂ)‖ ≤ 29 / 10
    rw [Complex.norm_real, Real.norm_of_nonneg h0]
    linarith
  · show ((starRingEnd ℂ) (slotDir k) * (r : ℂ)).re ≤ 2
    have h1 : (slotDir k).re ≤ 1 := (Complex.re_le_norm _).trans (norm_slotDir k).le
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith

/-- The centre lies in the standard disc. -/
theorem zero_mem_stdDisc : ((0 : ℝ), (0 : ℂ)) ∈ stdDisc := by
  have := mem_stdDisc_of_real (r := 0) le_rfl (by norm_num)
  simpa using this

/-- The midpoint of the chord at slot `0` lies in the standard disc. -/
theorem two_mem_stdDisc : ((0 : ℝ), (2 : ℂ)) ∈ stdDisc := by
  have := mem_stdDisc_of_real (r := 2) (by norm_num) le_rfl
  simpa using this

/-- The midpoint of the chord at slot `0` lies in the standard band. -/
theorem two_mem_stdBand : ((0 : ℝ), (2 : ℂ)) ∈ stdBand := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> norm_num

/-- The standard disc lies in the chart domain of a disk-leaf. -/
theorem stdDisc_subset_diskLeafDomain : stdDisc ⊆ diskLeafDomain := fun p hp =>
  Or.inl ⟨by rw [hp.1]; simp, lt_of_le_of_lt hp.2.1 (by norm_num)⟩

/-- The standard disc is convex. -/
theorem convex_stdDisc : Convex ℝ stdDisc := by
  rintro p ⟨hp1, hp2, hp3⟩ q ⟨hq1, hq2, hq3⟩ a b ha hb hab
  refine ⟨?_, ?_, fun k => ?_⟩
  · simp [hp1, hq1]
  · calc ‖(a • p + b • q).2‖ ≤ ‖a • p.2‖ + ‖b • q.2‖ := norm_add_le _ _
      _ = a * ‖p.2‖ + b * ‖q.2‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (29 / 10) + b * (29 / 10) := by gcongr
      _ = 29 / 10 := by rw [← add_mul, hab, one_mul]
  · have e : ((starRingEnd ℂ) (slotDir k) * (a • p + b • q).2).re =
        a * ((starRingEnd ℂ) (slotDir k) * p.2).re +
          b * ((starRingEnd ℂ) (slotDir k) * q.2).re := by
      simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul, Complex.mul_re, Complex.add_re,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [e]
    calc a * ((starRingEnd ℂ) (slotDir k) * p.2).re + b * ((starRingEnd ℂ) (slotDir k) * q.2).re
        ≤ a * 2 + b * 2 := by gcongr <;> [exact hp3 k; exact hq3 k]
      _ = 2 := by rw [← add_mul, hab, one_mul]

/-- The standard band is convex. -/
theorem convex_stdBand : Convex ℝ stdBand := by
  rintro p ⟨hp1, hp2, hp3, hp4⟩ q ⟨hq1, hq2, hq3, hq4⟩ a b ha hb hab
  rw [abs_le] at hp4 hq4
  have e1 : (a • p + b • q).2.re = a * p.2.re + b * q.2.re := by simp
  have e2 : (a • p + b • q).2.im = a * p.2.im + b * q.2.im := by simp
  refine ⟨by simp [hp1, hq1], ?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e1]; nlinarith
  · rw [e2, abs_le]; constructor <;> nlinarith

/-- The half turn about the vertical axis through the midpoint of the band. -/
theorem stdFlip_false (p : ℝ × ℂ) : stdFlip false p = (p.1, 26 / 5 - p.2) := by
  simp [stdFlip]

/-- The symmetries of the band are involutions. -/
theorem stdFlip_stdFlip (b : Bool) (p : ℝ × ℂ) : stdFlip b (stdFlip b p) = p := by
  cases b
  · simp [stdFlip]
  · refine Prod.ext (by simp [stdFlip]) ?_
    have h : (starRingEnd ℂ) (26 / 5 : ℂ) = 26 / 5 := by
      rw [map_div₀, Complex.conj_ofNat, Complex.conj_ofNat]
    simp [stdFlip, map_sub, h]

/-- The symmetries of the band preserve the band. -/
theorem stdFlip_mem_stdBand (b : Bool) {p : ℝ × ℂ} (hp : p ∈ stdBand) :
    stdFlip b p ∈ stdBand := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  cases b
  · refine ⟨by simpa [stdFlip] using h1, ?_, ?_, ?_⟩
    · simp [stdFlip]; norm_num at *; linarith
    · simp [stdFlip]; norm_num at *; linarith
    · simpa [stdFlip] using h4
  · refine ⟨by simpa [stdFlip] using h1, ?_, ?_, ?_⟩
    · simp [stdFlip]; norm_num at *; linarith
    · simp [stdFlip]; norm_num at *; linarith
    · simpa [stdFlip] using h4

/-- The symmetries of the band map the band onto itself. -/
theorem stdFlip_image_stdBand (b : Bool) : stdFlip b '' stdBand = stdBand := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact stdFlip_mem_stdBand b hq
  · intro hp
    exact ⟨stdFlip b p, stdFlip_mem_stdBand b hp, stdFlip_stdFlip b p⟩

/-- A point of the chart domain of a disk-leaf whose image under the half turn of the band lies
in that domain as well lies in the box around the band: two charts at the ends of an edge
overlap in that box only. -/
theorem mem_stdOverlap_of_stdFlip_mem {p : ℝ × ℂ} (hp : p ∈ diskLeafDomain)
    (hp' : stdFlip false p ∈ diskLeafDomain) : p ∈ stdOverlap := by
  rw [stdFlip_false] at hp'
  have hre : (26 / 5 - p.2 : ℂ).re = 26 / 5 - p.2.re := by simp
  have him : (26 / 5 - p.2 : ℂ).im = -p.2.im := by simp
  have hn := Complex.sq_norm p.2
  rw [Complex.normSq_apply] at hn
  have hn' := Complex.sq_norm (26 / 5 - p.2)
  rw [Complex.normSq_apply, hre, him] at hn'
  have h0 := norm_nonneg p.2
  have h0' := norm_nonneg (26 / 5 - p.2 : ℂ)
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · rcases hp' with ⟨-, h2'⟩ | ⟨-, h2', h3', h4'⟩
    · have e1 : p.2.re < 3 := lt_of_le_of_lt (Complex.re_le_norm _) h2
      have e2 : 26 / 5 - p.2.re < 3 := by
        have := Complex.re_le_norm (26 / 5 - p.2 : ℂ)
        rw [hre] at this
        linarith
      refine ⟨h1, by linarith, by linarith, ?_⟩
      rw [abs_lt]
      constructor <;> nlinarith
    · simp only [hre, him, abs_neg] at h2' h3' h4'
      have e1 : p.2.re < 3 := lt_of_le_of_lt (Complex.re_le_norm _) h2
      exact ⟨h1, by linarith, by linarith, h4'⟩
  · rcases hp' with ⟨-, h2'⟩ | ⟨-, h2', h3', h4'⟩
    · have e2 : 26 / 5 - p.2.re < 3 := by
        have := Complex.re_le_norm (26 / 5 - p.2 : ℂ)
        rw [hre] at this
        linarith
      exact ⟨h1, by linarith, h3, h4⟩
    · simp only [hre, him, abs_neg] at h2' h3' h4'
      exact ⟨h1, by linarith, h3, h4⟩

/-! ### The atlas -/

/-- The standard orientation of `ℝ × ℂ`, as an orientation of the manifold `ℝ × ℂ`. -/
noncomputable def stdOr : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex

/-- The half turn of the band is a smooth map of `ℝ × ℂ`. -/
theorem contMDiff_stdFlip_false : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (stdFlip false) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have h2 : stdFlip false = fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) := funext stdFlip_false
  rw [h2]
  exact h.contMDiff

/-- The half turn of the band preserves the orientation of `ℝ × ℂ`. -/
theorem preservesAt_stdFlip_false (z : ℝ × ℂ) : stdOr.PreservesAt stdOr (stdFlip false) z := by
  have h2 : stdFlip false = fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2) := funext stdFlip_false
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, (26 / 5 : ℂ) - p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (0 - ContinuousLinearMap.snd ℝ ℝ ℂ)) z :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const _ _).sub hasFDerivAt_snd)
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [h2, hd.fderiv]
  have h3 : (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (0 - ContinuousLinearMap.snd ℝ ℝ ℂ) :
      ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.prodMap LinearMap.id ((-1 : ℝ) • LinearMap.id) := by
    ext p <;> simp
  rw [ContinuousLinearMap.det, h3, LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul,
    LinearMap.det_id, Complex.finrank_real_complex]
  norm_num

/-- Two vertical lines in `ℝ × ℂ`, over the points `0` and `26/5` of the plane. -/
def stdLines : Set (ℝ × ℂ) := {p | p.2 = 0 ∨ p.2 = 26 / 5}

/-- The charts of the example: the identity for the first disk-leaf and the half turn of the
band for the second. -/
noncomputable def exChart : Fin 0 ⊕ Fin 2 ⊕ Fin 0 → ℝ × ℂ → ℝ × ℂ :=
  Sum.elim (fun l => l.elim0)
    (Sum.elim (fun d => if d = 0 then id else stdFlip false) (fun v => v.elim0))

/-- The incidences of the example: the two disk-leaves are the two ends of the one edge. -/
def exEnds : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3 ≃ Fin 1 × Bool where
  toFun := Sum.elim (fun l => l.elim0)
    (Sum.elim (fun d => (0, decide (d = 1))) (fun v => v.1.elim0))
  invFun eb := Sum.inr (Sum.inl (if eb.2 then 1 else 0))
  left_inv := by
    rintro (l | d | ⟨v, k⟩)
    · exact l.elim0
    · fin_cases d <;> rfl
    · exact v.elim0
  right_inv := by
    rintro ⟨e, b⟩
    fin_cases e
    cases b <;> rfl

/-- The two discs joined by the standard band, with the charts `exChart`, form an atlas in
standard position with respect to every set `γ` which meets each of the two chart domains in
the vertical segments over finitely many points near the centre. -/
theorem isAtlas_example (γ : Set (ℝ × ℂ))
    (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F) :
    IsAtlas stdOr γ (fun l : Fin 0 => l.elim0)
      (fun d : Fin 2 => exChart (Sum.inr (Sum.inl d)) '' stdDisc) (fun v : Fin 0 => v.elim0)
      (fun _ : Fin 1 => stdBand) exEnds (fun _ => false) exChart := by
  have hslot : ∀ x : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3, endSlot x = 0 := by
    rintro (l | d | ⟨v, k⟩)
    · exact l.elim0
    · rfl
    · exact v.elim0
  have hcons : Function.Injective
      (endConstituent : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3 → Fin 0 ⊕ Fin 2 ⊕ Fin 0) := by
    rintro (l | d | ⟨v, k⟩) (l' | d' | ⟨v', k'⟩) h
    all_goals first | exact l.elim0 | exact l'.elim0 | exact v.elim0 | exact v'.elim0 | skip
    simp only [endConstituent, Sum.map_inr, Sum.map_inl, id] at h
    exact congrArg _ (congrArg _ (Sum.inl.inj (Sum.inr.inj h)))
  have himg : ∀ S : Set (ℝ × ℂ), slotRot 0 '' S = S := by
    intro S
    have : slotRot 0 = id := funext slotRot_zero
    rw [this, Set.image_id]
  refine ⟨?_, ?_, fun l => l.elim0, fun d => rfl, fun v => v.elim0, ?_, ?_, fun l => l.elim0,
    fun v => v.elim0, hγ⟩
  · rintro (l | d | v)
    · exact l.elim0
    · fin_cases d
      · exact contMDiffOn_id
      · exact contMDiff_stdFlip_false.contMDiffOn
    · exact v.elim0
  · rintro (l | d | v) p -
    · exact l.elim0
    · refine ⟨by rw [ModelWithCorners.interior_eq_univ]; trivial, ?_⟩
      fin_cases d
      · exact Manifold.Orientation.preservesAt_id stdOr p
      · exact preservesAt_stdFlip_false p
    · exact v.elim0
  · rintro (l | d | ⟨v, k⟩)
    · exact l.elim0
    · fin_cases d
      · show stdBand = id '' (slotRot 0 '' stdBand)
        rw [himg, Set.image_id]
      · show stdBand = stdFlip false '' (slotRot 0 '' stdBand)
        rw [himg, stdFlip_image_stdBand]
    · exact v.elim0
  · rintro (l | d | v) (l' | d' | v') p p' hp hp'
    all_goals first | exact l.elim0 | exact l'.elim0 | exact v.elim0 | exact v'.elim0 | skip
    have hp1 : p ∈ diskLeafDomain := hp
    have hp1' : p' ∈ diskLeafDomain := hp'
    have hinj : ∀ x y : Fin 0 ⊕ Fin 2 ⊕ Fin 0 × Fin 3, x ≠ y →
        endConstituent x = Sum.inr (Sum.inl d) → endConstituent y = Sum.inr (Sum.inl d) → False :=
      fun x y hxy hx hy => hxy (hcons (hx.trans hy.symm))
    fin_cases d <;> fin_cases d'
    · show p = p' ↔ _
      constructor
      · exact fun h => Or.inl ⟨rfl, h⟩
      · rintro (⟨-, h⟩ | ⟨x, y, hxy, -, hx, hy, -⟩)
        · exact h
        · exact (hinj x y hxy hx hy).elim
    · show p = stdFlip false p' ↔ _
      constructor
      · intro h
        have h' : stdFlip false p = p' := by rw [h, stdFlip_stdFlip]
        refine Or.inr ⟨Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1), by simp, rfl, rfl, rfl, p,
          mem_stdOverlap_of_stdFlip_mem hp1 (h' ▸ hp1'), (slotRot_zero p).symm, ?_⟩
        show p' = slotRot 0 (stdFlip false p)
        rw [slotRot_zero, h']
      · rintro (⟨hc, -⟩ | ⟨x, y, hxy, -, hx, hy, q, hq, rfl, rfl⟩)
        · simp at hc
        · rw [hslot, hslot, slotRot_zero, slotRot_zero]
          exact (stdFlip_stdFlip false q).symm
    · show stdFlip false p = p' ↔ _
      constructor
      · intro h
        refine Or.inr ⟨Sum.inr (Sum.inl 1), Sum.inr (Sum.inl 0), by simp, rfl, rfl, rfl, p,
          mem_stdOverlap_of_stdFlip_mem hp1 (h ▸ hp1'), (slotRot_zero p).symm, ?_⟩
        show p' = slotRot 0 (stdFlip false p)
        rw [slotRot_zero, h]
      · rintro (⟨hc, -⟩ | ⟨x, y, hxy, -, hx, hy, q, hq, rfl, rfl⟩)
        · simp at hc
        · rw [hslot, hslot, slotRot_zero, slotRot_zero]
    · show stdFlip false p = stdFlip false p' ↔ _
      constructor
      · intro h
        have := congrArg (stdFlip false) h
        rw [stdFlip_stdFlip, stdFlip_stdFlip] at this
        exact Or.inl ⟨rfl, this⟩
      · rintro (⟨-, h⟩ | ⟨x, y, hxy, -, hx, hy, -⟩)
        · rw [h]
        · exact (hinj x y hxy hx hy).elim

/-- Each of the two charts of the example meets the two lines in the vertical segment over the
centre. -/
theorem exChart_mem_stdLines (d : Fin 2) : ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ stdLines ↔ p.2 ∈ F := by
  refine ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ]; norm_num, fun p hp => ?_⟩
  have hne : p.2 ≠ 26 / 5 := by
    intro h
    rcases hp with ⟨-, h2⟩ | ⟨-, -, h3, -⟩
    · rw [h] at h2
      norm_num at h2
    · rw [h] at h3
      norm_num at h3
  rw [Finset.mem_singleton]
  fin_cases d
  · show p ∈ stdLines ↔ _
    exact ⟨fun h => h.resolve_right hne, fun h => Or.inl h⟩
  · show stdFlip false p ∈ stdLines ↔ _
    rw [stdFlip_false]
    constructor
    · rintro (h | h)
      · exact absurd (sub_eq_zero.1 h).symm hne
      · simpa using h
    · intro h
      right
      simp [h]

/-! ### The graph clasper -/

/-- The two discs joined by the standard band, as a graph clasper for a set `γ` in standard
position: two disk-leaves, the standard disc and its image under the half turn of the band, and
one edge, the standard band.  The set `γ` has to meet each of the two chart domains in the
vertical segments over finitely many points near the centre. -/
noncomputable def edgeTree (γ : Set (ℝ × ℂ))
    (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F) :
    GraphClasper stdOr γ where
  numLeaves := 0
  numDiskLeaves := 2
  numNodes := 0
  numEdges := 1
  leaf := fun l => l.elim0
  diskLeaf := fun d => exChart (Sum.inr (Sum.inl d)) '' stdDisc
  node := fun v => v.elim0
  edge := fun _ => stdBand
  exists_atlas' := ⟨exEnds, fun _ => false, exChart, isAtlas_example γ hγ⟩

/-- The standard strict tree clasper of degree one for the two lines `stdLines` in `ℝ × ℂ`: two
disk-leaves, the standard disc and its image under the half turn of the band, joined by the
standard band. -/
noncomputable def stdTree : GraphClasper stdOr stdLines :=
  edgeTree stdLines exChart_mem_stdLines

section EdgeTree

variable (γ : Set (ℝ × ℂ))
  (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
    ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F)

/-- The underlying surface of the two discs joined by the standard band. -/
theorem edgeTree_carrier :
    (edgeTree γ hγ).carrier = stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand := by
  ext p
  simp only [GraphClasper.carrier, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro (((⟨l, -⟩ | ⟨d, hd⟩) | ⟨v, -⟩) | ⟨e, he⟩)
    · exact l.elim0
    · change Fin 2 at d
      fin_cases d
      · left; left
        have : (edgeTree γ hγ).diskLeaf (0 : Fin 2) = id '' stdDisc := rfl
        rw [← Set.image_id stdDisc, ← this]
        exact hd
      · left; right
        exact hd
    · exact v.elim0
    · right
      exact he
  · rintro ((h | h) | h)
    · left; left; right
      refine ⟨(0 : Fin 2), ?_⟩
      show p ∈ id '' stdDisc
      rwa [Set.image_id]
    · left; left; right
      exact ⟨(1 : Fin 2), h⟩
    · right
      exact ⟨(0 : Fin 1), h⟩

/-- The two discs joined by the standard band form a connected surface. -/
theorem isConnected_edgeTree_carrier : IsConnected (edgeTree γ hγ).carrier := by
  rw [edgeTree_carrier]
  have hD : IsConnected stdDisc := ⟨⟨_, zero_mem_stdDisc⟩, convex_stdDisc.isPreconnected⟩
  have hB : IsConnected stdBand := ⟨⟨_, two_mem_stdBand⟩, convex_stdBand.isPreconnected⟩
  have hD' : IsConnected (stdFlip false '' stdDisc) :=
    hD.image _ contMDiff_stdFlip_false.continuous.continuousOn
  have hDB : IsConnected (stdDisc ∪ stdBand) :=
    IsConnected.union ⟨_, two_mem_stdDisc, two_mem_stdBand⟩ hD hB
  have h2 : stdFlip false (0, 2) ∈ stdBand := stdFlip_mem_stdBand false two_mem_stdBand
  have : stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand =
      (stdDisc ∪ stdBand) ∪ stdFlip false '' stdDisc := by
    rw [Set.union_right_comm]
  rw [this]
  exact IsConnected.union ⟨_, Or.inr h2, Set.mem_image_of_mem _ two_mem_stdDisc⟩ hDB hD'

/-- The two discs joined by the standard band form a tree clasper. -/
theorem isTree_edgeTree : (edgeTree γ hγ).IsTree := by
  refine ⟨isConnected_edgeTree_carrier γ hγ, ?_⟩
  have h : (⋃ v, (edgeTree γ hγ).node v) ∪ ⋃ e, (edgeTree γ hγ).edge e = stdBand := by
    ext p
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨v, -⟩ | ⟨e, he⟩)
      · exact v.elim0
      · exact he
    · exact fun h => Or.inr ⟨(0 : Fin 1), h⟩
  rw [h]
  have := convex_stdBand.contractibleSpace ⟨_, two_mem_stdBand⟩
  infer_instance

/-- The two discs joined by the standard band form a strict graph clasper: it is admissible and
has no leaves. -/
theorem isStrict_edgeTree : (edgeTree γ hγ).IsStrict := by
  refine ⟨fun x hx => ⟨(0 : Fin 2), ?_⟩, rfl⟩
  rw [(isConnected_edgeTree_carrier γ hγ).isPreconnected.connectedComponentIn hx, edgeTree_carrier]
  intro p hp
  left; left
  have : (edgeTree γ hγ).diskLeaf (0 : Fin 2) = id '' stdDisc := rfl
  rw [this, Set.image_id] at hp
  exact hp

end EdgeTree

/-! ### The framed link, simplicity and tameness -/

/-- The two chart domains of the example cover the domain of a disk-leaf and its image under the
half turn of the band. -/
theorem iUnion_exChart_image :
    (⋃ c, exChart c '' chartDomain c) = diskLeafDomain ∪ stdFlip false '' diskLeafDomain := by
  ext p
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨l | d | v, hp⟩
    · exact l.elim0
    · fin_cases d
      · left
        have h : exChart (Sum.inr (Sum.inl (0 : Fin 2))) '' chartDomain (nl := 0) (nn := 0)
            (Sum.inr (Sum.inl (0 : Fin 2))) = id '' diskLeafDomain := rfl
        simpa [h] using hp
      · right
        exact hp
    · exact v.elim0
  · rintro (h | h)
    · refine ⟨Sum.inr (Sum.inl 0), ?_⟩
      show p ∈ id '' diskLeafDomain
      rwa [Set.image_id]
    · exact ⟨Sum.inr (Sum.inl 1), h⟩

/-- The framed link associated with the two discs joined by the standard band: its two
components have the standard solid torus `stdTube` around the first disk-leaf and the image of
`stdTube` under the half turn of the band, around the second, as tubes, inside the union of the
two chart domains. -/
theorem isSurgeryTube_edgeTree (γ : Set (ℝ × ℂ))
    (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F) :
    (edgeTree γ hγ).IsSurgeryTube (diskLeafDomain ∪ stdFlip false '' diskLeafDomain)
      (fun x : Fin 1 × Bool => if x.2 then stdFlip false ∘ stdTube else stdTube) := by
  refine ⟨exEnds, fun _ => false, exChart, isAtlas_example γ hγ, iUnion_exChart_image.symm, ?_⟩
  rintro (l | d | ⟨v, k⟩) t w -
  · exact l.elim0
  · fin_cases d
    · show stdTube (t, w) = id (slotRot 0 (stdTube (t, w)))
      rw [slotRot_zero]
      rfl
    · show (stdFlip false ∘ stdTube) (t, w) = stdFlip false (slotRot 0 (stdTube (t, w)))
      rw [slotRot_zero]
      rfl
  · exact v.elim0

/-- A set that meets the domain of a disk-leaf and its image under the half turn of the band
exactly in the vertical segments over the centres is in standard position with respect to the
charts of the example. -/
theorem exChart_mem_iff_of_segments {γ : Set (ℝ × ℂ)}
    (h0 : ∀ p ∈ diskLeafDomain, p ∈ γ ↔ p.2 = 0)
    (h1 : ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 = 0) (d : Fin 2) :
    ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F := by
  refine ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ]; norm_num, fun p hp => ?_⟩
  rw [Finset.mem_singleton]
  fin_cases d
  · exact h0 p hp
  · exact h1 p hp

/-- The two discs joined by the standard band form a simple graph clasper for every set that
meets the two chart domains exactly in the vertical segments over the centres of the discs: the
disk-leaves meet the set in the points `(0, 0)` and `(0, 26/5)`. -/
theorem isSimple_edgeTree {γ : Set (ℝ × ℂ)}
    (h0 : ∀ p ∈ diskLeafDomain, p ∈ γ ↔ p.2 = 0)
    (h1 : ∀ p ∈ diskLeafDomain, stdFlip false p ∈ γ ↔ p.2 = 0) :
    (edgeTree γ (exChart_mem_iff_of_segments h0 h1)).IsSimple := by
  intro d
  change Fin 2 at d
  fin_cases d
  · refine ⟨(0, 0), ?_⟩
    have h : (edgeTree γ (exChart_mem_iff_of_segments h0 h1)).diskLeaf (0 : Fin 2) =
        id '' stdDisc := rfl
    show (edgeTree γ (exChart_mem_iff_of_segments h0 h1)).diskLeaf (0 : Fin 2) ∩ γ = {(0, 0)}
    rw [h, Set.image_id]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hpγ⟩
      exact Prod.ext hp.1 ((h0 p (stdDisc_subset_diskLeafDomain hp)).1 hpγ)
    · rintro rfl
      exact ⟨zero_mem_stdDisc, (h0 _ (stdDisc_subset_diskLeafDomain zero_mem_stdDisc)).2 rfl⟩
  · refine ⟨(0, 26 / 5), ?_⟩
    have h : (edgeTree γ (exChart_mem_iff_of_segments h0 h1)).diskLeaf (1 : Fin 2) =
        stdFlip false '' stdDisc := rfl
    show (edgeTree γ (exChart_mem_iff_of_segments h0 h1)).diskLeaf (1 : Fin 2) ∩ γ =
      {(0, 26 / 5)}
    rw [h]
    ext p
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hpγ⟩
      have hq2 : q.2 = 0 := (h1 q (stdDisc_subset_diskLeafDomain hq)).1 hpγ
      rw [stdFlip_false]
      refine Prod.ext hq.1 ?_
      simp [hq2]
    · rintro rfl
      have hz : stdFlip false ((0 : ℝ), (0 : ℂ)) = (0, 26 / 5) := by
        rw [stdFlip_false]
        simp
      rw [← hz]
      exact ⟨⟨_, zero_mem_stdDisc, rfl⟩,
        (h1 _ (stdDisc_subset_diskLeafDomain zero_mem_stdDisc)).2 rfl⟩

/-- The two discs joined by the standard band form a tame graph clasper for every set in standard
position: there is a map which realises surgery on it.  The map is the one of
`Clasper.exists_hopfClasp_surgeryMap`, which exchanges the two clasped solid tori of the framed
link; it is the identity outside the union of the two chart domains. -/
theorem exists_isSurgeryMap_edgeTree (γ : Set (ℝ × ℂ))
    (hγ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ diskLeafDomain, exChart (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 ∈ F) :
    ∃ f : ℝ × ℂ → ℝ × ℂ, (edgeTree γ hγ).IsSurgeryMap f ∧
      ∀ p, p ∉ diskLeafDomain ∪ stdFlip false '' diskLeafDomain → f p = p := by
  obtain ⟨f, ν, h⟩ := exists_hopfClasp_surgeryMap
  obtain ⟨K, -, hKN, hK⟩ := h.1
  exact ⟨f, .of_isTubeRegluing (isSurgeryTube_edgeTree γ hγ) ⟨h.1, isTubeRegluing_of_t2 h.2⟩,
    fun p hp => hK p fun hpK => hp (hKN hpK)⟩

end Clasper

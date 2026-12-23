/-
Isotopies of a disc that keep disjoint arcs across it.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Family
import Canon.Lemmas.Jordan.ChordStraightening
import Canon.Lemmas.Jordan.Straighten
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Isotopies that keep disjoint arcs across a disc

A homeomorphism of the disc that fixes the circle and carries each of finitely many disjoint arcs
across the disc to itself is isotopic to the identity through such homeomorphisms.  By straightening
the arcs are chords of a convex cell.  An isotopy that moves points along one chord makes the
homeomorphism the identity on it, and then the two halves of the cell are treated one by one.

## Main results

* `BarNatan.Slides.of_arcs`
-/

open Set Metric Filter Topology Jordan

namespace BarNatan

/-- The homeomorphism `h` of the plane is the lower end of an isotopy, drawn as a homeomorphism of
`ℂ × ℝ` that keeps the heights, which starts at the height one with the identity, moves only points
of the set `U`, and carries the set `S` to itself. -/
def Slides (U S : Set ℂ) (h : ℂ ≃ₜ ℂ) : Prop :=
  ∃ G : (ℂ × ℝ) ≃ₜ (ℂ × ℝ), (∀ p, (G p).2 = p.2) ∧ (∀ z t, 1 ≤ t → (G (z, t)).1 = z) ∧
    (∀ z t, t ≤ 0 → (G (z, t)).1 = h z) ∧ (∀ z t, z ∉ U → (G (z, t)).1 = z) ∧
    ∀ p, (G p).1 ∈ S ↔ p.1 ∈ S

namespace Slides

variable {U U' S S' : Set ℂ} {h h' : ℂ ≃ₜ ℂ}

theorem trans (H : Slides U S h) (H' : Slides U S h') : Slides U S (h.trans h') := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := H
  obtain ⟨G', k1, k2, k3, k4, k5⟩ := H'
  have e : ∀ z t, (G.trans G') (z, t) = G' ((G (z, t)).1, t) := fun z t => by
    rw [Homeomorph.trans_apply]
    exact congrArg G' (Prod.ext rfl (h1 (z, t)))
  refine ⟨G.trans G', fun p => (k1 _).trans (h1 p), fun z t ht => ?_, fun z t ht => ?_,
    fun z t hz => ?_, fun p => (k5 _).trans (h5 p)⟩
  · rw [e, k2 _ _ ht, h2 _ _ ht]
  · rw [e, k3 _ _ ht, h3 _ _ ht, Homeomorph.trans_apply]
  · rw [e, h4 _ _ hz, k4 _ _ hz]

theorem congr (H : Slides U S h) (hU : U ⊆ U') (hS : ∀ z ∈ U, z ∈ S ↔ z ∈ S') :
    Slides U' S' h := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := H
  refine ⟨G, h1, h2, h3, fun z t hz => h4 z t fun hz' => hz (hU hz'), fun p => ?_⟩
  by_cases hp : p.1 ∈ U
  · have : (G p).1 ∈ U := by
      by_contra hc
      have h6 : G ((G p).1, p.2) = G p := Prod.ext (h4 _ _ hc) ((h1 _).trans (h1 p).symm)
      exact hc (by rwa [← G.injective h6] at hp)
    rw [← hS _ this, h5, hS _ hp]
  · rw [show (G p).1 = p.1 from h4 p.1 p.2 hp]

theorem conj (H : Slides U S h) (e : ℂ ≃ₜ ℂ) :
    Slides (e '' U) (e '' S) (e.symm.trans (h.trans e)) := by
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := H
  let E := e.prodCongr (Homeomorph.refl ℝ)
  have key : ∀ z t, (E.symm.trans (G.trans E)) (z, t) = (e (G (e.symm z, t)).1, t) := fun z t =>
    Prod.ext rfl (h1 (e.symm z, t))
  refine ⟨E.symm.trans (G.trans E), fun p => ?_, fun z t ht => ?_, fun z t ht => ?_,
    fun z t hz => ?_, fun p => ?_⟩
  · rw [← Prod.mk.eta (p := p), key]
  · rw [key, h2 _ _ ht, e.apply_symm_apply]
  · rw [key, h3 _ _ ht]
    rfl
  · rw [key, h4 _ _ fun hz' => hz ⟨_, hz', e.apply_symm_apply z⟩, e.apply_symm_apply]
  · rw [← Prod.mk.eta (p := p), key, e.injective.mem_set_image, h5, ← e.injective.mem_set_image,
      e.apply_symm_apply]

/-- The Alexander trick in a convex cell. -/
theorem of_convex {A : Set ℂ} (hA : Convex ℝ A) (hAb : Bornology.IsBounded A)
    (hh : ∀ z, z ∉ interior A → h z = z) : Slides (interior A) ∅ h := by
  obtain ⟨Ψ, hc, h0, h1, hfix⟩ := exists_family_of_convex hA hAb h hh
  let c : ℝ → unitInterval := fun t => projIcc 0 1 zero_le_one (1 - t)
  have hcc : Continuous c := continuous_projIcc.comp (by fun_prop)
  obtain ⟨G, hG⟩ := exists_homeomorph_of_family (X := ℂ) (T := ℝ) isOpen_interior
    hAb.isCompact_closure (interior_subset.trans subset_closure) (f := fun z t => Ψ (c t) z)
    (hc.comp ((hcc.comp continuous_snd).prodMk continuous_fst)) (fun t => (Ψ (c t)).bijective)
    fun t z hz => hfix _ z hz
  refine ⟨G, fun ⟨z, t⟩ => by rw [hG], fun z t ht => ?_, fun z t ht => ?_,
    fun z t hz => ?_, fun p => by simp⟩
  · have : c t = 0 := projIcc_of_le_left _ (by linarith)
    rw [hG, this, h0]
    rfl
  · have : c t = 1 := projIcc_of_right_le _ (by linarith)
    rw [hG, this, h1]
  · rw [hG, hfix _ z hz]

end Slides

/-- The open quadrilateral with the corners `±1` and `±ε i`. -/
def kite (ε : ℝ) : Set ℂ := {z | |z.re| + |z.im| / ε < 1}

/-- A homeomorphism of the line that moves only points between `-1` and `1` extends to a
homeomorphism of the plane which is the end of an isotopy that moves points along the horizontals of
a thin neighbourhood of this interval. -/
theorem exists_slides_kite {μ : ℝ → ℝ} (hμ : Continuous μ) (hm : StrictMono μ)
    (h1 : ∀ x, 1 ≤ |x| → μ x = x) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℂ ≃ₜ ℂ, (∀ x : ℝ, k x = μ x) ∧ (∀ z ∉ kite ε, k z = z) ∧
      Slides (kite ε) {z | z.im = 0} k := by
  obtain ⟨a, hac, ha0, ha1, hapos⟩ : ∃ a : ℝ → ℝ, Continuous a ∧ (∀ y, 0 ≤ a y) ∧ a 0 = 1 ∧
      ∀ y, 0 < a y → a y = 1 - |y| / ε :=
    ⟨fun y => max (1 - |y| / ε) 0, by fun_prop, fun y => le_max_right _ _, by simp, fun y hy =>
      max_eq_left (not_lt.1 fun h => hy.ne' (max_eq_right h.le))⟩
  obtain ⟨ν, hν⟩ : ∃ ν : ℂ → ℝ, ∀ z, ν z = a z.im * (μ (z.re / a z.im) - z.re / a z.im) :=
    ⟨_, fun _ => rfl⟩
  have hb : ∀ x, |μ x - x| ≤ 2 := fun x => by
    rcases le_total 1 |x| with hx | hx
    · rw [h1 x hx, sub_self, abs_zero]
      exact zero_le_two
    · rw [abs_le] at hx
      have h2 := hm.monotone hx.1
      have h3 := hm.monotone hx.2
      rw [h1 (-1) (by simp)] at h2
      rw [h1 1 (by simp)] at h3
      rw [abs_le]
      constructor <;> linarith
  have hνc : Continuous ν := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases (ha0 z.im).eq_or_lt with hz | hz
    · have h2 : Tendsto (fun w : ℂ => a w.im * 2) (𝓝 z) (𝓝 0) := by
        have : Continuous fun w : ℂ => a w.im * 2 := by fun_prop
        exact this.tendsto' _ _ (by rw [← hz, zero_mul])
      have h3 : ν z = 0 := by rw [hν, ← hz, zero_mul]
      rw [ContinuousAt, h3]
      refine squeeze_zero_norm (fun w => ?_) h2
      rw [Real.norm_eq_abs, hν, abs_mul, abs_of_nonneg (ha0 _)]
      exact mul_le_mul_of_nonneg_left (hb _) (ha0 _)
    · have h2 : ContinuousAt (fun w : ℂ => w.re / a w.im) z :=
        Complex.continuous_re.continuousAt.div (hac.comp Complex.continuous_im).continuousAt hz.ne'
      rw [funext hν]
      exact (hac.comp Complex.continuous_im).continuousAt.mul
        ((hμ.continuousAt.comp h2).sub h2)
  have hν0 : ∀ z ∉ kite ε, ν z = 0 := fun z hz => by
    rcases (ha0 z.im).eq_or_lt with h2 | h2
    · rw [hν, ← h2, zero_mul]
    · have h4 : 1 ≤ |z.re / a z.im| := by
        rw [abs_div, abs_of_pos h2, one_le_div h2, hapos _ h2]
        exact sub_le_iff_le_add.2 (not_lt.1 hz)
      rw [hν, h1 _ h4, sub_self, mul_zero]
  -- the points of a horizontal are moved in an increasing way
  have hline : ∀ y s : ℝ, 0 ≤ s → s ≤ 1 →
      Function.Bijective fun x : ℝ => x + s * ν ⟨x, y⟩ := fun y s hs hs' => by
    rcases (ha0 y).eq_or_lt with h2 | h2
    · have : (fun x : ℝ => x + s * ν ⟨x, y⟩) = id := by
        ext x
        rw [hν, ← h2, zero_mul, mul_zero, add_zero]
        rfl
      rw [this]
      exact Function.bijective_id
    · have h3 : ∀ x : ℝ, x + s * ν ⟨x, y⟩ = (1 - s) * x + s * (a y * μ (x / a y)) := fun x => by
        rw [hν, mul_sub, mul_div_cancel₀ _ h2.ne']
        ring
      have h4 : StrictMono fun x : ℝ => x + s * ν ⟨x, y⟩ := fun x x' hx => by
        have h5 : a y * μ (x / a y) < a y * μ (x' / a y) :=
          mul_lt_mul_of_pos_left (hm (div_lt_div_of_pos_right hx h2)) h2
        simp only [h3]
        rcases hs.eq_or_lt with rfl | hs
        · simpa using hx
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (sub_nonneg.2 hs'))
            (mul_lt_mul_of_pos_left h5 hs)
      have h5 : ∀ x : ℝ, 1 ≤ |x| → x + s * ν ⟨x, y⟩ = x := fun x hx => by
        rw [hν0 ⟨x, y⟩ fun h => ?_, mul_zero, add_zero]
        have h6 : |x| + |y| / ε < 1 := h
        linarith [div_nonneg (abs_nonneg y) hε.le]
      refine ⟨h4.injective, Continuous.surjective ?_ ?_ ?_⟩
      · have : Continuous fun x : ℝ => (⟨x, y⟩ : ℂ) := by
          simp only [Complex.mk_eq_add_mul_I]
          fun_prop
        fun_prop
      · exact tendsto_id.congr' ((eventually_ge_atTop 1).mono fun x hx =>
          (h5 x (hx.trans (le_abs_self x))).symm)
      · exact tendsto_id.congr' ((eventually_le_atBot (-1)).mono fun x hx =>
          (h5 x (le_trans (by linarith) (neg_le_abs x))).symm)
  let c : ℝ → ℝ := fun t => max 0 (min (1 - t) 1)
  have hc0 : ∀ t, 0 ≤ c t := fun t => le_max_left _ _
  have hc1 : ∀ t, c t ≤ 1 := fun t => max_le zero_le_one (min_le_right _ _)
  have hbij : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Function.Bijective fun z : ℂ => z + (s * ν z : ℝ) :=
    fun s hs hs' => by
    constructor
    · intro z w h
      have h2 : z.im = w.im := by simpa using congrArg Complex.im h
      have h3 : z.re + s * ν z = w.re + s * ν w := by simpa using congrArg Complex.re h
      refine Complex.ext ((hline z.im s hs hs').1 ?_) h2
      have h4 : (⟨w.re, z.im⟩ : ℂ) = w := Complex.ext rfl h2
      change z.re + s * ν z = w.re + s * ν ⟨w.re, z.im⟩
      rw [h4, h3]
    · intro w
      obtain ⟨x, hx⟩ := (hline w.im s hs hs').2 w.re
      exact ⟨⟨x, w.im⟩, Complex.ext (by simpa using hx) (by simp)⟩
  have hopen : IsOpen (kite ε) := isOpen_lt (by fun_prop) continuous_const
  have hK : IsCompact (closure (kite ε)) := by
    refine (isBounded_iff_forall_norm_le.2 ⟨1 + ε, fun z hz => ?_⟩).isCompact_closure
    have h2 : |z.re| + |z.im| / ε < 1 := hz
    have h3 : |z.im| / ε < 1 := by linarith [abs_nonneg z.re]
    rw [div_lt_one hε] at h3
    linarith [Complex.norm_le_abs_re_add_abs_im z, div_nonneg (abs_nonneg z.im) hε.le]
  obtain ⟨G, hG⟩ := exists_homeomorph_of_family (X := ℂ) (T := ℝ) hopen hK subset_closure
    (f := fun z t => z + (c t * ν z : ℝ)) (by fun_prop) (fun t => hbij _ (hc0 t) (hc1 t))
    fun t z hz => by rw [hν0 z hz, mul_zero, Complex.ofReal_zero, add_zero]
  obtain ⟨K, hK'⟩ := exists_homeomorph_of_family (X := ℂ) (T := Unit) hopen hK subset_closure
    (f := fun z _ => z + ν z) (by fun_prop) (fun _ => by simpa using hbij 1 zero_le_one le_rfl)
    fun _ z hz => by rw [hν0 z hz, Complex.ofReal_zero, add_zero]
  have hk : ∀ z, ((Homeomorph.prodPUnit ℂ).symm.trans (K.trans (Homeomorph.prodPUnit ℂ))) z =
      z + ν z := fun z => congrArg Prod.fst (hK' z ())
  refine ⟨(Homeomorph.prodPUnit ℂ).symm.trans (K.trans (Homeomorph.prodPUnit ℂ)), fun x => ?_,
    fun z hz => ?_, G, fun ⟨z, t⟩ => by rw [hG], fun z t ht => ?_, fun z t ht => ?_,
    fun z t hz => ?_, fun ⟨z, t⟩ => ?_⟩
  · rw [hk, hν, Complex.ofReal_im, Complex.ofReal_re, ha1, div_one, one_mul]
    push_cast
    ring
  · rw [hk, hν0 z hz, Complex.ofReal_zero, add_zero]
  · have : c t = 0 := max_eq_left (min_le_of_left_le (by linarith))
    rw [hG, this, zero_mul, Complex.ofReal_zero, add_zero]
  · have : c t = 1 := by
      simp only [c]
      rw [min_eq_right (by linarith), max_eq_right zero_le_one]
    rw [hG, this, one_mul, hk]
  · rw [hG, hν0 z hz, mul_zero, Complex.ofReal_zero, add_zero]
  · rw [hG]
    simp

/-- The homeomorphism of the plane that carries `-1` to `a` and `1` to `b`. -/
noncomputable def chordHomeo {a b : ℂ} (hab : a ≠ b) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ ((b - a) / 2) (div_ne_zero (sub_ne_zero.2 hab.symm) two_ne_zero)).trans
    (Homeomorph.addLeft ((a + b) / 2))

section Chord

variable {a b : ℂ} (hab : a ≠ b)

theorem chordHomeo_apply (z : ℂ) : chordHomeo hab z = (a + b) / 2 + (b - a) / 2 * z := rfl

theorem chordHomeo_ofReal (x : ℝ) :
    chordHomeo hab x = ((1 - x) / 2 : ℝ) • a + ((1 + x) / 2 : ℝ) • b := by
  rw [chordHomeo_apply, Complex.real_smul, Complex.real_smul]
  push_cast
  ring

theorem chordHomeo_one : chordHomeo hab 1 = b := by
  rw [chordHomeo_apply]
  ring

theorem chordHomeo_neg_one : chordHomeo hab (-1) = a := by
  rw [chordHomeo_apply]
  ring

theorem chordHomeo_image : (fun x : ℝ => chordHomeo hab x) '' Icc (-1) 1 = segment ℝ a b := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(1 - x) / 2, (1 + x) / 2, by linarith [hx.2], by linarith [hx.1], by ring,
      (chordHomeo_ofReal hab x).symm⟩
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    refine ⟨v - u, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [chordHomeo_ofReal]
    congr 2 <;> linarith

/-- A thin quadrilateral about a chord of a convex cell lies in the cell and off a closed set that
does not meet the chord. -/
theorem exists_kite_subset {A X : Set ℂ} (hA : Convex ℝ A)
    (hs : IsChordArc A (segment ℝ a b) a b) (hX : IsClosed X)
    (hXs : Disjoint (segment ℝ a b) X) :
    ∃ ε > 0, chordHomeo hab '' kite ε ⊆ interior A \ X := by
  set T := chordHomeo hab
  have hA' : Convex ℝ (T ⁻¹' A) := fun x hx y hy u v hu hv huv => by
    have h1 : (u : ℂ) + v = 1 := by exact_mod_cast huv
    have h2 : T (u • x + v • y) = u • T x + v • T y := by
      simp only [T, chordHomeo_apply, Complex.real_smul]
      linear_combination (-(a + b) / 2) * h1
    rw [mem_preimage, h2]
    exact hA hx hy hu hv huv
  have h0 : T ⁻¹' A ∈ 𝓝 0 := by
    refine mem_of_superset ((isOpen_interior.preimage T.continuous).mem_nhds ?_)
      (preimage_mono interior_subset)
    refine hs.chord ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [chordHomeo_apply, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1 h0
  have hJ : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc (-1) 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨δ', hδ', hδX⟩ := hJ.exists_thickening_subset_open (hX.preimage T.continuous).isOpen_compl
    (by
      rintro _ ⟨x, hx, rfl⟩ hx'
      exact disjoint_left.1 hXs (chordHomeo_image hab ▸ ⟨x, hx, rfl⟩) hx')
  refine ⟨min δ δ' / 2, by positivity, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hε : 0 < min δ δ' / 2 := by positivity
  have hz' : |z.re| + |z.im| / (min δ δ' / 2) < 1 := hz
  have him : |z.im| < min δ δ' / 2 := by
    rw [← div_lt_one hε]
    linarith [abs_nonneg z.re]
  have hre : |z.re| < 1 := by linarith [div_nonneg (abs_nonneg z.im) hε.le]
  constructor
  · have h1 : ∀ e : ℂ, e ∈ T ⁻¹' A → -e ∈ T ⁻¹' A → ∀ x : ℝ, gauge (T ⁻¹' A) (x • e) ≤ |x| :=
      fun e he he' x => by
        rcases abs_cases x with ⟨hx, -⟩ | ⟨hx, -⟩
        · exact gauge_le_of_mem (abs_nonneg x) ⟨e, he, by rw [hx]⟩
        · exact gauge_le_of_mem (abs_nonneg x) ⟨-e, he', by simp [hx]⟩
    have h2 : T ⁻¹' interior A = interior (T ⁻¹' A) := T.preimage_interior A
    change z ∈ T ⁻¹' interior A
    rw [h2, ← gauge_lt_one_iff_mem_interior hA' h0]
    have h3 : z = z.re • (1 : ℂ) + (z.im / (min δ δ' / 2)) • ((min δ δ' / 2 : ℝ) * Complex.I) := by
      rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ hε.ne', mul_one, Complex.re_add_im]
    have h4 : ∀ s : ℝ, |s| = min δ δ' / 2 → (s : ℂ) * Complex.I ∈ T ⁻¹' A := fun s hs => hδA (by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        hs]
      linarith [min_le_left δ δ'])
    rw [h3]
    refine (gauge_add_le hA' (absorbent_nhds_zero h0) _ _).trans_lt (lt_of_le_of_lt
      (add_le_add (h1 1 ?_ ?_ _) (h1 _ (h4 _ (abs_of_pos hε)) ?_ _)) ?_)
    · exact (congrArg (· ∈ A) (chordHomeo_one hab)).mpr hs.right_mem
    · exact (congrArg (· ∈ A) (chordHomeo_neg_one hab)).mpr hs.left_mem
    · rw [← neg_mul, ← Complex.ofReal_neg]
      exact h4 _ (by rw [abs_neg, abs_of_pos hε])
    · rwa [abs_div, abs_of_pos hε]
  · exact hδX (mem_thickening_iff.2 ⟨z.re, ⟨z.re, abs_le.1 hre.le, rfl⟩, by
      rw [Complex.dist_eq, show z - z.re = z.im * Complex.I from
        sub_eq_of_eq_add' (Complex.re_add_im z).symm, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      linarith [min_le_right δ δ']⟩)

/-- A homeomorphism that carries a chord of a convex cell to itself agrees on the chord with the end
of an isotopy that keeps the chord and moves only points close to it. -/
theorem exists_slides_chord {A X : Set ℂ} (hA : Convex ℝ A)
    (hs : IsChordArc A (segment ℝ a b) a b) (hX : IsClosed X)
    (hXs : Disjoint (segment ℝ a b) X) {h : ℂ ≃ₜ ℂ} (hh : ∀ z, z ∉ interior A → h z = z)
    (hhs : h '' segment ℝ a b = segment ℝ a b) :
    ∃ k : ℂ ≃ₜ ℂ, (∀ z ∈ segment ℝ a b, k z = h z) ∧ (∀ z ∉ interior A \ X, k z = z) ∧
      Slides (interior A \ X) (segment ℝ a b) k := by
  have hab := hs.isArc.ne
  set T := chordHomeo hab
  obtain ⟨ε, hε, hεA⟩ := exists_kite_subset hab hA hs hX hXs
  have hmem : ∀ x : ℝ, T x ∈ segment ℝ a b ↔ |x| ≤ 1 := fun x => by
    rw [← chordHomeo_image hab, abs_le]
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    rwa [← Complex.ofReal_injective (T.injective hyx)]
  -- the points of the line off the chord are fixed
  have hout : ∀ x : ℝ, 1 ≤ |x| → h (T x) = T x := fun x hx => hh _ fun hi => by
    have h1 : chordSide a b (T x) = 0 := by
      rw [chordHomeo_ofReal, chordSide_combination _ _ _ _ (by ring), chordSide_left,
        chordSide_right, mul_zero, mul_zero, add_zero]
    rcases mem_pair_of_chordSide_eq_zero hA hab hs.left_notMem hs.right_notMem hs.chord
      (interior_subset hi) h1 with h2 | h2 | h2
    · have h3 := (hmem x).1 (openSegment_subset_segment ℝ a b h2)
      have h4 : x = 1 ∨ x = -1 := by
        rcases abs_cases x with ⟨h5, -⟩ | ⟨h5, -⟩
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rcases h4 with rfl | rfl
      · rw [Complex.ofReal_one, chordHomeo_one] at hi
        exact hs.right_notMem hi
      · rw [Complex.ofReal_neg, Complex.ofReal_one, chordHomeo_neg_one] at hi
        exact hs.left_notMem hi
    · exact hs.left_notMem (h2 ▸ hi)
    · exact hs.right_notMem (h2 ▸ hi)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ → ℝ, ∀ x : ℝ, h (T x) = T (μ x) := by
    refine ⟨fun x => (T.symm (h (T x))).re, fun x => ?_⟩
    change h (T x) = T ((T.symm (h (T x))).re : ℝ)
    rcases le_total 1 |x| with hx | hx
    · rw [hout x hx, T.symm_apply_apply, Complex.ofReal_re]
    · have h1 : h (T x) ∈ segment ℝ a b := hhs ▸ mem_image_of_mem h ((hmem x).2 hx)
      rw [← chordHomeo_image hab] at h1
      obtain ⟨y, -, hy⟩ := h1
      rw [← show T y = h (T x) from hy, T.symm_apply_apply, Complex.ofReal_re]
  have hμc : Continuous μ := by
    have : μ = fun x : ℝ => (T.symm (h (T x))).re := by
      ext x
      rw [hμ, T.symm_apply_apply, Complex.ofReal_re]
    rw [this]
    fun_prop
  have hμ1 : ∀ x, 1 ≤ |x| → μ x = x := fun x hx =>
    Complex.ofReal_injective (T.injective ((hμ x).symm.trans (hout x hx)))
  have hμi : Function.Injective μ := fun x y hxy => Complex.ofReal_injective (T.injective
    (h.injective (by rw [hμ, hμ, hxy])))
  have hμm : StrictMono μ := (hμc.strictMono_of_inj hμi).resolve_right fun hanti => by
    have := hanti one_lt_two
    rw [hμ1 1 (by simp), hμ1 2 (by rw [abs_of_pos zero_lt_two]; exact one_le_two)] at this
    linarith
  obtain ⟨k, hk, hk', hks⟩ := exists_slides_kite hμc hμm hμ1 hε
  refine ⟨T.symm.trans (k.trans T), fun z hz => ?_, fun z hz => ?_,
    (hks.conj T).congr hεA ?_⟩
  · rw [← chordHomeo_image hab] at hz
    obtain ⟨x, -, rfl⟩ := hz
    exact (congrArg (fun w => T (k w)) (T.symm_apply_apply (x : ℂ))).trans
      ((congrArg T (hk x)).trans (hμ x).symm)
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hk' _ fun hz' => hz (hεA ⟨_, hz',
      T.apply_symm_apply z⟩), T.apply_symm_apply]
  · rintro _ ⟨z, hz, rfl⟩
    rw [T.injective.mem_set_image]
    constructor
    · intro hz0
      have h1 : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using hz0.symm)
      rw [← h1, hmem]
      have h2 : |z.re| + |z.im| / ε < 1 := hz
      linarith [div_nonneg (abs_nonneg z.im) hε.le]
    · intro hz0
      rw [← chordHomeo_image hab] at hz0
      obtain ⟨x, -, hx⟩ := hz0
      rw [← T.injective hx]
      exact Complex.ofReal_im x

end Chord

/-! ### The two halves of a cell -/

/-- A homeomorphism that fixes the points of a line and carries each side of it to itself is applied
on one side only. -/
theorem exists_homeomorph_side {σ : ℂ → ℝ} (hσ : Continuous σ) {h : ℂ ≃ₜ ℂ}
    (h0 : ∀ z, σ z = 0 → h z = z) (hs : ∀ z, 0 ≤ σ (h z) ↔ 0 ≤ σ z) :
    ∃ g : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ σ z → g z = h z) ∧ ∀ z, σ z ≤ 0 → g z = z := by
  have h0' : ∀ z, σ z = 0 → h.symm z = z := fun z hz => by rw [h.symm_apply_eq, h0 z hz]
  have hs' : ∀ z, 0 ≤ σ (h.symm z) ↔ 0 ≤ σ z := fun z => by rw [← hs, h.apply_symm_apply]
  have inv : ∀ {f g : ℂ ≃ₜ ℂ}, (∀ z, 0 ≤ σ (f z) ↔ 0 ≤ σ z) → (∀ z, g (f z) = z) →
      Function.LeftInverse (fun z => if 0 ≤ σ z then g z else z)
        fun z => if 0 ≤ σ z then f z else z := fun {f g} hf hgf z => by
    by_cases hz : 0 ≤ σ z
    · simp only [if_pos hz, if_pos ((hf z).2 hz), hgf]
    · simp only [if_neg hz]
  have cont : ∀ {f : ℂ ≃ₜ ℂ}, (∀ z, σ z = 0 → f z = z) →
      Continuous fun z => if 0 ≤ σ z then f z else z := fun {f} hf =>
    Continuous.if_le f.continuous continuous_id continuous_const hσ fun z hz => hf z hz.symm
  refine ⟨⟨⟨_, _, inv hs h.symm_apply_apply, inv hs' h.apply_symm_apply⟩, cont h0, cont h0'⟩,
    fun z hz => if_pos hz, fun z hz => ?_⟩
  rcases hz.eq_or_lt with hz | hz
  · exact (if_pos hz.ge).trans (h0 z hz)
  · exact if_neg hz.not_ge

theorem convex_chordSide_pos (a b : ℂ) : Convex ℝ {w | 0 < chordSide a b w} :=
  fun x hx y hy u v hu hv huv => by
    rw [mem_ofPred_eq] at hx hy ⊢
    rw [chordSide_combination a b x y huv]
    rcases hu.eq_or_lt with rfl | hu
    · rw [zero_add] at huv
      rwa [huv, zero_mul, zero_add, one_mul]
    · exact add_pos_of_pos_of_nonneg (mul_pos hu hx) (mul_nonneg hv hy.le)

/-- A homeomorphism that moves only points of a bounded set and fixes a line carries each side of
the line to itself. -/
theorem chordSide_nonneg_iff {a b : ℂ} (hab : a ≠ b) {U : Set ℂ} (hU : Bornology.IsBounded U)
    {h : ℂ ≃ₜ ℂ} (hh : ∀ z, z ∉ U → h z = z) (h0 : ∀ z, chordSide a b z = 0 → h z = z) (z : ℂ) :
    0 ≤ chordSide a b (h z) ↔ 0 ≤ chordSide a b z := by
  obtain ⟨R, hR⟩ := hU.exists_norm_le
  have key : ∀ {a b : ℂ}, a ≠ b → (∀ z, chordSide a b z = 0 → h z = z) →
      ∀ z, 0 < chordSide a b z → 0 < chordSide a b (h z) := fun {a b} hab h0 z hz => by
    by_contra hc
    have hd : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hab.symm)
    -- a point far away on this side
    obtain ⟨s, hs, hsR⟩ : ∃ s : ℝ, 0 < s ∧ |R| + ‖a‖ < s * ‖b - a‖ :=
      ⟨(|R| + ‖a‖ + 1) / ‖b - a‖, by positivity, by rw [div_mul_cancel₀ _ hd.ne']; linarith⟩
    set w : ℂ := a + s * Complex.I * (b - a) with hw
    have hwU : w ∉ U := fun h => by
      have h1 := norm_sub_le w a
      rw [hw, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.le, ← hw] at h1
      linarith [hR w h, le_abs_self R]
    have hw0 : 0 < chordSide a b w := by
      have : chordSide a b w = s * Complex.normSq (b - a) := by
        rw [chordSide, hw, add_sub_cancel_left, mul_assoc, Complex.mul_conj]
        simp
      rw [this]
      exact mul_pos hs (Complex.normSq_pos.2 (sub_ne_zero.2 hab.symm))
    obtain ⟨x, hx, hx0⟩ := (convex_chordSide_pos a b).isPreconnected.intermediate_value hz hw0
      ((continuous_chordSide a b).comp h.continuous).continuousOn
      ⟨not_lt.1 hc, ((congrArg (chordSide a b) (hh w hwU)).symm ▸ hw0.le :)⟩
    have : h x = x := h.injective (h0 _ hx0)
    rw [Function.comp_apply, this] at hx0
    exact (ne_of_gt hx) hx0
  rcases lt_trichotomy (chordSide a b z) 0 with hz | hz | hz
  · have := key hab.symm (fun z hz => h0 z (by rw [chordSide_swap b a, hz, neg_zero])) z
      (by rw [chordSide_swap a b]; linarith)
    rw [chordSide_swap a b] at this
    exact iff_of_false (by linarith) (by linarith)
  · rw [h0 z hz]
  · exact iff_of_true (key hab h0 z hz).le hz.le

/-! ### Chords and arcs -/

/-- A homeomorphism that moves only points inside a convex cell and carries each of finitely many
disjoint chords to itself is the end of an isotopy of such homeomorphisms. -/
theorem Slides.of_chords {ι : Type*} (s : Finset ι) (p q : ι → ℂ) :
    ∀ {A : Set ℂ}, Convex ℝ A → IsCompact A →
      (∀ i ∈ s, IsChordArc A (segment ℝ (p i) (q i)) (p i) (q i)) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j))) →
      ∀ {h : ℂ ≃ₜ ℂ}, (∀ z, z ∉ interior A → h z = z) →
        (∀ i ∈ s, h '' segment ℝ (p i) (q i) = segment ℝ (p i) (q i)) →
        Slides (interior A) (⋃ i ∈ s, segment ℝ (p i) (q i)) h := by
  classical
  induction s using Finset.strongInduction with
  | _ s ih =>
    intro A hA hAc hL hdisj h hh hhL
    rcases s.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
    · simpa using Slides.of_convex hA hAc.isBounded hh
    have hn' := hL n hn
    set a := p n with ha
    set b := q n with hb
    have hab : a ≠ b := hn'.isArc.ne
    -- the other chords
    set X := ⋃ i ∈ s.erase n, segment ℝ (p i) (q i) with hX
    have hXc : IsClosed X := (s.erase n).finite_toSet.isClosed_biUnion fun i hi =>
      (hL i (Finset.mem_of_mem_erase hi)).isArc.isClosed
    have hsX : ⋃ i ∈ s, segment ℝ (p i) (q i) = segment ℝ a b ∪ X := by
      conv_lhs => rw [← Finset.insert_erase hn]
      rw [Finset.set_biUnion_insert]
    have hXs : Disjoint (segment ℝ a b) X := by
      rw [hX, disjoint_iUnion₂_right]
      exact fun i hi => hdisj n hn i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi).symm
    obtain ⟨k, hk, hk', hkS⟩ := exists_slides_chord hA hn' hXc hXs hh (hhL n hn)
    have hkX : ∀ z ∈ X, k.symm z = z := fun z hz => by
      rw [k.symm_apply_eq, hk' z fun h => h.2 hz]
    -- after the first isotopy the chord is fixed
    set f := h.trans k.symm with hf
    have hfA : ∀ z, z ∉ interior A → f z = z := fun z hz => by
      rw [hf, Homeomorph.trans_apply, hh z hz, k.symm_apply_eq, hk' z fun h => hz h.1]
    have hf0 : ∀ z, chordSide a b z = 0 → f z = z := fun z hz => by
      by_cases hzA : z ∈ interior A
      · have : z ∈ segment ℝ a b := by
          rcases mem_pair_of_chordSide_eq_zero hA hab hn'.left_notMem hn'.right_notMem hn'.chord
            (interior_subset hzA) hz with h | rfl | rfl
          · exact openSegment_subset_segment ℝ a b h
          · exact left_mem_segment ℝ _ _
          · exact right_mem_segment ℝ _ _
        rw [hf, Homeomorph.trans_apply, ← hk z this, k.symm_apply_apply]
      · exact hfA z hzA
    have hfL : ∀ i ∈ s.erase n, f '' segment ℝ (p i) (q i) = segment ℝ (p i) (q i) := fun i hi => by
      have : f '' segment ℝ (p i) (q i) = k.symm '' (h '' segment ℝ (p i) (q i)) :=
        image_comp k.symm h _
      rw [this, hhL i (Finset.mem_of_mem_erase hi)]
      exact (image_congr fun z hz => hkX z (mem_iUnion₂.2 ⟨i, hi, hz⟩)).trans (image_id' _)
    -- one side of the chord
    have step : ∀ c d : ℂ, c ≠ d → c ∉ interior A → d ∉ interior A →
        openSegment ℝ c d ⊆ interior A → openSegment ℝ c d ⊆ segment ℝ a b →
        ({c, d} : Set ℂ) = {a, b} →
        (∀ z ∈ segment ℝ a b, chordSide c d z = 0) →
        (∀ z, chordSide c d z = 0 → f z = z) →
        ∃ g : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ chordSide c d z → g z = f z) ∧
          (∀ z, chordSide c d z ≤ 0 → g z = z) ∧ Slides (interior A) (segment ℝ a b ∪ X) g := by
      intro c d hcd hci hdi hcdA hcds hpair hseg0 hline
      have hside := chordSide_nonneg_iff hcd (hAc.isBounded.subset interior_subset) hfA hline
      obtain ⟨g, hg, hg'⟩ := exists_homeomorph_side (continuous_chordSide c d) hline hside
      let P : ι → Prop := fun i => (∀ z ∈ segment ℝ (p i) (q i), 0 ≤ chordSide c d z) ∧
        ∀ z ∈ segment ℝ (p i) (q i), z ∉ ({p i, q i} : Set ℂ) → 0 < chordSide c d z
      have ht : ∀ i ∈ (s.erase n).filter P, i ∈ s ∧ i ≠ n ∧ P i := fun i hi => by
        rw [Finset.mem_filter, Finset.mem_erase] at hi
        exact ⟨hi.1.2, hi.1.1, hi.2⟩
      have hne : ∀ i ∈ s, i ≠ n → ({p i, q i} : Set ℂ) ≠ {c, d} := fun i hi hin h => by
        have : p i ∈ ({a, b} : Set ℂ) := hpair ▸ h ▸ mem_insert _ _
        refine disjoint_left.1 (hdisj i hi n hn hin) (left_mem_segment ℝ _ _) ?_
        rcases this with h | h <;> rw [h]
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
      have hconv : Convex ℝ {w : ℂ | 0 ≤ chordSide c d w} := by
        intro x hx y hy u v hu hv huv
        simp only [mem_ofPred_eq] at hx hy ⊢
        rw [chordSide_combination c d x y huv]
        exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)
      refine ⟨g, hg, hg', (ih _ ((Finset.filter_subset _ _).trans_ssubset (Finset.erase_ssubset hn))
        (hA.inter hconv) (hAc.inter_right (isClosed_le continuous_const (continuous_chordSide c d)))
        (fun i hi => (hL i (ht i hi).1).half hA hcd hci hdi hcdA (hne i (ht i hi).1 (ht i hi).2.1)
          (ht i hi).2.2.1 (ht i hi).2.2.2)
        (fun i hi j hj => hdisj i (ht i hi).1 j (ht j hj).1) (fun z hz => ?_) fun i hi => ?_).congr
        (interior_mono inter_subset_left) fun z hz => ?_⟩
      · rcases le_or_gt (chordSide c d z) 0 with h0 | h0
        · exact hg' z h0
        · rw [hg z h0.le, hfA z fun hzA => hz ?_]
          exact interior_maximal (inter_subset_inter interior_subset
            fun w (hw : 0 < chordSide c d w) => hw.le) (isOpen_interior.inter
              (isOpen_lt continuous_const (continuous_chordSide c d))) ⟨hzA, h0⟩
      · rw [image_congr fun z hz => hg z ((ht i hi).2.2.1 z hz)]
        exact hfL i (Finset.mem_of_mem_filter i hi)
      · have h0 := chordSide_pos_of_mem_interior hcd hz
        constructor
        · intro hz'
          obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz'
          exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_of_mem_filter i hi, hzi⟩)
        · rintro (hz' | hz')
          · exact absurd (hseg0 z hz') h0.ne'
          · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz'
            have hi' := Finset.mem_erase.1 hi
            refine mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, ?_⟩, hzi⟩
            refine ((hL i hi'.2).side hA hcd hci hdi hcdA fun w hw hwc => ?_).resolve_right
              fun h => ?_
            · exact disjoint_left.1 (hdisj i hi'.2 n hn hi'.1) hw (hcds hwc)
            · have := h.1 z hzi
              rw [chordSide_swap c d] at this
              linarith
    have hseg0 : ∀ z ∈ segment ℝ a b, chordSide a b z = 0 := by
      rintro _ ⟨u, v, -, -, huv, rfl⟩
      rw [chordSide_combination a b a b huv, chordSide_left, chordSide_right, mul_zero, mul_zero,
        add_zero]
    obtain ⟨g₁, h₁, h₁', H₁⟩ := step a b hab hn'.left_notMem hn'.right_notMem hn'.chord
      (openSegment_subset_segment ℝ a b) rfl hseg0 hf0
    obtain ⟨g₂, h₂, h₂', H₂⟩ := step b a hab.symm hn'.right_notMem hn'.left_notMem
      (openSegment_symm ℝ b a ▸ hn'.chord)
      (openSegment_symm ℝ b a ▸ openSegment_subset_segment ℝ a b) (pair_comm b a)
      (fun z hz => by rw [chordSide_swap a b, hseg0 z hz, neg_zero])
      fun z hz => hf0 z (by rw [chordSide_swap b a, hz, neg_zero])
    have hh' : h = (g₁.trans g₂).trans k := by
      ext z
      have h1 : g₂ (g₁ z) = f z := by
        rcases le_total 0 (chordSide a b z) with hz | hz
        · have h2 := (chordSide_nonneg_iff hab (hAc.isBounded.subset interior_subset) hfA hf0
            z).2 hz
          rw [h₁ z hz, h₂' _ (by rw [chordSide_swap a b]; linarith)]
        · rw [h₁' z hz, h₂ z (by rw [chordSide_swap a b]; linarith)]
      rw [Homeomorph.trans_apply, Homeomorph.trans_apply, h1, hf, Homeomorph.trans_apply,
        k.apply_symm_apply]
    rw [hsX, hh']
    exact (H₁.trans H₂).trans (hkS.congr sdiff_subset fun z hz => (or_iff_left hz.2).symm)

/-- A homeomorphism that carries the union of finitely many disjoint arcs to itself and fixes an end
of each carries each arc into itself. -/
theorem image_arc_subset {ι : Type*} [Finite ι] {L : ι → Set ℂ} {p q : ι → ℂ}
    (hL : ∀ i, IsArc (L i) (p i) (q i)) (hdisj : Pairwise fun i j => Disjoint (L i) (L j))
    {h : ℂ ≃ₜ ℂ} (hp : ∀ i, h (p i) = p i) (hh : h '' ⋃ i, L i = ⋃ i, L i) (i : ι) :
    h '' L i ⊆ L i := by
  have h1 : (h '' L i) ⊆ L i ∪ ⋃ j ∈ {j | j ≠ i}, L j := by
    refine (image_mono (subset_iUnion L i)).trans (hh.subset.trans (iUnion_subset fun j => ?_))
    by_cases hj : j = i
    · exact hj ▸ subset_union_left
    · exact subset_union_of_subset_right (subset_biUnion_of_mem (u := L) (x := j) hj) _
  have h2 : Disjoint (L i) (⋃ j ∈ {j | j ≠ i}, L j) := by
    rw [disjoint_iUnion₂_right]
    exact fun j hj => hdisj (Ne.symm hj)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 ((hL i).isPreconnected.image h
    h.continuous.continuousOn) _ _ (hL i).isClosed ((toFinite _).isClosed_biUnion
      fun j _ => (hL j).isClosed) h1 (by rw [h2.inter_eq, inter_empty])).resolve_right fun h3 => ?_
  have h4 := h3 (mem_image_of_mem h (hL i).left_mem)
  rw [hp] at h4
  exact disjoint_left.1 h2 (hL i).left_mem h4

/-- A homeomorphism of the disc that fixes the circle and carries the union of finitely many
disjoint arcs across the disc to itself is the end of an isotopy of such homeomorphisms. -/
theorem Slides.of_arcs {ι : Type*} [Finite ι] {L : ι → Set ℂ} {p q : ι → ℂ}
    (hL : ∀ i, IsArc (L i) (p i) (q i)) (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (hin : ∀ i, L i ⊆ ball 0 1 ∪ {p i, q i}) (hdisj : Pairwise fun i j => Disjoint (L i) (L j))
    {h : ℂ ≃ₜ ℂ} (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) (hhL : h '' ⋃ i, L i = ⋃ i, L i) :
    Slides (ball 0 1) (⋃ i, L i) h := by
  cases nonempty_fintype ι
  have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall 0 one_ne_zero
  have hnot : ∀ {z : ℂ}, ‖z‖ = 1 → z ∉ ball (0 : ℂ) 1 := fun hz h => by
    rw [mem_ball_zero_iff, hz] at h
    exact lt_irrefl _ h
  have hmem : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun hz =>
    mem_closedBall_zero_iff.2 hz.le
  have hchord : ∀ i, IsChordArc (closedBall (0 : ℂ) 1) (L i) (p i) (q i) := fun i =>
    ⟨hL i, hmem (hp i), hmem (hq i), hint ▸ hnot (hp i), hint ▸ hnot (hq i), hint ▸ hin i,
      (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset (hmem (hp i)) (hmem (hq i))
        (hL i).ne⟩
  obtain ⟨g, hg, hgL⟩ := exists_homeomorph_straighten_chords Finset.univ p q L
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1) (fun i _ => hchord i)
    (fun i _ j _ hij z _ hz hz' => disjoint_left.1 (hdisj hij) hz hz') fun i _ j _ hij h => by
      have h1 : p i ∈ ({p j, q j} : Set ℂ) := h ▸ mem_insert _ _
      refine disjoint_left.1 (hdisj hij) (hL i).left_mem ?_
      rcases h1 with h1 | h1 <;> rw [h1]
      exacts [(hL j).left_mem, (hL j).right_mem]
  have hL' : ∀ i, h '' L i = L i := fun i => by
    refine (image_arc_subset hL hdisj (fun i => hh _ (hp i).ge) hhL i).antisymm fun z hz => ?_
    have h1 : h.symm '' ⋃ i, L i = ⋃ i, L i := by
      conv_lhs => rw [← hhL]
      exact h.symm_image_image _
    have h2 := image_arc_subset hL hdisj (h := h.symm)
      (fun i => by rw [h.symm_apply_eq, hh _ (hp i).ge]) h1 i (mem_image_of_mem _ hz)
    exact ⟨_, h2, h.apply_symm_apply z⟩
  have hg' : ∀ z, z ∉ interior (closedBall (0 : ℂ) 1) → g.symm z = z := fun z hz => by
    rw [g.symm_apply_eq, hg z hz]
  have hL₀ : ∀ i, g.symm '' L i = segment ℝ (p i) (q i) := fun i => by
    rw [← hgL i (Finset.mem_univ i)]
    exact g.symm_image_image _
  have key := Slides.of_chords Finset.univ p q (convex_closedBall (0 : ℂ) 1)
    (isCompact_closedBall 0 1)
    (fun i _ => ⟨isArc_segment (hL i).ne, (hchord i).left_mem, (hchord i).right_mem,
      (hchord i).left_notMem, (hchord i).right_notMem, ?_, (hchord i).chord⟩)
    (fun i _ j _ hij => ?_) (h := g.trans (h.trans g.symm)) (fun z hz => ?_) fun i _ => ?_
  · have h1 := key.conj g
    have h2 : g.symm.trans ((g.trans (h.trans g.symm)).trans g) = h := by
      ext z
      simp
    have h3 : g '' interior (closedBall 0 1) = ball 0 1 := by
      rw [hint] at hg hg' ⊢
      exact (mapsTo_of_fix_compl g hg).image_subset.antisymm fun z hz =>
        ⟨g.symm z, mapsTo_of_fix_compl g.symm hg' hz, g.apply_symm_apply z⟩
    have h4 : g '' ⋃ i ∈ Finset.univ, segment ℝ (p i) (q i) = ⋃ i, L i := by
      simp only [Finset.mem_univ, iUnion_true, image_iUnion]
      exact iUnion_congr fun i => hgL i (Finset.mem_univ i)
    rwa [h2, h3, h4] at h1
  · rw [← insert_endpoints_openSegment]
    rintro z (rfl | rfl | hz)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ((hchord i).chord hz)
  · rw [← hL₀, ← hL₀]
    exact (disjoint_image_iff g.symm.injective).2 (hdisj hij)
  · have h1 : h z = z := hh z (by
      rw [hint, mem_ball_zero_iff] at hz
      exact not_lt.1 hz)
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hg z hz, h1, hg' z hz]
  · have h1 : (g.trans (h.trans g.symm)) '' segment ℝ (p i) (q i) =
        g.symm '' (h '' (g '' segment ℝ (p i) (q i))) := by
      rw [image_image, image_image]
      rfl
    rw [h1, hgL i (Finset.mem_univ i), hL', hL₀]

end BarNatan

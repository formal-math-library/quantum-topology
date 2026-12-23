/-
A closed braid through the thickened rectangle of the straight coupons.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.BoxPolar
import Canon.Lemmas.Knot.SumPrinciple.GermNormalisation
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxLoop
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxPolygon
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxSqueeze

/-!
# The thick configuration

A link that crosses a slab about a rectangle of the first page in straight segments is drawn as a
closed braid by a diffeomorphism of space that turns a box in the slab rigidly about the axis
into consecutive slots.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_confLoop_through_rectangle`: the strands of a braided link that
  meets a wedge about the rectangle only in the middle circles of its squares.
* `FieldTheoryResults.SurgeryHQFT.exists_thickConfiguration`: the closed braid with the box.
-/

open Set Function
open Braid Braid.ClosedBraid IsotopyExtension FieldTheoryResults.Orbifold
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-- A braided link that meets the wedge of angles up to a quarter turn over the rectangle only at
the radii of the middles of its squares, and each of these at the angle zero, is swept by a loop
of configurations in which one strand stands in each middle over the wedge and the others stay
out of the rectangle. -/
theorem exists_confLoop_through_rectangle {n g : ℕ}
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hK : IsBraided K)
    (honly : ∀ i t p θ, p ∈ Icc (1 : ℝ) ((g : ℝ) + 1) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) →
      |θ| ≤ Real.pi / 2 → K i t = cyl p θ → p.2 = 0 ∧ ∃ j : Fin g, p.1 = (g : ℝ) + 1 / 2 - (j : ℕ))
    (hseg : ∀ j : Fin g, ∃ i t, K i t = cyl ((g : ℝ) + 1 / 2 - (j : ℕ), 0) 0) :
    ∃ (M : ℕ) (π : Equiv.Perm (Fin M)) (r z : Fin M → ℝ → ℝ) (f : Fin n → Fin M)
      (σ : Fin g → Fin M) (ψ : Fin n → ℝ → ℝ),
      IsConfLoop π r z ∧ (∀ x, ∃! c, π.SameCycle (f c) x) ∧
      (∀ c, ContDiff ℝ ∞ (ψ c) ∧ (∀ t, 0 < deriv (ψ c) t) ∧
        ∀ t, ψ c (t + 2 * Real.pi) = ψ c t + 2 * Real.pi) ∧
      (∀ c t, K c t = cyl (r (f c) (minimalPeriod π (f c) * ψ c t),
        z (f c) (minimalPeriod π (f c) * ψ c t)) (minimalPeriod π (f c) * ψ c t)) ∧
      (∀ j θ, |θ| ≤ Real.pi / 2 → r (σ j) θ = (g : ℝ) + 1 / 2 - (j : ℕ) ∧ z (σ j) θ = 0) ∧
      ∀ b, b ∉ range σ → ∀ θ, |θ| ≤ Real.pi / 2 →
        (r b θ, z b θ) ∉ Icc (1 : ℝ) ((g : ℝ) + 1) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  obtain ⟨d, ρ, ζ, ψr, hψr, hψrp, hψrs, hd, hρ, hζ, hρp, hζp, hρpos, hform⟩ :=
    K.exists_reparam_angular_form hK
  obtain ⟨r₀, z₀, f₀, hc₀, hf₀, hK₀⟩ := exists_confLoop_of_angular_form d ρ ζ
    (K.reparam ψr hψr hψrp hψrs) hd hρ hζ hρp hζp hρpos hform
  choose ψi hψi hψip hψis hψri _hψir using fun c =>
    Knot.exists_inverse_reparam (hψr c) (hψrp c) (hψrs c)
  let ι : (Σ i : Fin n, Fin (d i)) ≃ Fin (∑ i, d i) := finSigmaFinEquiv
  set π : Equiv.Perm (Fin (∑ i, d i)) :=
    (ι.symm.trans (AngularStrands.blockRotate d)).trans ι with hπ
  set r : Fin (∑ i, d i) → ℝ → ℝ := fun b => r₀ (ι.symm b) with hr
  set z : Fin (∑ i, d i) → ℝ → ℝ := fun b => z₀ (ι.symm b) with hz
  have hc : IsConfLoop π r z := hc₀.relabel ι
  set f : Fin n → Fin (∑ i, d i) := fun c => ι (f₀ c) with hfdef
  have hf : ∀ x, ∃! c, π.SameCycle (f c) x := fun x => by
    simp only [hπ, hfdef, sameCycle_conj_iff]
    exact hf₀ _
  have hcurve : ∀ c t, K c (ψr c t) = cyl (r (f c) (minimalPeriod π (f c) * t),
      z (f c) (minimalPeriod π (f c) * t)) (minimalPeriod π (f c) * t) := fun c t => by
    rw [← Knot.Link.reparam_apply K ψr hψr hψrp hψrs, hK₀]
    simp only [hπ, hfdef, hr, hz, minimalPeriod_conj, Equiv.symm_apply_apply]
  -- every point of a strand is on the link
  have hon : ∀ b θ, ∃ c t, K c t = cyl (r b θ, z b θ) θ := fun b θ => by
    obtain ⟨c, ⟨k, hk⟩, -⟩ := hf b
    refine ⟨c, ψr c ((θ + k * (2 * Real.pi)) / minimalPeriod π (f c)), ?_⟩
    rw [hcurve, mul_div_cancel₀ _ (Nat.cast_pos.2 (minimalPeriod_pos π _)).ne', hc.shift_r_int,
      hc.shift_z_int, hk, cyl_add_int_mul_two_pi]
  have hmid : ∀ b θ, |θ| ≤ Real.pi / 2 →
      (r b θ, z b θ) ∈ Icc (1 : ℝ) ((g : ℝ) + 1) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) →
      z b θ = 0 ∧ ∃ j : Fin g, r b θ = (g : ℝ) + 1 / 2 - (j : ℕ) := fun b θ hθ h => by
    obtain ⟨c, t, e⟩ := hon b θ
    exact honly c t (r b θ, z b θ) θ h hθ e
  have hbd : ∀ j : Fin g, (1 : ℝ) + 1 / 2 ≤ (g : ℝ) + 1 / 2 - (j : ℕ) ∧
      (g : ℝ) + 1 / 2 - (j : ℕ) ≤ (g : ℝ) + 1 / 2 := fun j => by
    have : (j : ℕ) + (1 : ℝ) ≤ g := by exact_mod_cast j.isLt
    constructor <;> linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))]
  -- the strands in the middles
  have hσ : ∀ j : Fin g, ∃ b, ∀ θ, |θ| ≤ Real.pi / 2 →
      r b θ = (g : ℝ) + 1 / 2 - (j : ℕ) ∧ z b θ = 0 := fun j => by
    obtain ⟨i, t, e⟩ := hseg j
    rw [← hψri i t, hcurve] at e
    obtain ⟨e₁, k, hk⟩ := cyl_eq_cyl (p := (r (f i) _, z (f i) _)) (hc.pos _ _)
      (show (0 : ℝ) < (g : ℝ) + 1 / 2 - (j : ℕ) by linarith [(hbd j).1]) e
    set b := (π ^ k) (f i)
    have h0 : (r b 0, z b 0) = ((g : ℝ) + 1 / 2 - (j : ℕ), 0) := by
      rw [sub_zero] at hk
      rw [← hc.shift_r_int, ← hc.shift_z_int, zero_add, ← hk, e₁]
    set mid := (g : ℝ) + 1 / 2 - (j : ℕ) with hmd
    have hu : IsOpen {θ | |r b θ - mid| < 1 / 2 ∧ |z b θ| < 1 / 2} :=
      (isOpen_lt ((hc.continuous_r b).sub continuous_const).abs continuous_const).inter
        (isOpen_lt (hc.continuous_z b).abs continuous_const)
    have hin : ∀ θ, |θ| ≤ Real.pi / 2 → |r b θ - mid| ≤ 1 / 2 → |z b θ| ≤ 1 / 2 →
        r b θ = mid ∧ z b θ = 0 := fun θ hθ hx hy => by
      have h1 := abs_le.1 hx
      have h2 := abs_le.1 hy
      have h3 := hbd j
      obtain ⟨ez, j', er⟩ := hmid b θ hθ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have : (j' : ℕ) = (j : ℕ) := by
        rw [er, hmd] at h1
        rcases lt_trichotomy (j' : ℕ) (j : ℕ) with hl | hl | hl
        · have : (j' : ℕ) + (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hl
          linarith
        · exact hl
        · have : (j : ℕ) + (1 : ℝ) ≤ (j' : ℕ) := by exact_mod_cast hl
          linarith
      exact ⟨by rw [er, hmd, this], ez⟩
    have hne : (Icc (-(Real.pi / 2)) (Real.pi / 2) ∩
        {θ | |r b θ - mid| < 1 / 2 ∧ |z b θ| < 1 / 2}).Nonempty :=
      ⟨0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by
        simp only [Prod.mk.injEq] at h0
        simp [h0.1, h0.2]⟩
    have hclosed : IsClosed {θ | |r b θ - mid| ≤ 1 / 2 ∧ |z b θ| ≤ 1 / 2} :=
      (isClosed_le ((hc.continuous_r b).sub continuous_const).abs continuous_const).inter
        (isClosed_le (hc.continuous_z b).abs continuous_const)
    have hsub := (isPreconnected_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)
      ).subset_of_closure_inter_subset hu hne ?_
    · exact ⟨b, fun θ hθ => hin θ hθ (hsub (abs_le.1 hθ)).1.le (hsub (abs_le.1 hθ)).2.le⟩
    · rintro θ ⟨hcl, hθ⟩
      obtain ⟨hx, hy⟩ := closure_minimal
        (t := {θ | |r b θ - mid| ≤ 1 / 2 ∧ |z b θ| ≤ 1 / 2})
        (fun s hs => ⟨hs.1.le, hs.2.le⟩) hclosed hcl
      obtain ⟨er, ez⟩ := hin θ (abs_le.2 hθ) hx hy
      simp [er, ez]
  choose σ hσ using hσ
  refine ⟨_, π, r, z, f, σ, ψi, hc, hf, fun c => ⟨hψi c, hψip c, hψis c⟩,
    fun c t => by rw [← hcurve, hψri], hσ, fun b hb θ hθ h => ?_⟩
  obtain ⟨ez, j, er⟩ := hmid b θ hθ h
  exact hb ⟨j, (hc.inj θ b (σ j) (er.trans (hσ j θ hθ).1.symm)
    (ez.trans (hσ j θ hθ).2.symm)).symm⟩

/-- **The thick configuration.**  A link that crosses the slab about the rectangle in straight
segments goes to a closed braid by an orientation preserving diffeomorphism of space under which
a box somewhat longer than the coupons becomes a wedge about consecutive slots, with an angle
proportional to the second coordinate. -/
theorem exists_thickConfiguration {n g : ℕ} (hg : 0 < g)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) {b d : ℝ}
    (hb : 0 < b) (hbd : b < d) (hb1 : b < 1 / 2)
    (hL : ∀ i t, L i t ∈ pageSlab g d →
      L i t 2 = 0 ∧ (∃ j : Fin g, L i t 0 = (g : ℝ) + 1 / 2 - (j : ℕ)) ∧ 0 < deriv (L i) t 1)
    (hseg : ∀ j : Fin g, ∃ i t, L i t = !₂[(g : ℝ) + 1 / 2 - (j : ℕ), 0, 0]) :
    ∃ (N : ℕ) (w : List (Fin (N - 1) × Bool)) (f : Fin n → Fin N) (a : ℕ) (_ : a + g ≤ N)
      (F : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
      (ψ : Fin n → ℝ → ℝ),
      (∀ i : Fin N, ∃! c, (strandPerm w).SameCycle (f c) i) ∧
      (∀ y, 0 < (fderiv ℝ F y).det) ∧
      (∀ c, ContDiff ℝ ∞ (ψ c) ∧ (∀ t, 0 < deriv (ψ c) t) ∧
        ∀ t, ψ c (t + 2 * Real.pi) = ψ c t + 2 * Real.pi) ∧
      (∀ c t, F (L c t) = drawnLoop w (f c) (ψ c t)) ∧
      ∃ b' : ℝ, b < b' ∧ ∀ y : EuclideanSpace ℝ (Fin 3),
        y 0 ∈ Icc (1 + 1 / 16 : ℝ) ((g : ℝ) + 1 - 1 / 16) → |y 1| ≤ b' → |y 2| ≤ 1 / 4 →
          F y = cyl (y 0 + ((N : ℝ) - a - 1 / 2 - g), y 2) (Real.pi / (4 * b) * y 1) := by
  set e := min d (1 / 2) with he
  have hbe : b < e := lt_min hbd hb1
  have hLe : ∀ i t, L i t ∈ pageSlab g e →
      L i t 2 = 0 ∧ (∃ j : Fin g, L i t 0 = (g : ℝ) + 1 / 2 - (j : ℕ)) ∧ 0 < deriv (L i) t 1 :=
    fun i t h => hL i t (pageSlab_mono g (min_le_left _ _) h)
  have he0 : 0 < e := hb.trans hbe
  obtain ⟨μs, hμs⟩ := exists_squeeze L hb hbe hLe
  obtain ⟨μp, hμp1, hμp⟩ := exists_polarStretch
  set μ := max (max μs μp) (max 2 (4096 * ((g : ℝ) + 1) / e)) with hμ
  have hμ2 : 2 ≤ μ := (le_max_left _ _).trans (le_max_right _ _)
  have hμe : 4096 * ((g : ℝ) + 1) ≤ μ * e := by
    rw [← div_le_iff₀ he0]
    exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Hs, L', hHs, hL', hL's, hHsv⟩ := hμs μ ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨Ha, K, hHa, hK, hKb, hfix, hKs⟩ := exists_straightBraid L' (half_pos he0)
    (by linarith [min_le_right d (1 / 2)]) hL's
  obtain ⟨Hp, K', hHp, hK', hK'b, hHpv⟩ := hμp μ ((le_max_right _ _).trans (le_max_left _ _)) K hKb
  -- lines over the wedge are thin
  have hthin : ∀ x : ℝ, x ∈ Icc (1 : ℝ) ((g : ℝ) + 1) → ∀ q, μ * |q| ≤ 1 → ∀ y, |y| ≤ 1 / 2 →
      !₂[x, x * (2 * q / (1 - q ^ 2)), y] ∈ pageSlab g (e / 2 / 256) := fun x hx q hq y hy => by
    have hq1 : |q| ≤ 1 / 2 := by nlinarith [abs_nonneg q]
    have hq2 : 3 / 4 ≤ 1 - q ^ 2 := by nlinarith [sq_abs q, abs_nonneg q]
    have hT : |x * (2 * q / (1 - q ^ 2))| ≤ ((g : ℝ) + 1) * (4 * |q|) := by
      rw [abs_mul, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x), abs_div, abs_mul, abs_two,
        abs_of_pos (by linarith : 0 < 1 - q ^ 2)]
      refine mul_le_mul hx.2 ?_ (div_nonneg (by positivity) (by linarith)) (by positivity)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg q]
    have hsmall : ((g : ℝ) + 1) * (4 * |q|) ≤ e / 2 / 256 := by
      have h1 : 4096 * ((g : ℝ) + 1) * |q| ≤ μ * e * |q| :=
        mul_le_mul_of_nonneg_right hμe (abs_nonneg q)
      nlinarith [mul_le_mul_of_nonneg_left hq he0.le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp
    · linarith [hx.1]
    · linarith [hx.2]
    · exact (abs_mul _ _).symm.trans_le (hT.trans hsmall)
    · linarith
  have htan : ∀ x, |x| ≤ Real.pi / 4 → |Real.tan x| ≤ 1 := fun x hx => by
    have h := abs_le.1 hx
    have hπ := Real.pi_pos
    refine abs_le.2 ⟨?_, ?_⟩
    · rw [← Real.tan_pi_div_four, ← Real.tan_neg]
      exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ h.1
    · rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ h.2
  have hμq : ∀ x : ℝ, |x| ≤ Real.pi / 4 → μ * |Real.tan x / μ| ≤ 1 := fun x hx => by
    rw [abs_div, abs_of_pos (by linarith : 0 < μ), mul_div_cancel₀ _ (by linarith : μ ≠ 0)]
    exact htan x hx
  have hang : ∀ x : ℝ, |x| ≤ Real.pi / 4 → 2 * Real.arctan (μ * (Real.tan x / μ)) = 2 * x :=
    fun x hx => by
      have h := abs_le.1 hx
      rw [mul_div_cancel₀ _ (by linarith : μ ≠ 0), Real.arctan_tan
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  -- the whole move of the box
  set b' := min (5 * b / 4) ((b + e) / 2) with hb'
  set a₀ := Real.pi / (8 * b) with ha₀
  have hmove : ∀ y : EuclideanSpace ℝ (Fin 3), y 0 ∈ Icc (1 : ℝ) ((g : ℝ) + 1) → |y 1| ≤ b' →
      |y 2| ≤ 1 / 2 →
      Hp 1 (Ha 1 (Hs 1 y)) = cyl (y 0, y 2) (Real.pi / (4 * b) * y 1) := fun y h0 h1 h2 => by
    have hx : |a₀ * y 1| ≤ Real.pi / 4 := by
      rw [abs_mul, ha₀, abs_of_pos (by positivity : 0 < Real.pi / (8 * b))]
      calc Real.pi / (8 * b) * |y 1| ≤ Real.pi / (8 * b) * (5 * b / 4) :=
            mul_le_mul_of_nonneg_left (h1.trans (min_le_left _ _)) (by positivity)
        _ ≤ Real.pi / 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]
    rw [hHsv y h0 h1 h2, hfix 1 (hthin _ h0 _ (hμq _ hx) _ h2), id_eq,
      hHpv (y 0, y 2) (show (1 / 2 : ℝ) ≤ y 0 by linarith [h0.1]) _ (hμq _ hx), hang _ hx, ha₀]
    congr 1
    field_simp
    ring
  -- the strands
  have honly : ∀ i t p θ, p ∈ Icc (1 : ℝ) ((g : ℝ) + 1) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) →
      |θ| ≤ Real.pi / 2 → K' i t = cyl p θ →
      p.2 = 0 ∧ ∃ j : Fin g, p.1 = (g : ℝ) + 1 / 2 - (j : ℕ) := fun i t p θ hp hθ h => by
    have hx : |θ / 2| ≤ Real.pi / 4 := by rw [abs_div, abs_two]; linarith
    have hv := hHpv p (by linarith [hp.1.1]) _ (hμq _ hx)
    rw [hang _ hx, mul_div_cancel₀ _ (two_ne_zero' ℝ), ← h, ← hK'] at hv
    obtain ⟨⟨G, -, hl, -⟩, -⟩ := hHp.2.2 1
    have hKe := hl.injective hv
    obtain ⟨h2, j, hj⟩ := hKs i t (hKe ▸ hthin _ hp.1 _ (hμq _ hx) _ (abs_le.2 hp.2))
    rw [← hKe] at h2 hj
    exact ⟨by simpa using h2, j, by simpa using hj⟩
  have hseg' : ∀ j : Fin g, ∃ i t, K' i t = cyl ((g : ℝ) + 1 / 2 - (j : ℕ), 0) 0 := fun j => by
    obtain ⟨i, t, e'⟩ := hseg j
    refine ⟨i, t, ?_⟩
    have hj : (j : ℕ) + (1 : ℝ) ≤ g := by exact_mod_cast j.isLt
    rw [← hK', ← hK, ← hL', e', hmove]
    · simp
    · simp only [mem_Icc]
      constructor <;> simp <;> linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ (j : ℕ))]
    · simpa [hb'] using ⟨by linarith, by linarith⟩
    · simp
  obtain ⟨M, π, r, z, f, σ, ψ, hc, hf, hψ, hcurve, hσ, hout⟩ :=
    exists_confLoop_through_rectangle K' hK'b honly hseg'
  obtain ⟨w, f', a, ha, hf', Hl, hHl, hHlc, hHlv⟩ := exists_isotopy_drawnLoop hg hc hf σ hσ hout
  have hH := ((hHs.comp hHa).comp hHp).comp hHl
  obtain ⟨F, hF⟩ := exists_diffeomorph_of_isotopy hH
  refine ⟨M, w, f', a, ha, F, ψ, hf', fun y => ?_, hψ, fun c t => ?_, b',
    lt_min (by linarith) (by linarith), fun y h0 h1 h2 => ?_⟩
  · rw [show (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      fun x => Hl 1 (Hp 1 (Ha 1 (Hs 1 x))) from funext hF]
    exact hH.det_pos 1 y
  · rw [hF, hL', hK, hK', hcurve, hHlc]
  · rw [hF, hmove y ⟨by linarith [h0.1], by linarith [h0.2]⟩ h1 (h2.trans (by norm_num))]
    refine hHlv (y 0, y 2) h0 h2 _ ?_
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / (4 * b))]
    calc Real.pi / (4 * b) * |y 1| ≤ Real.pi / (4 * b) * (5 * b / 4) :=
          mul_le_mul_of_nonneg_left (h1.trans (min_le_left _ _)) (by positivity)
      _ = 5 * Real.pi / 16 := by field_simp; ring

end FieldTheoryResults.SurgeryHQFT

end

/-
Ends of motions of discs in the plane, and their isotopy classes.
-/
import Canon.Lemmas.BordismPresentation.Model.MotionFlow

/-!
# Motions of discs in the plane

A map of the plane is a motion of discs along given paths of their centres if it is the end of an
isotopy which translates small discs along the paths and fixes the points outside a large disc.
Motions compose, can be reparametrised and can be put into a small disc.  Every path of separated
centres has a motion, and the ends of two motions along homotopic paths are isotopic relative to
the small discs and the outside.

## Main definitions

* `BordismPresentation.Motion.IsMotion a R c F`: the map `F` is the end of a motion along `c`.
* `BordismPresentation.Motion.concat c c'`: one path after the other.

## Main results

* `BordismPresentation.Motion.exists_isMotion_conj`: existence.
* `BordismPresentation.Motion.IsMotion.trans`, `IsMotion.reparam`, `IsMotion.rescale`: operations.
* `BordismPresentation.Motion.IsMotion.exists_isotopy`: homotopic paths.
-/

open Set Metric
open scoped ContDiff ComplexConjugate

noncomputable section

namespace BordismPresentation.Motion

variable {ι : Type*}

/-- The map `F` of the plane is the end of an isotopy which starts at the identity, fixes the
points of norm at least `R` and translates the closed discs of radius `a` about the points
`c i 0` along the paths `c i`. -/
def IsMotion (a R : ℝ) (c : ι → ℝ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ Φ Ψ : ℝ × ℂ → ℂ, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
    (∀ s z, Ψ (s, Φ (s, z)) = z ∧ Φ (s, Ψ (s, z)) = z) ∧
    (∀ z, Φ (0, z) = z) ∧ (∀ z, Φ (1, z) = F z) ∧
    (∀ s z, R ≤ ‖z‖ → Φ (s, z) = z) ∧
    ∀ i s v, ‖v‖ ≤ a → Φ (s, c i 0 + v) = c i s + v

/-- The paths `c` and then `c'`, each run with a standstill at its two ends. -/
def concat (c c' : ι → ℝ → ℂ) (i : ι) (s : ℝ) : ℂ :=
  c i (Real.smoothTransition (2 * s)) + (c' i (Real.smoothTransition (2 * s - 1)) - c' i 0)

/-- The paths may be renumbered and some left out. -/
theorem IsMotion.reindex {κ : Type*} {a R : ℝ} {c : ι → ℝ → ℂ} {F : ℂ → ℂ}
    (h : IsMotion a R c F) (e : κ → ι) : IsMotion a R (fun k => c (e k)) F := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, hd⟩ := h
  exact ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, fun k => hd (e k)⟩

/-- A motion may be run along a reparametrisation of its paths. -/
theorem IsMotion.reparam {a R : ℝ} {c : ι → ℝ → ℂ} {F : ℂ → ℂ} (h : IsMotion a R c F)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (h₀ : τ 0 = 0) (h₁ : τ 1 = 1) :
    IsMotion a R (fun i s => c i (τ s)) F := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, hd⟩ := h
  refine ⟨fun p => Φ (τ p.1, p.2), fun p => Ψ (τ p.1, p.2),
    hΦ.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd),
    hΨ.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd), fun s z => hinv _ z,
    fun z => by simp [h₀, h0], fun z => by simp [h₁, h1], fun s z hz => hfix _ z hz,
    fun i s v hv => ?_⟩
  simp only [h₀]
  exact hd i _ v hv

/-- Two motions, the second starting where the first ends, give a motion. -/
theorem IsMotion.trans {a R : ℝ} {c c' : ι → ℝ → ℂ} {F G : ℂ → ℂ} (h : IsMotion a R c F)
    (h' : IsMotion a R c' G) (hcc : ∀ i, c' i 0 = c i 1) :
    IsMotion a R (concat c c') fun z => G (F z) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, hd⟩ := h
  obtain ⟨Φ', Ψ', hΦ', hΨ', hinv', h0', h1', hfix', hd'⟩ := h'
  let t₁ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s)
  let t₂ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1)
  have ht₁ : ContDiff ℝ ∞ t₁ := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have ht₂ : ContDiff ℝ ∞ t₂ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have e0 : t₁ 0 = 0 ∧ t₂ 0 = 0 :=
    ⟨Real.smoothTransition.zero_of_nonpos (by norm_num),
      Real.smoothTransition.zero_of_nonpos (by norm_num)⟩
  have e1 : t₁ 1 = 1 ∧ t₂ 1 = 1 :=
    ⟨Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)⟩
  refine ⟨fun p => Φ' (t₂ p.1, Φ (t₁ p.1, p.2)), fun p => Ψ (t₁ p.1, Ψ' (t₂ p.1, p.2)),
    hΦ'.comp ((ht₂.comp contDiff_fst).prodMk
      (hΦ.comp ((ht₁.comp contDiff_fst).prodMk contDiff_snd))),
    hΨ.comp ((ht₁.comp contDiff_fst).prodMk
      (hΨ'.comp ((ht₂.comp contDiff_fst).prodMk contDiff_snd))),
    fun s z => ⟨by simp only [(hinv' _ _).1, (hinv _ _).1],
      by simp only [(hinv _ _).2, (hinv' _ _).2]⟩,
    fun z => by simp only [e0, h0, h0'], fun z => by simp only [e1, h1, h1'],
    fun s z hz => by simp only [hfix _ z hz, hfix' _ z hz], fun i s v hv => ?_⟩
  simp only [concat, sub_self, add_zero,
    Real.smoothTransition.zero_of_nonpos (show (2 : ℝ) * 0 ≤ 0 by norm_num),
    Real.smoothTransition.zero_of_nonpos (show (2 : ℝ) * 0 - 1 ≤ 0 by norm_num), hd i _ v hv]
  rcases le_or_gt (2 * s) 1 with hs | hs
  · have e : t₂ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [show Real.smoothTransition (2 * s - 1) = 0 from e, e, h0', sub_self, add_zero, t₁]
  · have e : t₁ s = 1 := Real.smoothTransition.one_of_one_le hs.le
    simp only [show Real.smoothTransition (2 * s) = 1 from e, e, ← hcc i, hd' i _ v hv, t₂]
    ring

/-- A motion put into the disc about `b` by the similarity `z ↦ b + k z`: its discs shrink with
it, and discs about further points off that disc stand still. -/
theorem IsMotion.rescale {κ : Type*} {a R : ℝ} {c : ι → ℝ → ℂ} {F : ℂ → ℂ}
    (h : IsMotion a R c F) (b : ℂ) {k : ℝ} (hk : 0 < k) (p : κ → ℂ) {a' R' : ℝ}
    (ha : a' ≤ k * a) (hp : ∀ j, k * R + a' ≤ ‖p j - b‖) (hR : ‖b‖ + k * R ≤ R') :
    IsMotion a' R' (Sum.elim (fun i s => b + k * c i s) fun j _ => p j)
      fun z => b + k * F ((z - b) / k) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, h1, hfix, hd⟩ := h
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hin : ∀ z : ℂ, k * R ≤ ‖z - b‖ → ∀ s, Φ (s, (z - b) / k) = (z - b) / k := fun z hz s =>
    hfix s _ (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le, le_div_iff₀ hk]
      linarith)
  have hback : ∀ z : ℂ, b + k * ((z - b) / k) = z := fun z => by
    rw [mul_div_cancel₀ _ hk', add_sub_cancel]
  have hsm : ∀ {Θ : ℝ × ℂ → ℂ}, ContDiff ℝ ∞ Θ →
      ContDiff ℝ ∞ fun q : ℝ × ℂ => b + k * Θ (q.1, (q.2 - b) / k) := fun hΘ =>
    contDiff_const.add (contDiff_const.mul (hΘ.comp (contDiff_fst.prodMk
      ((contDiff_snd.sub contDiff_const).div_const _))))
  refine ⟨fun q => b + k * Φ (q.1, (q.2 - b) / k), fun q => b + k * Ψ (q.1, (q.2 - b) / k),
    hsm hΦ, hsm hΨ, fun s z => ?_, fun z => by simp only [h0, hback],
    fun z => by simp only [h1], fun s z hz => ?_, fun i s v hv => ?_⟩
  · constructor <;>
      simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ hk', (hinv _ _).1, (hinv _ _).2,
        hback]
  · simp only [hin z (by linarith [norm_sub_norm_le z b]) s, hback]
  · rcases i with i | j
    · have hv' : ‖v / k‖ ≤ a := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hk.le, div_le_iff₀ hk]
        linarith
      simp only [Sum.elim_inl]
      rw [show (b + k * c i 0 + v - b) / (k : ℂ) = c i 0 + v / k by field_simp; ring,
        hd i s _ hv']
      field_simp
      ring
    · simp only [Sum.elim_inr]
      rw [hin _ ?_ s, hback]
      have := norm_le_add_norm_add (p j - b) v
      rw [show p j + v - b = p j - b + v by ring]
      linarith [hp j]

variable [Fintype ι]

/-- Every smooth path of separated centres inside a disc has a motion, run with a standstill at
its two ends; if the centres are real, one which commutes with complex conjugation. -/
theorem exists_isMotion_conj (c : ι → ℝ → ℂ) (hc : ∀ i, ContDiff ℝ ∞ (c i)) {a d R : ℝ}
    (ha : 0 ≤ a) (hd : a < d) (hsep : ∀ i j, i ≠ j → ∀ s, 2 * d ≤ ‖c i s - c j s‖)
    (hin : ∀ i s, ‖c i s‖ + d ≤ R) :
    ∃ F : ℂ → ℂ, IsMotion a R (fun i s => c i (Real.smoothTransition s)) F ∧
      ((∀ i s, conj (c i s) = c i s) → ∀ z, F (conj z) = conj (F z)) := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, hfix, hdisc, -, hconj⟩ := exists_following (fun i q => c i q.1)
    (fun i => (hc i).comp contDiff_fst) ha hd (fun i j hij q => hsep i j hij q.1)
    fun i q => hin i q.1
  have hsm : ∀ {Θ : (ℝ × ℝ) × ℂ → ℂ}, ContDiff ℝ ∞ Θ →
      ContDiff ℝ ∞ fun p : ℝ × ℂ => Θ ((Real.smoothTransition p.1, 0), p.2) := fun hΘ =>
    hΘ.comp (((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_const).prodMk
      contDiff_snd)
  have hI : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨fun z => Φ ((1, 0), z), ⟨fun p => Φ ((Real.smoothTransition p.1, 0), p.2),
    fun p => Ψ ((Real.smoothTransition p.1, 0), p.2), hsm hΦ, hsm hΨ,
    fun s z => hinv _ (hI s) _ (by simp) z, fun z => by simp [h0],
    fun z => by simp, fun s z hz => (hfix _ z hz).1, fun i s v hv => ?_⟩,
    fun hr z => hconj (fun i q => hr i q.1) _ z⟩
  simpa using hdisc i _ (hI s) 0 (by simp) v hv

/-- **Homotopic paths have isotopic motions**: the ends of motions along two paths of separated
centres which are joined by a homotopy with fixed ends are joined by an isotopy which translates
each disc to its final place and fixes the points outside. -/
theorem IsMotion.exists_isotopy {c c' : ι → ℝ → ℂ} {a d R : ℝ} {F G : ℂ → ℂ}
    (hF : IsMotion a R c F) (hG : IsMotion a R c' G) (C : ι → ℝ × ℝ → ℂ)
    (hC : ∀ i, ContDiff ℝ ∞ (C i)) (ha : 0 ≤ a) (hd : a < d)
    (hsep : ∀ i j, i ≠ j → ∀ q, 2 * d ≤ ‖C i q - C j q‖) (hin : ∀ i q, ‖C i q‖ + d ≤ R)
    (h₀ : ∀ i s, C i (s, 0) = c i s) (h₁ : ∀ i s, C i (s, 1) = c' i s)
    (hl : ∀ i r, C i (0, r) = c i 0) (hr : ∀ i r, C i (1, r) = c i 1) :
    ∃ K K' : ℝ × ℂ → ℂ, ContDiff ℝ ∞ K ∧ ContDiff ℝ ∞ K' ∧
      (∀ r z, K' (r, K (r, z)) = z ∧ K (r, K' (r, z)) = z) ∧
      (∀ z, K (0, z) = F z) ∧ (∀ z, K (1, z) = G z) ∧
      (∀ r z, R ≤ ‖z‖ → K (r, z) = z) ∧
      ∀ i r v, ‖v‖ ≤ a → K (r, c i 0 + v) = c i 1 + v := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, h0, hfix, hdisc, -, -⟩ := exists_following C hC ha hd hsep hin
  obtain ⟨A, A', hA, hA', hAinv, hA0, hA1, hAfix, hAd⟩ := hF
  obtain ⟨B, B', hB, hB', hBinv, hB0, hB1, hBfix, hBd⟩ := hG
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- from the motion of a path to the given one, and from one flow to the other
  let GA : ℝ × ℂ → ℂ := fun p => Φ ((1, 0), Ψ ((σ p.1, 0), A (σ p.1, p.2)))
  let GA' : ℝ × ℂ → ℂ := fun p => A' (σ p.1, Φ ((σ p.1, 0), Ψ ((1, 0), p.2)))
  let GB : ℝ × ℂ → ℂ := fun p => Φ ((1, 1), Ψ ((σ p.1, 1), B (σ p.1, p.2)))
  let GB' : ℝ × ℂ → ℂ := fun p => B' (σ p.1, Φ ((σ p.1, 1), Ψ ((1, 1), p.2)))
  let M : ℝ × ℂ → ℂ := fun p => Φ ((1, σ p.1), p.2)
  let M' : ℝ × ℂ → ℂ := fun p => Ψ ((1, σ p.1), p.2)
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => σ p.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  have at' : ∀ {Θ : (ℝ × ℝ) × ℂ → ℂ}, ContDiff ℝ ∞ Θ → ∀ {u w : ℝ × ℂ → ℝ} {g : ℝ × ℂ → ℂ},
      ContDiff ℝ ∞ u → ContDiff ℝ ∞ w → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun p => Θ ((u p, w p), g p) := fun hΘ _ _ _ hu hw hg =>
    hΘ.comp ((hu.prodMk hw).prodMk hg)
  have hGA : ContDiff ℝ ∞ GA := at' hΦ contDiff_const contDiff_const
    (at' hΨ hs contDiff_const (hA.comp (hs.prodMk contDiff_snd)))
  have hGB : ContDiff ℝ ∞ GB := at' hΦ contDiff_const contDiff_const
    (at' hΨ hs contDiff_const (hB.comp (hs.prodMk contDiff_snd)))
  have hGA' : ContDiff ℝ ∞ GA' := hA'.comp (hs.prodMk
    (at' hΦ hs contDiff_const (at' hΨ contDiff_const contDiff_const contDiff_snd)))
  have hGB' : ContDiff ℝ ∞ GB' := hB'.comp (hs.prodMk
    (at' hΦ hs contDiff_const (at' hΨ contDiff_const contDiff_const contDiff_snd)))
  have hM : ContDiff ℝ ∞ M := at' hΦ contDiff_const hs contDiff_snd
  have hM' : ContDiff ℝ ∞ M' := at' hΨ contDiff_const hs contDiff_snd
  have iA : ∀ u z, GA' (u, GA (u, z)) = z ∧ GA (u, GA' (u, z)) = z := fun u z => by
    constructor <;> simp only [GA, GA', (hinv _ h01.2 _ h01.1 _).1, (hinv _ h01.2 _ h01.1 _).2,
      (hinv _ (hσ u) _ h01.1 _).1, (hinv _ (hσ u) _ h01.1 _).2, (hAinv _ _).1, (hAinv _ _).2]
  have iB : ∀ u z, GB' (u, GB (u, z)) = z ∧ GB (u, GB' (u, z)) = z := fun u z => by
    constructor <;> simp only [GB, GB', (hinv _ h01.2 _ h01.2 _).1, (hinv _ h01.2 _ h01.2 _).2,
      (hinv _ (hσ u) _ h01.2 _).1, (hinv _ (hσ u) _ h01.2 _).2, (hBinv _ _).1, (hBinv _ _).2]
  have iM : ∀ u z, M' (u, M (u, z)) = z ∧ M (u, M' (u, z)) = z := fun u z =>
    hinv _ h01.2 _ (hσ u) z
  -- values at the ends, outside and on the discs
  have s0 : σ 0 = 0 := Real.smoothTransition.zero
  have s1 : σ 1 = 1 := Real.smoothTransition.one
  have hΨ0 : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z, Ψ ((0, r), z) = z := fun r hr z => by
    simpa [h0] using (hinv 0 h01.1 r hr z).1
  have hA0' : ∀ z, GA (0, z) = Φ ((1, 0), z) := fun z => by simp [GA, s0, hA0, hΨ0 0 h01.1]
  have hA1' : ∀ z, GA (1, z) = F z := fun z => by
    simp [GA, s1, hA1, (hinv 1 h01.2 0 h01.1 (F z)).2]
  have hB0' : ∀ z, GB (0, z) = Φ ((1, 1), z) := fun z => by simp [GB, s0, hB0, hΨ0 1 h01.2]
  have hB1' : ∀ z, GB (1, z) = G z := fun z => by
    simp [GB, s1, hB1, (hinv 1 h01.2 1 h01.2 (G z)).2]
  have hΨd : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1, ∀ v : ℂ, ‖v‖ ≤ a →
      Ψ ((s, r), C i (s, r) + v) = C i (0, r) + v := fun i s hs r hr' v hv => by
    rw [← hdisc i s hs r hr' v hv, (hinv s hs r hr' _).1]
  have dA : ∀ u i v, ‖v‖ ≤ a → GA (u, c i 0 + v) = c i 1 + v := fun u i v hv => by
    simp only [GA, hAd i _ v hv]
    rw [← h₀ i (σ u), hΨd i _ (hσ u) _ h01.1 v hv, hdisc i _ h01.2 _ h01.1 v hv, hr]
  have dB : ∀ u i v, ‖v‖ ≤ a → GB (u, c i 0 + v) = c i 1 + v := fun u i v hv => by
    have e0 : c' i 0 = c i 0 := (h₁ i 0).symm.trans (hl i 1)
    simp only [GB]
    rw [← e0, hBd i _ v hv, ← h₁ i (σ u), hΨd i _ (hσ u) _ h01.2 v hv,
      hdisc i _ h01.2 _ h01.2 v hv, hr]
  have dM : ∀ u i v, ‖v‖ ≤ a → M (u, c i 0 + v) = c i 1 + v := fun u i v hv => by
    have h := hdisc i 1 h01.2 _ (hσ u) v hv
    rw [hl, hr] at h
    exact h
  let K : ℝ × ℂ → ℂ := fun p =>
    GA (1 - p.1, GA' (0, M (p.1, GB' (0, GB (p.1, p.2)))))
  let K' : ℝ × ℂ → ℂ := fun p =>
    GB' (p.1, GB (0, M' (p.1, GA (0, GA' (1 - p.1, p.2)))))
  refine ⟨K, K', hGA.comp ((contDiff_const.sub contDiff_fst).prodMk (hGA'.comp
      (contDiff_const.prodMk (hM.comp (contDiff_fst.prodMk (hGB'.comp
      (contDiff_const.prodMk hGB))))))),
    hGB'.comp (contDiff_fst.prodMk (hGB.comp (contDiff_const.prodMk (hM'.comp
      (contDiff_fst.prodMk (hGA.comp (contDiff_const.prodMk
      (hGA'.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))))))))),
    fun u z => ?_, fun z => ?_, fun z => ?_, fun u z hz => ?_, fun i u v hv => ?_⟩
  · constructor <;> simp only [K, K', (iA _ _).1, (iA _ _).2, (iB _ _).1, (iB _ _).2, (iM _ _).1,
      (iM _ _).2]
  · simp only [K, (iB _ _).1, sub_zero, M, s0, ← hA0', hA1', (iA _ _).1]
  · simp only [K, hB1', sub_self, (iA _ _).2, M, s1]
    rw [← hB0', (iB _ _).2]
  · have f1 : ∀ w, GA (w, z) = z := fun w => by
      simp only [GA, hAfix _ z hz, (hfix _ z hz).1, (hfix _ z hz).2]
    have f2 : ∀ w, GB (w, z) = z := fun w => by
      simp only [GB, hBfix _ z hz, (hfix _ z hz).1, (hfix _ z hz).2]
    have f1' : GA' (0, z) = z := by
      have h := (iA 0 z).1
      rwa [f1] at h
    have f2' : GB' (0, z) = z := by
      have h := (iB 0 z).1
      rwa [f2] at h
    simp only [K, f2, f2', M, (hfix _ z hz).1, f1', f1]
  · have g1 : GA' (0, c i 1 + v) = c i 0 + v := by rw [← dA 0 i v hv, (iA _ _).1]
    have g2 : GB' (0, c i 1 + v) = c i 0 + v := by rw [← dB 0 i v hv, (iB _ _).1]
    simp only [K, dB u i v hv, g2, dM u i v hv, g1, dA _ i v hv]

end BordismPresentation.Motion

/-
The multiplicity at a point off the curves is additive when Whitney disks are composed.
-/
import Canon.Lemmas.HeegaardFloer.ClassMultiplicity
import Canon.Lemmas.HeegaardFloer.WhitneyPath

/-!
# Multiplicities of composed classes

Read on the square, a Whitney disk is a path of arcs, and composing two disks concatenates the
paths.  The multiplicity of a class at a point `w` off the curves is the number of turns along
the boundary circle of a function that cuts out the divisor of `w` along a representative.  For
the composite such a function is glued from those of the two parts, and the turns add.

## Main results

* `FloerAnalysis.hasWinding_section_unique`: the turns do not depend on the section.
* `FloerAnalysis.hasWinding_of_halves`: turns of a function glued from two halves.
* `FloerAnalysis.hasClassMultiplicity_trans`: multiplicities add under composition.
* `FloerAnalysis.hasClassMultiplicity_refl`: the constant class has multiplicity zero.
* `FloerAnalysis.hasClassMultiplicity_symm`: the inverse class has the opposite multiplicity.
-/

noncomputable section

open Set Metric Complex
open scoped Real unitInterval

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.WhitneyPath HeegaardFloer.DivisorLift

/-- The right edge of the square runs along the circle with the angle `π (t - 1/2)`. -/
theorem coe_strip_right (t : I) :
    (strip (t, 1) : ℂ) = Complex.exp (((π * ((t : ℝ) - 1 / 2) : ℝ) : ℂ) * Complex.I) := by
  rw [coe_strip]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Icc.coe_one]
    ring
  · rw [Complex.exp_ofReal_mul_I_im]

/-- The left edge of the square runs along the circle with the angle `π (3/2 - t)`. -/
theorem coe_strip_left (t : I) :
    (strip (t, 0) : ℂ) = Complex.exp (((π * (3 / 2 - (t : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  have e : π * (3 / 2 - (t : ℝ)) = π - π * ((t : ℝ) - 1 / 2) := by ring
  rw [coe_strip]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, e, Real.cos_pi_sub, Icc.coe_zero]
    ring
  · rw [Complex.exp_ofReal_mul_I_im, e, Real.sin_pi_sub]

/-- Continuous arguments on two adjacent intervals glue to one on their union, and their
increases add. -/
theorem exists_glued_argument {h : ℝ → ℂ} {p q r : ℝ} (hpq : p ≤ q) (hqr : q ≤ r) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Icc p q)) (hb : ContinuousOn b (Icc q r))
    (hah : ∀ t ∈ Icc p q, Complex.exp (a t * Complex.I) = h t)
    (hbh : ∀ t ∈ Icc q r, Complex.exp (b t * Complex.I) = h t) :
    ∃ c : ℝ → ℝ, ContinuousOn c (Icc p r) ∧
      (∀ t ∈ Icc p r, Complex.exp (c t * Complex.I) = h t) ∧
      c r - c p = (a q - a p) + (b r - b q) := by
  classical
  have hshift : Complex.exp (((a q - b q : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    rw [sub_mul, Complex.exp_sub, hah q (right_mem_Icc.2 hpq), ← hbh q (left_mem_Icc.2 hqr)]
    exact div_self (Complex.exp_ne_zero _)
  have hB : ∀ t : ℝ, q ≤ t →
      (if t ≤ q then a t else b t + (a q - b q)) = b t + (a q - b q) := by
    intro t ht
    by_cases h' : t ≤ q
    · rw [if_pos h', le_antisymm h' ht]
      ring
    · rw [if_neg h']
  refine ⟨fun t => if t ≤ q then a t else b t + (a q - b q), ?_, fun t ht => ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hpq hqr]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact ha.congr fun t ht => if_pos ht.2
    · exact (hb.add continuousOn_const).congr fun t ht => hB t ht.1
  · by_cases h' : t ≤ q
    · simpa only [if_pos h'] using hah t ⟨ht.1, h'⟩
    · simp only [if_neg h', Complex.ofReal_add, add_mul, Complex.exp_add, hshift, mul_one]
      exact hbh t ⟨(not_le.1 h').le, ht.2⟩
  · simp only [if_pos hpq, hB r hqr]
    ring

/-- Turns of a function glued from two halves: when `g` on the lower half of the disk is `gu`
and on the upper half is `gv`, both read on the square at double speed, it turns as often as
the two together. -/
theorem hasWinding_of_halves {g gu gv : ℂ → ℂ} {n m : ℤ}
    (hlow : ∀ t s t' : I, (t' : ℝ) = 2 * (t : ℝ) →
      g (strip (t, s)) = gu (strip (t', s)))
    (hup : ∀ t s t' : I, (t' : ℝ) = 2 * (t : ℝ) - 1 →
      g (strip (t, s)) = gv (strip (t', s)))
    (hu : HasWinding gu n) (hv : HasWinding gv m) : HasWinding g (n + m) := by
  obtain ⟨a₁, a₂, ca₁, ca₂, ea₁, ea₂, ha⟩ := hu
  obtain ⟨b₁, b₂, cb₁, cb₂, eb₁, eb₂, hb⟩ := hv
  have hπ := Real.pi_pos
  set h : ℝ → ℂ := fun t => g (Complex.exp (t * Complex.I)) / ‖g (Complex.exp (t * Complex.I))‖
    with hh
  have low_right : ∀ θ ∈ Icc (-(π / 2)) 0,
      g (Complex.exp (θ * Complex.I)) =
        gu (Complex.exp ((2 * θ + π / 2 : ℝ) * Complex.I)) := fun θ hθ => by
    have h1 : θ / π + 1 / 2 ∈ Icc (0 : ℝ) (1 / 2) := by
      constructor
      · have : -(1 / 2) ≤ θ / π := by rw [le_div_iff₀ hπ]; linarith [hθ.1]
        linarith
      · have : θ / π ≤ 0 := div_nonpos_of_nonpos_of_nonneg hθ.2 hπ.le
        linarith
    have := hlow ⟨θ / π + 1 / 2, h1.1, by linarith [h1.2]⟩ 1
      ⟨2 * (θ / π + 1 / 2), by linarith [h1.1], by linarith [h1.2]⟩ rfl
    simp only [coe_strip_right] at this
    rwa [show π * (θ / π + 1 / 2 - 1 / 2) = θ by field_simp; ring,
      show π * (2 * (θ / π + 1 / 2) - 1 / 2) = 2 * θ + π / 2 by field_simp; ring] at this
  have up_right : ∀ θ ∈ Icc (0 : ℝ) (π / 2),
      g (Complex.exp (θ * Complex.I)) =
        gv (Complex.exp ((2 * θ - π / 2 : ℝ) * Complex.I)) := fun θ hθ => by
    have h1 : θ / π + 1 / 2 ∈ Icc (1 / 2 : ℝ) 1 := by
      constructor
      · have : 0 ≤ θ / π := div_nonneg hθ.1 hπ.le
        linarith
      · have : θ / π ≤ 1 / 2 := by rw [div_le_iff₀ hπ]; linarith [hθ.2]
        linarith
    have := hup ⟨θ / π + 1 / 2, by linarith [h1.1], h1.2⟩ 1
      ⟨2 * (θ / π + 1 / 2) - 1, by linarith [h1.1], by linarith [h1.2]⟩ rfl
    simp only [coe_strip_right] at this
    rwa [show π * (θ / π + 1 / 2 - 1 / 2) = θ by field_simp; ring,
      show π * (2 * (θ / π + 1 / 2) - 1 - 1 / 2) = 2 * θ - π / 2 by field_simp; ring] at this
  have up_left : ∀ θ ∈ Icc (π / 2) π,
      g (Complex.exp (θ * Complex.I)) =
        gv (Complex.exp ((2 * θ - π / 2 : ℝ) * Complex.I)) := fun θ hθ => by
    have h1 : 3 / 2 - θ / π ∈ Icc (1 / 2 : ℝ) 1 := by
      constructor
      · have : θ / π ≤ 1 := by rw [div_le_iff₀ hπ]; linarith [hθ.2]
        linarith
      · have : 1 / 2 ≤ θ / π := by rw [le_div_iff₀ hπ]; linarith [hθ.1]
        linarith
    have := hup ⟨3 / 2 - θ / π, by linarith [h1.1], h1.2⟩ 0
      ⟨2 * (3 / 2 - θ / π) - 1, by linarith [h1.1], by linarith [h1.2]⟩ rfl
    simp only [coe_strip_left] at this
    rwa [show π * (3 / 2 - (3 / 2 - θ / π)) = θ by field_simp; ring,
      show π * (3 / 2 - (2 * (3 / 2 - θ / π) - 1)) = 2 * θ - π / 2 by field_simp; ring] at this
  have low_left : ∀ θ ∈ Icc π (3 * π / 2),
      g (Complex.exp (θ * Complex.I)) =
        gu (Complex.exp ((2 * θ - 3 * π / 2 : ℝ) * Complex.I)) := fun θ hθ => by
    have h1 : 3 / 2 - θ / π ∈ Icc (0 : ℝ) (1 / 2) := by
      constructor
      · have : θ / π ≤ 3 / 2 := by rw [div_le_iff₀ hπ]; linarith [hθ.2]
        linarith
      · have : 1 ≤ θ / π := by rw [le_div_iff₀ hπ]; linarith [hθ.1]
        linarith
    have := hlow ⟨3 / 2 - θ / π, h1.1, by linarith [h1.2]⟩ 0
      ⟨2 * (3 / 2 - θ / π), by linarith [h1.1], by linarith [h1.2]⟩ rfl
    simp only [coe_strip_left] at this
    rwa [show π * (3 / 2 - (3 / 2 - θ / π)) = θ by field_simp; ring,
      show π * (3 / 2 - 2 * (3 / 2 - θ / π)) = 2 * θ - 3 * π / 2 by field_simp; ring] at this
  obtain ⟨c₁, cc₁, ec₁, hc₁⟩ := exists_glued_argument (h := h)
    (p := -(π / 2)) (q := 0) (r := π / 2) (by linarith) (by linarith)
    (a := fun θ => a₁ (2 * θ + π / 2)) (b := fun θ => b₁ (2 * θ - π / 2))
    (ca₁.comp (by fun_prop) fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    (cb₁.comp (by fun_prop) fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    (fun θ hθ => by
      rw [ea₁ _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ← low_right θ hθ])
    (fun θ hθ => by
      rw [eb₁ _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ← up_right θ hθ])
  obtain ⟨c₂, cc₂, ec₂, hc₂⟩ := exists_glued_argument (h := h)
    (p := π / 2) (q := π) (r := 3 * π / 2) (by linarith) (by linarith)
    (a := fun θ => b₂ (2 * θ - π / 2)) (b := fun θ => a₂ (2 * θ - 3 * π / 2))
    (cb₂.comp (by fun_prop) fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    (ca₂.comp (by fun_prop) fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    (fun θ hθ => by
      rw [eb₂ _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ← up_left θ hθ])
    (fun θ hθ => by
      rw [ea₂ _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ← low_left θ hθ])
  refine ⟨c₁, c₂, cc₁, cc₂, ec₁, ec₂, ?_⟩
  rw [hc₁, hc₂]
  ring_nf at ha hb ⊢
  push_cast
  linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] {q : (Fin d → S) → X} {w : S}

omit [TopologicalSpace X] in
/-- Two sections of the lines along one map of the disk have first coordinates that turn equally
often. -/
theorem hasWinding_section_unique (hq : Function.Surjective q) {f : ℂ → X}
    {G G' : ℂ → Fin (d + 1) → ℂ} (hG : ContinuousOn G (closedBall 0 1))
    (hG' : ContinuousOn G' (closedBall 0 1))
    (hGl : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, q p = f z →
      ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p)
    (hGl' : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p, q p = f z →
      ∃ a : ℂ, a ≠ 0 ∧ G' z = a • coordVec w p)
    {n n' : ℤ} (hn : HasWinding (fun z => G z 0) n) (hn' : HasWinding (fun z => G' z 0) n') :
    n = n' := by
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, pairing (G z) (G z) ≠ 0 := fun z hz => by
    obtain ⟨p, hp⟩ := hq (f z)
    obtain ⟨a, ha, e⟩ := hGl z hz p hp
    refine pairing_self_ne_zero ?_
    rw [e]
    exact smul_ne_zero ha (coordVec_ne_zero w p)
  set c : ℂ → ℂ := fun z => pairing (G z) (G' z) / pairing (G z) (G z) with hc
  have hrel : ∀ z ∈ closedBall (0 : ℂ) 1, c z ≠ 0 ∧ G' z = c z • G z := fun z hz => by
    obtain ⟨p, hp⟩ := hq (f z)
    obtain ⟨a, ha, e⟩ := hGl z hz p hp
    obtain ⟨a', ha', e'⟩ := hGl' z hz p hp
    have e'' : G' z = (a' / a) • G z := by
      rw [e, e', smul_smul, div_mul_cancel₀ _ ha]
    have : c z = a' / a := by
      simp only [hc]
      rw [e'', show pairing (G z) ((a' / a) • G z) = a' / a * pairing (G z) (G z) by
        simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring, mul_div_assoc, div_self (hne z hz), mul_one]
    exact ⟨this ▸ div_ne_zero ha' ha, this ▸ e''⟩
  have hcc : ContinuousOn c (closedBall 0 1) := by
    have hp : ∀ {H : ℂ → Fin (d + 1) → ℂ}, ContinuousOn H (closedBall 0 1) →
        ContinuousOn (fun z => pairing (G z) (H z)) (closedBall 0 1) := fun {H} hH => by
      simp only [pairing]
      exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn hG)).mul
          ((continuous_apply i).comp_continuousOn hH)
    exact (hp hG').div (hp hG) hne
  have h0 := (hasWinding_zero_of_forall_ne_zero hcc fun z hz => (hrel z hz).1).mul hn
  rw [zero_add] at h0
  refine (h0.congr fun z hz => ?_).unique hn'
  rw [(hrel z (mem_closedBall_zero_iff.2 hz.le)).2, Pi.smul_apply, smul_eq_mul]

/-- Sections along the two parts of a composite glue, and the turns add. -/
theorem exists_section_splice (hq : Function.Surjective q)
    {Tα Tβ : Set X} {x y z : X} (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) {n m : ℤ}
    {Gu Gv : ℂ → Fin (d + 1) → ℂ} (hGu : ContinuousOn Gu (closedBall 0 1))
    (hGv : ContinuousOn Gv (closedBall 0 1))
    (hlu : ∀ ζ ∈ closedBall (0 : ℂ) 1, ∀ p, q p = diskExtension u.1 ζ →
      ∃ a : ℂ, a ≠ 0 ∧ Gu ζ = a • coordVec w p)
    (hlv : ∀ ζ ∈ closedBall (0 : ℂ) 1, ∀ p, q p = diskExtension v.1 ζ →
      ∃ a : ℂ, a ≠ 0 ∧ Gv ζ = a • coordVec w p)
    (hn : HasWinding (fun ζ => Gu ζ 0) n) (hm : HasWinding (fun ζ => Gv ζ 0) m) :
    ∃ G : ℂ → Fin (d + 1) → ℂ, ContinuousOn G (closedBall 0 1) ∧
      (∀ ζ ∈ closedBall (0 : ℂ) 1, ∀ p, q p = diskExtension (splice u v hx hy hz).1 ζ →
        ∃ a : ℂ, a ≠ 0 ∧ G ζ = a • coordVec w p) ∧
      HasWinding (fun ζ => G ζ 0) (n + m) := by
  classical
  have ext : ∀ (f : C(closedBall (0 : ℂ) 1, X)) (ζ : closedBall (0 : ℂ) 1),
      diskExtension f ζ = f ζ := fun f ζ => by
    simp only [diskExtension, dif_pos ζ.2]
  -- rescale the upper section so that the two agree at the common corner
  have hiI : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  have hmI : -Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
  obtain ⟨p, hp⟩ := hq y
  obtain ⟨a, ha, ea⟩ := hlu Complex.I hiI p
    (by rw [hp, ext u.1 ⟨_, hiI⟩, u.2.2.1 ⟨_, hiI⟩ rfl])
  obtain ⟨b, hb, eb⟩ := hlv (-Complex.I) hmI p
    (by rw [hp, ext v.1 ⟨_, hmI⟩, v.2.1 ⟨_, hmI⟩ rfl])
  set Hu : C(closedBall (0 : ℂ) 1, Fin (d + 1) → ℂ) :=
    ⟨fun ζ => Gu ζ, hGu.comp_continuous continuous_subtype_val fun ζ => ζ.2⟩ with hHu
  have hcv : Continuous fun ζ : closedBall (0 : ℂ) 1 => Gv ζ :=
    hGv.comp_continuous continuous_subtype_val fun ζ => ζ.2
  set Hv : C(closedBall (0 : ℂ) 1, Fin (d + 1) → ℂ) :=
    ⟨fun ζ => (a / b) • Gv ζ, hcv.const_smul (a / b)⟩ with hHv
  let U : Set (Fin (d + 1) → ℂ) := Set.univ
  let wu : {f : C(closedBall (0 : ℂ) 1, Fin (d + 1) → ℂ) //
      IsWhitneyDisk U U (Gu (-Complex.I)) (Gu Complex.I) f} :=
    ⟨Hu, fun ζ h => congrArg Gu h, fun ζ h => congrArg Gu h, fun _ _ _ => trivial,
      fun _ _ _ => trivial⟩
  let wv : {f : C(closedBall (0 : ℂ) 1, Fin (d + 1) → ℂ) //
      IsWhitneyDisk U U (Gu Complex.I) ((a / b) • Gv Complex.I) f} :=
    ⟨Hv, fun ζ h => by
      change (a / b) • Gv ζ = _
      rw [h, eb, ea, smul_smul, div_mul_cancel₀ _ hb],
      fun ζ h => congrArg (fun r => (a / b) • Gv r) h, fun _ _ _ => trivial,
      fun _ _ _ => trivial⟩
  have hU : ∀ r : Fin (d + 1) → ℂ, r ∈ U ∩ U := fun r => ⟨trivial, trivial⟩
  set H := (splice wu wv (hU _) (hU _) (hU _)).1 with hH
  refine ⟨fun ζ => if h : ζ ∈ closedBall (0 : ℂ) 1 then H ⟨ζ, h⟩ else 0, ?_, fun ζ hζ p hp => ?_,
    ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact H.continuous.congr fun ζ => by simp only [Set.domRestrict_apply, dif_pos ζ.2]
  · obtain ⟨⟨t, s⟩, hts⟩ := surjective_strip ⟨ζ, hζ⟩
    rw [ext _ ⟨ζ, hζ⟩, ← hts] at hp
    simp only [dif_pos hζ]
    rw [← hts, hH]
    rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · set t' : I := ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩ with ht'
      rw [splice_lower u v t s t' rfl, ← ext u.1] at hp
      rw [splice_lower wu wv t s t' rfl]
      exact hlu _ (strip (t', s)).2 p hp
    · set t' : I := ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩ with ht'
      rw [splice_upper u v t s t' rfl, ← ext v.1] at hp
      rw [splice_upper wu wv t s t' rfl]
      obtain ⟨c, hc, e⟩ := hlv _ (strip (t', s)).2 p hp
      exact ⟨a / b * c, mul_ne_zero (div_ne_zero ha hb) hc, by
        change (a / b) • Gv _ = _
        rw [e, smul_smul]⟩
  · refine hasWinding_of_halves (gu := fun ζ => Gu ζ 0) (gv := fun ζ => a / b * Gv ζ 0)
      (fun t s t' ht => ?_) (fun t s t' ht => ?_) hn ?_
    · simp only [dif_pos (strip (t, s)).2]
      rw [hH, splice_lower wu wv t s t' ht]
      rfl
    · simp only [dif_pos (strip (t, s)).2]
      rw [hH, splice_upper wu wv t s t' ht]
      rfl
    · have := (hasWinding_const (div_ne_zero ha hb)).mul hm
      rwa [zero_add] at this

/-- Multiplicities at a point off the curves add when classes are composed as paths of arcs. -/
theorem hasClassMultiplicity_trans [T2Space S] (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ τ : Equiv.Perm (Fin d), p' = p ∘ τ)
    {a b : Fin d → Set S} (hwa : ∀ k, w ∉ a k) (hwb : ∀ k, w ∉ b k) {x y z : X}
    (hx : x ∈ torus.model q a ∩ torus.model q b) (hy : y ∈ torus.model q a ∩ torus.model q b)
    (hz : z ∈ torus.model q a ∩ torus.model q b)
    {φ : WhitneyClass (torus.model q a) (torus.model q b) x y}
    {ψ : WhitneyClass (torus.model q a) (torus.model q b) y z}
    {χ : WhitneyClass (torus.model q a) (torus.model q b) x z}
    (hχ : classEquiv hx hz χ =
      Path.Homotopic.Quotient.trans (classEquiv hx hy φ) (classEquiv hy hz ψ))
    {n m k : ℤ} (hn : HasClassMultiplicity q a b w φ n)
    (hm : HasClassMultiplicity q a b w ψ m) (hk : HasClassMultiplicity q a b w χ k) :
    k = n + m := by
  obtain ⟨u, hu, rfl, hun⟩ := hn
  obtain ⟨v, hv, rfl, hvm⟩ := hm
  obtain ⟨r, hr, rfl, hrk⟩ := hk
  rw [← classEquiv_splice (hx := hx) (hy := hy) (hz := hz)] at hχ
  have hhom := (WhitneyClass.mk_eq_mk_iff _ _).1 ((classEquiv hx hz).injective hχ)
  obtain ⟨G', hG', hl', hw'⟩ := ClassMultiplicity.exists_section_hasWinding hq hfib hwa hwb hhom hrk
  have hray : ∀ ζ ∈ closedBall (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t • ζ ∈ closedBall (0 : ℂ) 1 := by
    intro ζ hζ t ht
    rw [mem_closedBall_zero_iff] at hζ ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_one₀ ht.2 (norm_nonneg ζ) hζ
  obtain ⟨Gu, hGu, hlu⟩ := exists_lift w hq hfib (isCompact_closedBall (0 : ℂ) 1) hray
    (MultiplicityUnique.continuousOn_diskExtension u)
  obtain ⟨Gv, hGv, hlv⟩ := exists_lift w hq hfib (isCompact_closedBall (0 : ℂ) 1) hray
    (MultiplicityUnique.continuousOn_diskExtension v)
  obtain ⟨G, hG, hl, hw⟩ := exists_section_splice hq.surjective hx hy hz ⟨u, hu⟩ ⟨v, hv⟩ hGu hGv hlu hlv
    (ClassMultiplicity.hasWinding_of_hasMultiplicity hq hfib hun hGu hlu)
    (ClassMultiplicity.hasWinding_of_hasMultiplicity hq hfib hvm hGv hlv)
  exact hasWinding_section_unique hq.surjective hG' hG hl' hl hw' hw

/-- The class of the constant path has multiplicity zero at a point off the curves of the first
family. -/
theorem hasClassMultiplicity_refl
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ τ : Equiv.Perm (Fin d), p' = p ∘ τ)
    {a b : Fin d → Set S} (hwa : ∀ k, w ∉ a k) {x : X}
    (hx : x ∈ torus.model q a ∩ torus.model q b)
    {φ : WhitneyClass (torus.model q a) (torus.model q b) x x}
    (hφ : classEquiv hx hx φ = Path.Homotopic.Quotient.refl (constArc x hx)) :
    HasClassMultiplicity q a b w φ 0 := by
  have hu : IsWhitneyDisk (torus.model q a) (torus.model q b) x x (ContinuousMap.const _ x) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  refine ⟨_, hu, (classEquiv hx hx).injective (Eq.trans ?_ hφ.symm), ∅, fun _ => 0,
    fun ζ hζ => ⟨?_, fun h => absurd h (Finset.notMem_empty ζ)⟩,
    fun z₀ h => absurd h (Finset.notMem_empty z₀), rfl⟩
  · change Path.Homotopic.Quotient.mk (toPath (hx := hx) (hy := hx) ⟨_, hu⟩) = _
    rfl
  · rintro ⟨p, hp, k, rfl⟩
    obtain ⟨p', hp', hq'⟩ := hx.1
    simp only [diskExtension, dif_pos hζ, ContinuousMap.const_apply] at hp
    obtain ⟨τ, rfl⟩ := (hfib p' p).1 (hq'.trans hp.symm)
    exact absurd (hp' (τ k)) (hwa (τ k))

/-- The inverse class has the opposite multiplicity. -/
theorem hasClassMultiplicity_symm [T2Space S] (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ τ : Equiv.Perm (Fin d), p' = p ∘ τ)
    {a b : Fin d → Set S} (hwa : ∀ k, w ∉ a k) (hwb : ∀ k, w ∉ b k) {x y : X}
    (hx : x ∈ torus.model q a ∩ torus.model q b) (hy : y ∈ torus.model q a ∩ torus.model q b)
    {φ : WhitneyClass (torus.model q a) (torus.model q b) x y}
    {ψ : WhitneyClass (torus.model q a) (torus.model q b) y x}
    (hψ : classEquiv hy hx ψ = Path.Homotopic.Quotient.symm (classEquiv hx hy φ))
    {n m : ℤ} (hn : HasClassMultiplicity q a b w φ n)
    (hm : HasClassMultiplicity q a b w ψ m) : m = -n := by
  have h0 := hasClassMultiplicity_trans hq hfib hwa hwb hx hy hx
    (χ := (classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _))
    (by rw [Equiv.apply_symm_apply, hψ, Path.Homotopic.Quotient.trans_symm]) hn hm
    (hasClassMultiplicity_refl hfib hwa hx (Equiv.apply_symm_apply _ _))
  omega

end FloerAnalysis

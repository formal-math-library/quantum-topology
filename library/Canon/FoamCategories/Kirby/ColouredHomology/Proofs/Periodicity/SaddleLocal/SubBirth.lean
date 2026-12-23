/-
Births in narrow tubes carried to births in the tube.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.SaddleLocal.SubMotion
import Canon.Lasagna.SphereProduct.Proofs.Shapes.MotionDots

/-!
# A birth in a narrow tube

Let the strands of a cable of narrow tubes go to those of a cable of the tube.  With them the arc
of a born annulus of a narrow tube goes to the born arc of the tube, along the segments between
points of equal parameter, above the axis.  So the bare annulus of the narrow tube goes to the
bare annulus of the tube, and the dots on its strands to the dots on theirs.

## Main definitions and results

* `Lasagna.SubTube.birthImage`: where the strands after the birth go.
* `Lasagna.SubTube.exists_birth_square`: the square of the two bare annuli and the motions.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set
open FoamCat.KirbyColour (strandPairEquiv)

noncomputable section

namespace Lasagna.SubTube

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m N : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {k₀ : (Fin N → ℕ) × (Fin N → ℕ)}

/-- The ends of a born arc of a tube that runs in the direction of `s`, named in the big tube. -/
def endFlip (s : Bool) : Bool ≃ Bool where
  toFun b := b == s
  invFun b := b == s
  left_inv b := by cases b <;> cases s <;> rfl
  right_inv b := by cases b <;> cases s <;> rfl

/-- The strands after a birth in a narrow tube, as old strands and ends of the arc. -/
def birthIndex (k₀ : (Fin N → ℕ) × (Fin N → ℕ)) (j₀ : Fin N) (s : Bool) :
    Strand (addPair k₀ j₀) ≃ Strand k₀ ⊕ Bool :=
  (strandPairEquiv k₀ j₀).symm.trans ((Equiv.refl (Strand k₀)).sumCongr (endFlip s))

/-- Where the strands after a birth in a narrow tube go. -/
def birthImage (α : Strand k₀ ≃ Strand k) (j₀ : Fin N) (i : Fin m) (s : Bool) :
    Strand (addPair k₀ j₀) ≃ Strand (addPair k i) :=
  (birthIndex k₀ j₀ s).trans ((α.sumCongr (Equiv.refl Bool)).trans (strandPairEquiv k i))

theorem birthIndex_old (j₀ : Fin N) (s : Bool) (a : Strand k₀) :
    birthIndex k₀ j₀ s (Strand.old j₀ a) = .inl a := by
  show (Equiv.refl _).sumCongr (endFlip s)
    ((strandPairEquiv k₀ j₀).symm (strandPairEquiv k₀ j₀ (.inl a))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem birthIndex_born (j₀ : Fin N) (s b : Bool) :
    birthIndex k₀ j₀ s (Strand.born k₀ j₀ b) = .inr (b == s) := by
  show (Equiv.refl _).sumCongr (endFlip s)
    ((strandPairEquiv k₀ j₀).symm (strandPairEquiv k₀ j₀ (.inr b))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Old strands go where they went. -/
theorem birthImage_old (α : Strand k₀ ≃ Strand k) (j₀ : Fin N) (i : Fin m) (s : Bool)
    (a : Strand k₀) : birthImage α j₀ i s (Strand.old j₀ a) = Strand.old i (α a) := by
  rw [birthImage, Equiv.trans_apply, birthIndex_old]
  rfl

/-- The new strand along the narrow tube goes to that along its direction. -/
theorem birthImage_born (α : Strand k₀ ≃ Strand k) (j₀ : Fin N) (i : Fin m) (s b : Bool) :
    birthImage α j₀ i s (Strand.born k₀ j₀ b) = Strand.born k i (b == s) := by
  rw [birthImage, Equiv.trans_apply, birthIndex_born]
  rfl

/-- The parameter run backwards for the direction `-1` stays in the unit interval. -/
theorem orientTime_mem {δ : ℝ} (hδ : δ * δ = 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    orientTime δ u ∈ Icc (0 : ℝ) 1 := by
  rcases mul_self_eq_one_iff.1 hδ with e | e <;> simp only [orientTime, e] <;>
    constructor <;> linarith [hu.1, hu.2]

/-- The times of born arcs commute with running backwards. -/
theorem orientTime_bornTime {δ ε : ℝ} (hδ : δ * δ = 1) (hε : 0 < ε) (hε' : ε < 1 / 4) (u : ℝ) :
    orientTime δ (bornTime ε (1 - u)) = bornTime ε (1 - orientTime δ u) := by
  rcases mul_self_eq_one_iff.1 hδ with e | e
  · simp [orientTime, e]
  · have := bornTime_one_sub hε hε' u
    simp only [orientTime, e]
    rw [show 1 - ((1 - -1) / 2 + -1 * u) = u by ring]
    linarith

/-- Born arcs are nowhere below the axis. -/
theorem bornArc_im_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (i : Fin m) :
    0 ≤ (bornArc k i u).im := by
  by_contra h
  rw [not_le] at h
  rcases Shape.bornArc_eq_end k i hu h.le with rfl | rfl
  · rw [(bornArc_ends k i).1, Shape.point_im] at h; exact lt_irrefl _ h
  · rw [(bornArc_ends k i).2, Shape.point_im] at h; exact lt_irrefl _ h

/-- A born arc of a narrow tube, run along the big one, lies right of its middle before it and
left of it afterwards. -/
theorem re_placeArc {ε δ p : ℝ} (hε : 0 < ε) (hδ : δ * δ = 1) (j₀ : Fin N) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) (1 / 2)) :
    p < (place ε δ p (bornArc k₀ j₀ (orientTime δ u))).re ∧
      (place ε δ p (bornArc k₀ j₀ (orientTime δ (1 - u)))).re < p := by
  have h₁ : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
  have h₂ : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have r := (bornArc_re k₀ j₀ h₁).1 hu.2
  have l := (bornArc_re k₀ j₀ h₂).2 (by linarith [hu.2])
  have m₁ := mul_pos hε (Real.arctan_pos.2 r)
  have m₂ := mul_neg_of_pos_of_neg hε (Real.arctan_lt_zero.2 l)
  rcases mul_self_eq_one_iff.1 hδ with e | e <;> subst e <;> simp only [re_place]
  · rw [show orientTime 1 u = u by simp [orientTime],
      show orientTime 1 (1 - u) = 1 - u by simp [orientTime]]
    constructor <;> linarith
  · rw [show orientTime (-1) u = 1 - u by simp [orientTime]; ring,
      show orientTime (-1) (1 - u) = u by simp [orientTime]]
    constructor <;> linarith

/-- The velocity at the middle of that arc points left. -/
theorem re_deriv_placeArc {ε δ p : ℝ} (hε : 0 < ε) (hδ : δ * δ = 1) (j₀ : Fin N) :
    (deriv (fun u => place ε δ p (bornArc k₀ j₀ (orientTime δ u))) (1 / 2)).re < 0 := by
  have ht : HasDerivAt (orientTime δ) δ (1 / 2) :=
    (((hasDerivAt_id (1 / 2 : ℝ)).const_mul δ).const_add ((1 - δ) / 2)).congr_deriv (mul_one δ)
  have hb := (((contDiff_bornArc k₀ j₀).differentiable (by simp))
    (orientTime δ (1 / 2))).hasDerivAt.scomp (1 / 2) ht
  have hd := (hasFDerivAt_place ε δ p
    (bornArc k₀ j₀ (orientTime δ (1 / 2)))).comp_hasDerivAt (1 / 2) hb
  have e : deriv (fun u => place ε δ p (bornArc k₀ j₀ (orientTime δ u))) (1 / 2) = _ := hd.deriv
  rw [e, map_smul, Complex.smul_re, (re_placeDiff ε δ _ _).1, smul_eq_mul,
    show orientTime δ (1 / 2) = 1 / 2 by simp only [orientTime]; ring]
  set q := ε * (1 / (1 + (bornArc k₀ j₀ (1 / 2)).re ^ 2))
  have hq : 0 < q := by positivity
  rw [← mul_assoc, ← mul_assoc δ δ, hδ, one_mul]
  exact mul_neg_of_pos_of_neg hq (deriv_bornArc_half_re k₀ j₀)

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {L' : Knot.Link (𝓡 3) (sphere (0 : E4) 1) N} {T' : Knot.Tube L'} {ε : ℝ} {c : Fin N → Fin m}
  {δ p : Fin N → ℝ} {R : Type} [CommRing R] {A : Theory.{0} R 2}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **A birth in a narrow tube and the motion to the tube.** -/
theorem exists_birth_square (h : IsSubTube T T' ε c δ p) (hF : A.IgnoresSweptFields T)
    (α : Strand k₀ ≃ Strand k)
    (hα : ∀ a, (α a).1 = c a.1 ∧ (α a).direction = δ a.1 * a.direction)
    {j₀ : Fin N} {i : Fin m} (hi : c j₀ = i) {s : Bool} (hs : δ j₀ = if s then 1 else -1)
    {C : ℝ} (hC : C < 1)
    (hp : ∀ a : Strand (addPair k₀ j₀), |(place ε (δ a.1) (p a.1) a.point).re| ≤ C)
    (hpt : ∀ a : Strand (addPair k i), |a.point.re| ≤ C) :
    ∃ (P : Strand (addPair k₀ j₀) → ℝ → ℂ)
      (e : (⨁ d, A.space (cable T' (addPair k₀ j₀)) d) →ₗ[R]
        ⨁ d, A.space (cable T (addPair k i)) d)
      (e₁ : (⨁ d, A.space (cable T' k₀) d) ≃ₗ[R] ⨁ d, A.space (cable T k) d),
      Shape.IsMotion (fun a : Strand (addPair k₀ j₀) => c a.1)
        (fun a => δ a.1 * a.direction) P ∧
      (∀ a, P a 0 = place ε (δ a.1) (p a.1) a.point) ∧
      (∀ a, (birthImage α j₀ i s a).1 = c a.1 ∧
        (birthImage α j₀ i s a).direction = δ a.1 * a.direction ∧
          P a 1 = (birthImage α j₀ i s a).point) ∧
      (∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ‖P a t‖ < 1) ∧
      A.IsMotionMap (fun a : Strand (addPair k₀ j₀) => c a.1)
        (fun a => δ a.1 * a.direction) P T 0 1 e ∧
      e ∘ₗ A.bareMap T' k₀ j₀ = A.bareMap T k i ∘ₗ e₁.toLinearMap ∧
      ∀ a, e ∘ₗ A.strandDot T' a x = A.strandDot T (birthImage α j₀ i s a) x ∘ₗ e := by
  have hδ : δ j₀ * δ j₀ = 1 := h.dir_sq j₀
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hre : ∀ (l : (Fin m → ℕ) × (Fin m → ℕ)) (a : Strand l), (a.point.re : ℂ) = a.point :=
    fun l a => Complex.ext rfl (by simp [Shape.point_im])
  have hre₀ : ∀ a : Strand k₀, ((place ε (δ a.1) (p a.1) a.point).re : ℂ) =
      place ε (δ a.1) (p a.1) a.point := fun a =>
    Complex.ext rfl (by rw [Complex.ofReal_im, im_place, Shape.point_im])
  -- the paths
  obtain ⟨lam, hlam, hlam'⟩ :=
    Shape.exists_bends (σ := Strand k₀) (η := (1 - C) / 2) (by linarith)
  let W : Strand k₀ → ℝ → ℂ := Shape.linePath
    (fun a => (place ε (δ a.1) (p a.1) a.point).re) (fun a => (α a).point.re) lam
  let Γ : ℝ → ℝ → ℂ := fun t u =>
    (1 - t) • place ε (δ j₀) (p j₀) (bornArc k₀ j₀ (orientTime (δ j₀) u)) + t • bornArc k i u
  have W0 : ∀ a, W a 0 = place ε (δ a.1) (p a.1) a.point := fun a =>
    (Shape.linePath_zero _ _ _ a).trans (hre₀ a)
  have W1 : ∀ a, W a 1 = (α a).point := fun a =>
    (Shape.linePath_one _ _ _ a).trans (hre _ _)
  have hW : Shape.IsMotion (fun a : Strand k₀ => c a.1) (fun a => δ a.1 * a.direction) W := by
    refine Shape.isMotion_linePath (fun a => ?_) hlam (fun a b hc e => ?_) fun a b hc e => ?_
    · rw [mul_mul_mul_comm, h.dir_sq, (Shape.isPlaced_cable T' k₀).dir_sq, one_mul]
    · obtain ⟨e₁, e₂⟩ := h.place_injective hc ((hre₀ a).symm.trans
        ((congrArg _ e).trans (hre₀ b)))
      exact Strand.point_injective e₁ e₂
    · exact α.injective (Strand.point_injective (((hα a).1.trans hc).trans (hα b).1.symm)
        ((hre _ _).symm.trans ((congrArg _ e).trans (hre _ _))))
  have hA : ContDiff ℝ ∞ fun u => place ε (δ j₀) (p j₀) (bornArc k₀ j₀ (orientTime (δ j₀) u)) :=
    (contDiff_place _ _ _).comp ((contDiff_bornArc k₀ j₀).comp
      (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hΓ : Shape.IsBornMotion (fun a : Strand k₀ => c a.1) (fun a => δ a.1 * a.direction)
      W i Γ 0 := by
    refine ⟨hW, ((contDiff_const.sub contDiff_fst).smul (hA.comp contDiff_snd)).add
      (contDiff_fst.smul ((contDiff_bornArc k i).comp contDiff_snd)),
      fun a ha t ht u hu e => ?_, fun t ht u hu e => ?_, fun t ht e => ?_⟩
    · rcases ht.1.eq_or_lt with rfl | h₀
      · simp only [Γ, sub_zero, one_smul, zero_smul, add_zero, W0] at e
        obtain ⟨hj, e'⟩ := h.place_injective (hi.trans ha.symm) e
        exact Shape.bornArc_ne_point k₀ j₀ a hj.symm (orientTime_mem hδ hu) e'
      rcases ht.2.eq_or_lt with rfl | h₁
      · simp only [Γ, sub_self, zero_smul, one_smul, zero_add, W1] at e
        exact Shape.bornArc_ne_point k i (α a) ((hα a).1.trans ha) hu e
      · have := congrArg Complex.im e
        simp only [Γ, Complex.add_im, Complex.smul_im, im_place, smul_eq_mul] at this
        linarith [(Shape.im_linePath_le (q₀ := fun a => (place ε (δ a.1) (p a.1) a.point).re)
          (q₁ := fun a => (α a).point.re) a (hlam' a).1 ht).2 ⟨h₀, h₁⟩,
          mul_nonneg (sub_nonneg.2 ht.2)
            (bornArc_im_nonneg (orientTime_mem hδ hu) j₀ (k := k₀)),
          mul_nonneg ht.1 (bornArc_im_nonneg hu i (k := k))]
    · obtain ⟨r₁, r₂⟩ := re_placeArc (k₀ := k₀) (p := p j₀) h.pos hδ j₀ hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
      have b₁ := (bornArc_re k i hu').1 hu.2
      have b₂ := (bornArc_re k i (s := 1 - u) ⟨by linarith [hu'.2], by linarith [hu.1]⟩).2
        (by linarith [hu.2])
      have := congrArg Complex.re e
      simp only [Γ, Complex.add_re, Complex.smul_re, smul_eq_mul] at this
      rcases ht.1.eq_or_lt with rfl | h₀
      · linarith
      · nlinarith [mul_le_mul_of_nonneg_left (r₂.trans r₁).le (sub_nonneg.2 ht.2),
          mul_pos h₀ (sub_pos.2 (b₂.trans b₁))]
    · have := congrArg Complex.re (((((hA.differentiable (by simp)) _).hasDerivAt.const_smul
        (1 - t)).add ((((contDiff_bornArc k i).differentiable (by simp))
          (1 / 2)).hasDerivAt.const_smul t)).deriv.symm.trans e)
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, Complex.zero_re] at this
      rcases ht.1.eq_or_lt with rfl | h₀
      · linarith [re_deriv_placeArc (k₀ := k₀) (p := p j₀) h.pos hδ j₀]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2)
            (re_deriv_placeArc (k₀ := k₀) (p := p j₀) h.pos hδ j₀).le,
          mul_neg_of_pos_of_neg h₀ (deriv_bornArc_half_re k i)]
  have Γ0 : Γ 0 = fun u => place ε (δ j₀) (p j₀) (bornArc k₀ j₀ (orientTime (δ j₀) u)) :=
    funext fun u => by simp [Γ]
  have Γ1 : Γ 1 = bornArc k i := funext fun u => by simp [Γ]
  -- the strands after the birth
  set Φ := birthIndex k₀ j₀ s
  have hΦ : ∀ a, Shape.pairComp (fun a : Strand k₀ => c a.1) i (Φ a) = c a.1 ∧
      Shape.pairDir (fun a : Strand k₀ => δ a.1 * a.direction) (Φ a) = δ a.1 * a.direction ∧
      Shape.pairPath W Γ (Φ a) 0 = place ε (δ a.1) (p a.1) a.point ∧
      Shape.pairPath W Γ (Φ a) 1 = (birthImage α j₀ i s a).point := fun a => by
    rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [birthIndex_old, birthImage_old, Strand.point_old, Strand.point_old]
      simp [Shape.pairComp, Shape.pairDir, Shape.pairPath, W0, W1]
    · rw [birthIndex_born, birthImage_born, Strand.point_born, Strand.point_born,
        Strand.direction_born]
      simp only [Shape.pairComp, Shape.pairDir, Shape.pairPath, Sum.elim_inr, Strand.fst_born,
        Γ0, Γ1, hi, hs, true_and, and_true]
      cases b <;> cases s <;> norm_num [orientTime]
  have hG : ∀ a, (birthImage α j₀ i s a).1 = c a.1 ∧
      (birthImage α j₀ i s a).direction = δ a.1 * a.direction := fun a => by
    rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [birthImage_old]
      simpa using hα a
    · rw [birthImage_born]
      simp only [Strand.fst_born, Strand.direction_born, hi, hs, true_and]
      cases b <;> cases s <;> norm_num
  let P : Strand (addPair k₀ j₀) → ℝ → ℂ := fun a => Shape.pairPath W Γ (Φ a)
  have hc : (fun a => Shape.pairComp (fun a : Strand k₀ => c a.1) i (Φ a)) =
      fun a : Strand (addPair k₀ j₀) => c a.1 := funext fun a => (hΦ a).1
  have hd : (fun a => Shape.pairDir (fun a : Strand k₀ => δ a.1 * a.direction) (Φ a)) =
      fun a : Strand (addPair k₀ j₀) => δ a.1 * a.direction := funext fun a => (hΦ a).2.1
  have hsim : (fun a t => Shape.pairPath W Γ a (0 + (1 - 0) * t)) = Shape.pairPath W Γ := by
    funext a t; simp
  have hup := hΓ.isMotion_pairPath hI.1
  have hP : Shape.IsMotion (fun a : Strand (addPair k₀ j₀) => c a.1)
      (fun a => δ a.1 * a.direction) P := by
    have := (hsim ▸ hup).reindex Φ
    simp only [Function.comp_def, hc, hd] at this
    exact this
  have hKs : Shape.IsPlaced T (cable T' (addPair k₀ j₀))
      (fun a : Strand (addPair k₀ j₀) => c a.1) (fun a => P a 0)
      fun a => δ a.1 * a.direction := by
    simpa only [P, (hΦ _).2.2.1] using isPlaced_push h (Shape.isPlaced_cable T' (addPair k₀ j₀))
  have hK₀ : Shape.IsPlaced T (cable T' k₀) (fun a : Strand k₀ => c a.1) (fun a => W a 0)
      fun a => δ a.1 * a.direction := by
    simpa only [W0] using isPlaced_push h (Shape.isPlaced_cable T' k₀)
  have hK₁ : Shape.IsPlaced T (cable T k) (fun a : Strand k₀ => c a.1) (fun a => W a 1)
      fun a => δ a.1 * a.direction :=
    (Shape.isPlaced_cable T k).reindex α (fun a => (hα a).1.symm) W1 fun a => (hα a).2.symm
  have hKe : Shape.IsPlaced T (cable T (addPair k i))
      (fun a : Strand (addPair k₀ j₀) => c a.1) (fun a => P a 1)
      fun a => δ a.1 * a.direction :=
    (Shape.isPlaced_cable T (addPair k i)).reindex (birthImage α j₀ i s)
      (fun a => (hG a).1.symm) (fun a => (hΦ a).2.2.2) fun a => (hG a).2.symm
  have hKm : Shape.IsPlaced T (cable T' (addPair k₀ j₀))
      (Shape.pairComp (fun a : Strand k₀ => c a.1) i) (fun a => Shape.pairPath W Γ a 0)
      (Shape.pairDir fun a : Strand k₀ => δ a.1 * a.direction) :=
    hKs.reindex Φ.symm (fun a => by rw [← (hΦ _).1, Φ.apply_symm_apply])
      (fun a => by simp only [P, Φ.apply_symm_apply])
      fun a => by rw [← (hΦ _).2.1, Φ.apply_symm_apply]
  have hKp : Shape.IsPlaced T (cable T (addPair k i))
      (Shape.pairComp (fun a : Strand k₀ => c a.1) i) (fun a => Shape.pairPath W Γ a 1)
      (Shape.pairDir fun a : Strand k₀ => δ a.1 * a.direction) :=
    hKe.reindex Φ.symm (fun a => by rw [← (hΦ _).1, Φ.apply_symm_apply])
      (fun a => by simp only [P, Φ.apply_symm_apply])
      fun a => by rw [← (hΦ _).2.1, Φ.apply_symm_apply]
  obtain ⟨e₁, he₁, -⟩ := A.exists_motionEquiv hW hK₀ hK₁
  obtain ⟨e, he, -⟩ := A.exists_motionEquiv (hsim ▸ hup) hKm hKp
  have heP : A.IsMotionMap (fun a : Strand (addPair k₀ j₀) => c a.1)
      (fun a => δ a.1 * a.direction) P T 0 1 e.toLinearMap := by
    have := Theory.IsMotionMap.reindex Φ he
    simp only [Function.comp_def, hc, hd] at this
    exact this
  refine ⟨P, e.toLinearMap, e₁, hP, fun a => (hΦ a).2.2.1,
    fun a => ⟨(hG a).1, (hG a).2, (hΦ a).2.2.2⟩, fun a t ht => ?_, heP, ?_, fun a => ?_⟩
  · rcases Strand.old_or_born a with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · simp only [P, Φ, birthIndex_old, Shape.pairPath, Sum.elim_inl, W]
      refine Shape.norm_linePath_lt a (C := C) (η := (1 - C) / 2) ?_ ?_ (hlam' a).1 (hlam' a).2
        (by linarith) ht
      · simpa using hp (Strand.old j₀ a)
      · simpa using hpt (Strand.old i (α a))
    · have h₀ := hp (Strand.born k₀ j₀ b)
      have h₁ := hpt (birthImage α j₀ i s (Strand.born k₀ j₀ b))
      rw [← (hΦ _).2.2.2] at h₁
      rw [← (hΦ _).2.2.1] at h₀
      have i₀ : (Shape.pairPath W Γ (Φ (Strand.born k₀ j₀ b)) 0).im = 0 := by
        rw [(hΦ _).2.2.1, im_place, Shape.point_im]
      have i₁ : (Shape.pairPath W Γ (Φ (Strand.born k₀ j₀ b)) 1).im = 0 := by
        rw [(hΦ _).2.2.2, Shape.point_im]
      simp only [P, Φ, birthIndex_born, Shape.pairPath, Sum.elim_inr] at h₀ h₁ i₀ i₁ ⊢
      simp only [Γ, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at h₀ h₁ i₀ i₁
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [Γ, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        i₀, i₁, mul_zero, add_zero, abs_zero]
      rw [abs_le] at h₀ h₁
      refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) hC <;> nlinarith [ht.1, ht.2]
  · -- the square
    have hw := Shape.endWidth_spec T k i
    have hw' := Shape.endWidth_spec T' k₀ j₀
    set ν := min (Shape.endWidth T k i) (Shape.endWidth T' k₀ j₀) / 2
    have hν : 0 < ν := half_pos (lt_min hw.1 hw'.1)
    have hν₁ : ν < Shape.endWidth T k i :=
      (half_lt_self (lt_min hw.1 hw'.1)).trans_le (min_le_left _ _)
    have hν₂ : ν < Shape.endWidth T' k₀ j₀ :=
      (half_lt_self (lt_min hw.1 hw'.1)).trans_le (min_le_right _ _)
    have hν' : ν < 1 / 4 := hν₁.trans_le hw.2
    obtain ⟨B, hB, sB⟩ := Shape.exists_bareLayer T' k₀ j₀ hν hν'
    obtain ⟨B', hB', sB'⟩ := Shape.exists_bareLayer T k i hν hν'
    rw [← A.totalMap_eq_bareMap ⟨hν, hν₂⟩ B hB sB, ← A.totalMap_eq_bareMap ⟨hν, hν₁⟩ B' hB' sB']
    refine A.totalMap_birth_comm (W := W) (Γ := Γ) hF hΓ hI.1 hup ?_ ?_ hν hν' hK₀ hK₁ hKm hKp
      (θ := fun _ => 0) (Shape.isSchedule_const hI.1) (fun _ _ => rfl) B hB ?_ B' hB' ?_
      (by rw [hsim]; exact he) he₁
    · rw [Γ0]; exact (re_deriv_placeArc h.pos hδ j₀).ne
    · rw [Γ1]; exact (deriv_bornArc_half_re k i).ne
    · have hst : Shape.IsMotion (fun a : Strand k₀ => a.1) Strand.direction
          (fun a (_ : ℝ) => a.point) :=
        ⟨fun _ => contDiff_const, (Shape.isPlaced_cable T' k₀).dir_sq,
          fun _ _ _ _ hc e => Strand.point_injective hc e⟩
      convert hasShape_push h sB using 1
      have hs0 : Shape.strands k₀ (Shape.constPath k₀) (Icc (1 / 2) 1) =
          Shape.motionShape (fun a : Strand k₀ => a.1) Strand.direction
            (fun a (_ : ℝ) => a.point) (1 / 2) (fun _ => 0) := by
        rw [Shape.motionShape_eq hst (by norm_num) contDiff_const, Shape.strands_eq_iUnion]
        rfl
      have hm : push ε c δ p (Shape.strands k₀ (Shape.constPath k₀) (Icc (1 / 2) 1)) =
          Shape.motionShape (fun a : Strand k₀ => c a.1) (fun a => δ a.1 * a.direction)
            W (1 / 2) (fun _ => 0) := by
        rw [hs0, push_motionShape h hst (by norm_num) contDiff_const,
          Shape.motionShape_eq (isMotion_push h hst) (by norm_num) contDiff_const,
          Shape.motionShape_eq hW (by norm_num) contDiff_const]
        refine iUnion_congr fun a => ?_
        rw [show W a ∘ (fun _ : ℝ => (0 : ℝ)) =
          (fun s => place ε (δ a.1) (p a.1) a.point) ∘ (fun _ : ℝ => (0 : ℝ)) from
            funext fun _ => W0 a]
      rw [Shape.bareShape, push_union, hm, Shape.bornShape, Shape.bornInterval_one,
        push_arc h j₀ ((contDiff_bornCurve k₀ j₀ ν 1).differentiable (by simp)),
        Shape.bornPicture, Shape.bornInterval_one, hi]
      refine congrArg _ (congrArg (fun M => Shape.arc i M _) (funext fun u => ?_))
      simp only [Shape.movingCurve, bornCurve, Γ0, orientTime_bornTime hδ hν hν' u,
        one_mul]
      refine Prod.ext ?_ rfl
      rcases mul_self_eq_one_iff.1 hδ with e' | e' <;> simp only [orientTime, e']
      · ring_nf
      · rw [show 1 - ((1 - -1) / 2 + -1 * u) = u by ring, bornHeight_one_sub]
    · rwa [Shape.bornPicture_const hΓ α (fun a => ⟨(hα a).1, (hα a).2, W1 a⟩) Γ1
        (by norm_num)]
  · -- a dot
    obtain ⟨I, hb, hS, hDot, ⟨ρ, hρ, t, hc'⟩, -⟩ :=
      (Shape.exists_strandDotting T' a).choose_spec
    refine heP.comp_dotMap hP hKs (birthImage α j₀ i s)
      (fun a => ⟨(hG a).1, (hG a).2, (hΦ a).2.2.2⟩) hb ?_ hDot (a := a)
      ⟨ρ, hρ, δ a.1 * t, ?_⟩ Even.zero x
    · have hst : Shape.IsMotion (fun a : Strand (addPair k₀ j₀) => a.1) Strand.direction
          (fun a (_ : ℝ) => a.point) :=
        ⟨fun _ => contDiff_const, (Shape.isPlaced_cable T' _).dir_sq,
          fun _ _ _ _ hc e => Strand.point_injective hc e⟩
      have := hasShape_push h hS
      rw [show Shape.strands (addPair k₀ j₀) (Shape.constPath _) (Icc (1 / 2) 1) =
          Shape.motionShape (fun a : Strand (addPair k₀ j₀) => a.1) Strand.direction
            (fun a (_ : ℝ) => a.point) (1 / 2) (fun _ => 0) by
        rw [Shape.motionShape_eq hst (by norm_num) contDiff_const, Shape.strands_eq_iUnion]
        rfl, push_motionShape h hst (by norm_num) contDiff_const,
        Shape.motionShape_eq (isMotion_push h hst) (by norm_num) contDiff_const] at this
      rw [Shape.motionShape_eq hP (by norm_num) contDiff_const]
      convert this using 1
      refine iUnion_congr fun b => ?_
      rw [show P b ∘ (fun _ : ℝ => (0 : ℝ)) =
        (fun s => place ε (δ b.1) (p b.1) b.point) ∘ (fun _ : ℝ => (0 : ℝ)) from
          funext fun _ => (hΦ b).2.2.1]
    · rw [hc', h.shellMap_eq, show P a 0 = _ from (hΦ a).2.2.1]

end Lasagna.SubTube

end

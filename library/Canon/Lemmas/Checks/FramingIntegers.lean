/-
The framings of a link in Euclidean 3-space, up to deformation, are given by integers.
-/
import Canon.Knot.IntFramed
import Canon.Lemmas.Knot.FramingRealisation

/-!
# Framings of a link and integers

A framing of a link in `ℝ³` is a smooth field of nonzero vectors along the link, perpendicular to
it, and two framings are the same if one can be deformed into the other through framings of the
same link.  An integer-framed link (`Knot.IntFramedLink`) has an integer for each component in
place of the field.  The two notions agree: the integers are the self-linking numbers.

## Main results

* `Checks.FramingIntegers.deforms_iff`: two framings of a link can be deformed into each other
  exactly if they give its components the same self-linking numbers.
* `Checks.FramingIntegers.exists_equiv`: links with a framing up to deformation correspond to
  integer-framed links.
-/

open Knot
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Checks.FramingIntegers

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A framing of the link `L` in `ℝ³`: a smooth field of nonzero vectors along each component,
perpendicular to it. -/
structure Framing (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) where
  /-- The vector at the point of parameter `t` of the `i`-th component. -/
  field (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3)
  /-- The field is smooth. -/
  contDiff (i : Fin n) : ContDiff ℝ ∞ (field i)
  /-- The field has the period of the component. -/
  periodic (i : Fin n) : Function.Periodic (field i) (2 * Real.pi)
  /-- The field vanishes nowhere. -/
  ne_zero (i : Fin n) (t : ℝ) : field i t ≠ 0
  /-- The field is perpendicular to the component. -/
  inner_deriv (i : Fin n) (t : ℝ) : ⟪field i t, deriv (L i) t⟫_ℝ = 0

/-- One framing of a link can be deformed into another: they are the members at `0` and at `1` of a
smooth family of framings of that link. -/
def Deforms (v w : Framing L) : Prop :=
  ∃ V : ℝ → Framing L, (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (V p.1).field i p.2) ∧
    V 0 = v ∧ V 1 = w

namespace Framing

/-- The framed link formed by a link and a framing of it. -/
def framedLink (v : Framing L) : FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  FramedLink.withFraming L v.field v.contDiff v.periodic fun i t c h => v.ne_zero i t <| by
    have h1 := v.inner_deriv i t
    rw [h, inner_smul_left, RCLike.conj_to_real, mul_eq_zero,
      or_iff_left (inner_self_ne_zero.2 (L.deriv_ne_zero i t))] at h1
    rw [h, h1, zero_smul]

/-- Two framings with the same field are equal. -/
theorem ext_field {v w : Framing L} (h : ∀ i t, v.field i t = w.field i t) : v = w := by
  cases v
  cases w
  congr
  exact funext fun i => funext fun t => h i t

/-- Every framing has exactly one family of self-linking numbers, given by the Gauss integrals with
small shifts along the field. -/
theorem exists_forall_isSelfLinkingNumber_iff (v : Framing L) :
    ∃ k : Fin n → ℤ, (∀ i z, (v.framedLink.component i).IsSelfLinkingNumber z ↔ z = k i) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i,
        linkingIntegral (v.framedLink.toFun i) (v.framedLink.pushoff i ε) =
          4 * Real.pi * k i := by
  obtain ⟨k, ε₀, hε₀, h⟩ := v.framedLink.exists_int_forall_linkingIntegral_pushoff
  refine ⟨k, fun i z => ⟨?_, ?_⟩, ε₀, hε₀, fun ε h0 h1 i => (h ε h0 h1 i).1⟩
  · rintro ⟨ε₁, hε₁, h'⟩
    obtain ⟨P, hP0, hP1, rfl⟩ := h' (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_right _ _)
    have h1 := (h (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_left _ _) i).1
    have h2 := P.linkingIntegral_eq_four_pi_mul_linkingNumber (i := 0) (j := 1) (by decide)
    rw [hP0, hP1] at h2
    exact_mod_cast mul_left_cancel₀ (by positivity) (h2.symm.trans h1)
  · rintro rfl
    exact v.framedLink.exists_pos_forall_link_pushoff i hε₀ fun ε h0 h1 => (h ε h0 h1 i).1

/-- Turning one framing of a link about the link brings it to a positive inner product with any
other framing. -/
theorem exists_inner_normalRot_pos (v w : Framing L) (i : Fin n) :
    ∃ (φ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ φ ∧ (∀ t, φ (t + 2 * Real.pi) = φ t + k * (2 * Real.pi)) ∧
      ∀ t, 0 < ⟪v.field i t, normalRot (deriv (L i) t) (w.field i t) (φ t)⟫_ℝ := by
  have hTp := Link.deriv_periodic_of_periodic (L.periodic i)
  have hN : ∀ t, 0 < ⟪v.field i t, w.field i t⟫_ℝ ^ 2 +
      ⟪v.field i t, normalQuarter (deriv (L i) t) (w.field i t)⟫_ℝ ^ 2 := fun t => by
    rw [inner_sq_add_inner_normalQuarter_sq (L.deriv_ne_zero i t) (v.inner_deriv i t)
      (w.inner_deriv i t)]
    exact mul_pos (real_inner_self_pos.2 (v.ne_zero i t)) (real_inner_self_pos.2 (w.ne_zero i t))
  obtain ⟨φ, k, hφ, hk, h⟩ := Link.AngularForm.exists_polar_angle
    ((v.contDiff i).inner ℝ (w.contDiff i))
    ((v.contDiff i).inner ℝ (contDiff_normalQuarter (contDiff_infty_iff_deriv.1 (L.contDiff i)).2
      (w.contDiff i) (L.deriv_ne_zero i)))
    (fun t => by simp only [v.periodic i t, w.periodic i t])
    (fun t => by simp only [v.periodic i t, w.periodic i t, hTp t]) hN
  refine ⟨φ, k, hφ, hk, fun t => ?_⟩
  rw [inner_normalRot_right]
  refine (Real.sqrt_pos.2 (hN t)).trans_eq ?_
  linear_combination -Real.cos (φ t) * (h t).1 - Real.sin (φ t) * (h t).2 -
    √(⟪v.field i t, w.field i t⟫_ℝ ^ 2 +
      ⟪v.field i t, normalQuarter (deriv (L i) t) (w.field i t)⟫_ℝ ^ 2) *
        Real.cos_sq_add_sin_sq (φ t)

end Framing

/-- **Framings and self-linking numbers.**  Two framings of a link can be deformed into each other
exactly if they give each component the same self-linking number. -/
theorem deforms_iff {v w : Framing L} :
    Deforms v w ↔ ∀ i z, (v.framedLink.component i).IsSelfLinkingNumber z ↔
      (w.framedLink.component i).IsSelfLinkingNumber z := by
  obtain ⟨k, hk, ε₁, hε₁, h1⟩ := v.exists_forall_isSelfLinkingNumber_iff
  obtain ⟨k', hk', ε₂, hε₂, h2⟩ := w.exists_forall_isSelfLinkingNumber_iff
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [hk, hk']
  constructor
  · rintro ⟨V, hV, rfl, rfl⟩ i z
    obtain ⟨ε₃, hε₃, h3⟩ := FramedLink.IsotopicB.exists_pos_forall_linkingIntegral_pushoff_eq
      (K := (V 0).framedLink) (K' := (V 1).framedLink)
      ⟨fun u => (V u).framedLink, fun i => (L.contDiff i).comp contDiff_snd, hV, rfl, rfl⟩
    have e := h3 (min ε₁ (min ε₂ ε₃)) (lt_min hε₁ (lt_min hε₂ hε₃))
      ((min_le_right _ _).trans (min_le_right _ _)) i
    rw [h1 _ (lt_min hε₁ (lt_min hε₂ hε₃)) (min_le_left _ _),
      h2 _ (lt_min hε₁ (lt_min hε₂ hε₃)) ((min_le_right _ _).trans (min_le_left _ _))] at e
    rw [Int.cast_injective (mul_left_cancel₀ hpi e)]
  · intro h
    have hkk : ∀ i, k i = k' i := fun i => (h i _).1 rfl
    choose φ m hφ hm hpos using v.exists_inner_normalRot_pos w
    -- the angles do not advance over a period
    have hturn : ∀ i t, w.framedLink.turnedField φ i t =
        normalRot (deriv (L i) t) (w.field i t) (φ i t) := fun i t => by
      show normalRot (deriv (L i) t) (normalPart (deriv (L i) t) (w.field i t)) (φ i t) = _
      rw [normalPart_of_inner_eq_zero (w.inner_deriv i t)]
    have hiso : v.framedLink.IsotopicB (w.framedLink.twist m) :=
      (w.framedLink.isotopic_turn_of_inner_pos v.framedLink (fun _ _ => rfl) hφ
        (fun i => ⟨m i, hm i⟩) fun i t => by
          rw [hturn]
          exact hpos i t).trans
        (w.framedLink.isotopic_turn_turn hφ _ _ _ m hm fun i t => by ring)
    obtain ⟨ε₃, hε₃, h3⟩ := hiso.exists_pos_forall_linkingIntegral_pushoff_eq
    obtain ⟨ε₄, hε₄, h4⟩ := w.framedLink.exists_pos_forall_linkingIntegral_pushoff_twist m
    have hφp : ∀ i, Function.Periodic (φ i) (2 * Real.pi) := fun i t => by
      set ε := min (min ε₁ ε₂) (min ε₃ ε₄)
      have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
      have e : 4 * Real.pi * k i = 4 * Real.pi * k' i + 4 * Real.pi * m i := by
        rw [← h1 ε hε ((min_le_left _ _).trans (min_le_left _ _)) i,
          ← h2 ε hε ((min_le_left _ _).trans (min_le_right _ _)) i,
          ← h4 ε hε ((min_le_right _ _).trans (min_le_right _ _)) i]
        exact h3 ε hε ((min_le_right _ _).trans (min_le_left _ _)) i
      rw [hkk, left_eq_add, mul_eq_zero, or_iff_right hpi] at e
      rw [hm, e, zero_mul, add_zero]
    -- pass to the turned field and turn back at the same time
    set σ := Real.smoothTransition
    let x (u : ℝ) (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
      (1 - σ u) • v.field i t + σ u • normalRot (deriv (L i) t) (w.field i t) (φ i t)
    have hxT : ∀ u i t, ⟪x u i t, deriv (L i) t⟫_ℝ = 0 := fun u i t => by
      rw [inner_add_left, inner_smul_left, inner_smul_left, v.inner_deriv,
        inner_normalRot (w.inner_deriv i t), mul_zero, mul_zero, add_zero]
    have hx0 : ∀ u i t, x u i t ≠ 0 := fun u i t h0 => by
      have e := congrArg (fun y => ⟪v.field i t, y⟫_ℝ) h0
      simp only [x, inner_add_right, inner_smul_right, inner_zero_right] at e
      have e1 := real_inner_self_pos.2 (v.ne_zero i t)
      have e2 := hpos i t
      have e3 : 0 ≤ 1 - σ u := sub_nonneg.2 (Real.smoothTransition.le_one u)
      have e4 : 0 ≤ σ u := Real.smoothTransition.nonneg u
      nlinarith [mul_nonneg e3 e1.le, mul_nonneg e4 e2.le]
    have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hV : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        normalRot (deriv (L i) p.2) (x p.1 i p.2) (-(σ p.1 * φ i p.2)) := fun i => by
      have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (L i) p.2 :=
        (contDiff_infty_iff_deriv.1 (L.contDiff i)).2.comp contDiff_snd
      have hφ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ i p.2 := (hφ i).comp contDiff_snd
      exact contDiff_normalRot hT (((contDiff_const.sub hσ).smul ((v.contDiff i).comp
        contDiff_snd)).add (hσ.smul (contDiff_normalRot hT ((w.contDiff i).comp contDiff_snd) hφ'
          fun p => L.deriv_ne_zero i p.2))) (hσ.mul hφ').neg fun p => L.deriv_ne_zero i p.2
    refine ⟨fun u => {
      field i t := normalRot (deriv (L i) t) (x u i t) (-(σ u * φ i t))
      contDiff i := (hV i).comp (f := fun t => (u, t)) (contDiff_const.prodMk contDiff_id)
      periodic i t := by
        simp only [x, Link.deriv_periodic_of_periodic (L.periodic i) t, v.periodic i t,
          w.periodic i t, hφp i t]
      ne_zero i t h0 := by
        have e := inner_normalRot_self (L.deriv_ne_zero i t) (hxT u i t) (-(σ u * φ i t))
        rw [h0, inner_zero_left, eq_comm, inner_self_eq_zero] at e
        exact hx0 u i t e
      inner_deriv i t := inner_normalRot (hxT u i t) _ }, hV, Framing.ext_field fun i t => ?_,
      Framing.ext_field fun i t => ?_⟩
    · simp [x, σ, normalRot_zero]
    · simp only [x, σ, Real.smoothTransition.one, sub_self, zero_smul, zero_add, one_smul, one_mul]
      rw [normalRot_normalRot (L.deriv_ne_zero i t) (w.inner_deriv i t), add_neg_cancel,
        normalRot_zero]

/-- **Framings are integers.**  Links in `ℝ³` with a framing up to deformation correspond to
integer-framed links: the link stays the same, and the integers are the self-linking numbers of its
components.  In particular every family of integers occurs, and the integers determine the framing
up to deformation. -/
theorem exists_equiv (n : ℕ) :
    ∃ e : ((L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) × Quot (Deforms (L := L))) ≃
        IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      ∀ (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (v : Framing L),
        (e ⟨L, Quot.mk _ v⟩).toLink = L ∧
          ∀ i, (v.framedLink.component i).IsSelfLinkingNumber ((e ⟨L, Quot.mk _ v⟩).framing i) := by
  choose k hk _ using fun (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (v : Framing L) =>
    v.exists_forall_isSelfLinkingNumber_iff
  have hkd : ∀ L (v w : Framing L), Deforms v w ↔ k L v = k L w := fun L v w => by
    simp only [deforms_iff, hk, funext_iff]
    exact forall_congr' fun i => ⟨fun h => (h _).1 rfl, fun h z => by rw [h]⟩
  refine ⟨Equiv.ofBijective
    (fun p => ⟨p.1, Quot.lift (k p.1) (fun v w h => (hkd _ v w).1 h) p.2⟩) ⟨?_, ?_⟩,
    fun L v => ⟨rfl, fun i => (hk L v i _).2 rfl⟩⟩
  · rintro ⟨L, ⟨v⟩⟩ ⟨L', ⟨w⟩⟩ h
    obtain rfl : L = L' := congrArg IntFramedLink.toLink h
    exact congrArg (Sigma.mk L) (Quot.sound ((hkd L v w).2 (congrArg IntFramedLink.framing h)))
  · rintro ⟨L, m⟩
    obtain ⟨K, rfl, hK, hm⟩ := FramedLink.exists_toLink_eq_isSelfLinkingNumber L m
    let v : Framing K.toLink :=
      ⟨K.framing, K.contDiff_framing, K.periodic_framing, K.framing_ne_zero, hK⟩
    exact ⟨⟨K.toLink, Quot.mk _ v⟩, congrArg (IntFramedLink.mk K.toLink)
      (funext fun i => ((hk _ v i _).1 (hm i)).symm)⟩

end Checks.FramingIntegers

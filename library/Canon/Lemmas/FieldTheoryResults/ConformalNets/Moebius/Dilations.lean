/-
The dilations on the vacuum sector.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Moebius.Group
import Canon.Lemmas.FieldTheoryResults.ConformalNets.RealGapUnit

/-!
# Dilations

A diffeomorphism of the circle that keeps the upper half acts on the vacuum sector by exactly one
unitary that keeps the cone. For dilations these unitaries are multiplicative, and the product of
the reflections about two points inverts them.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsSqueezeUnitary`: the unitary of such a diffeomorphism.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isSqueezeUnitary`: existence.
* `FieldTheoryResults.ConformalNets.IsSqueezeUnitary.unique`: uniqueness.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped Real

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A : Net} {C : Net.CircleRep A} {S : StandardForm (A.alg upperHalf).alg}
  {R : S.space ≃ₗᵢ[ℂ] C.space} {g g' : ℝ → ℝ}

/-- The lift of a diagonal matrix that fixes `-1` keeps the upper half and commutes with its
mirror. -/
theorem IsMoebiusLift.isSqueeze {s : ℝ} (hg : IsMoebiusLift s 0 0 1 g)
    (h : g (-1) = -1) : IsSqueeze g := by
  have h₃ : g 3 = 3 := by
    have := hg.isCircleDiffeo.map_add_four (-1)
    rw [h] at this
    norm_num at this
    exact this
  have hc : ∀ t, lineCos (2 - t) = -lineCos t := fun t => by
    rw [lineCos, lineCos, show π / 4 * (2 - t + 1) = π - π / 4 * (t + 1) by ring, Real.cos_pi_sub]
  have hs' : ∀ t, lineSin (2 - t) = lineSin t := fun t => by
    rw [lineSin, lineSin, show π / 4 * (2 - t + 1) = π - π / 4 * (t + 1) by ring, Real.sin_pi_sub]
  have hm : IsMoebiusLift s 0 0 1 fun t => 2 - g (2 - t) := by
    obtain ⟨hd, hp, h4⟩ := hg.isCircleDiffeo
    refine ⟨⟨contDiff_const.sub (hd.comp (contDiff_const.sub contDiff_id)), fun t => ?_,
      fun t => ?_⟩, fun t => ?_⟩
    · rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
      exact hp _
    · have := h4 (2 - (t + 4))
      rw [show (2 : ℝ) - (t + 4) + 4 = 2 - t by ring] at this
      show 2 - g (2 - (t + 4)) = 2 - g (2 - t) + 4
      linarith
    · obtain ⟨r, hr, e₁, e₂⟩ := hg.exists_scale (2 - t)
      rw [hc, hs'] at e₁ e₂
      exact ⟨r, hr, by rw [hc]; linarith, by rw [hs']; linarith⟩
  refine ⟨hg.isCircleDiffeo, fun t => ?_, ?_, h⟩
  · have := congrFun (hm.eq_of_apply_eq hg (p := -1) (by
      rw [show (2 : ℝ) - -1 = 3 by norm_num, h₃, h]; norm_num)) t
    linarith
  · exact hg.apply_eq h one_pos (by norm_num) (by norm_num) (by rw [lineCos_one]; ring)
      (by rw [lineCos_one]; ring)

/-- A Möbius transformation that fixes the ends of the upper half is a dilation. -/
theorem exists_isMoebiusLift_of_apply_eq {σ : moebiusCover} (h₁ : σ.1 (-1) = -1)
    (h₂ : σ.1 1 = 1) : ∃ s, 0 < s ∧ IsMoebiusLift s 0 0 1 σ.1 := by
  obtain ⟨a, b, c, d, -, hl⟩ := mem_moebiusCover_iff.1 σ.2
  obtain ⟨r, hr, e₁, e₂⟩ := hl.exists_scale (-1)
  obtain ⟨r', hr', e₃, e₄⟩ := hl.exists_scale 1
  rw [h₁, lineCos_neg_one, lineSin_neg_one] at e₁ e₂
  rw [h₂, lineCos_one, lineSin_one] at e₃ e₄
  have ha : 0 < a := by linarith
  have hc : c = 0 := by linarith
  have hb : b = 0 := by linarith
  have hd : 0 < d := by linarith
  exact ⟨a / d, div_pos ha hd, (hl.smul (inv_pos.2 hd)).congr (by field_simp) (by rw [hb, mul_zero])
    (by rw [hc, mul_zero]) (inv_mul_cancel₀ hd.ne')⟩

/-- `G` is the canonical unitary that the diffeomorphism `g` of the upper half induces on its
standard form. -/
def IsSqueezeUnitary (S : StandardForm (A.alg upperHalf).alg) (g : ℝ → ℝ)
    (G : S.space ≃ₗᵢ[ℂ] S.space) : Prop :=
  ∃ (f : Interval.Emb upperHalf upperHalf)
    (τ : NormalStarAlgHom (A.alg upperHalf).alg (A.alg upperHalf).alg),
    ((∀ t, (f t : ℝ) = g t) ∧ ∀ y, τ y = A.map f y) ∧ Function.Bijective τ.toStarAlgHom ∧
      IsCanonicalUnitary S S τ G

/-- **Existence.** -/
theorem exists_isSqueezeUnitary (S : StandardForm (A.alg upperHalf).alg) (hg : IsSqueeze g) :
    ∃ G, IsSqueezeUnitary S g G := by
  obtain ⟨hg, -, h₁, h₂⟩ := hg
  obtain ⟨Ψ, hΨ, hl, hr⟩ := hg.exists_inverse
  let f : Interval.Emb upperHalf upperHalf := Interval.Emb.ofFun g hg.contDiff
    (fun t _ => (hg.deriv_pos t).ne') fun t ht => ⟨(show (-1 : ℝ) = _ from h₂.symm).le.trans
      (hg.strictMono.monotone ht.1), (hg.strictMono.monotone ht.2).trans_eq h₁⟩
  let f' : Interval.Emb upperHalf upperHalf := Interval.Emb.ofFun Ψ hΨ.contDiff
    (fun t _ => (hΨ.deriv_pos t).ne') fun t ht => by
      obtain ⟨a, b⟩ := ht
      have e := hΨ.strictMono.monotone a
      have e' := hΨ.strictMono.monotone b
      rw [show upperHalf.lo = g (-1) from h₂.symm, hl] at e
      rw [show upperHalf.hi = g 1 from h₁.symm, hl] at e'
      exact ⟨e, e'⟩
  let τ := A.normalMapHom f fun a b hab => hg.strictMono hab
  have hτ : Function.Bijective τ.toStarAlgHom := ⟨A.map_injective _, fun y => ⟨A.map f' y, by
    show A.map f (A.map f' y) = y
    rw [← A.map_comp, A.map_congr (g := Interval.Emb.id _) (fun t => hr t), A.map_id]⟩⟩
  obtain ⟨G, hG⟩ := exists_isCanonicalUnitary S S τ hτ
  exact ⟨G, f, τ, ⟨fun _ => rfl, fun _ => rfl⟩, hτ, hG⟩

/-- **Uniqueness.** -/
theorem IsSqueezeUnitary.unique {G G' : S.space ≃ₗᵢ[ℂ] S.space} (h : IsSqueezeUnitary S g G)
    (h' : IsSqueezeUnitary S g G') : G = G' := by
  obtain ⟨f, τ, ⟨hf, hτ⟩, hb, hG⟩ := h
  obtain ⟨f', τ', ⟨hf', hτ'⟩, -, hG'⟩ := h'
  obtain rfl : τ = τ' := NormalStarAlgHom.ext fun y => by
    rw [hτ, hτ', A.map_congr fun t => (hf t).trans (hf' t).symm]
  exact hG.unique hb hG'

/-- Composites. -/
theorem IsSqueezeUnitary.comp {G G' : S.space ≃ₗᵢ[ℂ] S.space} (h : IsSqueezeUnitary S g G)
    (h' : IsSqueezeUnitary S g' G') : IsSqueezeUnitary S (g' ∘ g) (G.trans G') := by
  obtain ⟨f, τ, ⟨hf, hτ⟩, hb, hG⟩ := h
  obtain ⟨f', τ', ⟨hf', hτ'⟩, hb', hG'⟩ := h'
  exact ⟨f'.comp f, τ'.comp τ, ⟨fun t => (hf' _).trans (congrArg g' (hf t)), fun y => by
    show τ' (τ y) = _
    rw [hτ, hτ', A.map_comp]⟩, hb'.comp hb, hG.trans hG'⟩

/-- The reflection about `0` carries the unitary of a diffeomorphism to that of its mirror
image. -/
theorem IsSqueezeUnitary.reflect {G : S.space ≃ₗᵢ[ℂ] S.space} (h : IsSqueezeUnitary S g G)
    (hg : IsSqueeze g) {r : Interval.Emb upperHalf upperHalf} (hr : ∀ t, (r t : ℝ) = -(t : ℝ))
    {j : S.space ≃ₗᵢ⋆[ℂ] S.space} (hj : IsReflectionConjugation r S j) :
    IsSqueezeUnitary S (fun t => -g (-t)) (j.trans (G.trans j)) := by
  obtain ⟨f, τ, ⟨hf, hτ⟩, -, hG⟩ := h
  obtain ⟨-, f', τ', ⟨hf', hτ'⟩, hb', -⟩ := exists_isSqueezeUnitary S hg.mirrored
  refine ⟨f', τ', ⟨hf', hτ'⟩, hb', fun x v => ?_, fun v => (hj.1 v).trans ((hG.2 _).trans (hj.1 _))⟩
  show j (G (j (S.rep x v))) = S.rep (τ' x) (j (G (j v)))
  rw [hj.2, hG.1, hj.2, hτ, hτ', ← A.map_star, ← A.map_star, star_star, ← A.map_comp, ← A.map_comp,
    A.map_congr fun t => ?_]
  show (r (f (r t)) : ℝ) = f' t
  rw [hr, hf, hr, hf']

end FieldTheoryResults.ConformalNets

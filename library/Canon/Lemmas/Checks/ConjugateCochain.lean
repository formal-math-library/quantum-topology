import Canon.TensorCat.VecG.ConjugateCochain
import Canon.TensorCat.VecG.TwistedCochain

/-!
# Conjugation of cochains is an action up to coboundaries

For a 3-cocycle `ω` on `G` the conjugation of the cochains that trivialize `ω` on a subgroup is a
right action of `G` on their classes (Naidu and Nikshych, 2008, section 2).

* `Checks.ConjugateCochain.slant`: the function `ν_x` of the article.
* `Checks.ConjugateCochain.conjugateCochain_conjugateCochain`: conjugation by `g` and then by `h`
  is conjugation by `g * h` up to the coboundary of `x ↦ ν_x (g, h)`.
* `Checks.ConjugateCochain.isCohomologousCochain_one`,
  `Checks.ConjugateCochain.isCohomologousCochain_conjugateCochain`: conjugation by `1` keeps the
  class, and conjugation respects classes.
-/

universe u

namespace Checks.ConjugateCochain

open TensorCat.VecG groupCohomology

variable {k : Type u} [Field k] {G : Type} [Group G] (ω : mulCocycles₃ G kˣ)

/-- The function `ν_x (g, h) = ω (g, h, x) ω (g h x h⁻¹ g⁻¹, g, h) / ω (g, h x h⁻¹, h)`. -/
def slant (g h x : G) : kˣ :=
  ω.1 g h x * ω.1 (g * h * x * h⁻¹ * g⁻¹) g h / ω.1 g (h * x * h⁻¹) h

variable {L L' L'' : Subgroup G}

/-- Conjugation by `g` followed by conjugation by `h` is conjugation by `g * h`, up to the
coboundary of `x ↦ ν_x (g, h)`. -/
theorem conjugateCochain_conjugateCochain (g h : G) (ψ : L → L → kˣ)
    (hL : L' ≤ L.map (MulAut.conj g⁻¹).toMonoidHom)
    (hL' : L'' ≤ L'.map (MulAut.conj h⁻¹).toMonoidHom)
    (hL'' : L'' ≤ L.map (MulAut.conj (g * h)⁻¹).toMonoidHom) (a b : L'') :
    conjugateCochain ω h (conjugateCochain ω g ψ hL) hL' a b * slant ω g h (a * b : L'') =
      slant ω g h a * slant ω g h b * conjugateCochain ω (g * h) ψ hL'' a b := by
  let F : G → G → G → Additive kˣ := fun a b c => Additive.ofMul (ω.1 a b c)
  have hR (a b c d : G) :
      F (a * b) c d + F a b (c * d) - (F a b c + F a (b * c) d + F b c d) = 0 := by
    have := congrArg Additive.ofMul (mem_mulCocycles₃.1 ω.2 a b c d)
    simp only [ofMul_mul] at this
    simp only [F]
    grind
  have hψ (x y : L) (x' y' : L) (hx : (x : G) = x') (hy : (y : G) = y') : ψ x y = ψ x' y' := by
    rw [Subtype.ext hx, Subtype.ext hy]
  have e := hψ ⟨g * (h * a * h⁻¹) * g⁻¹, conj_mem hL ⟨_, conj_mem hL' a⟩⟩
    ⟨g * (h * b * h⁻¹) * g⁻¹, conj_mem hL ⟨_, conj_mem hL' b⟩⟩
    ⟨g * h * a * (g * h)⁻¹, conj_mem hL'' a⟩ ⟨g * h * b * (g * h)⁻¹, conj_mem hL'' b⟩
    (by simp [mul_assoc]) (by simp [mul_assoc])
  apply Additive.ofMul.injective
  simp only [conjugateCochain, slant, e, ofMul_mul, ofMul_inv, ofMul_div, Subgroup.coe_mul]
  have r1 := hR g h a b
  have r2 := hR g (h * a * h⁻¹) h b
  have r3 := hR g (h * a * h⁻¹) (h * b * h⁻¹) h
  have r4 := hR (g * h * a * h⁻¹ * g⁻¹) g h b
  have r5 := hR (g * h * a * h⁻¹ * g⁻¹) g (h * b * h⁻¹) h
  have r6 := hR (g * h * a * h⁻¹ * g⁻¹) (g * h * b * h⁻¹ * g⁻¹) g h
  simp only [F, mul_assoc, mul_inv_rev, inv_mul_cancel_left, inv_mul_cancel, mul_one]
    at r1 r2 r3 r4 r5 r6 ⊢
  grind

/-- Conjugation by `1` does not change the class of a cochain. -/
theorem isCohomologousCochain_one (ψ : L → L → kˣ)
    (hL : L ≤ L.map (MulAut.conj (1 : G)⁻¹).toMonoidHom) :
    IsCohomologousCochain ψ (conjugateCochain ω 1 ψ hL) := by
  have h (φ : L → L → kˣ) (a b : L) : conjugateCochain ω 1 φ hL a b =
      φ a b * (ω.1 a 1 b * (ω.1 1 a b * ω.1 a b 1)⁻¹) := by
    simp [conjugateCochain]
  refine ⟨fun a => slant ω 1 1 a, fun a b => ?_⟩
  have e := conjugateCochain_conjugateCochain ω 1 1 ψ hL hL (by simpa using hL) a b
  have e' : conjugateCochain ω (1 * 1) ψ (by simpa using hL) a b =
      conjugateCochain ω 1 ψ hL a b := by
    simp [conjugateCochain]
  rw [e', h, h, ← mul_assoc (slant ω 1 1 a * slant ω 1 1 b), mul_right_comm] at e
  rw [h]
  exact mul_right_cancel e

/-- Conjugation respects the classes of cochains. -/
theorem isCohomologousCochain_conjugateCochain (g : G) {ψ ψ' : L → L → kˣ}
    (h : IsCohomologousCochain ψ ψ') (hL : L' ≤ L.map (MulAut.conj g⁻¹).toMonoidHom) :
    IsCohomologousCochain (conjugateCochain ω g ψ hL) (conjugateCochain ω g ψ' hL) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun a => c ⟨g * a * g⁻¹, conj_mem hL a⟩, fun a b => ?_⟩
  have e := hc ⟨g * a * g⁻¹, conj_mem hL a⟩ ⟨g * b * g⁻¹, conj_mem hL b⟩
  have hm : (⟨g * a * g⁻¹, conj_mem hL a⟩ : L) * ⟨g * b * g⁻¹, conj_mem hL b⟩ =
      ⟨g * (a * b : L') * g⁻¹, conj_mem hL (a * b)⟩ := Subtype.ext (by simp [mul_assoc])
  rw [hm] at e
  simp only [conjugateCochain]
  rw [mul_right_comm, e, mul_assoc]

end Checks.ConjugateCochain

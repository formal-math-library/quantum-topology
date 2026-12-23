import Canon.Lemmas.ComplementaryLemmas.HorizontalSection.Line

/-!
# Horizontal sections at infinitesimally near points of the line

Two points `b` and `b + ε` of the affine line with `ε ^ 2 = 0` have the same formal completion.  The
values of a horizontal section at the two points are related by the connection: this is parallel
transport to first order.

## Main results

* `ComplementaryLemmas.HorizontalSection.toFun_graph_add`
-/

universe u

open TensorProduct Polynomial

namespace ComplementaryLemmas.HorizontalSection

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B : Type u} [CommRing B] [Algebra k B]
  {A : Type u} [CommRing A] [Algebra k[X] A] {nabla : Derivation k k[X] k[X] → A → A}
  {b : B} {I : Ideal (k[X] ⊗[k] B)}

/-- **Parallel transport to first order.**  In a point `b` let a horizontal section have the value
`v` at `a` and the value `w` at the derivative of `a`.  Then its value at `a` is `v + ε w` in the
infinitesimally near point `b + ε`. -/
theorem toFun_graph_add (s : HorizontalSection nabla B I) {ε : B} (hε : ε ^ 2 = 0)
    (h : I ≤ (Ideal.span {graphFun k b}).radical)
    (h' : I ≤ (Ideal.span {graphFun k (b + ε)}).radical) {a : A} {v w : B}
    (hv : s.toFun _ h a = Ideal.Quotient.mk _ (1 ⊗ₜ v))
    (hw : s.toFun _ h (nabla derivative' a) = Ideal.Quotient.mk _ (1 ⊗ₜ w)) :
    s.toFun _ h' a = Ideal.Quotient.mk _ (1 ⊗ₜ (v + ε * w)) := by
  have hK₂ : I ≤ (Ideal.span {graphFun k b} ^ 2).radical := by
    rwa [Ideal.radical_pow _ two_ne_zero]
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (s.toFun _ hK₂ a)
  have e₁ := s.toFun_eq_mk hK₂ h (Ideal.pow_le_self two_ne_zero) hg.symm
  have e₂ := s.horizontal derivative' h hK₂ a g hg.symm
  rw [hv, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at e₁
  rw [hw, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton] at e₂
  have hb : graphFun k b = graphFun k (b + ε) + 1 ⊗ₜ ε := by
    rw [graphFun, graphFun, TensorProduct.tmul_add]
    ring
  have hle : graphFun k (b + ε) ∣ graphFun k b ^ 2 := by
    rw [hb, add_sq, Algebra.TensorProduct.tmul_pow, hε, TensorProduct.tmul_zero, add_zero, sq]
    exact dvd_add (Dvd.intro _ rfl) ((Dvd.intro_left _ rfl).mul_right _)
  have hd : lineDer k B (g - (1 ⊗ₜ v + graphFun k b * 1 ⊗ₜ w)) = lineDer k B g - 1 ⊗ₜ w := by
    have hc (c : B) : lineDer k B (1 ⊗ₜ c) = 0 := by
      change LinearMap.rTensor B _ ((1 : k[X]) ⊗ₜ[k] c) = 0
      simp
    rw [map_sub, map_add, hc, lineDer_mul, hc, mul_zero, zero_add, zero_add]
    exact congrArg (lineDer k B g - ·)
      ((congrArg (_ * ·) (derivative_graphFun b)).trans (mul_one _))
  have he := graphFun_pow_dvd (n := 1) (b := b) (e := g - (1 ⊗ₜ v + graphFun k b * 1 ⊗ₜ w))
    (by rw [← sub_sub]; exact dvd_sub e₁ (Dvd.intro _ rfl)) (by rw [hd, pow_one]; exact e₂)
  rw [s.toFun_eq_mk hK₂ h' (by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact hle) hg.symm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have hf := dvd_add (hle.trans he) (Dvd.intro (1 ⊗ₜ[k] w) rfl : graphFun k (b + ε) ∣ _)
  convert hf using 1
  rw [hb, TensorProduct.tmul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  ring

end ComplementaryLemmas.HorizontalSection

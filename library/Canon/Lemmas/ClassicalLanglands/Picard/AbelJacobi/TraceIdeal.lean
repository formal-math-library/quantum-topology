import Canon.Lemmas.ClassicalLanglands.Picard.LocallyPrincipal
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.LocalChart

/-!
# Invertible ideals through their trace

An ideal is invertible when the values of its linear forms generate the unit ideal. With this
criterion invertibility passes from a chart to the overlap, and back from the overlap to a chart
for an ideal containing an element congruent to one modulo the coordinate.

## Main results

* `ClassicalLanglands.Picard.invertible_of_forall_exists_dual`.
* `ClassicalLanglands.Picard.IsLocalChart.invertible_ideal_overlap`,
  `ClassicalLanglands.Picard.IsLocalChart.invertible_ideal_chart`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

/-- An ideal with a linear form not vanishing modulo each maximal ideal is invertible. -/
theorem invertible_of_forall_exists_dual {B : Type u} [CommRing B] (I : Ideal B)
    (H : ∀ q : Ideal B, q.IsMaximal → ∃ (ψ : Module.Dual B I) (f : I), ψ f ∉ q) :
    Module.Invertible B I := by
  refine invertible_of_locally_principal I fun q hq ↦ ?_
  obtain ⟨ψ, f, hf⟩ := H q hq
  refine ⟨ψ f, hf, f, f.2, fun x hx ↦ ⟨ψ ⟨x, hx⟩, ?_⟩, fun a ha ↦ ?_⟩
  · have h : x • f = (f : B) • (⟨x, hx⟩ : I) := Subtype.ext (mul_comm x f)
    have := congrArg ψ h
    simp only [_root_.map_smul, smul_eq_mul] at this
    rw [mul_comm, this, mul_comm]
  · have h : a • f = 0 := Subtype.ext ha
    rw [mul_comm, ← smul_eq_mul, ← _root_.map_smul, h, map_zero]

variable {R : Type u} [CommRing R] {B₀ B : Type u} [CommRing B₀] [CommRing B] [Algebra R B₀]
  [Algebra R B] {r : B₀ →ₐ[R] B} {v : Bˣ} {I₀ : Ideal B₀} {I : Ideal B} {ι : I₀ →ₗ[R] I}

/-- An ideal on the overlap which restricts to an invertible ideal of the chart is invertible. -/
theorem IsLocalChart.invertible_ideal_overlap (h : IsLocalChart r v ι)
    [Module.Invertible B₀ I₀] : Module.Invertible B I := by
  refine invertible_of_forall_exists_dual I fun q hq ↦ ?_
  by_contra! hall
  have key : ∀ z : Module.Dual B₀ I₀ ⊗[B₀] I₀, r (contractLeft B₀ I₀ z) ∈ q := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => rw [map_add, map_add]; exact add_mem hz hw
    | tmul φ p =>
      obtain ⟨ψ, hψ⟩ := h.exists_extend φ
      rw [contractLeft_apply, ← hψ p]
      exact hall ψ (ι p)
  obtain ⟨z, hz⟩ := (Module.Invertible.linearEquiv B₀ I₀).surjective 1
  refine hq.ne_top ((Ideal.eq_top_iff_one q).2 ?_)
  have := key z
  rwa [show contractLeft B₀ I₀ z = 1 from hz, map_one] at this

/-- An ideal on a chart with invertible restriction to the overlap and containing an element
congruent to one modulo the coordinate is invertible. -/
theorem IsLocalChart.invertible_ideal_chart (h : IsLocalChart r v ι)
    (hr : Function.Injective r) {t : B₀} (ht : r t = v) {a : B₀}
    (ha : a ∈ I₀) {c : B₀} (hac : a + c * t = 1) [Module.Invertible B I] :
    Module.Invertible B₀ I₀ := by
  classical
  -- finitely many elements, with `a`, generate the ideal
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top (R := B) (M := I))
  choose n p hp using fun y : I ↦ h.exists_pow y
  let T : Finset I₀ := insert ⟨a, ha⟩ (S.image p)
  have hgen : ∀ x : I₀, x ∈ Submodule.span B₀ (T : Set I₀) := by
    have hclear : ∀ y : I, ∃ m : ℕ, ∃ x ∈ Submodule.span B₀ (T : Set I₀),
        ι x = (v : B) ^ m • y := by
      intro y
      have hy : y ∈ Submodule.span B (S : Set I) := hS ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem y hy =>
        exact ⟨n y, p y, Submodule.subset_span (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem p hy)), hp y⟩
      | zero => exact ⟨0, 0, zero_mem _, by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨m, x, hx, hxy⟩ := hy
        obtain ⟨m', x', hx', hxz⟩ := hz
        refine ⟨m + m', t ^ m' • x + t ^ m • x',
          add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hx'), ?_⟩
        rw [map_add, h.map_smul, h.map_smul, hxy, hxz, map_pow, map_pow, ht, smul_smul,
          smul_smul, smul_add, pow_add, mul_comm ((v : B) ^ m')]
      | smul b y _ hy =>
        obtain ⟨m, x, hx, hxy⟩ := hy
        obtain ⟨d, b₀, hb : r b₀ = _⟩ := h.exists_pow_ring b
        refine ⟨d + m, b₀ • x, Submodule.smul_mem _ _ hx, ?_⟩
        rw [h.map_smul, hxy, hb, smul_smul, smul_smul, pow_add]
        ring_nf
    intro x
    obtain ⟨m, x', hx', hxx⟩ := hclear (ι x)
    have hx : t ^ m • x = x' := h.injective (by rw [h.map_smul, map_pow, ht, hxx])
    obtain ⟨e, he⟩ : a ∣ 1 - (c * t) ^ m :=
      dvd_trans (dvd_of_eq (eq_sub_of_add_eq hac)) (one_sub_dvd_one_sub_pow _ m)
    have hsplit : x = (e * (x : B₀)) • (⟨a, ha⟩ : I₀) + c ^ m • x' := by
      rw [← hx]
      refine Subtype.ext ?_
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
      rw [← mul_assoc, ← mul_pow, show e * (x : B₀) * a = a * e * x by ring, ← he, ← add_mul,
        sub_add_cancel, one_mul]
    rw [hsplit]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_insert_self _ _)))
      (Submodule.smul_mem _ _ hx')
  refine invertible_of_forall_exists_dual I₀ fun q hq ↦ ?_
  by_cases htq : t ∈ q
  · refine ⟨I₀.subtype, ⟨a, ha⟩, fun haq : a ∈ q ↦ hq.ne_top ((Ideal.eq_top_iff_one q).2 ?_)⟩
    rw [← hac]
    exact add_mem haq (q.mul_mem_left c htq)
  by_contra! hall
  -- a linear form on the overlap is, up to a power of the coordinate, one on the chart
  have hform : ∀ φ : Module.Dual B I, ∃ (N : ℕ) (ψ : Module.Dual B₀ I₀),
      ∀ x, r (ψ x) = (v : B) ^ N * φ (ι x) := by
    intro φ
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ T, (v : B) ^ N * φ (ι x) ∈ r.range := by
      choose d hd using fun x : I₀ ↦ h.exists_pow_ring (φ (ι x))
      refine ⟨T.sup d, fun x hx ↦ ?_⟩
      rw [← Nat.sub_add_cancel (Finset.le_sup (f := d) hx), pow_add, mul_assoc]
      exact mul_mem ⟨t ^ (T.sup d - d x), (map_pow r t _).trans (by rw [ht])⟩ (hd x)
    have hall' : ∀ x : I₀, (v : B) ^ N * φ (ι x) ∈ r.range := fun x ↦ by
      induction hgen x using Submodule.span_induction with
      | mem x hx => exact hN x hx
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add, mul_add]; exact add_mem hx hy
      | smul b x _ hx =>
        rw [h.map_smul, _root_.map_smul, smul_eq_mul, mul_left_comm]
        exact mul_mem ⟨b, rfl⟩ hx
    choose ψ hψ using hall'
    refine ⟨N, { toFun := ψ, map_add' := fun x y ↦ hr ?_, map_smul' := fun b x ↦ hr ?_ }, hψ⟩
    · exact (hψ _).trans (by simp only [map_add, mul_add]; exact congrArg₂ _ (hψ x).symm (hψ y).symm)
    · refine (hψ _).trans ?_
      rw [RingHom.id_apply, smul_eq_mul, map_mul, show r (ψ x) = _ from hψ x, h.map_smul, _root_.map_smul,
        smul_eq_mul, mul_left_comm]
  have key : ∀ z : Module.Dual B I ⊗[B] I, ∃ m : ℕ, ∃ b ∈ q,
      r b = (v : B) ^ m * contractLeft B I z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, zero_mem _, by simp⟩
    | tmul φ y =>
      obtain ⟨N, ψ, hψ⟩ := hform φ
      exact ⟨N + n y, ψ (p y), hall ψ (p y), by
        rw [hψ, hp, _root_.map_smul, smul_eq_mul, contractLeft_apply, pow_add, mul_assoc]⟩
    | add z w hz hw =>
      obtain ⟨m, b, hb, hbz⟩ := hz
      obtain ⟨m', b', hb', hbw⟩ := hw
      exact ⟨m + m', t ^ m' * b + t ^ m * b', add_mem (q.mul_mem_left _ hb) (q.mul_mem_left _ hb'),
        by simp only [map_add, map_mul, map_pow, ht, hbz, hbw, mul_add, pow_add]; ring⟩
  obtain ⟨z, hz⟩ := (Module.Invertible.linearEquiv B I).surjective 1
  obtain ⟨m, b, hb, hbz⟩ := key z
  rw [show contractLeft B I z = 1 from hz, mul_one] at hbz
  have : b = t ^ m := hr (by rw [hbz, map_pow, ht])
  exact htq (hq.isPrime.mem_of_pow_mem m (this ▸ hb))

end ClassicalLanglands.Picard

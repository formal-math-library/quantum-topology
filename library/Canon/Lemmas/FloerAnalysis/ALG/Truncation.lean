/-
The algebra of the truncation of mapping cones.
-/
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Truncating mapping cones

* `injective_of_dominant`, `surjective_of_dominant`: let `D₀, D₁ : A → B` be chain maps, and
  `F`, `G` increasing exhaustive families of submodules starting at zero.  If `D₀` is bijective on
  homology, reaching every cycle of `F k` from a cycle of `G k`, and `D₁` maps `G (k + 1)` into
  `F k`, then `D₀ + D₁` is bijective on homology.
* `quotient_injective`, `quotient_surjective`: the projection modulo an acyclic subcomplex is
  bijective on homology.
* `inclusion_injective`, `inclusion_surjective`: the inclusion of a subcomplex with acyclic
  quotient is bijective on homology.

In the surgery formula these show that the part of a mapping cone outside a window of labels is
acyclic and may be left out.
-/

namespace FloerAnalysis.Truncation

section Dominant

variable {R A B : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {D₀ D₁ : A →ₗ[R] B} {F : ℕ → Submodule R B}
  {G : ℕ → Submodule R A}

/-- The sum of a dominant quasi-isomorphism and a map lowering the bound is injective on
homology. -/
theorem injective_of_dominant (h₁ : ∀ a, D₁ (dA a) = dB (D₁ a))
    (h₀ : ∀ a, D₀ (dA a) = dB (D₀ a)) (hG : G 0 = ⊥) (hGex : ∀ a, ∃ k, a ∈ G k)
    (hlow : ∀ k, ∀ a ∈ G (k + 1), D₁ a ∈ F k)
    (hinj : ∀ a, dA a = 0 → D₀ a ∈ LinearMap.range dB → a ∈ LinearMap.range dA)
    (hsurj : ∀ k, ∀ b ∈ F k, dB b = 0 →
      ∃ a ∈ G k, dA a = 0 ∧ D₀ a - b ∈ LinearMap.range dB)
    {a : A} (ha : dA a = 0) (him : D₀ a + D₁ a ∈ LinearMap.range dB) :
    a ∈ LinearMap.range dA := by
  obtain ⟨k, hk⟩ := hGex a
  induction k generalizing a with
  | zero => rw [hG, Submodule.mem_bot] at hk; subst hk; exact zero_mem _
  | succ k ih =>
    obtain ⟨a', ha', hda', hd⟩ := hsurj k _ (hlow k a hk) (by rw [← h₁, ha, map_zero])
    obtain ⟨e, he⟩ := hinj (a + a') (by rw [map_add, ha, hda', add_zero]) (by
      have := add_mem him hd
      convert this using 1
      rw [map_add]
      abel)
    have h2 : a' ∈ LinearMap.range dA := ih hda' (by
      have hb : D₀ (dA e) + D₁ (dA e) ∈ LinearMap.range dB := by
        rw [h₀, h₁, ← map_add]
        exact LinearMap.mem_range_self _ _
      have := sub_mem hb him
      convert this using 1
      rw [he, map_add, map_add]
      abel) ha'
    simpa [he] using sub_mem (LinearMap.mem_range_self dA e) h2

/-- The sum of a dominant quasi-isomorphism and a map lowering the bound is surjective on
homology. -/
theorem surjective_of_dominant (h₁ : ∀ a, D₁ (dA a) = dB (D₁ a)) (hF : F 0 = ⊥)
    (hFex : ∀ b, ∃ k, b ∈ F k) (hlow : ∀ k, ∀ a ∈ G (k + 1), D₁ a ∈ F k)
    (hsurj : ∀ k, ∀ b ∈ F k, dB b = 0 →
      ∃ a ∈ G k, dA a = 0 ∧ D₀ a - b ∈ LinearMap.range dB)
    {b : B} (hb : dB b = 0) :
    ∃ a, dA a = 0 ∧ b - (D₀ a + D₁ a) ∈ LinearMap.range dB := by
  obtain ⟨k, hk⟩ := hFex b
  induction k generalizing b with
  | zero =>
    rw [hF, Submodule.mem_bot] at hk
    exact ⟨0, map_zero _, by simp [hk]⟩
  | succ k ih =>
    obtain ⟨a, ha, hda, hd⟩ := hsurj _ b hk hb
    obtain ⟨a', hda', hd'⟩ := ih (b := D₁ a) (by rw [← h₁, hda, map_zero]) (hlow k a ha)
    refine ⟨a - a', by rw [map_sub, hda, hda', sub_zero], ?_⟩
    convert sub_mem (neg_mem hd) hd' using 1
    rw [map_sub, map_sub]
    abel

end Dominant

section Subcomplex

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {d : M →ₗ[R] M}
  {K : Submodule R M}

/-- If a subcomplex is acyclic, a cycle whose class in the quotient is a boundary is a
boundary. -/
theorem quotient_injective (hd : d ∘ₗ d = 0) (hK : K ≤ K.comap d)
    (hac : ∀ x ∈ K, d x = 0 → ∃ y ∈ K, d y = x) {c : M} (hc : d c = 0)
    (him : K.mkQ c ∈ LinearMap.range (K.mapQ K d hK)) : c ∈ LinearMap.range d := by
  obtain ⟨q, hq⟩ := him
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.mapQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hq
  obtain ⟨y, -, hy⟩ := hac _ hq (by simp [hc, show d (d e) = 0 from LinearMap.congr_fun hd e])
  exact ⟨e - y, by rw [map_sub, hy, sub_sub_cancel]⟩

/-- If a subcomplex is acyclic, every cycle of the quotient is the class of a cycle. -/
theorem quotient_surjective (hd : d ∘ₗ d = 0) (hK : K ≤ K.comap d)
    (hac : ∀ x ∈ K, d x = 0 → ∃ y ∈ K, d y = x) {q : M ⧸ K}
    (hq : K.mapQ K d hK q = 0) : ∃ c, d c = 0 ∧ K.mkQ c = q := by
  obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨y, hyK, hy⟩ := hac _ hq (LinearMap.congr_fun hd e)
  refine ⟨e - y, by rw [map_sub, hy, sub_self], ?_⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
  simpa using hyK

/-- If the quotient by a subcomplex is acyclic, a cycle of the subcomplex that bounds in the
whole complex bounds in the subcomplex. -/
theorem inclusion_injective (hd : d ∘ₗ d = 0)
    (hac : ∀ c, d c ∈ K → ∃ e, c - d e ∈ K) {x : M} (hx : x ∈ K)
    (him : x ∈ LinearMap.range d) : ∃ y ∈ K, d y = x := by
  obtain ⟨c, rfl⟩ := him
  obtain ⟨e, he⟩ := hac c hx
  exact ⟨c - d e, he, by
    rw [map_sub, show d (d e) = 0 from LinearMap.congr_fun hd e, sub_zero]⟩

/-- If the quotient by a subcomplex is acyclic, every cycle is homologous to a cycle of the
subcomplex. -/
theorem inclusion_surjective (hd : d ∘ₗ d = 0)
    (hac : ∀ c, d c ∈ K → ∃ e, c - d e ∈ K) {c : M} (hc : d c = 0) :
    ∃ x ∈ K, d x = 0 ∧ c - x ∈ LinearMap.range d := by
  obtain ⟨e, he⟩ := hac c (by rw [hc]; exact zero_mem K)
  refine ⟨c - d e, he, ?_, ?_⟩
  · rw [map_sub, hc, show d (d e) = 0 from LinearMap.congr_fun hd e, sub_zero]
  · simp

end Subcomplex

end FloerAnalysis.Truncation

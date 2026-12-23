import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.CharacteristicPrimes

/-!
# A criterion for points outside the characteristic variety

A point lies outside the characteristic variety of a module if and only if every element is
annihilated by an operator whose symbol does not vanish there.

## Main result

* `DifferentialFrame.notMem_characteristicPrimes_iff`
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R D : Type*} [CommRing R] [Ring D] {n : ℕ} {Φ : DifferentialFrame R D n}
  {M : Type*} [AddCommGroup M] [Module D M]

/-- Characteristic varieties contain all specialisations of their points. -/
theorem mem_characteristicPrimes_of_le {p q : PrimeSpectrum (MvPolynomial (Fin n) R)} (hpq : p ≤ q)
    (hp : p ∈ Φ.characteristicPrimes M) : q ∈ Φ.characteristicPrimes M := by
  obtain ⟨S, G, hG, h⟩ := hp
  exact ⟨S, G, hG, h.trans hpq⟩

/-- **Points outside the characteristic variety**: every element is annihilated by an operator
whose symbol does not vanish there. -/
theorem notMem_characteristicPrimes_iff {θ : PrimeSpectrum (MvPolynomial (Fin n) R)} :
    θ ∉ Φ.characteristicPrimes M ↔
      ∀ x : M, ∃ a, ∃ P ∈ Φ.orderLT (a + 1), Φ.symbol a P ∉ θ.asIdeal ∧ P • x = 0 := by
  constructor
  · intro h x
    have hs : Submodule.span D (({⟨x, Submodule.mem_span_singleton_self x⟩} :
        Finset (Submodule.span D {x})) : Set (Submodule.span D {x})) = ⊤ := by
      rw [Finset.coe_singleton, eq_top_iff]
      rintro ⟨y, hy⟩ -
      obtain ⟨P, rfl⟩ := Submodule.mem_span_singleton.1 hy
      exact Submodule.mem_span_singleton.2 ⟨P, rfl⟩
    have hG := spanFiltration_isGood (Φ := Φ) _ hs
    set G := Φ.spanFiltration _ hs
    have h1 : ¬ Module.annihilator (MvPolynomial (Fin n) R) G.Gr ≤ θ.asIdeal :=
      fun h1 => h ⟨_, G, hG, h1⟩
    obtain ⟨s, hs1, hs2⟩ := Set.not_subset.1 h1
    obtain ⟨a, ha⟩ : ∃ a, homogeneousComponent a s ∉ θ.asIdeal := by
      by_contra! hc
      exact hs2 (by rw [← sum_homogeneousComponent s]; exact sum_mem fun a _ => hc a)
    have h2 := (G.mem_annihilator_iff (homogeneousComponent_isHomogeneous a s)).1
      (G.homogeneousComponent_mem_annihilator hs1 a) 0 ⟨x, Submodule.mem_span_singleton_self x⟩
      (AddSubgroup.subset_closure ⟨1, Φ.one_mem_orderLT, _, Finset.mem_coe.2
        (Finset.mem_singleton_self _), (one_smul _ _).symm⟩)
    obtain ⟨Q, hQ, hQx⟩ : ∃ Q ∈ Φ.orderLT a, Φ.nf (homogeneousComponent a s) • x = Q • x := by
      have h3 : ∀ y ∈ G.level a, ∃ Q ∈ Φ.orderLT a, (y : M) = Q • x := by
        intro y hy
        induction hy using AddSubgroup.closure_induction with
        | mem y hy =>
          obtain ⟨P, hP, g, hg, rfl⟩ := hy
          rw [Finset.mem_singleton.1 (Finset.mem_coe.1 hg)]
          exact ⟨P, hP, rfl⟩
        | zero => exact ⟨0, zero_mem _, (zero_smul _ _).symm⟩
        | add y z _ _ hy hz =>
          obtain ⟨P, hP, hy⟩ := hy
          obtain ⟨Q, hQ, hz⟩ := hz
          exact ⟨P + Q, add_mem hP hQ, by rw [add_smul, ← hy, ← hz]; rfl⟩
        | neg y _ hy =>
          obtain ⟨P, hP, hy⟩ := hy
          exact ⟨-P, neg_mem hP, by rw [neg_smul, ← hy]; rfl⟩
      exact h3 _ h2
    refine ⟨a, Φ.nf (homogeneousComponent a s) - Q, sub_mem (Φ.nf_mem_orderLT
      (isHomogeneous_mem_polyLT (homogeneousComponent_isHomogeneous a s)))
        (Φ.orderLT_mono a.le_succ hQ), ?_, by rw [sub_smul, hQx, sub_self]⟩
    rwa [map_sub, Φ.symbol_eq_zero hQ, sub_zero,
      Φ.symbol_nf (homogeneousComponent_isHomogeneous a s)]
  · rintro h ⟨S, G, hG, hθ⟩
    have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
    have h1 : ∀ y : G.Gr, ∃ s ∉ θ.asIdeal, s • y = 0 := by
      intro y
      induction y using G.gr_induction with
      | zero => exact ⟨1, θ.asIdeal.ne_top_iff_one.1 θ.2.ne_top, smul_zero _⟩
      | add y z hy hz =>
        obtain ⟨s, hs, hy⟩ := hy
        obtain ⟨t, ht, hz⟩ := hz
        exact ⟨s * t, θ.2.mul_notMem hs ht, by
          rw [smul_add, mul_comm s t, mul_smul, hy, smul_zero, mul_comm t s, mul_smul, hz,
            smul_zero, add_zero]⟩
      | cls j x =>
        obtain ⟨a, P, hP, hPθ, hPx⟩ := h (x : S)
        exact ⟨_, hPθ, by
          rw [G.symbol_smul_cls hP, G.cls_eq_zero_iff]
          change P • (x : S) ∈ G.level (a + j)
          rw [show P • (x : S) = 0 from Subtype.ext hPx]
          exact zero_mem _⟩
    have h2 : θ ∈ Module.support (MvPolynomial (Fin n) R) G.Gr := by
      rwa [Module.support_eq_zeroLocus]
    obtain ⟨y, hy⟩ := Module.mem_support_iff_exists_annihilator.1 h2
    obtain ⟨s, hs, hsy⟩ := h1 y
    exact hs (hy ((Submodule.mem_annihilator_span_singleton y s).2 hsy))

end DifferentialFrame

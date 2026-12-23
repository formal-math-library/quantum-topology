import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.FiniteClasses
import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.GenericPoints

/-!
# Bundles with the same good halves form finitely many classes

Fix a bundle with `n` sections and `n - 1` points at which exactly one of them vanishes. A bundle
of the same degree that is good wherever the first is has a section vanishing at those points and
otherwise only at zeros of that section, so it is one of finitely many. Hence the evaluation
determinants have finite fibres.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.exists_finite_classes_of_good`.
* `exists_finite_classes_of_splitSections`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve.Bundle

variable {k : Type u} [Field k] [IsAlgClosed k] {C : TwoChartCurve k}

/-- The bundles of the same degree that are good on every set on which `L` is good form finitely
many isomorphism classes. -/
theorem exists_finite_classes_of_good {n : ℕ} {L : C.Bundle k} (hn : L.euler = n)
    (hgn : (trivial C k).h1 + 1 ≤ n) :
    ∃ S : Set (C.Bundle k), S.Finite ∧ ∀ L' : C.Bundle k, L'.euler = n →
      (∀ F : Finset (C.A →ₐ[k] k), F.card = n →
        L.vanishingSections F = ⊥ → L'.vanishingSections F = ⊥) →
      ∃ G ∈ S, Nonempty (Iso L' G) := by
  classical
  obtain ⟨P, hP, -, hdim⟩ := L.exists_finrank_vanishingSections hn hgn Set.finite_empty (n - 1)
    (by omega)
  have hne : L.vanishingSections P ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hdim
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hys := (mem_vanishingSections L).1 hy
  have hspan : ∀ z ∈ L.vanishingSections P, ∃ c : k, c • y = z := fun z hz ↦ by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (by omega : Module.finrank k
      (L.vanishingSections P) = 1) (x := (⟨y, hy⟩ : L.vanishingSections P))
      (fun h ↦ hy0 (congrArg Subtype.val h)) ⟨z, hz⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨S, hS, hSL⟩ := exists_finite_classes (L.finite_setOf_mem_vanishingAt hys.1 hy0)
    ((n : ℤ) - (trivial C k).euler).toNat
  refine ⟨S, hS, fun L' hn' hgood ↦ ?_⟩
  obtain ⟨N, f, hf, heul, hsec, -⟩ := exists_subbundle_vanishing L' P
  have hN : N.sections ≠ ⊥ := fun h ↦ by
    have := N.euler_eq
    have := sections_eq_bot_iff.1 h
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hy' : f.map x ∈ L'.vanishingSections P := by
    have := Submodule.mem_map_of_mem (f := f.map.restrictScalars k) hx
    rwa [hsec] at this
  have hy'0 : f.map x ≠ 0 := fun h ↦ hx0 (hf (h.trans (map_zero f.map).symm))
  have hys' := (mem_vanishingSections L').1 hy'
  refine hSL L' ?_ _ hys'.1 hy'0 fun e he ↦ ?_
  · have h0 : L'.h0 ≠ 0 := fun h ↦ hy'0 (by
      rw [← Submodule.mem_bot (R := k), ← sections_eq_bot_iff.2 h]
      exact hys'.1)
    have := euler_trivial_le h0
    omega
  by_cases heP : e ∈ P
  · exact hys.2 e heP
  have hbad : L.vanishingSections (insert e P) ≠ ⊥ := fun h ↦ by
    have h' := hgood (insert e P) (by rw [Finset.card_insert_of_notMem heP, hP]; omega) h
    have hmem : f.map x ∈ L'.vanishingSections (insert e P) :=
      (mem_vanishingSections L').2 ⟨hys'.1,
        fun g hg ↦ (Finset.mem_insert.1 hg).elim (fun hge ↦ hge ▸ he) (hys'.2 g)⟩
    rw [h', Submodule.mem_bot] at hmem
    exact hy'0 hmem
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbad
  rw [mem_vanishingSections] at hz
  obtain ⟨c, rfl⟩ := hspan z ((mem_vanishingSections L).2
    ⟨hz.1, fun g hg ↦ hz.2 g (Finset.mem_insert_of_mem hg)⟩)
  have hc : c ≠ 0 := fun h ↦ hz0 (by rw [h, zero_smul])
  show y ∈ L.vanishingAt e
  have hmul := Submodule.smul_mem _ c⁻¹ (hz.2 e (Finset.mem_insert_self e P))
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmul

/-- The bundles of the same degree whose split evaluations are bijective wherever those of `L` are
form finitely many isomorphism classes. -/
theorem exists_finite_classes_of_splitSections [DecidableEq (C.A →ₐ[k] k)] {n : ℕ}
    {L : C.Bundle k} (hn : L.euler = n) (hgn : (trivial C k).h1 + 1 ≤ n) :
    ∃ S : Set (C.Bundle k), S.Finite ∧ ∀ L' : C.Bundle k, L'.euler = n →
      (∀ (P : Finset (C.A →ₐ[k] k)) (s : Finset P), P.card = 2 * n →
        Function.Bijective (L.splitSections P s) → Function.Bijective (L'.splitSections P s)) →
      ∃ G ∈ S, Nonempty (Iso L' G) := by
  obtain ⟨S, hS, hSL⟩ := exists_finite_classes_of_good hn hgn
  refine ⟨S, hS, fun L' hn' hbij ↦ hSL L' hn' fun F hF hgood ↦ ?_⟩
  have h0 : ∀ M : C.Bundle k, M.euler = n → M.h0 = n := fun M hM ↦ by
    have h := M.euler_eq
    rw [h1_eq_zero_of_lt_euler (L := M) (by omega), hM] at h
    omega
  obtain ⟨G, hG, hGF, hdim⟩ := L.exists_finrank_vanishingSections hn hgn F.finite_toSet n le_rfl
  have hG0 : L.vanishingSections G = ⊥ := by
    have := L.finite_vanishingSections G
    rw [← Submodule.finrank_eq_zero (R := k), hdim, Nat.sub_self]
  let P := F ∪ G
  have hP : P.card = 2 * n := by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_right.2 fun e he ↦ Finset.mem_coe.not.1 (hGF e he)), hF, hG]
    omega
  let s : Finset P := Finset.univ.filter fun c ↦ c.1 ∈ F
  have hs : s.map (Function.Embedding.subtype _) = F := by
    ext e
    simp only [s, P, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    exact ⟨fun ⟨c, hc, h⟩ ↦ h ▸ hc, fun h ↦ ⟨⟨e, Finset.mem_union_left G h⟩, h, rfl⟩⟩
  have hs' : sᶜ.map (Function.Embedding.subtype _) = G := by
    ext e
    simp only [s, P, Finset.mem_map, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coe_subtype]
    refine ⟨fun ⟨c, hc, h⟩ ↦ ?_, fun h ↦ ⟨⟨e, Finset.mem_union_right F h⟩, hGF e h, rfl⟩⟩
    exact h ▸ (Finset.mem_union.1 c.2).resolve_left hc
  have hL := (L.bijective_splitSections_iff (P := P) (by rw [h0 L hn, hP]) s).2
    ⟨by rw [hs]; exact hgood, by rw [hs']; exact hG0⟩
  have h := ((L'.bijective_splitSections_iff (P := P) (by rw [h0 L' hn', hP]) s).1
    (hbij P s hP hL)).1
  rwa [hs] at h

end ClassicalLanglands.Picard.TwoChartCurve.Bundle

import Canon.Bridge.Proofs.Export.FiniteType.InsertionTransfer
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClassMoves

/-!
# The filtration by Y-graphs spanned by insertions in framed braid closures

Over the notions of this library, the step `d` of the filtration by Y-graphs is the span of the
alternating sums of the surgeries on the framed closures of a braid on at least three strands with
sets of conjugates of the Borromean commutator inserted.

## Main results

* `Export.yFiltration_eq_span_surgeryInsertionSums`
-/

noncomputable section

open scoped Manifold commutatorElement

namespace Export

open Canon (HomologySphereClass)
open Canon.BraidGroup (IsClosureClass borromeanBraid)

/-- The alternating sums of surgeries on framed closures with inserted conjugates of the
Borromean commutator. -/
def surgeryInsertionSums (d : ℕ) : Set (Manifold3.HomologySphereClass →₀ ℚ) :=
  {x | ∃ (n : ℕ) (h₀ : 0 < n - 1) (h₁ : 1 < n - 1) (φ : Fin n → ℤ) (β : Braid.BraidGroup n)
    (g : Fin d → Braid.BraidGroup n) (W : Finset (Fin d) → BordismB.ClosedOrientedManifold 3)
    (hW : ∀ S, Manifold3.IsIntegralHomologySphere (𝓡 3) (W S).carrier),
    (∀ S, ∃ (m : ℕ) (a : Fin n → Fin m)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      (IsBraidClosureThrough (β * keptProd (fun i => g i *
          ⁅Braid.BraidGroup.σ (⟨0, h₀⟩ : Fin (n - 1)) ^ 2, Braid.BraidGroup.σ ⟨1, h₁⟩ ^ 2⁆ *
          (g i)⁻¹) S) a L.toLink ∧
        ∀ p, L.framing (a p) = φ p) ∧ Kirby.IsSurgery L (W S).carrier (W S).orientation) ∧
    x = ∑ S : Finset (Fin d),
      (-1 : ℚ) ^ S.card • Finsupp.single (Manifold3.HomologySphereClass.mk (W S) (hW S)) 1}

variable {d : ℕ}

/-- The sums go to presented sums. -/
theorem lmapDomain_mem_presentedInsertionSums {x : Manifold3.HomologySphereClass →₀ ℚ}
    (hx : x ∈ surgeryInsertionSums d) :
    Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv x ∈
      presentedInsertionSums d := by
  obtain ⟨n, h₀, h₁, φ, β, g, W, hW, h, rfl⟩ := hx
  obtain ⟨c, hc, e⟩ := lmapDomain_surgerySum _ W hW h
  refine ⟨n, φ, Bridge.Braid.groupEquiv n β, fun i => Bridge.Braid.groupEquiv n (g i), c,
    fun S => ?_, e⟩
  have := hc S
  rw [map_mul, groupEquiv_keptProd] at this
  simp only [map_mul, map_inv, groupEquiv_borromean h₀ h₁] at this
  exact this

/-- A presented sum on at least three strands comes from surgeries on framed closures. -/
theorem presentedSum_mem_map_span {n : ℕ} (hn : 3 ≤ n) {φ : Fin n → ℤ}
    {β : Canon.BraidGroup n} {g : Fin d → Canon.BraidGroup n}
    {c : Finset (Fin d) → HomologySphereClass}
    (hc : ∀ S, IsClosureClass (β * keptProd (fun i => g i * borromeanBraid n * (g i)⁻¹) S) φ
      (c S)) :
    ∑ S : Finset (Fin d), (-1 : ℚ) ^ S.card • Finsupp.single (c S) 1 ∈
      (Submodule.span ℚ (surgeryInsertionSums d)).map
        (Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv) := by
  have h₀ : 0 < n - 1 := by omega
  have h₁ : 1 < n - 1 := by omega
  obtain ⟨β', rfl⟩ := (Bridge.Braid.groupEquiv n).surjective β
  choose g' hg' using fun i => (Bridge.Braid.groupEquiv n).surjective (g i)
  obtain rfl : g = fun i => Bridge.Braid.groupEquiv n (g' i) := funext fun i => (hg' i).symm
  obtain ⟨W, hW, h, e⟩ := exists_surgeryFamily (φ := φ)
    (γ := fun S => β' * keptProd (fun i => g' i *
      ⁅Braid.BraidGroup.σ (⟨0, h₀⟩ : Fin (n - 1)) ^ 2, Braid.BraidGroup.σ ⟨1, h₁⟩ ^ 2⁆ *
      (g' i)⁻¹) S) (c := c) fun S => by
    rw [map_mul, groupEquiv_keptProd]
    simp only [map_mul, map_inv, groupEquiv_borromean h₀ h₁]
    exact hc S
  exact ⟨_, Submodule.subset_span ⟨n, h₀, h₁, φ, β', g', W, hW, h, rfl⟩, e⟩

/-- **The step `d` is spanned by insertions in framed braid closures.** -/
theorem yFiltration_eq_span_surgeryInsertionSums (d : ℕ) :
    Manifold3.yFiltration ℚ d = Submodule.span ℚ (surgeryInsertionSums d) := by
  refine Submodule.map_injective_of_injective
    (f := Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv)
    (Finsupp.mapDomain_injective Manifold3.HomologySphereClass.otherEquiv.injective) ?_
  rw [map_yFiltration_eq_span_presentedInsertionSums]
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨n, φ, β, g, c, hc, rfl⟩
    rcases le_or_gt 3 n with hn | hn
    · exact presentedSum_mem_map_span hn hc
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · obtain ⟨β', hβ'⟩ : ∃ β', Canon.BraidGroup.inclusion (n + 2).le_succ
          (Canon.BraidGroup.inclusion (n + 1).le_succ
            (Canon.BraidGroup.inclusion n.le_succ β)) = β' := ⟨_, rfl⟩
      refine presentedSum_mem_map_span (n := n + 2 + 1) (by omega)
        (φ := Fin.snoc (Fin.snoc (Fin.snoc φ 1) 1) 1) (β := β') (g := fun i => i.elim0)
        (c := c) fun S => ?_
      have h := hc S
      simp only [keptProd, List.ofFn_zero, List.prod_nil, mul_one] at h ⊢
      rwa [← hβ', Canon.BraidGroup.isClosureClass_inclusion (Or.inl rfl),
        Canon.BraidGroup.isClosureClass_inclusion (Or.inl rfl),
        Canon.BraidGroup.isClosureClass_inclusion (Or.inl rfl)]
    · have hb : borromeanBraid n = 1 := by
        rw [borromeanBraid, Canon.BraidGroup.natGen, Canon.BraidGroup.natGen,
          dif_neg (show ¬ 1 < n - 1 by omega)]
        simp [commutatorElement_def]
      have hk : ∀ S, keptProd (fun i => g i * borromeanBraid n * (g i)⁻¹) S = 1 := fun S =>
        List.prod_eq_one fun x hx => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
          simp [hb]
      have hcS : ∀ S, c S = c ∅ := fun S => by
        have h := hc S
        have h' := hc ∅
        rw [hk] at h h'
        exact h.unique h'
      have hz : ∑ S : Finset (Fin d), (-1 : ℤ) ^ S.card = 0 := by
        have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
        rw [← Finset.powerset_univ, Finset.sum_powerset_neg_one_pow_card_of_nonempty
          Finset.univ_nonempty]
      simp only [hcS, ← Finset.sum_smul]
      rw [show ∑ S : Finset (Fin d), (-1 : ℚ) ^ S.card = 0 by exact_mod_cast hz, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.map_span]
    exact Submodule.span_mono (by
      rintro _ ⟨x, hx, rfl⟩
      exact lmapDomain_mem_presentedInsertionSums hx)

end Export

/-
A Heegaard splitting is a two-sided splitting.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold3.HeegaardPieces
import Canon.Lemmas.TopManifold.GlueCobordism
import Canon.Manifold3.OrientedRegluing

/-!
# Heegaard splittings are two-sided

Collars of the splitting surface in the two pieces fit together to a bicollar.

## Main results

* `FiniteTypeFoundations.Regluing.isTwoSidedSplitting`: the splitting is two-sided.
* `FiniteTypeFoundations.Regluing.exists_surface_chart`: the surface is locally a plane.
-/

open Set Topology TopManifold
open scoped NNReal

namespace FiniteTypeFoundations.Regluing

variable {M : Type} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The splitting surface of a Heegaard splitting is locally a plane. -/
theorem exists_surface_chart (h : Manifold3.IsHeegaardSplitting g H₁ H₂) (y : ↥(H₁ ∩ H₂)) :
    ∃ φ : OpenPartialHomeomorph ↥(H₁ ∩ H₂) (EuclideanSpace ℝ (Fin 2)), y ∈ φ.source := by
  have hmem : ∀ a : H₁, a ∈ boundary 3 H₁ ↔ (a : M) ∈ H₂ := fun a => by
    rw [h.boundary_fst]; rfl
  let i : ↥(H₁ ∩ H₂) ≃ₜ boundary 3 H₁ :=
    { toFun := fun x => ⟨⟨x, x.2.1⟩, (hmem _).2 x.2.2⟩
      invFun := fun a => ⟨a.1, a.1.2, (hmem _).1 a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨Ψ, hΨ⟩ := exists_chart_boundary (n := 2) (i y)
  exact ⟨i.toOpenPartialHomeomorph.trans Ψ, by simp [hΨ]⟩

/-- The surface of a Heegaard splitting has a collar in the first piece, meeting the second
piece only in its bottom. -/
private theorem exists_collar (h : Manifold3.IsHeegaardSplitting g H₁ H₂) :
    ∃ c : C(ℝ≥0 × ↥(H₁ ∩ H₂), M), Function.Injective c ∧ (∀ p, c p ∈ H₁) ∧
      (∀ y, c (0, y) = y) ∧ ∀ p, c p ∈ H₂ → p.1 = 0 := by
  have : CompactSpace H₁ := isCompact_iff_compactSpace.1 h.isCompact_fst
  obtain ⟨c, hc, hc0, hcb⟩ := exists_collar_of_isEmbedding (n := 2)
    h.isTopologicalManifold_fst (exists_surface_chart h)
    (j₀ := fun x : ↥(H₁ ∩ H₂) => (⟨x, x.2.1⟩ : H₁))
    (IsEmbedding.inclusion (inter_subset_left : H₁ ∩ H₂ ⊆ H₁))
    (by rintro _ ⟨x, rfl⟩; rw [h.boundary_fst]; exact x.2.2)
  refine ⟨⟨fun p => c p, continuous_subtype_val.comp c.continuous⟩,
    Subtype.val_injective.comp hc.injective, fun p => (c p).2,
    fun y => congrArg Subtype.val (hc0 y), fun p hp => hcb p ?_⟩
  rw [h.boundary_fst]
  exact hp

/-- **A Heegaard splitting is two-sided**: two collars of the surface give a bicollar. -/
theorem isTwoSidedSplitting (h : Manifold3.IsHeegaardSplitting g H₁ H₂) :
    Manifold3.IsTwoSidedSplitting H₁ H₂ := by
  classical
  obtain ⟨c₁, hi₁, hm₁, h0₁, hb₁⟩ := exists_collar h
  obtain ⟨c₂', hi₂', hm₂', h0₂', hb₂'⟩ := exists_collar h.symm
  let s : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₂ ∩ H₁) := Homeomorph.setCongr (inter_comm H₁ H₂)
  let c₂ : ℝ≥0 × ↥(H₁ ∩ H₂) → M := fun p => c₂' (p.1, s p.2)
  have h0₂ : ∀ y, c₂ (0, y) = y := fun y => (h0₂' _).trans rfl
  let c : ↥(H₁ ∩ H₂) × ℝ → M := fun p =>
    if p.2 ≤ 0 then c₁ (Real.toNNReal (-p.2), p.1) else c₂ (Real.toNNReal p.2, p.1)
  have hneg : ∀ {x t}, t ≤ 0 → c (x, t) = c₁ (Real.toNNReal (-t), x) := fun {x t} ht => if_pos ht
  have hpos : ∀ {x t}, 0 < t → c (x, t) = c₂ (Real.toNNReal t, x) := fun {x t} ht =>
    if_neg (not_le.2 ht)
  have hfst : ∀ x t, c (x, t) ∈ H₁ ↔ t ≤ 0 := fun x t => by
    refine ⟨fun hc => ?_, fun ht => by rw [hneg ht]; exact hm₁ _⟩
    by_contra ht
    rw [hpos (not_le.1 ht)] at hc
    exact ht (Real.toNNReal_eq_zero.1 (hb₂' _ hc))
  have hsnd : ∀ x t, c (x, t) ∈ H₂ ↔ 0 ≤ t := fun x t => by
    refine ⟨fun hc => ?_, fun ht => ?_⟩
    · by_contra ht
      rw [hneg (not_le.1 ht).le] at hc
      exact ht (neg_nonpos.1 (Real.toNNReal_eq_zero.1 (hb₁ _ hc)))
    · rcases ht.eq_or_lt with rfl | ht
      · rw [hneg le_rfl, neg_zero, Real.toNNReal_zero, h0₁]
        exact x.2.2
      · rw [hpos ht]
        exact hm₂' _
  have hcont : Continuous c := by
    refine continuous_if_le continuous_snd continuous_const (c₁.continuous.comp ?_).continuousOn
      (Continuous.continuousOn ?_) fun p hp => ?_
    · exact (continuous_real_toNNReal.comp continuous_snd.neg).prodMk continuous_fst
    · exact c₂'.continuous.comp ((continuous_real_toNNReal.comp continuous_snd).prodMk
        (s.continuous.comp continuous_fst))
    · rw [hp, neg_zero, Real.toNNReal_zero]
      exact (h0₁ _).trans (h0₂ _).symm
  have hinj : Function.Injective c := by
    rintro ⟨x, t⟩ ⟨y, u⟩ e
    have h1 : t ≤ 0 ↔ u ≤ 0 := by rw [← hfst x t, ← hfst y u, e]
    by_cases ht : t ≤ 0
    · rw [hneg ht, hneg (h1.1 ht)] at e
      obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 (hi₁ e)
      rw [Real.toNNReal_eq_toNNReal_iff (neg_nonneg.2 ht) (neg_nonneg.2 (h1.1 ht))] at e1
      rw [neg_inj.1 e1]
    · have ht' := not_le.1 ht
      have hu' := not_le.1 (mt h1.2 ht)
      rw [hpos ht', hpos hu'] at e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hi₂' e)
      rw [Real.toNNReal_eq_toNNReal_iff ht'.le hu'.le] at e1
      exact Prod.ext (s.injective e2) e1
  refine ⟨h.isClosed_fst, h.isClosed_snd, h.union_eq_univ,
    h.isCompact_fst.inter_right h.isClosed_snd, c,
    IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj ?_,
    fun x => ⟨?_, fun t => ⟨hfst x t, hsnd x t⟩⟩⟩
  · refine Brouwer.isOpenMap_of_continuous_of_injective
      (E := EuclideanSpace ℝ (Fin 2) × ℝ) (F := EuclideanSpace ℝ (Fin 3)) (ι := id)
      (by simp) continuous_id Function.injective_id (fun p => ?_) h.exists_chart hcont hinj
    obtain ⟨φ, hφ⟩ := exists_surface_chart h p.1
    exact ⟨φ.prod (OpenPartialHomeomorph.refl ℝ), by simp [hφ]⟩
  · rw [hneg le_rfl, neg_zero, Real.toNNReal_zero, h0₁]

end FiniteTypeFoundations.Regluing

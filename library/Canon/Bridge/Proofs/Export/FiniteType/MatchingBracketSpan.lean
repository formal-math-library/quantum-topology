import Canon.Bridge.Proofs.Export.FiniteType.InsertionFiltration
import Canon.Bridge.Proofs.Export.FiniteType.InsertionSpanReviewed
import Canon.Bridge.Proofs.Export.FiniteType.MatchingTransfer
import Canon.Export.FiniteType.MatchingBracket
import Canon.Lemmas.Export.FiniteType.ClaspChains
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.AbelianLinking

/-!
# Insertion brackets and brackets of matchings span the filtration by Y-graphs

Insertion brackets span each step of the filtration; every matching has brackets, each congruent
up to a sign to the older configuration of the matching, so they span each graded piece.

## Main results

* `Export.span_isInsertionBracket_eq`
* `Export.exists_isMatchingBracket`
* `Export.mem_yFiltration_of_isMatchingBracket`
* `Export.yFiltration_eq_span_image_sup`
-/

noncomputable section

namespace Export

open Canon.BraidGroup (SlotLabel slotExtension pureSeries tripleBox)

variable {d v : ℕ}

/-- The insertion brackets are the sums of surgeries with inserted commutators. -/
theorem setOf_isInsertionBracket_eq (d : ℕ) :
    {x | IsInsertionBracket d x} = surgeryInsertionSums d := by
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨n, hn, φ, β, g, W, hW, h, e⟩
    exact ⟨n, by omega, by omega, φ, β, g, W, hW, h, e⟩
  · rintro ⟨n, h₀, h₁, φ, β, g, W, hW, h, e⟩
    exact ⟨n, by omega, φ, β, g, W, hW, h, e⟩

/-- **The insertion brackets of degree `d` span the step `d`.** -/
theorem span_isInsertionBracket_eq (d : ℕ) :
    Submodule.span ℚ {x | IsInsertionBracket d x} = Manifold3.yFiltration ℚ d := by
  rw [setOf_isInsertionBracket_eq, yFiltration_eq_span_surgeryInsertionSums]

/-- The conjugates of a matching in the older part of the library are the boxes modulo weight two. -/
theorem groupEquiv_conj_borromean_mem {N : ℕ}
    (e : (Fin v × Fin 3) ⊕ (Fin v × Fin 3) ≃ Fin N) (g : Fin v → Braid.BraidGroup N)
    (hg : ∀ (i : Fin v) (k : Fin 3), Braid.BraidGroup.toPerm N (g i)
      ⟨k, k.2.trans_le (IsMatchingBracket.three_le e i)⟩ = e (.inr (i, k))) (i : Fin v) :
    Bridge.Braid.groupEquiv N (g i *
        IsInsertionBracket.borromeanBraid (IsMatchingBracket.three_le e i) * (g i)⁻¹) *
      (tripleBox (e (.inr (i, 0))) (e (.inr (i, 1))) (e (.inr (i, 2))))⁻¹ ∈ pureSeries N 2 := by
  have hN := IsMatchingBracket.three_le e i
  rw [map_mul, map_mul, map_inv, IsInsertionBracket.borromeanBraid,
    groupEquiv_borromean (by omega) (by omega)]
  refine conj_borromeanBraid_mul_inv_mem_turn hN (t := fun k => e (.inr (i, k)))
    (fun a b h => by simpa using h) 0 fun k => ?_
  rw [Braid.toPerm_groupEquiv]
  simpa using hg i k

/-- The conjugates of a matching are commutators of pure braids. -/
theorem groupEquiv_conj_borromean_mem_one {N : ℕ}
    (e : (Fin v × Fin 3) ⊕ (Fin v × Fin 3) ≃ Fin N) (g : Fin v → Braid.BraidGroup N)
    (hg : ∀ (i : Fin v) (k : Fin 3), Braid.BraidGroup.toPerm N (g i)
      ⟨k, k.2.trans_le (IsMatchingBracket.three_le e i)⟩ = e (.inr (i, k))) (i : Fin v) :
    Bridge.Braid.groupEquiv N (g i *
        IsInsertionBracket.borromeanBraid (IsMatchingBracket.three_le e i) * (g i)⁻¹) ∈
      pureSeries N 1 := by
  have h := mul_mem
    (Canon.BraidGroup.pureSeries_antitone _ one_le_two (groupEquiv_conj_borromean_mem e g hg i))
    (Canon.BraidGroup.tripleBox_mem (e (.inr (i, 0))) (e (.inr (i, 1))) (e (.inr (i, 2))))
  rwa [inv_mul_cancel_right] at h

/-- A bracket of a matching is, modulo the next step, a sign times the configuration. -/
theorem mk_lmapDomain_of_isMatchingBracket {τ : Equiv.Perm (Fin v × Fin 3)}
    (hτ : τ ∈ slotMatchings v) {x : Manifold3.HomologySphereClass →₀ ℚ}
    (h : IsMatchingBracket τ x) :
    (Submodule.Quotient.mk
        (Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv x) :
          Canon.BraidGroup.YGraphQuotient v) = (-1 : ℚ) ^ v • Canon.BraidGroup.matchingValue τ := by
  obtain ⟨N, e, g, hr, hl, hg, W, hW, hS, rfl⟩ := h
  have hβ := IsMatchingBracket.toPerm_chainBraid (τ := τ) (e := e)
  have hll := IsMatchingBracket.crossingCount_leaf_leaf hr hl
  have hrl := IsMatchingBracket.crossingCount_ring_leaf (τ := τ) hr
  have hrr := IsMatchingBracket.crossingCount_ring_ring (τ := τ) (e := e)
  obtain ⟨f, hf⟩ := isSlotRealisation_groupEquiv (τ := τ) (β := IsMatchingBracket.chainBraid τ e) hβ
    (fun s => e (.inl s)) (fun s => e (.inr s)) e (fun _ => rfl) (fun _ => rfl)
    (fun s t _ => hll s t) hrl fun s t _ => hrr s t
  obtain ⟨c, hc, hsum⟩ := lmapDomain_surgerySum _ W hW hS
  rw [hsum]
  refine (presentedSum_matching_mk insertion_respectsWeight hτ.1 hf
    (groupEquiv_conj_borromean_mem_one e g hg) (groupEquiv_conj_borromean_mem e g hg)
    (fun p => (slotExtension_matchingForm_self hτ.2 (f p)).symm)).2 c fun S => ?_
  rw [← groupEquiv_keptProd, ← map_mul]
  exact hc S

/-- **Every matching has a bracket.** -/
theorem exists_isMatchingBracket {τ : Equiv.Perm (Fin v × Fin 3)} (hτ : τ ∈ slotMatchings v) :
    ∃ x, IsMatchingBracket τ x := by
  classical
  obtain ⟨N, e, hr, hl⟩ := IsMatchingBracket.exists_chains hτ.1 hτ.2
  set β := IsMatchingBracket.chainBraid τ e
  have hperm : ∀ i : Fin v, ∃ g : Braid.BraidGroup N, ∀ k : Fin 3,
      Braid.BraidGroup.toPerm N g ⟨k, k.2.trans_le (IsMatchingBracket.three_le e i)⟩ =
        e (.inr (i, k)) := fun i => by
    obtain ⟨u, hu⟩ := Canon.exists_toPerm_apply (IsMatchingBracket.three_le e i)
      (fun k : Fin 3 => e (.inr (i, k))) fun a b h => by simpa using h
    obtain ⟨g, rfl⟩ := (Bridge.Braid.groupEquiv N).surjective u
    exact ⟨g, fun k => by rw [← hu k, Braid.toPerm_groupEquiv]; rfl⟩
  choose g hg using hperm
  obtain ⟨f, hf⟩ := isSlotRealisation_groupEquiv (τ := τ) (β := β)
    IsMatchingBracket.toPerm_chainBraid
    (fun s => e (.inl s)) (fun s => e (.inr s)) e (fun _ => rfl) (fun _ => rfl)
    (fun s t _ => IsMatchingBracket.crossingCount_leaf_leaf hr hl s t)
    (IsMatchingBracket.crossingCount_ring_leaf hr)
    fun s t _ => IsMatchingBracket.crossingCount_ring_ring s t
  obtain ⟨⟨c, hc⟩, -⟩ := presentedSum_matching_mk insertion_respectsWeight hτ.1 hf
    (groupEquiv_conj_borromean_mem_one e g hg)
    (groupEquiv_conj_borromean_mem e g hg)
    (fun p => (slotExtension_matchingForm_self hτ.2 (f p)).symm)
  obtain ⟨W, hW, hS, -⟩ := exists_surgeryFamily (φ := fun _ => 0)
    (γ := fun S => β * keptProd (fun i => g i *
      IsInsertionBracket.borromeanBraid (IsMatchingBracket.three_le e i) * (g i)⁻¹) S)
    (c := c) fun S => by rw [map_mul, groupEquiv_keptProd]; exact hc S
  exact ⟨_, N, e, g, hr, hl, hg, W, hW, hS, rfl⟩

/-- A bracket of a matching lies in the step of its number of Y-graphs. -/
theorem mem_yFiltration_of_isMatchingBracket {τ : Equiv.Perm (Fin v × Fin 3)}
    {x : Manifold3.HomologySphereClass →₀ ℚ} (h : IsMatchingBracket τ x) :
    x ∈ Manifold3.yFiltration ℚ v := by
  obtain ⟨N, e, g, -, -, -, W, hW, hS, rfl⟩ := h
  set β := IsMatchingBracket.chainBraid τ e
  obtain ⟨c, hc, hsum⟩ := lmapDomain_surgerySum _ W hW hS
  rw [← Submodule.comap_map_eq_of_injective
    (f := Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv)
    (Finsupp.mapDomain_injective Manifold3.HomologySphereClass.otherEquiv.injective)
    (Manifold3.yFiltration ℚ v), Submodule.mem_comap,
    map_yFiltration_eq_span_presentedInsertionSums, hsum]
  refine Submodule.subset_span ⟨N, fun _ => 0, Bridge.Braid.groupEquiv N β,
    fun i => Bridge.Braid.groupEquiv N (g i), c, fun S => ?_, rfl⟩
  have hb : (fun i => Bridge.Braid.groupEquiv N (g i) * Canon.BraidGroup.borromeanBraid N *
      (Bridge.Braid.groupEquiv N (g i))⁻¹) = fun i => Bridge.Braid.groupEquiv N (g i *
        IsInsertionBracket.borromeanBraid (IsMatchingBracket.three_le e i) * (g i)⁻¹) :=
    funext fun i => by
      have := IsMatchingBracket.three_le e i
      rw [map_mul, map_mul, map_inv, IsInsertionBracket.borromeanBraid,
        groupEquiv_borromean (by omega) (by omega)]
  rw [hb, ← groupEquiv_keptProd, ← map_mul]
  exact hc S

/-- **Any choice of brackets of the matchings spans each step modulo the next.** -/
theorem yFiltration_eq_span_image_sup
    {b : Equiv.Perm (Fin v × Fin 3) → Manifold3.HomologySphereClass →₀ ℚ}
    (hb : ∀ τ ∈ slotMatchings v, IsMatchingBracket τ (b τ)) :
    Manifold3.yFiltration ℚ v =
      Submodule.span ℚ (b '' slotMatchings v) ⊔ Manifold3.yFiltration ℚ (v + 1) := by
  refine Submodule.map_injective_of_injective
    (f := Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv)
    (Finsupp.mapDomain_injective Manifold3.HomologySphereClass.otherEquiv.injective) ?_
  rw [map_yFiltration_eq_span_matchings_sup
      (b := fun τ => Finsupp.lmapDomain ℚ ℚ Manifold3.HomologySphereClass.otherEquiv (b τ))
      fun τ hτ => mk_lmapDomain_of_isMatchingBracket hτ (hb τ hτ),
    Submodule.map_sup, Clasper.map_yFiltration_eq, Submodule.map_span, Set.image_image]

end Export

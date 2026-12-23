/-
Tests for brackets of matchings.
-/
import Canon.Export.FiniteType.MatchingBracket
import Canon.Lemmas.Braid.ClosureSurgery
import Canon.Lemmas.Export.FiniteType.ClaspChains
import Canon.Lemmas.Export.FiniteType.ThetaClasping
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Manifold3.FiniteTypeAugmentation

/-!
# Tests for brackets of matchings

The empty matching and that of the theta graph, the permutations that have no bracket, the link with insertion brackets and
the augmentation.
-/

namespace Export.MatchingBracketSanity

open scoped Manifold

open Braid Braid.BraidGroup

/-- The bracket of the empty matching is the class of the 3-sphere. -/
theorem exists_empty :
    IsMatchingBracket (1 : Equiv.Perm (Fin 0 × Fin 3))
      (Finsupp.single (Manifold3.HomologySphereClass.mk
        ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩
        HomologySphere.isIntegralHomologySphere_unitSphere) 1) := by
  refine ⟨0, Equiv.equivOfIsEmpty _ _, fun i => i.elim0, fun s => s.1.elim0,
    fun s => s.1.elim0, fun i => i.elim0,
    fun _ => ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩,
    fun _ => HomologySphere.isIntegralHomologySphere_unitSphere, fun S => ?_, ?_⟩
  · refine ⟨0, fun p => p.elim0,
      ⟨(ClosedBraid.closedBraid ([] : List (Fin (0 - 1) × Bool)) (fun c : Fin 0 => c.elim0)
        fun k => k.elim0).toSphere, fun c => c.elim0⟩,
      ⟨⟨[], fun c => c.elim0, _, ?_, ClosedBraid.isClosedBraidFrom_closedBraid _ _ _,
        Knot.Link.IsotopicB.refl _, fun p => p.elim0⟩, fun p => p.elim0⟩,
      Kirby.isSurgery_sphere_of_fin_zero _⟩
    exact map_one (mk 0)
  · rw [Fintype.sum_subsingleton _ ∅]
    simp

/-- The chains of the theta matching are three rows ring, leaf, leaf, ring of full twists: negative,
positive, negative. -/
theorem chainBraid_theta :
    IsMatchingBracket.chainBraid thetaPairing thetaStrand = mk 12 (FreeGroup.mk thetaWord) := by
  rw [mk_thetaWord, IsMatchingBracket.chainBraid]
  have h : ∀ p : Fin (12 - 1),
      ((∃ s, s(p.val, p.val + 1) =
          s((thetaStrand (.inr s)).val, (thetaStrand (.inl s)).val)) ↔ p.val % 4 = 0 ∨ p.val % 4 = 2) ∧
      ((∃ s, s(p.val, p.val + 1) = s((thetaStrand (.inl s)).val,
          (thetaStrand (.inl (thetaPairing s))).val)) ↔ p.val % 4 = 1) := by decide +kernel
  refine congrArg _ (congrArg List.ofFn (funext fun p => ?_))
  congr 2
  rw [IsMatchingBracket.claspTwist]
  simp only [(h p).1, (h p).2]
  revert p
  decide

/-- Two Y-graphs with their `k`-th leaves clasped have a bracket of that matching. -/
theorem exists_theta : ∃ x, IsMatchingBracket thetaPairing x := by
  obtain ⟨g, W, hW, hg, hS⟩ := exists_thetaClasping
  rw [← chainBraid_theta] at hS
  exact ⟨_, 12, thetaStrand, g, by unfold IsMatchingBracket.Adjacent; decide,
    by unfold IsMatchingBracket.Adjacent; decide, hg, W, hW, hS, rfl⟩

/-- Chains ring, leaf, leaf, ring of Hopf clasps, negative between a ring and its leaf and positive
between the two leaves, are brackets of the matching of the theta graph, whatever the paths of the
insertions at the rings. -/
theorem isMatchingBracket_of_chains {g : Fin 2 → BraidGroup 12}
    (hg : ∀ (i : Fin 2) (k : Fin 3),
      toPerm 12 (g i) ⟨k, by omega⟩ = thetaStrand (.inr (i, k)))
    {x : Manifold3.HomologySphereClass →₀ ℚ}
    (hx : IsInsertionBracket.IsSum (fun _ => 0) (mk 12 (FreeGroup.mk thetaWord))
      (fun i => g i * IsInsertionBracket.borromeanBraid (n := 12) (by omega) * (g i)⁻¹) x) :
    IsMatchingBracket thetaPairing x := by
  rw [← chainBraid_theta] at hx
  exact ⟨12, thetaStrand, g, by unfold IsMatchingBracket.Adjacent; decide,
    by unfold IsMatchingBracket.Adjacent; decide, hg, hx⟩

variable {v : ℕ} {τ : Equiv.Perm (Fin v × Fin 3)} {x : Manifold3.HomologySphereClass →₀ ℚ}

/-- Only permutations without fixed points have brackets. -/
theorem apply_ne (h : IsMatchingBracket τ x) (s : Fin v × Fin 3) : τ s ≠ s := by
  obtain ⟨N, e, g, -, hl, -⟩ := h
  exact IsMatchingBracket.apply_ne_of_adjacent hl s

/-- Only involutions have brackets. -/
theorem involutive (h : IsMatchingBracket τ x) : Function.Involutive τ := by
  obtain ⟨N, e, g, hr, hl, -⟩ := h
  exact IsMatchingBracket.involutive_of_adjacent hr hl

/-- A bracket of a matching has a presentation by a pure braid in which paired leaves have linking
number one, a ring has linking number minus one with its own leaf and no other strands link
(crossing counts are twice these). -/
theorem exists_linking (h : IsMatchingBracket τ x) :
    ∃ (N : ℕ) (e : (Fin v × Fin 3) ⊕ (Fin v × Fin 3) ≃ Fin N) (β : BraidGroup N)
      (b : Fin v → BraidGroup N), toPerm N β = 1 ∧
      (∀ s t, crossingCount β id s(e (.inl s), e (.inl t)) = if τ s = t then 2 else 0) ∧
      (∀ s t, crossingCount β id s(e (.inr s), e (.inl t)) = if s = t then -2 else 0) ∧
      (∀ s t, crossingCount β id s(e (.inr s), e (.inr t)) = 0) ∧
      IsInsertionBracket.IsSum (fun _ => 0) β b x := by
  obtain ⟨N, e, g, hr, hl, -, hsum⟩ := h
  exact ⟨N, e, _, _, IsMatchingBracket.toPerm_chainBraid,
    IsMatchingBracket.crossingCount_leaf_leaf hr hl, IsMatchingBracket.crossingCount_ring_leaf hr,
    IsMatchingBracket.crossingCount_ring_ring, hsum⟩

/-- One Y-graph has no matching: no permutation of three legs has a bracket. -/
theorem not_one (τ : Equiv.Perm (Fin 1 × Fin 3)) (x : Manifold3.HomologySphereClass →₀ ℚ) :
    ¬ IsMatchingBracket τ x := fun h => by
  have h1 := apply_ne h
  have h2 := involutive h
  clear h
  revert h1 h2
  unfold Function.Involutive
  revert τ
  decide

/-- A bracket of a matching of at least one Y-graph is an insertion bracket of that degree. -/
theorem isInsertionBracket (hv : 0 < v) (h : IsMatchingBracket τ x) : IsInsertionBracket v x := by
  obtain ⟨N, e, g, -, -, -, hsum⟩ := h
  exact ⟨N, IsMatchingBracket.three_le e ⟨0, hv⟩, _, _, g, hsum⟩

/-- The coefficients of a bracket of a matching of at least one Y-graph sum to zero. -/
theorem augmentation_eq_zero (hv : 0 < v) (h : IsMatchingBracket τ x) :
    Manifold3.homologySphereAugmentation ℚ x = 0 := by
  obtain ⟨N, e, g, -, -, -, W, hW, -, rfl⟩ := h
  simp only [map_sum, map_smul, Manifold3.homologySphereAugmentation_single, smul_eq_mul, mul_one]
  exact Finset.sum_neg_one_pow_card_fin ℚ hv

end Export.MatchingBracketSanity

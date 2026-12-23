/-
Tests for the maps of Heegaard Floer homology induced by cobordisms.
-/
import Canon.HeegaardFloer.CobordismMap
import Canon.Lemmas.Checks.Cases.CylinderSpinC
import Canon.StatementNotions.MoveMaps.Sanity

/-!
# Tests for `FloerAnalysis.IsCobordismMap`

* The cylinder over a based three-manifold induces the identity of `HF⁺`, for every `Spin^c`
  structure of it that restricts to the given one on both ends; there is such a structure.
* In a Heegaard triple subordinate to a framed link the circles of the third family that frame no
  component are translates of circles of the second; constant loops and the circles of the first
  family do not qualify.
-/

open scoped Manifold ContDiff Polynomial

namespace FloerAnalysis.CobordismMapSanity

open IsCobordismMap Set

variable {X : BasedThreeManifold} {t : X.SpinClass}

/-- Example: the cylinder induces the identity. -/
theorem isCobordismMap_id (n : FloerVertex X .plus t)
    {s : SpinCStructure (BordismB.cylinder X.toClosedOrientedManifold).orientation}
    (hs : HasEnds s t t) :
    IsCobordismMap (BordismB.cylinder X.toClosedOrientedManifold) s
      (LinearMap.id : n.floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup) :=
  .move hs (StatementNotions.isMoveMaps_id n) rfl

/-- The cylinder has a structure with the given restrictions, and so induces the identity. -/
theorem exists_isCobordismMap_id (n : FloerVertex X .plus t) :
    ∃ s : SpinCStructure (BordismB.cylinder X.toClosedOrientedManifold).orientation,
      IsCobordismMap (BordismB.cylinder X.toClosedOrientedManifold) s
        (LinearMap.id : n.floerGroup →ₗ[(ZMod 2)[X]] n.floerGroup) :=
  (Checks.CylinderSpinC.exists_restrictsTo (M := X.toClosedOrientedManifold) t).imp fun _ =>
    isCobordismMap_id n

section Subordinate

variable {S M : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace M] {r d : ℕ} {U : Set M}
  {T : Fin r → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}
  {ι : S → M} {a b c : Fin d → Circle → S} {z : S}

/-- Property: in a triple subordinate to a framed link the `l`-th component has its framing in
`c (σ (m l))`, and every circle of `b` that is none of the meridians `b (m l)` is carried to its
partner in `c` by a homotopy off the basepoint and all other circles of the two families. -/
theorem exists_partners_of_isSubordinate (h : IsSubordinate U T ι a b c z) :
    ∃ (σ : Equiv.Perm (Fin d)) (m : Fin r → Fin d), Function.Injective m ∧
      (∀ l, ∃ A : unitInterval × Circle → M, Continuous A ∧
        range (fun u => A (0, u)) =
          T l '' {p | (p.2 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1} ∧
        range (fun u => A (1, u)) = range (ι ∘ c (σ (m l)))) ∧
      ∀ i ∉ range m, ∃ F : unitInterval × Circle → S, Continuous F ∧ (∀ u, F (0, u) = b i u) ∧
        range (fun u => F (1, u)) = range (c (σ i)) ∧
        ∀ p, F p ∉ insert z (otherCircles b ∅ i ∪ otherCircles c ∅ (σ i)) := by
  obtain ⟨⟨-, σ, L, hL, hne, -, hF⟩, m, k, A, hm, hA, -, -, hk, -⟩ := h
  have hσ : ∀ l, k l = σ (m l) := fun l => by
    by_contra hl
    have := (hk l).1
    rw [(hne (m l) (k l) hl).inter_eq, ncard_empty] at this
    exact zero_ne_one this
  have hmL : ∀ l, m l ∈ L := fun l => by
    by_contra hl
    have := (hk l).1
    rw [hσ, (hF _ hl).1] at this
    norm_num at this
  have himage : Finset.univ.image m = L := Finset.eq_of_subset_of_card_le
    (fun i hi => by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hi
      exact hmL l)
    (by rw [Finset.card_image_of_injective _ hm, Finset.card_univ, Fintype.card_fin, hL])
  refine ⟨σ, m, hm, fun l => ⟨fun q => A (l, q), hA.comp (by fun_prop), (hk l).2.1,
    hσ l ▸ (hk l).2.2⟩, fun i hi => ?_⟩
  have hiL : i ∉ L := fun h => hi <| by
    rw [← himage] at h
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h
    exact ⟨l, hl⟩
  obtain ⟨-, F, hF, h0, -, h1, hp⟩ := hF i hiL
  exact ⟨F, hF, h0, h1, hp⟩

/-- Non-example: the circles of the first family are not subordinate to any framed link, so the
other circles of `c` are not free. -/
theorem not_isSubordinate_lower (hd : 0 < d) : ¬ IsSubordinate U T ι a b a z := fun h => by
  obtain ⟨-, ha, -, -, -, hac, -⟩ := h.1.1
  exact hac ⟨0, hd⟩ ⟨0, hd⟩ 1 1 rfl (by simp [crossingSign, ← Complex.normSq_eq_conj_mul_self])

/-- Non-example: constant loops are not subordinate to any framed link. -/
theorem not_isSubordinate_const (hd : 0 < d) (p : S) :
    ¬ IsSubordinate U T ι a b (fun _ _ => p) z := fun h => by
  have h1 := congrArg (fun u : Circle => (u : ℂ))
    ((h.1.1.2.2.2.1.1 ⟨0, hd⟩).isEmbedding.injective (a₁ := 1) (a₂ := -1) rfl)
  norm_num at h1

end Subordinate

end FloerAnalysis.CobordismMapSanity

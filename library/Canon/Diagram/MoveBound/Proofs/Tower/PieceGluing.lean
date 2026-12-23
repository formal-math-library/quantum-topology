/-
A bounded homeomorphism from bounded homeomorphisms of the geometric pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Glue
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Canon.Manifold3.Irreducible
import Canon.Manifold3.SeifertFibred
import Canon.Hyperbolic.Manifold
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Analysis.Complex.Circle

/-!
# Bounded homeomorphisms from their pieces

A homeomorphism `H` of space carries a polyhedron `M` to `M'` and is given by a bounded map `g` on
the frontier.  If `M` has a bounded decomposition into geometric pieces on whose frontiers `H` is
bounded, and on every piece there is a bounded map onto its image that agrees with `H` on the
frontier, then there is one on `M`.

## Main results

* `LowDimensionalTopology.Tower.exists_pieces_of_decomposition`: the gluing.
* `LowDimensionalTopology.Tower.exists_pieces_of_geometric_pieces`: the bound from its three inputs, the
  decomposition, the Seifert pieces and the hyperbolic pieces.
-/

open Set Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The frontier of a finite union of closed sets lies on their frontiers. -/
theorem exists_mem_frontier_of_mem_frontier_iUnion {X : Type*} [TopologicalSpace X] {l : ℕ}
    {P : Fin l → Set X} (hP : ∀ i, IsClosed (P i)) {x : X} (hx : x ∈ frontier (⋃ i, P i)) :
    ∃ i, x ∈ frontier (P i) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 ((isClosed_iUnion_of_finite hP).frontier_subset hx)
  refine ⟨i, (hP i).frontier_eq ▸ ⟨hi, fun h => hx.2 ?_⟩⟩
  exact interior_mono (subset_iUnion P i) h

/-- **A bounded map from the pieces.**  The pieces `P i` meet only in their frontiers, where the
injective map `H` agrees with `g₁`; each piece has a map with at most `K` pieces onto its image
that agrees with `g₁` on its frontier.  Then there is one with at most `l * K` pieces on `M`. -/
theorem exists_pieces_of_decomposition {l K : ℕ}
    {H g g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {M : Set (EuclideanSpace ℝ (Fin 3))} {P : Fin l → Set (EuclideanSpace ℝ (Fin 3))}
    (hH : Function.Injective H) (hP : ∀ i, IsClosed (P i)) (hM : M = ⋃ i, P i)
    (hmeet : ∀ i j, i ≠ j → P i ∩ P j ⊆ frontier (P i))
    (hg₁ : ∀ i, EqOn g₁ H (frontier (P i))) (hg : EqOn g H (frontier M))
    (hpiece : ∀ i, ∃ f, HasPiecesOn K f (P i) ∧ ContinuousOn f (P i) ∧
      BijOn f (P i) (H '' P i) ∧ EqOn f g₁ (frontier (P i))) :
    ∃ f, HasPiecesOn (l * K) f M ∧ ContinuousOn f M ∧ BijOn f M (H '' M) ∧
      EqOn f g (frontier M) := by
  choose f hK hcont hbij hfg using hpiece
  have hfH : ∀ i, EqOn (f i) H (frontier (P i)) := fun i => (hfg i).trans (hg₁ i)
  obtain ⟨F, hFK, hFc, hFb, hFf⟩ := exists_glue hP hH.injOn hcont hbij hK
    fun i j hne x hx => hfH i (hmeet i j hne hx)
  subst hM
  refine ⟨F, hFK, hFc, hFb, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := exists_mem_frontier_of_mem_frontier_iUnion hP hx
  rw [hFf i ((hP i).frontier_subset hi), hfH i hi, hg hx]

/-- The heights of the decomposition and of a piece fit below `x ^ 1200`. -/
theorem pieceHeight_le {t x : ℕ} (h10 : 10 ≤ x) (htx : t + 2 ≤ x) :
    ((100 * (t + 2)) ^ 16 + 2) ^ 24 + (x ^ 110 + 2) + 2 ≤ x ^ 1200 := by
  have key : ∀ i j : ℕ, i ≤ j → x ^ i ≤ x ^ j := fun i j => Nat.pow_le_pow_right (by omega)
  have h₁ : 100 * (t + 2) ≤ x ^ 3 := by
    have h₁₀₀ : 100 * x ≤ x * x * x := Nat.mul_le_mul_right x (Nat.mul_le_mul h10 h10)
    calc 100 * (t + 2) ≤ 100 * x := Nat.mul_le_mul_left _ htx
      _ ≤ x * x * x := h₁₀₀
      _ = x ^ 3 := by rw [pow_succ, pow_two]
  have h₂ : (100 * (t + 2)) ^ 16 + 2 ≤ x ^ 49 := by
    have h₃ : (100 * (t + 2)) ^ 16 ≤ x ^ 48 :=
      (Nat.pow_le_pow_left h₁ 16).trans_eq (pow_mul x 3 16).symm
    have h₄ : 2 ≤ x ^ 48 := le_trans (le_trans (by omega) h10) (Nat.le_self_pow (by decide) x)
    calc (100 * (t + 2)) ^ 16 + 2 ≤ x ^ 48 + x ^ 48 := Nat.add_le_add h₃ h₄
      _ = 2 * x ^ 48 := (two_mul _).symm
      _ ≤ x * x ^ 48 := Nat.mul_le_mul_right _ (by omega)
      _ = x ^ 49 := (pow_succ' x 48).symm
  have h₅ : ((100 * (t + 2)) ^ 16 + 2) ^ 24 ≤ x ^ 1176 :=
    (Nat.pow_le_pow_left h₂ 24).trans_eq (pow_mul x 49 24).symm
  have h₆ : 2 + 2 ≤ x ^ 1176 :=
    le_trans (le_trans (by omega) h10) (Nat.le_self_pow (by decide) x)
  have h₇ : x ^ 110 ≤ x ^ 1176 := key 110 1176 (by decide)
  calc ((100 * (t + 2)) ^ 16 + 2) ^ 24 + (x ^ 110 + 2) + 2
      ≤ x ^ 1176 + x ^ 1176 + x ^ 1176 := by
        generalize ((100 * (t + 2)) ^ 16 + 2) ^ 24 = a at h₅ ⊢
        generalize x ^ 110 = b at h₇ ⊢
        generalize x ^ 1176 = c at h₅ h₆ h₇ ⊢
        omega
    _ = 3 * x ^ 1176 := by ring
    _ ≤ x * x ^ 1176 := Nat.mul_le_mul_right _ (by omega)
    _ = x ^ 1177 := (pow_succ' x 1176).symm
    _ ≤ x ^ 1200 := key 1177 1200 (by decide)

/-- **The bound from geometric pieces.**

`hdecomp`: `M` is cut into at most `B = exp⁽ˣ^¹¹⁰⁾(x)` polyhedra with `B` simplices,
`x = t + N + 10`, each Seifert fibred or hyperbolic and of depth at most `(100 (t + 2))¹⁶` in the
sense of `D`; after a change of `H` inside `M` it is given on their frontiers by a map with at most
`B` pieces.

`hseifert`, `hhyperbolic`: on such a piece a map given on the frontier extends with a bound that is
a tower of height polynomial in the depth. -/
theorem exists_pieces_of_geometric_pieces (D : ℕ → Set (EuclideanSpace ℝ (Fin 3)) → Prop)
    (hdecomp : ∀ (t N : ℕ) (M : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      IsPolyhedronWith t M → IsPolyhedronWith t (H '' M) → IsConnected M →
      Manifold3.IsIrreducible M → TopManifold.IsTopologicalManifold 3 M →
      (∀ x ∈ frontier M, Nonempty (connectedComponentIn (frontier M) x ≃ₜ Circle × Circle)) →
      HasPiecesOn N g (frontier M) → EqOn g H (frontier M) →
      let B := iteratedExp ((t + N + 10) ^ 110) (t + N + 10)
      ∃ (l : ℕ) (P : Fin l → Set (EuclideanSpace ℝ (Fin 3)))
        (g₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (H₁ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
        l ≤ B ∧ M = ⋃ i, P i ∧ (∀ i j, i ≠ j → P i ∩ P j ⊆ frontier (P i)) ∧
        H₁ '' M = H '' M ∧ EqOn g H₁ (frontier M) ∧
        ∀ i, IsPolyhedronWith B (P i) ∧ IsPolyhedronWith B (H₁ '' P i) ∧ IsConnected (P i) ∧
          Manifold3.IsIrreducible (P i) ∧ TopManifold.IsTopologicalManifold 3 (P i) ∧
          (∀ x ∈ frontier (P i),
            Nonempty (connectedComponentIn (frontier (P i)) x ≃ₜ Circle × Circle)) ∧
          D ((100 * (t + 2)) ^ 16) (P i) ∧ HasPiecesOn B g₁ (frontier (P i)) ∧
          EqOn g₁ H₁ (frontier (P i)) ∧
          (Nonempty (Manifold3.SeifertFibration (P i)) ∨
            ∃ S : Hyperbolic.CompleteStructure
              ↥(univ \ TopManifold.boundary 3 (P i) : Set (P i)), S.volume < ⊤))
    (hseifert : ∀ (d t N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      IsPolyhedronWith t P → IsPolyhedronWith t (H '' P) → IsConnected P →
      Manifold3.IsIrreducible P → TopManifold.IsTopologicalManifold 3 P →
      (∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle)) →
      D d P → Nonempty (Manifold3.SeifertFibration P) →
      HasPiecesOn N g (frontier P) → EqOn g H (frontier P) →
      ∃ f, HasPiecesOn (iteratedExp ((d + 2) ^ 24) (t + N + 10)) f P ∧ ContinuousOn f P ∧
        BijOn f P (H '' P) ∧ EqOn f g (frontier P))
    (hhyperbolic : ∀ (d t N : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3)))
      (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
      IsPolyhedronWith t P → IsPolyhedronWith t (H '' P) → IsConnected P →
      Manifold3.IsIrreducible P → TopManifold.IsTopologicalManifold 3 P →
      (∀ x ∈ frontier P, Nonempty (connectedComponentIn (frontier P) x ≃ₜ Circle × Circle)) →
      D d P → (∃ S : Hyperbolic.CompleteStructure
        ↥(univ \ TopManifold.boundary 3 P : Set P), S.volume < ⊤) →
      HasPiecesOn N g (frontier P) → EqOn g H (frontier P) →
      ∃ f, HasPiecesOn (iteratedExp ((d + 2) ^ 24) (t + N + 10)) f P ∧ ContinuousOn f P ∧
        BijOn f P (H '' P) ∧ EqOn f g (frontier P))
    {t N : ℕ} {M : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {H : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)} (hM : IsPolyhedronWith t M)
    (hM' : IsPolyhedronWith t (H '' M)) (hc : IsConnected M) (hirr : Manifold3.IsIrreducible M)
    (hman : TopManifold.IsTopologicalManifold 3 M)
    (htor : ∀ x ∈ frontier M, Nonempty (connectedComponentIn (frontier M) x ≃ₜ Circle × Circle))
    (hg : HasPiecesOn N g (frontier M)) (hgH : EqOn g H (frontier M)) :
    ∃ f, HasPiecesOn (iteratedExp ((t + N + 10) ^ 1200) (t + N + 10)) f M ∧ ContinuousOn f M ∧
      BijOn f M (H '' M) ∧ EqOn f g (frontier M) := by
  obtain ⟨l, P, g₁, H₁, hl, hU, hmeet, hH₁, hgH₁, hP⟩ :=
    hdecomp t N M g H hM hM' hc hirr hman htor hg hgH
  set x := t + N + 10 with hx
  set d := (100 * (t + 2)) ^ 16 + 2 with hd
  set B := iteratedExp (x ^ 110) x with hB
  set K := iteratedExp (d ^ 24) (B + B + 10)
  have hpiece : ∀ i, ∃ f, HasPiecesOn K f (P i) ∧ ContinuousOn f (P i) ∧
      BijOn f (P i) (H₁ '' P i) ∧ EqOn f g₁ (frontier (P i)) := fun i => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hS | hY⟩ := hP i
    · exact hseifert _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ hS h₈ h₉
    · exact hhyperbolic _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ hY h₈ h₉
  obtain ⟨f, hf, hfc, hfb, hfg⟩ := exists_pieces_of_decomposition H₁.injective
    (fun i => (hP i).1.isClosed) hU hmeet (fun i => (hP i).2.2.2.2.2.2.2.2.1) hgH₁ hpiece
  refine ⟨f, hf.mono ?_, hfc, hH₁ ▸ hfb, hfg⟩
  have hpos : 0 < x := by omega
  have hxB : x ≤ B := self_le_iteratedExp _ _
  have h₂ : 2 * iteratedExp (x ^ 110 + 1) x ≤ iteratedExp (x ^ 110 + 2) x :=
    two_mul_iteratedExp_le _ hpos
  have harg : B + B + 10 ≤ iteratedExp (x ^ 110 + 2) x := by
    have h₁ := two_mul_iteratedExp_le (x ^ 110) hpos
    omega
  have hK : K ≤ iteratedExp (d ^ 24 + (x ^ 110 + 2)) x := by
    rw [iteratedExp_add]
    exact iteratedExp_mono_right _ harg
  have hl' : l ≤ iteratedExp (d ^ 24 + (x ^ 110 + 2)) x :=
    hl.trans (iteratedExp_le_iteratedExp (by omega) le_rfl)
  refine (iteratedExp_mul_le hpos hl' hK).trans (iteratedExp_le_iteratedExp ?_ le_rfl)
  exact pieceHeight_le (by omega) (by omega)

end LowDimensionalTopology.Tower

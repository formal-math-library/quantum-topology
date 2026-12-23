/-
The theorems on τ from its agreement with the τ-invariant of grid diagrams.
-/
import Canon.GridConcordance.PositiveBraid.Proofs
import Canon.GridConcordance.Slice.Proofs
import Canon.Knot.Torus
import Canon.KnotFloer.Tau
import Canon.Lemmas.Grid.TauFunction
import Canon.Lemmas.GridConcordance.Invariance.TauSum
import Canon.Lemmas.GridConcordance.Slice.ConcordanceSum
import Canon.Lemmas.Knot.ConcordanceGroup.Basic

/-!
# The theorems on `τ`, from the agreement with grid diagrams

Corollary 3.4 of Manolescu, Ozsváth and Sarkar says that the invariant `τ` of Ozsváth and Szabó
is the grid `τ`-invariant of every grid presentation.  Given this agreement, existence,
uniqueness, concordance invariance, additivity, the four-ball genus bound and the value on
torus knots follow from the theorems proved for grid diagrams.

## Main results

* `KnotFloer.isTau_iff_isGridTau_of_agreement`: the two relations are the same.
* `KnotFloer.existsUnique_isTau_and_eq_of_agreement`,
  `KnotFloer.isTau_additive_of_agreement`, `KnotFloer.abs_tau_le_fourBallGenus_of_agreement`,
  `KnotFloer.isTau_torusKnot_of_agreement`: the four theorems, with the agreement as hypothesis.
-/

namespace KnotFloer

open scoped Manifold
open Metric

universe u

section

variable (h : ∀ {n : ℕ} (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
  (G : Grid.Diagram n), G.Presents K →
    (∃ m : ℤ, G.IsHatTau m) ∧ ∀ m : ℤ, IsTau K m ↔ G.IsHatTau m)
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

include h

/-- The agreement on every grid presentation makes `τ` the grid `τ` of the knot. -/
theorem isTau_iff_isGridTau_of_agreement (m : ℤ) : IsTau K m ↔ IsGridTau K m := by
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  exact ⟨fun hm => ⟨⟨n, G, hG⟩, fun n' G' hG' => ((h K G' hG').2 m).1 hm⟩,
    fun hm => ((h K G hG).2 m).2 (hm.2 n G hG)⟩

/-- Every knot has exactly one `τ`. -/
theorem existsUnique_isTau_of_agreement : ∃! m : ℤ, IsTau K m := by
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨m, hm⟩ := (h K G hG).1
  refine ⟨m, ((h K G hG).2 m).2 hm, fun m' hm' => ?_⟩
  exact (((h K G hG).2 m').1 hm').2.unique hm.2

/-- Concordance invariance of `τ`, given the agreement. -/
theorem existsUnique_isTau_and_eq_of_agreement :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∃! m : ℤ, IsTau K m) ∧
      ∀ (K₀ K₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m₀ m₁ : ℤ),
        Knot.Concordant K₀ K₁ → IsTau K₀ m₀ → IsTau K₁ m₁ → m₀ = m₁ :=
  ⟨fun _ => existsUnique_isTau_of_agreement h, fun _ _ _ _ hc h₀ h₁ =>
    (GridConcordance.isGridTau_zero_of_isSlice_and_eq_of_concordant_proved.2.2.2.2.2 _ _
      hc).2.2.2 _ _
      ((isTau_iff_isGridTau_of_agreement h _).1 h₀) ((isTau_iff_isGridTau_of_agreement h _).1 h₁)⟩

/-- Additivity of `τ` and the homomorphism on the concordance group, given the agreement. -/
theorem isTau_additive_of_agreement :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∃! m : ℤ, IsTau K m) ∧
      (∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        ∃ K, Knot.IsSphereConnectedSum K₁ K₂ K) ∧
      (∀ (K₁ K₂ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m₁ m₂ : ℤ),
        Knot.IsSphereConnectedSum K₁ K₂ K → IsTau K₁ m₁ → IsTau K₂ m₂ → IsTau K (m₁ + m₂)) ∧
      (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ),
        IsTau K m → IsTau K.sphereMirror.reverse (-m)) ∧
      (∃ (G : Type) (_ : AddCommGroup G)
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c) ∧
      ∀ (G : Type u) [AddCommGroup G]
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c →
          (∀ K, c K.sphereMirror.reverse = -c K) ∧
            ∃ f : G →+ ℤ, ∀ K, IsTau K (f (c K)) := by
  have hiff : ∀ {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℤ},
      IsTau K m ↔ IsGridTau K m := fun {_ m} => isTau_iff_isGridTau_of_agreement h m
  have hadd : ∀ (K₁ K₂ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (m₁ m₂ : ℤ), Knot.IsSphereConnectedSum K₁ K₂ K → IsTau K₁ m₁ → IsTau K₂ m₂ →
        IsTau K (m₁ + m₂) := fun _ _ _ _ _ hK h₁ h₂ =>
    hiff.2 (GridConcordance.isGridTau_connectedSum hK (hiff.1 h₁) (hiff.1 h₂))
  refine ⟨fun _ => existsUnique_isTau_of_agreement h, Knot.exists_isSphereConnectedSum, hadd,
    fun _ _ hm => hiff.2 (GridConcordance.isGridTau_sphereMirror_reverse (hiff.1 hm)),
    Knot.exists_isConcordanceGroup, fun G _ c hc =>
      ⟨GridConcordance.map_sphereMirror_reverse hc, ?_⟩⟩
  have hτ := fun K => (existsUnique_isTau_of_agreement h (K := K)).exists
  choose τ hτ using hτ
  obtain ⟨φ, hφ, -⟩ := hc.existsUnique_addMonoidHom τ
    (fun K K' hKK' => (existsUnique_isTau_and_eq_of_agreement h).2 _ _ _ _ hKK' (hτ K) (hτ K'))
    (fun K₁ K₂ K hK => (existsUnique_isTau_of_agreement h).unique (hτ K)
      (hadd _ _ _ _ _ hK (hτ K₁) (hτ K₂)))
  exact ⟨φ, fun K => hφ K ▸ hτ K⟩

/-- The four-ball genus bound, given the agreement. -/
theorem abs_tau_le_fourBallGenus_of_agreement
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃! m : ℤ, IsTau K m) ∧ ∀ m : ℤ, IsTau K m → |m| ≤ (Knot.fourBallGenus K : ℤ) :=
  ⟨existsUnique_isTau_of_agreement h, fun m hm =>
    GridConcordance.isGridTau_zero_of_isSlice_and_eq_of_concordant_proved.2.2.2.1 K m
      ((isTau_iff_isGridTau_of_agreement h m).1 hm)⟩

/-- The value on positive torus knots, given the agreement. -/
theorem isTau_torusKnot_of_agreement (p q : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hpq : Int.gcd p q = 1) :
    (∃! m : ℤ, IsTau (Knot.torusKnot p q hpq) m) ∧
      ∀ m : ℤ, IsTau (Knot.torusKnot p q hpq) m → 2 * m = (p - 1) * (q - 1) := by
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp.le
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hq.le
  exact ⟨existsUnique_isTau_of_agreement h, fun m hm =>
    (GridConcordance.isGridTau_closure_positiveBraid_proved.2 p q (by exact_mod_cast hp)
      (by exact_mod_cast hq) hpq).2.2.1 m ((isTau_iff_isGridTau_of_agreement h m).1 hm)⟩

end

end KnotFloer

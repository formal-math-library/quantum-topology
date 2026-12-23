import Canon.AlgebraicTopology.HomologyOrientationB
import Canon.Lemmas.HomologyOrientation.Positive
import Mathlib.Data.Sigma.Order

/-!
# Homology orientations and ordered bases

`AlgebraicTopology.HomologyOrientation X Y` is a type of rays of alternating forms whose arguments
are indexed by pairs, a degree and a place below the dimension of the homology in that degree. This
file compares it with the orientations of the total real homology given by ordered bases.

## Main result

* `Checks.HomologyOrientation.exists_equiv`: the homology orientations of a pair are the
  orientations of the total real homology `⨁ i, H_i(X, Y; ℝ)` in the usual sense, with opposites
  going to opposites. A graded basis determines a homology orientation `ω` exactly when the ordered
  basis that lists its vectors, lower degrees first, has the orientation that corresponds to `ω`.
-/

open AlgebraicTopology DirectSum

universe u

namespace Checks.HomologyOrientation

variable {X : Type u} [TopologicalSpace X] {Y : Set X}

/-- The homology orientations of a pair with finite total real homology are the orientations of
that vector space for arguments in a fixed order. The order `p` of the places lists lower degrees
first, and a graded basis `h` determines `ω` exactly when the ordered basis of its vectors has the
orientation that corresponds to `ω`. -/
theorem exists_equiv [Fintype (Σ i : ℕ, Fin (Module.finrank ℝ
      (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)))] :
    ∃ (N : ℕ) (p : Fin N ≃ Σ i : ℕ, Fin (Module.finrank ℝ
        (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)))
      (e : HomologyOrientation X Y ≃ Orientation ℝ
        (⨁ i : ℕ, relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i) (Fin N)),
      (∀ a b, a < b ↔ (p a).1 < (p b).1 ∨ (p a).1 = (p b).1 ∧ ((p a).2 : ℕ) < (p b).2) ∧
      (∀ ω, e (-ω) = -e ω) ∧
      ∀ (ω : HomologyOrientation X Y)
        (h : ∀ i, Module.Basis (Fin (Module.finrank ℝ
          (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))) ℝ
          (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i))
        (b : Module.Basis (Fin N) ℝ
          (⨁ i : ℕ, relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)),
        (∀ a, b a = DirectSum.lof ℝ ℕ _ (p a).1 (h (p a).1 (p a).2)) →
          (ω.IsPairPositive h ↔ e ω = b.orientation) := by
  let κ : ℕ → ℕ := fun i => Module.finrank ℝ
    (relativeHomology ℝ (Set.univ : Set X) Y (Set.subset_univ Y) i)
  let q : Fin (Fintype.card (Σₗ i, Fin (κ i))) ≃o Σₗ i, Fin (κ i) := monoEquivOfFin _ rfl
  let p : Fin (Fintype.card (Σₗ i, Fin (κ i))) ≃ Σ i, Fin (κ i) := q.toEquiv.trans ofLex
  have aux : ∀ (i j : ℕ) (s : Fin (κ i)) (t : Fin (κ j)),
      (∃ h : i = j, h.rec s < t) ↔ i = j ∧ (s : ℕ) < t := by
    intro i j s t
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩
  have hlex : ∀ x y : Σₗ i, Fin (κ i),
      x < y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ (x.2 : ℕ) < y.2 :=
    fun x y => Sigma.Lex.lt_def.trans (or_congr Iff.rfl (aux _ _ _ _))
  refine ⟨_, p, Orientation.reindex ℝ _ p.symm, fun a b => ?_, fun ω => ?_, fun ω h b hb => ?_⟩
  · exact q.lt_iff_lt.symm.trans (hlex (q a) (q b))
  · exact Orientation.reindex_neg _ _
  · have hb' : b = (DFinsupp.basis h).reindex p.symm := by
      refine Module.Basis.eq_of_apply_eq fun a => (hb a).trans ?_
      rw [Module.Basis.reindex_apply, Equiv.symm_symm]
      exact (HomologyOrientation.dfinsuppBasis_apply h (p a).1 (p a).2).symm
    rw [hb', Module.Basis.orientation_reindex, (Orientation.reindex ℝ _ p.symm).apply_eq_iff_eq]
    have hrefl : ∀ hk : ∀ i, κ i = κ i,
        Equiv.sigmaCongrRight (fun i => finCongr (hk i)) = Equiv.refl (Σ i, Fin (κ i)) :=
      fun hk => Equiv.ext fun _ => rfl
    constructor
    · rintro ⟨hk, hf, rfl⟩
      rw [hrefl, Module.Basis.reindex_refl]
      congr
      exact Subsingleton.elim _ _
    · rintro rfl
      refine ⟨fun _ => rfl, inferInstance, ?_⟩
      rw [hrefl, Module.Basis.reindex_refl]

end Checks.HomologyOrientation

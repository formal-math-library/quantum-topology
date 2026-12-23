import Canon.CobordismSingularities.Structured.Stratum

/-!
# The strata of structured bordisms are proper over their boxes

A stratum with corners is the part in the orthant of a double that is proper over the box, so its
points over a compact part of the box form a compact set.

## Main results

* `CobordismSingularities.IsBundleStratum.isCompact_pointsOver`: that statement.
-/

open CategoryTheory Bundle HigherBord

namespace CobordismSingularities

variable {n : ℕ}

/-- The points of a stratum of bordisms over a compact part of the box form a compact set. -/
theorem IsBundleStratum.isCompact_pointsOver {j c l m : ℕ} {K : Fin n → ℕ} {B : Type}
    {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
    {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) (β : Fin m) {T : Set ((Fin n → ℝ) × ExtSimplex l)}
    (hT : T ⊆ boxFamily I) (hTc : IsCompact T) :
    IsCompact {x : TotalInf n l | x.2 ∈ T ∧ ∃ z ∈ G β, z.1.1 = x} := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨hI, -, F, -, -, hG⟩ := hσ β
  have hS : IsClosed {x : Total r n l | ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply p).comp continuous_fst)
  have hcont : Continuous (Total.toInf : Total r n l → TotalInf n l) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    unfold extendZero
    split
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_const
  convert (((σ β).proper T (hI ▸ hT) hTc).inter_right hS).image hcont using 1
  rw [hG]
  ext y
  constructor
  · rintro ⟨hy, _, ⟨q, rfl⟩, rfl⟩
    exact ⟨q.1.1, ⟨⟨q.2.1.1, hy⟩, q.2.2⟩, rfl⟩
  · rintro ⟨x, ⟨⟨hx, hxT⟩, hxS⟩, rfl⟩
    exact ⟨hxT, _, ⟨⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hxS⟩, rfl⟩, rfl⟩

end CobordismSingularities

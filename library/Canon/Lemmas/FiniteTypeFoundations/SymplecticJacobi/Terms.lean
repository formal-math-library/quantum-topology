import Canon.FiniteTypeFoundations.SymplecticJacobi.Contraction
import Canon.Lemmas.Jacobi.StateSumGlue
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ContractStages

/-!
# The terms of the product of symplectic Jacobi diagrams

Evaluation of the weighted sums of gluings on explicit graphs: a set of pairs that uses a pair of
weight zero contributes nothing, and the term of a set of pairs is the glued graph with any names
of its vertices and legs.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymplecticJacobi

open Jacobi

namespace PairSet

variable {L : Type}

/-- The empty set of pairs. -/
def empty (L : Type) : PairSet L := ⟨∅, by simp, by simp⟩

/-- The set of a single pair of distinct points. -/
def single (a b : L) (h : a ≠ b) : PairSet L :=
  ⟨{(a, b)}, by simpa using h, by simp⟩

/-- In the empty set of pairs every point is alone. -/
theorem empty_partner (l : L) : (empty L).partner l = l :=
  (empty L).partner_of_notMem (by simp [empty])

/-- In a set of one pair the two points are exchanged and the others are alone. -/
theorem single_partner [DecidableEq L] (a b : L) (h : a ≠ b) (l : L) :
    (single a b h).partner l = Equiv.swap a b l := by
  by_cases ha : l = a
  · subst ha
    rw [Equiv.swap_apply_left]
    exact (single l b h).partner_fst (p := (l, b)) (by simp [single])
  · by_cases hb : l = b
    · subst hb
      rw [Equiv.swap_apply_right]
      exact (single a l h).partner_snd (p := (a, l)) (by simp [single])
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb, partner_of_notMem]
      simp [single, Ne.symm ha, Ne.symm hb]

end PairSet

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] {L : Type}

/-- A set of pairs with a pair of weight zero has weight zero. -/
theorem pairWeight_eq_zero (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (k : L → L → ℚ) (c : L → H) (P : PairSet L)
    {p : L × L} (hp : p ∈ P.pairs) (h : k p.1 p.2 * ω (c p.1) (c p.2) = 0) :
    pairWeight ω k c P = 0 :=
  Finset.prod_eq_zero hp h

/-- The empty set of pairs has weight one. -/
theorem pairWeight_empty (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (k : L → L → ℚ) (c : L → H) :
    pairWeight ω k c (PairSet.empty L) = 1 := by
  simp [pairWeight, PairSet.empty]

/-- The weight of a single pair. -/
theorem pairWeight_single (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (k : L → L → ℚ) (c : L → H) (a b : L)
    (h : a ≠ b) : pairWeight ω k c (PairSet.single a b h) = k a b * ω (c a) (c b) := by
  simp [pairWeight, PairSet.single]

variable [Fintype L] [DecidableEq L]

/-- If every pair of non-zero weight is among the given ones, only their subsets contribute. -/
theorem contraction_eq_sum_subset (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (k : L → L → ℚ) (c : L → H)
    (S : Finset (L × L)) (hS : ∀ a b, k a b * ω (c a) (c b) ≠ 0 → (a, b) ∈ S)
    (x : Jacobi.Space ℚ L) :
    contraction ω k c x =
      ∑ P ∈ Finset.univ.filter (fun P : PairSet L => P.pairs ⊆ S),
        pairWeight ω k c P • glueTerm c P x := by
  simp only [contraction, LinearMap.sum_apply, LinearMap.smul_apply]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun P _ hP => ?_).symm
  obtain ⟨p, hp, hpS⟩ := Finset.not_subset.mp (by simpa using hP : ¬ P.pairs ⊆ S)
  rw [pairWeight_eq_zero ω k c P hp (by by_contra h; exact hpS (hS _ _ h)), zero_smul]

/-- The term of a set of pairs on a graph without strut: the glued graph, with its vertices and
its remaining legs named in any way. -/
theorem glueTerm_cls {V : Type} [Fintype V] [DecidableEq V] (c : L → H) (P : PairSet L)
    (m : L → L) (hm : ∀ l, m (m l) = l) (hPm : ∀ l, P.partner l = m l) (D : Diagram V L)
    (hD : D.LegsOnVertices) {n j : ℕ} (f : V ≃ Fin n) (e : {l // m l = l} ≃ Fin j)
    (E : Diagram (Fin n) (Fin j))
    (hE : ((D.glue m (D.glueValid_of_involutive hm)).relabel f).relabelLegs e = E) :
    glueTerm c P (D.cls ℚ) = ofFin E (fun i => c (e.symm i).1) := by
  obtain rfl : P.partner = m := funext hPm
  rw [glueTerm, LinearMap.comp_apply, Jacobi.Space.contract_cls, Diagram.glueLoops_eq_zero D hD,
    pow_zero, one_smul, ofSpace_eq_fin _ e, Jacobi.Space.relabelLegs_cls,
    Diagram.cls_eq_of _ f, ofSpace_of, ← hE, Diagram.relabelLegs_relabel]
  rfl

/-- When no pair has a weight, only the empty set of pairs counts. -/
theorem contraction_eq_ofSpace (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (k : L → L → ℚ)
    (c : L → H) (h : ∀ a b, k a b * ω (c a) (c b) = 0) (x : Jacobi.Space ℚ L) :
    contraction ω k c x = ofSpace c x := by
  rw [contraction_eq_sum_subset ω k c ∅ (fun a b hab => absurd (h a b) hab)]
  refine (Finset.sum_eq_single_of_mem (PairSet.empty L)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _⟩)
    fun P hP hne => absurd (PairSet.ext (Finset.subset_empty.mp (Finset.mem_filter.mp hP).2))
      hne).trans ?_
  rw [pairWeight_empty, one_smul, glueTerm, LinearMap.comp_apply]
  have hid : (PairSet.empty L).partner = id := funext PairSet.empty_partner
  have key : ∀ (m : L → L) (hm : ∀ l, m (m l) = l), m = id →
      ofSpace (fun l : {l // m l = l} => c l.1) (Jacobi.Space.contract ℚ 0 m hm x) =
        ofSpace c x := by
    rintro m hm rfl
    rw [contract_id, ofSpace_relabelLegs]
    rfl
  exact key _ _ hid

end Space

end SymplecticJacobi

end FiniteTypeFoundations

end

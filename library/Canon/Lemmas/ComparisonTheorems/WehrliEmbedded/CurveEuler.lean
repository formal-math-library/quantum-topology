/-
The Euler characteristic of a compact curve with ends.
-/
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveEnds
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SingularHomology.EulerParts
import Mathlib.Data.Set.Card.Arithmetic

/-!
# The Euler characteristic of a compact curve with ends

An arc of a compact curve with ends has two ends and Euler characteristic one, and a circle has no
end and Euler characteristic zero.  So twice the Euler characteristic of the curve is the number of
its ends.

## Main results

* `ComparisonTheorems.WehrliEmbedded.IsCurveWithEnds.two_mul_eulerCharacteristic`
-/

open Set Topology AlgebraicTopology Jordan

namespace ComparisonTheorems.WehrliEmbedded

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- An arc is contractible. -/
theorem contractibleSpace_of_isArc {A : Set X} {a b : X} (hA : IsArc A a b) :
    ContractibleSpace A := by
  obtain ⟨γ, hγ, hγi, rfl, -, -⟩ := hA
  have he : IsEmbedding fun t : Icc (0 : ℝ) 1 => γ t :=
    (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.1 hγ) fun s t h =>
      Subtype.ext (hγi s.2 t.2 h)).isEmbedding
  let e : Icc (0 : ℝ) 1 ≃ₜ ↥(γ '' Icc 0 1) := he.toHomeomorph.trans
    (Homeomorph.setCongr (by ext z; simp))
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact e.symm.contractibleSpace

/-- An arc has Euler characteristic one. -/
theorem isHomologyFinite_of_isArc {A : Set X} {a b : X} (hA : IsArc A a b) :
    IsHomologyFinite A 3 ∧ eulerCharacteristic A = 1 := by
  have := contractibleSpace_of_isArc hA
  exact ⟨isHomologyFinite_of_contractibleSpace.mono (by norm_num),
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace _⟩

/-- A circle has Euler characteristic zero. -/
theorem isHomologyFinite_of_isJordanCurve {A : Set X} (hA : IsJordanCurve A) :
    IsHomologyFinite A 3 ∧ eulerCharacteristic A = 0 := by
  obtain ⟨γ, hγ, hγi, rfl⟩ := hA
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := Unit))
  let e : Circle × Unit ≃ₜ range γ :=
    (Homeomorph.prodPUnit Circle).trans (hγ.isClosedEmbedding hγi).isEmbedding.toHomeomorph
  exact ⟨h1.of_homotopyEquiv e.symm.toHomotopyEquiv,
    (eulerCharacteristic_eq_of_homeomorph e.symm).trans h2⟩

/-- **Twice the Euler characteristic of a compact curve with ends is the number of its ends.** -/
theorem IsCurveWithEnds.two_mul_eulerCharacteristic [SecondCountableTopology X] [CompactSpace X]
    {B : Set X} (hB : IsCurveWithEnds B) : 2 * eulerCharacteristic X = B.ncard := by
  classical
  have hfin : (range (connectedComponent : X → Set X)).Finite := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (connectedComponent : X → Set X)
      hB.isOpen_connectedComponent fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
    refine (s.finite_toSet.image connectedComponent).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact ⟨y, hy, connectedComponent_eq hxy⟩
  have := hfin.fintype
  have hd : Pairwise (Function.onFun Disjoint
      (Subtype.val : range (connectedComponent : X → Set X) → Set X)) := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    exact connectedComponent_disjoint fun e => h (Subtype.ext e)
  have hcov : ⋃ K : range (connectedComponent : X → Set X), (K : Set X) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨⟨_, x, rfl⟩, mem_connectedComponent⟩
  have hK : ∀ K : range (connectedComponent : X → Set X), IsHomologyFinite ↥(K : Set X) 3 ∧
      ((K : Set X) ∩ B).Finite ∧
      2 * eulerCharacteristic ↥(K : Set X) = ((K : Set X) ∩ B).ncard := by
    rintro ⟨_, x, rfl⟩
    rcases hB.isArc_or_isJordanCurve x with ⟨a, b, hab, hends⟩ | ⟨hJ, hdis⟩
    · obtain ⟨h1, h2⟩ := isHomologyFinite_of_isArc hab
      refine ⟨h1, ?_, ?_⟩
      · rw [hends]
        exact toFinite _
      · rw [h2, hends, ncard_pair hab.ne]
        rfl
    · obtain ⟨h1, h2⟩ := isHomologyFinite_of_isJordanCurve hJ
      refine ⟨h1, ?_, ?_⟩
      · rw [hdis.inter_eq]
        exact finite_empty
      · rw [h2, hdis.inter_eq, ncard_empty]
        rfl
  rw [eulerCharacteristic_eq_sum_of_parts _ (by
    rintro ⟨_, x, rfl⟩
    exact hB.isOpen_connectedComponent x) hd hcov fun K => (hK K).1, Finset.mul_sum,
    Finset.sum_congr rfl fun K _ => (hK K).2.2, ← Nat.cast_sum, ← finsum_eq_sum_of_fintype,
    ← ncard_iUnion_of_finite (fun K => (hK K).2.1) fun K L h =>
      (hd h).mono inter_subset_left inter_subset_left, ← iUnion_inter, hcov, univ_inter]

end ComparisonTheorems.WehrliEmbedded

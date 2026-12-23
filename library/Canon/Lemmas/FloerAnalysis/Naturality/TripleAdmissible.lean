/-
What the admissibility of a triple-diagram for a Spin^c structure gives.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.PairedAdmissible
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.FloerAnalysis.TripleDiagram.CharacteristicVectors
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates

/-!
# Admissible triple-diagrams

The doubly periodic domains of a triple-diagram in general position are triply periodic, so the
first Chern class of a `Spin^c` structure on its four-manifold has a value on each of them, which is
additive.  So strong admissibility is enough for every flavour, and for a structure with torsion on
the boundary the two forms of admissibility agree (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 8.4).

## Main results

* `FloerAnalysis.IsDoublyPeriodicSum.map_eq`: the value on a sum of doubly periodic domains.
* `FloerAnalysis.IsStronglyAdmissibleTriple.isWeaklyAdmissibleTripleFor`,
  `FloerAnalysis.IsWeaklyAdmissibleTriple.toStructure`: weak admissibility for a structure.
* `FloerAnalysis.IsStronglyAdmissibleTriple.isTriangleAdmissibleFor`,
  `FloerAnalysis.isTriangleAdmissibleFor_iff_of_torsion`: the flavours.
-/

open Set Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {K : CharacteristicVector a b c z} {P P₁ P₂ P₃ : S → ℤ}
  {f : Flavour}

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The domain zero is doubly periodic. -/
theorem isDoublyPeriodicDomain_zero : IsDoublyPeriodicDomain a b z 0 :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The opposite of a doubly periodic domain. -/
theorem IsDoublyPeriodicDomain.neg (h : IsDoublyPeriodicDomain a b z P) :
    IsDoublyPeriodicDomain a b z (-P) :=
  IsPeriodicDomain.neg h

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The two families of a doubly periodic domain have the same part. -/
theorem IsDoublyPeriodicDomain.swap (h : IsDoublyPeriodicDomain a b z P) :
    IsDoublyPeriodicDomain b a z P :=
  isPeriodicDomain_swap h

/-- Sums of doubly periodic domains of a triple in general position are triply periodic. -/
theorem IsPointedTriple.isTriplyPeriodicDomain_sum (hT : IsPointedTriple a b c z)
    (h₁ : IsDoublyPeriodicDomain a b z P₁) (h₂ : IsDoublyPeriodicDomain b c z P₂)
    (h₃ : IsDoublyPeriodicDomain a c z P₃) : IsTriplyPeriodicDomain a b c z (P₁ + P₂ + P₃) :=
  have hx : ∀ {g g' : Fin d → Circle → S},
      (∀ i j s t, g i s = g' j t → crossingSign (g i) (g' j) s t ≠ 0) → Crosses g g' :=
    fun h i j s t e h0 => h i j s t e (by simp [crossingSign, h0])
  FloerAnalysis.isTriplyPeriodicDomain_sum
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1)
    (hx hT.2.2.2.2.1) (hx hT.2.2.2.2.2.1) (hx hT.2.2.2.2.2.2.1) h₁ h₂ h₃

/-- The doubly periodic domains of a triple in general position are triply periodic. -/
theorem IsPointedTriple.isTriplyPeriodicDomain (hT : IsPointedTriple a b c z) :
    (IsDoublyPeriodicDomain a b z P → IsTriplyPeriodicDomain a b c z P) ∧
      (IsDoublyPeriodicDomain b c z P → IsTriplyPeriodicDomain a b c z P) ∧
      (IsDoublyPeriodicDomain a c z P → IsTriplyPeriodicDomain a b c z P) :=
  have h0 : ∀ {a b : Fin d → Circle → S}, IsDoublyPeriodicDomain a b z 0 :=
    isDoublyPeriodicDomain_zero
  ⟨fun h => by simpa only [add_zero] using hT.isTriplyPeriodicDomain_sum h h0 h0,
    fun h => by simpa only [add_zero, zero_add] using hT.isTriplyPeriodicDomain_sum h0 h h0,
    fun h => by simpa only [zero_add] using hT.isTriplyPeriodicDomain_sum h0 h0 h⟩

/-- **The value on a sum of doubly periodic domains.** -/
theorem IsDoublyPeriodicSum.map_eq (hT : IsPointedTriple a b c z)
    (h : IsDoublyPeriodicSum a b c z P P₁ P₂ P₃) : K P = K P₁ + K P₂ + K P₃ := by
  obtain ⟨-, -, h₁, h₂, h₃, rfl⟩ := h
  have t := hT.isTriplyPeriodicDomain_sum h₁ h₂ isDoublyPeriodicDomain_zero
  rw [add_zero] at t
  rw [K.map_add _ _ t (hT.isTriplyPeriodicDomain.2.2 h₃),
    K.map_add _ _ (hT.isTriplyPeriodicDomain.1 h₁) (hT.isTriplyPeriodicDomain.2.1 h₂)]

/-- The opposite of a sum of doubly periodic domains. -/
theorem IsDoublyPeriodicSum.neg (h : IsDoublyPeriodicSum a b c z P P₁ P₂ P₃) :
    IsDoublyPeriodicSum a b c z (-P) (-P₁) (-P₂) (-P₃) := by
  obtain ⟨hP, ⟨p, hp, h0⟩, h₁, h₂, h₃, rfl⟩ := h
  exact ⟨hP.neg, ⟨p, hp, neg_ne_zero.2 h0⟩, h₁.neg, h₂.neg, h₃.neg, by simp only [neg_add]⟩

/-- **A weakly admissible triple is weakly admissible for every structure.** -/
theorem IsWeaklyAdmissibleTriple.toStructure (h : IsWeaklyAdmissibleTriple a b c z) :
    IsWeaklyAdmissibleTripleFor K :=
  fun P P₁ P₂ P₃ hP _ => h P P₁ P₂ P₃ hP

/-- **A strongly admissible triple is weakly admissible for its structure.** -/
theorem IsStronglyAdmissibleTriple.isWeaklyAdmissibleTripleFor (hT : IsPointedTriple a b c z)
    (h : IsStronglyAdmissibleTriple K) : IsWeaklyAdmissibleTripleFor K := by
  refine fun P P₁ P₂ P₃ hP hk => ⟨by simpa using h _ _ _ _ hP 0 (by simpa using hk), ?_⟩
  have hn := hP.neg
  obtain ⟨p, hp, hp'⟩ := h _ _ _ _ hn 0 (by
    rw [← hn.map_eq hT, K.map_neg hP.1, hP.map_eq hT, hk]
    rfl)
  exact ⟨p, hp, by simpa using hp'⟩

/-- **A strongly admissible triple is admissible for every flavour.** -/
theorem IsStronglyAdmissibleTriple.isTriangleAdmissibleFor (hT : IsPointedTriple a b c z)
    (h : IsStronglyAdmissibleTriple K) (f : Flavour) : IsTriangleAdmissibleFor K f true :=
  ⟨fun _ => h, fun _ => h.isWeaklyAdmissibleTripleFor hT, fun _ P hP h0 n hn =>
    h P 0 P 0 ⟨hT.isTriplyPeriodicDomain.2.1 hP, h0, isDoublyPeriodicDomain_zero, hP,
      isDoublyPeriodicDomain_zero, by simp⟩ n (by simpa [K.map_zero] using hn)⟩

/-- **An admissible triple is so relative to the structure.** -/
theorem IsTriangleAdmissibleFor.relative (h : IsTriangleAdmissibleFor K f) :
    IsTriangleAdmissibleFor K f true :=
  ⟨h.1, fun hf => IsWeaklyAdmissibleTriple.toStructure (h.2.1 hf), h.2.2⟩

/-- A triple that is admissible for some flavour is weakly admissible for the structure. -/
theorem IsTriangleAdmissibleFor.isWeaklyAdmissibleTripleFor (hT : IsPointedTriple a b c z)
    (h : IsTriangleAdmissibleFor K f true) : IsWeaklyAdmissibleTripleFor K := by
  by_cases hf : (-1 : ℤ) ∈ f.levels
  · exact (h.1 hf).isWeaklyAdmissibleTripleFor hT
  · exact h.2.1 hf

/-- **For a structure with torsion on the boundary weak admissibility does not see the structure.**
-/
theorem isWeaklyAdmissibleTripleFor_iff_of_torsion
    (hK : ∀ P P₁ P₂ P₃, IsDoublyPeriodicSum a b c z P P₁ P₂ P₃ → K P₁ + K P₂ + K P₃ = 0) :
    IsWeaklyAdmissibleTripleFor K ↔ IsWeaklyAdmissibleTriple a b c z :=
  ⟨fun h P P₁ P₂ P₃ hP => h P P₁ P₂ P₃ hP (hK _ _ _ _ hP), fun h => h.toStructure⟩

/-- **For a structure with torsion on the boundary weak and strong admissibility agree**, and so do
the forms that the flavours ask for. -/
theorem isTriangleAdmissibleFor_iff_of_torsion (hT : IsPointedTriple a b c z)
    (hK : ∀ P P₁ P₂ P₃, IsDoublyPeriodicSum a b c z P P₁ P₂ P₃ → K P₁ + K P₂ + K P₃ = 0) :
    IsTriangleAdmissibleFor K f true ↔ IsWeaklyAdmissibleTriple a b c z := by
  rw [← isWeaklyAdmissibleTripleFor_iff_of_torsion hK]
  refine ⟨fun h => h.isWeaklyAdmissibleTripleFor hT, fun h =>
    IsStronglyAdmissibleTriple.isTriangleAdmissibleFor hT (fun P P₁ P₂ P₃ hP n hn => ?_) f⟩
  have h0 := hK _ _ _ _ hP
  obtain rfl : n = 0 := by omega
  simpa using (h _ _ _ _ hP h0).1

/-- A sum of value zero without negative coefficient on an admissible triple is zero. -/
theorem IsTriangleAdmissibleFor.eq_zero_of_nonneg (hT : IsPointedTriple a b c z)
    (h : IsTriangleAdmissibleFor K f true) (h₁ : IsDoublyPeriodicDomain a b z P₁)
    (h₂ : IsDoublyPeriodicDomain b c z P₂) (h₃ : IsDoublyPeriodicDomain a c z P₃)
    (hk : K P₁ + K P₂ + K P₃ = 0) (h0 : ∀ p ∈ offTriple a b c, 0 ≤ (P₁ + P₂ + P₃) p) {p : S}
    (hp : p ∈ offTriple a b c) : (P₁ + P₂ + P₃) p = 0 := by
  by_contra hne
  obtain ⟨q, hq, hlt⟩ := (h.isWeaklyAdmissibleTripleFor hT _ _ _ _
    ⟨hT.isTriplyPeriodicDomain_sum h₁ h₂ h₃, ⟨p, hp, hne⟩, h₁, h₂, h₃, rfl⟩ hk).2
  exact (h0 q hq).not_gt hlt

end FloerAnalysis

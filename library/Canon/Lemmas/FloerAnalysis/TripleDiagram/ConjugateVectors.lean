/-
Characteristic vectors on the conjugate surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.PermutedBoundary
import Canon.Lemmas.FloerAnalysis.TripleDiagram.CharacteristicVectors
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry

/-!
# Conjugate vectors

On the conjugate surface, with the three families in the same order, a characteristic vector of the
four-manifold of a triple-diagram is one of the conjugate triple.

## Main definition

* `FloerAnalysis.CharacteristicVector.conj`: the vector on the conjugate surface.

## Main result

* `FloerAnalysis.CharacteristicVector.isTriangleAdmissibleFor_conj`: admissibility there.
-/

open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis.Reflection
open FloerTheory.AbsoluteGrading (hasPeriodicBoundary_comm₂₃)

noncomputable section

namespace FloerAnalysis.CharacteristicVector

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} (K : CharacteristicVector a b c z)

/-- A triply periodic domain on the conjugate surface. -/
theorem isTriplyPeriodicDomain_conjFamily {P : ConjSurface S → ℤ} :
    IsTriplyPeriodicDomain (conjFamily a) (conjFamily b) (conjFamily c) (toConj S z) P ↔
      IsTriplyPeriodicDomain a b c z (P ∘ toConj S) := by
  rw [← isTriplyPeriodicDomain_reflect_iff (a := a) (b := b)]
  exact ⟨fun ⟨_, _, _, h⟩ => ⟨_, _, _, hasPeriodicBoundary_comm₂₃ h⟩,
    fun ⟨_, _, _, h⟩ => ⟨_, _, _, hasPeriodicBoundary_comm₂₃ h⟩⟩

/-- **The vector on the conjugate surface.** -/
def conj : CharacteristicVector (conjFamily a) (conjFamily b) (conjFamily c) (toConj S z) where
  toFun P := K (P ∘ toConj S)
  eq_zero P hP := K.eq_zero _ fun h => hP (isTriplyPeriodicDomain_conjFamily.2 h)
  map_add P Q hP hQ := K.map_add _ _ (isTriplyPeriodicDomain_conjFamily.1 hP)
    (isTriplyPeriodicDomain_conjFamily.1 hQ)
  congr P Q hP hQ h := K.congr _ _ (isTriplyPeriodicDomain_conjFamily.1 hP)
    (isTriplyPeriodicDomain_conjFamily.1 hQ) fun p hp => h fun hm => hp <| by
      simpa only [circleSet_conjFamily, ← image_union, (toConj S).injective.mem_set_image] using hm
  even_sub := by
    rintro P _ ⟨ja, jb, jc, ja', jb', jc', h, h', rfl⟩
    have key : ∀ {ja jb jc : Fin d → ℤ}, HasPeriodicBoundary (conjFamily a) (conjFamily b)
        (conjFamily c) (toConj S z) P ja jb jc →
        HasPeriodicBoundary a b c z (P ∘ toConj S) (-ja) (-jb) (-jc) := fun h =>
      hasPeriodicBoundary_reflect_iff.1 (by simpa using hasPeriodicBoundary_comm₂₃ h)
    have hq : ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (conjFamily b i) (conjFamily c j) =
        -∑ i, ∑ j, (-jb) i * (-jc') j * algebraicIntersection (b i) (c j) := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show algebraicIntersection (conjFamily b i) (conjFamily c j) = _ from
        algebraicIntersection_reflect (c j) (b i), algebraicIntersection_swap (c j) (b i)]
      simp
    rw [hq, sub_neg_eq_add, Int.even_add]
    exact Int.even_sub.1 (K.even_sub _ _ ⟨_, _, _, _, _, _, key h, key h', rfl⟩)

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The points off the conjugate triple. -/
theorem offTriple_conjFamily :
    offTriple (conjFamily a) (conjFamily b) (conjFamily c) = toConj S '' offTriple a b c := by
  rw [← offTriple_reflect, offTriple, offTriple, union_right_comm]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- A doubly periodic domain on the conjugate surface. -/
theorem isDoublyPeriodicDomain_of_conjFamily {P : ConjSurface S → ℤ}
    (h : IsDoublyPeriodicDomain (conjFamily a) (conjFamily b) (toConj S z) P) :
    IsDoublyPeriodicDomain a b z (P ∘ toConj S) := by
  refine Manifold3.IsPeriodicDomain.comp (toConj S).isEmbedding ?_
  rwa [image_univ, (toConj S).range_coe, image_singleton, ← circleSet_conjFamily,
    ← circleSet_conjFamily]

variable {K}

/-- **Admissibility on the conjugate surface.** -/
theorem isTriangleAdmissibleFor_conj {f : Flavour} {r : Bool} (h : IsTriangleAdmissibleFor K f r) :
    IsTriangleAdmissibleFor K.conj f r := by
  have hne : ∀ {P : ConjSurface S → ℤ} {p : ℤ → Prop},
      (∃ x ∈ offTriple (conjFamily a) (conjFamily b) (conjFamily c), p (P x)) ↔
        ∃ x ∈ offTriple a b c, p ((P ∘ toConj S) x) := fun {P p} => by
    rw [offTriple_conjFamily, exists_mem_image]
    rfl
  have hsum : ∀ {P P₁ P₂ P₃ : ConjSurface S → ℤ}, IsDoublyPeriodicSum (conjFamily a) (conjFamily b)
      (conjFamily c) (toConj S z) P P₁ P₂ P₃ → IsDoublyPeriodicSum a b c z (P ∘ toConj S)
        (P₁ ∘ toConj S) (P₂ ∘ toConj S) (P₃ ∘ toConj S) := by
    rintro P P₁ P₂ P₃ ⟨h, h0, h₁, h₂, h₃, rfl⟩
    exact ⟨isTriplyPeriodicDomain_conjFamily.1 h, (hne (p := (· ≠ 0))).1 h0,
      isDoublyPeriodicDomain_of_conjFamily h₁, isDoublyPeriodicDomain_of_conjFamily h₂,
      isDoublyPeriodicDomain_of_conjFamily h₃, rfl⟩
  refine ⟨fun hf P P₁ P₂ P₃ hP n hn => hne.2 (h.1 hf _ _ _ _ (hsum hP) n hn), fun hf => ?_,
    fun hf P hP h0 n hn => hne.2 (h.2.2 hf _ (isDoublyPeriodicDomain_of_conjFamily hP)
      ((hne (p := (· ≠ 0))).1 h0) n hn)⟩
  have h := h.2.1 hf
  cases r
  · exact fun P P₁ P₂ P₃ hP => (h _ _ _ _ (hsum hP)).imp hne.2 hne.2
  · exact fun P P₁ P₂ P₃ hP hk => (h _ _ _ _ (hsum hP) hk).imp hne.2 hne.2

end FloerAnalysis.CharacteristicVector

end

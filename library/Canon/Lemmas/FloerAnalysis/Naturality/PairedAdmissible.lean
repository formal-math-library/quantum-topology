/-
The admissibility of a triple of families of circles for given values on the periodic domains of
its pairs, and its relation to the admissibility of a triple-diagram.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.Admissible
import Canon.Lemmas.FloerAnalysis.Naturality.PeriodicSums
import Canon.Lemmas.FloerAnalysis.Naturality.SurfaceFamilies

/-!
# Admissibility for given pairings

For proofs it is convenient to take the values of the first Chern class on the periodic domains of
the three pairs of families as three relations.

## Main definition

* `FloerAnalysis.IsAdmissibleForPairings`: admissibility for three relations.

## Main results

* `FloerAnalysis.isAdmissibleForPairings_reverse`: the families in the opposite order.
* `FloerAnalysis.IsTriangleAdmissibleFor.isAdmissibleForPairings`: a triple-diagram that is
  admissible for a `Spin^c` structure is so for pairings with the values of its first Chern class.
-/

open HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis

/-- The triple `(A, B, C)` of families of circles on the surface `S`, pointed at `z`, is admissible
as the flavour `f` asks for the relations `c₁`, `c₂`, `c₃` between the periodic domains of its pairs
and integers: for a flavour with a negative level a non-zero sum of three periodic domains with
values that add up to `2 n ≥ 0` has a multiplicity above `n`, and for the others one with values
that add up to zero has multiplicities of both signs. -/
def IsAdmissibleForPairings {M : Type*} [TopologicalSpace M] {g : ℕ} (S : Set M)
    (A B C : Fin g → Circle → M) (z : M) (c₁ c₂ c₃ : (M → ℤ) → ℤ → Prop) (f : Flavour) : Prop :=
  let R := S \ (Manifold3.circleSet A ∪ Manifold3.circleSet B ∪ Manifold3.circleSet C)
  ∀ P₁ P₂ P₃ : M → ℤ,
    Manifold3.IsPeriodicDomain S (Manifold3.circleSet A) (Manifold3.circleSet B) {z} P₁ →
    Manifold3.IsPeriodicDomain S (Manifold3.circleSet B) (Manifold3.circleSet C) {z} P₂ →
    Manifold3.IsPeriodicDomain S (Manifold3.circleSet A) (Manifold3.circleSet C) {z} P₃ →
    (∃ p ∈ R, P₁ p + P₂ p + P₃ p ≠ 0) →
    ∀ k₁ k₂ k₃ : ℤ, c₁ P₁ k₁ → c₂ P₂ k₂ → c₃ P₃ k₃ →
      ((-1 : ℤ) ∈ f.levels →
        ∀ n : ℕ, k₁ + k₂ + k₃ = 2 * n → ∃ p ∈ R, (n : ℤ) < P₁ p + P₂ p + P₃ p) ∧
      ((-1 : ℤ) ∉ f.levels → k₁ + k₂ + k₃ = 0 →
        (∃ p ∈ R, 0 < P₁ p + P₂ p + P₃ p) ∧ ∃ p ∈ R, P₁ p + P₂ p + P₃ p < 0)

/-- **Admissibility of triples is kept** when the order of the three families is reversed, as the
pairings go along with the pairs. -/
theorem isAdmissibleForPairings_reverse {M : Type*} [TopologicalSpace M] {g : ℕ} {S S' : Set M}
    {A B C : Fin g → Circle → M} {z : M} {c₁ c₂ c₃ c₁' c₂' c₃' : (M → ℤ) → ℤ → Prop} {f : Flavour}
    (h : IsAdmissibleForPairings S A B C z c₁ c₂ c₃ f) (hS : S' = S)
    (h₁ : ∀ P k, c₂' P k → c₁ P k) (h₂ : ∀ P k, c₁' P k → c₂ P k)
    (h₃ : ∀ P k, c₃' P k → c₃ P k) :
    IsAdmissibleForPairings S' C B A z c₁' c₂' c₃' f := by
  subst hS
  intro P₁ P₂ P₃ hP₁ hP₂ hP₃ hne k₁ k₂ k₃ hk₁ hk₂ hk₃
  have hR : S' \ (Manifold3.circleSet A ∪ Manifold3.circleSet B ∪ Manifold3.circleSet C) =
      S' \ (Manifold3.circleSet C ∪ Manifold3.circleSet B ∪ Manifold3.circleSet A) := by
    ext p
    simp only [Set.mem_sdiff, Set.mem_union]
    tauto
  have hsum : ∀ p, P₁ p + P₂ p + P₃ p = P₂ p + P₁ p + P₃ p := fun p => by rw [add_comm (P₁ p)]
  have hk : k₁ + k₂ + k₃ = k₂ + k₁ + k₃ := by rw [add_comm k₁]
  obtain ⟨p, hp, hp'⟩ := hne
  have key := h P₂ P₁ P₃ (isPeriodicDomain_swap hP₂) (isPeriodicDomain_swap hP₁)
    (isPeriodicDomain_swap hP₃) ⟨p, hR.symm ▸ hp, hsum p ▸ hp'⟩ k₂ k₁ k₃ (h₁ _ _ hk₂) (h₂ _ _ hk₁)
    (h₃ _ _ hk₃)
  simp only [hR, ← hsum, ← hk] at key
  exact key

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {a b c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {f : Flavour}

/-- A periodic domain in the manifold, read on the surface of a diagram. -/
theorem isDoublyPeriodicDomain_comp_inclusion {P : X.carrier → ℤ}
    (h : Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ a i)
      (Manifold3.circleSet fun i => D.inclusion ∘ b i) {D.inclusion D.basepoint} P) :
    IsDoublyPeriodicDomain a b D.basepoint (P ∘ D.inclusion) := by
  refine Manifold3.IsPeriodicDomain.comp D.isDiagram.complexStructure.isEmbedding ?_
  rwa [Set.image_univ, D.isDiagram.complexStructure.range_eq, Set.image_singleton,
    ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp]

/-- **Admissibility for pairings.**  A triple-diagram on the surface of a diagram that is admissible
for a `Spin^c` structure on its four-manifold is so for relations that hold of the values of the
first Chern class only. -/
theorem IsTriangleAdmissibleFor.isAdmissibleForPairings
    {K : CharacteristicVector a b c D.basepoint} (h : IsTriangleAdmissibleFor K f true)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (hab : Crosses a b)
    (hac : Crosses a c) (hbc : Crosses b c) {c₁ c₂ c₃ : (X.carrier → ℤ) → ℤ → Prop}
    (h₁ : ∀ P k, Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ a i)
      (Manifold3.circleSet fun i => D.inclusion ∘ b i) {D.inclusion D.basepoint} P →
        c₁ P k → K (P ∘ D.inclusion) = k)
    (h₂ : ∀ P k, Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ b i)
      (Manifold3.circleSet fun i => D.inclusion ∘ c i) {D.inclusion D.basepoint} P →
        c₂ P k → K (P ∘ D.inclusion) = k)
    (h₃ : ∀ P k, Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ a i)
      (Manifold3.circleSet fun i => D.inclusion ∘ c i) {D.inclusion D.basepoint} P →
        c₃ P k → K (P ∘ D.inclusion) = k) :
    IsAdmissibleForPairings (D.lowerBody ∩ D.upperBody) (fun i => D.inclusion ∘ a i)
      (fun i => D.inclusion ∘ b i) (fun i => D.inclusion ∘ c i) (D.inclusion D.basepoint) c₁ c₂ c₃
      f := by
  have hR : D.inclusion '' offTriple a b c = (D.lowerBody ∩ D.upperBody) \
      ((Manifold3.circleSet fun i => D.inclusion ∘ a i) ∪
        (Manifold3.circleSet fun i => D.inclusion ∘ b i) ∪
          Manifold3.circleSet fun i => D.inclusion ∘ c i) := by
    rw [offTriple, D.image_compl, Set.image_union, Set.image_union, ← Manifold3.circleSet_comp,
      ← Manifold3.circleSet_comp, ← Manifold3.circleSet_comp]
  rw [IsAdmissibleForPairings, ← hR]
  intro P₁ P₂ P₃ p₁ p₂ p₃ hne k₁ k₂ k₃ e₁ e₂ e₃
  have d₁ := isDoublyPeriodicDomain_comp_inclusion p₁
  have d₂ := isDoublyPeriodicDomain_comp_inclusion p₂
  have d₃ := isDoublyPeriodicDomain_comp_inclusion p₃
  rw [Set.exists_mem_image] at hne
  have hs : IsDoublyPeriodicSum a b c D.basepoint _ _ _ _ :=
    ⟨isTriplyPeriodicDomain_sum ha hb hc hab hac hbc d₁ d₂ d₃, hne, d₁, d₂, d₃, rfl⟩
  simp only [Set.exists_mem_image]
  rw [← h₁ _ _ p₁ e₁, ← h₂ _ _ p₂ e₂, ← h₃ _ _ p₃ e₃]
  exact ⟨fun hf => h.1 hf _ _ _ _ hs, fun hf => h.2.1 hf _ _ _ _ hs⟩

end FloerAnalysis

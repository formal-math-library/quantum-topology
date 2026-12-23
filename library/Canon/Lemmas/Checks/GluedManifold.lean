/-
Finitary manifolds as the least class that contains Euclidean space.
-/
import Canon.Lemmas.FurtherTheory.GluedManifold.Circle

/-!
# Finitary manifolds and the closure of Euclidean space under collar-gluings

Ayala, Francis and Tanaka define the finitary manifolds as the least class of manifolds that
contains the basics and is closed under collar-gluings. Their example, that a disjoint union is a
collar-gluing, shows that the finite disjoint unions of copies of `ℝ^n`, from which the definition
of the library starts, need not be given separately: the empty manifold and `ℝ^n` are enough.

## Main results

* `Checks.isCollarGluing_sum`: the function that is `-1` on one summand and `1` on the other is a
  collar-gluing of a disjoint union.
* `Checks.isGluedManifold_iff_forall`: the finitary manifolds are the least class, invariant under
  homeomorphisms, that contains the empty space and `ℝ^n` and is closed under collar-gluings.
-/

universe u

open FactorizationHomology FurtherTheory Set Topology

namespace Checks

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A space homeomorphic to a topological manifold is one. -/
theorem isManifold_of_homeomorph (e : M ≃ₜ N) (h : IsCollarGluing.IsManifold n M) :
    IsCollarGluing.IsManifold n N := by
  obtain ⟨_, _, ⟨_⟩⟩ := h
  exact ⟨e.t2Space, e.symm.secondCountableTopology, ⟨e.chartedSpace⟩⟩

/-- A disjoint union of two topological manifolds is one. -/
theorem isManifold_sum (hM : IsCollarGluing.IsManifold n M) (hN : IsCollarGluing.IsManifold n N) :
    IsCollarGluing.IsManifold n (M ⊕ N) := by
  obtain ⟨_, _, ⟨_⟩⟩ := hM
  obtain ⟨_, _, ⟨_⟩⟩ := hN
  exact ⟨inferInstance, inferInstance, ⟨inferInstance⟩⟩

variable (M N) in
/-- The function on a disjoint union that is `-1` on the first summand and `1` on the second. -/
def sumHeight : C(M ⊕ N, ℝ) :=
  ⟨Sum.elim (fun _ => -1) fun _ => 1, by fun_prop⟩

/-- A disjoint union of manifolds is a collar-gluing with an empty collar. -/
theorem isCollarGluing_sum (hM : IsCollarGluing.IsManifold n M)
    (hN : IsCollarGluing.IsManifold n N) : IsCollarGluing n (sumHeight M N) := by
  have : IsEmpty (sumHeight M N ⁻¹' Ioo (-1 : ℝ) 1) :=
    ⟨fun ⟨x, hx⟩ => by rcases x with x | x <;> simp [sumHeight] at hx⟩
  refine isCollarGluing_of_homeomorph_prod (F := PEmpty.{1}) _ (isManifold_sum hM hN) ?_
    ⟨ChartedSpace.empty _ _⟩ Homeomorph.empty fun x => (IsEmpty.false x).elim
  rintro (x | x) <;> simp [sumHeight]

variable (M N) in
/-- The two pieces of this collar-gluing are the two summands. -/
theorem nonempty_homeomorph_sumHeight :
    Nonempty (M ≃ₜ sumHeight M N ⁻¹' Ico (-1 : ℝ) 1) ∧
      Nonempty (N ≃ₜ sumHeight M N ⁻¹' Ioc (-1 : ℝ) 1) := by
  have hl : ∀ x : M, Sum.inl x ∈ sumHeight M N ⁻¹' Ico (-1 : ℝ) 1 := fun x => by simp [sumHeight]
  have hr : ∀ x : N, Sum.inr x ∈ sumHeight M N ⁻¹' Ioc (-1 : ℝ) 1 := fun x => by simp [sumHeight]
  refine ⟨⟨(IsEmbedding.inl.codRestrict _ hl).toHomeomorphOfSurjective ?_⟩,
    ⟨(IsEmbedding.inr.codRestrict _ hr).toHomeomorphOfSurjective ?_⟩⟩
  · rintro ⟨x | x, hx⟩
    · exact ⟨x, rfl⟩
    · simp [sumHeight] at hx
  · rintro ⟨x | x, hx⟩
    · simp [sumHeight] at hx
    · exact ⟨x, rfl⟩

/-- `k + 1` copies of a space are `k` copies and one more. -/
def finSuccProd (k : ℕ) (X : Type*) [TopologicalSpace X] :
    (Fin k × X) ⊕ X ≃ₜ Fin (k + 1) × X :=
  (((Homeomorph.refl _).sumCongr (Homeomorph.uniqueProd (Fin 1) X).symm).trans
    Homeomorph.sumProdDistrib.symm).trans
      (finSumFinEquiv.toHomeomorphOfDiscrete.prodCongr (Homeomorph.refl X))

/-- A finite disjoint union of copies of `ℝ^n` is a topological manifold. -/
theorem isManifold_fin_prod (n k : ℕ) :
    IsCollarGluing.IsManifold n (Fin k × EuclideanSpace ℝ (Fin n)) := by
  induction k with
  | zero => exact ⟨inferInstance, inferInstance, ⟨ChartedSpace.empty _ _⟩⟩
  | succ k ih =>
    exact isManifold_of_homeomorph (finSuccProd k _)
      (isManifold_sum ih ⟨inferInstance, inferInstance, ⟨inferInstance⟩⟩)

/-- A space homeomorphic to a finitary manifold is one. -/
theorem isGluedManifold_of_homeomorph {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (h : IsGluedManifold n M) (e : M ≃ₜ N) : IsGluedManifold n N := by
  induction h generalizing N with
  | disks k e' => exact .disks k (e.symm.trans e')
  | glue f hf _ _ _ h₁ h₂ h₀ =>
    exact .glue _ (GluedManifold.isCollarGluing_comp_homeomorph hf e.symm)
      (h₁ (e.subtype fun x => by simp)) (h₂ (e.subtype fun x => by simp))
      (h₀ ((e.subtype fun x => by simp).prodCongr (Homeomorph.refl ℝ)))

/-- The finitary manifolds of dimension `n` are the least class of spaces, invariant under
homeomorphisms, that contains the empty space and `ℝ^n` and is closed under collar-gluings. -/
theorem isGluedManifold_iff_forall {M : Type u} [TopologicalSpace M] :
    IsGluedManifold n M ↔ ∀ Q : ∀ (X : Type u) [TopologicalSpace X], Prop,
      (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y], (X ≃ₜ Y) → Q X → Q Y) →
      Q PEmpty → Q (ULift (EuclideanSpace ℝ (Fin n))) →
      (∀ (X : Type u) [TopologicalSpace X] (f : C(X, ℝ)), IsCollarGluing n f →
        Q (f ⁻¹' Ico (-1 : ℝ) 1) → Q (f ⁻¹' Ioc (-1 : ℝ) 1) → Q ((f ⁻¹' {(0 : ℝ)}) × ℝ) → Q X) →
      Q M := by
  refine ⟨fun h Q hh h₀ h₁ hg => ?_, fun h => ?_⟩
  · have hd : ∀ k : ℕ, Q (ULift.{u} (Fin k × EuclideanSpace ℝ (Fin n))) := by
      intro k
      induction k with
      | zero => exact hh PEmpty _ Homeomorph.empty h₀
      | succ k ih =>
        let D := ULift.{u} (Fin k × EuclideanSpace ℝ (Fin n))
        let R := ULift.{u} (EuclideanSpace ℝ (Fin n))
        have hD : IsCollarGluing.IsManifold n D :=
          isManifold_of_homeomorph Homeomorph.ulift.symm (isManifold_fin_prod n k)
        have hR : IsCollarGluing.IsManifold n R :=
          isManifold_of_homeomorph Homeomorph.ulift.symm
            ⟨inferInstance, inferInstance, ⟨inferInstance⟩⟩
        obtain ⟨⟨l⟩, ⟨r⟩⟩ := nonempty_homeomorph_sumHeight D R
        have : IsEmpty (sumHeight D R ⁻¹' {(0 : ℝ)}) :=
          ⟨fun ⟨x, hx⟩ => by rcases x with x | x <;> simp [sumHeight] at hx⟩
        exact hh (D ⊕ R) _ (((Homeomorph.ulift.sumCongr Homeomorph.ulift).trans
          (finSuccProd k _)).trans Homeomorph.ulift.symm)
          (hg _ _ (isCollarGluing_sum hD hR) (hh _ _ l ih) (hh _ _ r h₁)
            (hh _ _ Homeomorph.empty h₀))
    induction h with
    | disks k e => exact hh _ _ (Homeomorph.ulift.trans e.symm) (hd k)
    | glue f hf _ _ _ h₁ h₂ h₀ => exact hg _ f hf h₁ h₂ h₀
  · exact h _ (fun X Y _ _ e hX => isGluedManifold_of_homeomorph hX e)
      (.disks 0 Homeomorph.empty)
      (.disks 1 (Homeomorph.ulift.trans (Homeomorph.uniqueProd (Fin 1) _).symm))
      fun X _ f hf h₁ h₂ h₀ => .glue f hf h₁ h₂ h₀

end Checks

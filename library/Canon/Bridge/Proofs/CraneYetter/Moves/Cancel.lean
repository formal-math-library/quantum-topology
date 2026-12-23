import Canon.Bridge.Proofs.CraneYetter.Moves.Completeness
import Canon.Other.Proofs.Lemmas.StateSum.FifteenJSymmetry

/-!
# A pair of opposite 4-simplices

A positive and a negative 4-simplex with the same vertices, contracted over the tetrahedra of
their even faces with the labels of the three triangles shared by two of these faces summed, give
the dimension of the category times the composites through the remaining interior triangle,
paired by the trace.

## Main results

* `CraneYetter.Bridge.sum_fifteenJPos_mul_fifteenJNeg`: the cancellation.
-/

open CategoryTheory MonoidalCategory Canon Canon.StateSum Module

namespace CraneYetter.Bridge

universe w v u i

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [RibbonCategory C]
  [IsFiniteSemisimpleSpherical k C] [Linear k C] [MonoidalLinear k C] in
/-- A map conjugated by the crossings of a strand over its first factors is the map conjugated by
the crossings with the second factors. -/
theorem crossing_passage {A B A' B' : C} (g : A ⊗ B ⟶ A' ⊗ B') (Z : C) :
    (β_ A Z).hom ▷ B ≫ (α_ Z A B).hom ≫ Z ◁ g ≫ (α_ Z A' B').inv ≫ (β_ A' Z).inv ▷ B' =
      (α_ A Z B).hom ≫ A ◁ (β_ B Z).inv ≫ (α_ A B Z).inv ≫ g ▷ Z ≫ (α_ A' B' Z).hom ≫
        A' ◁ (β_ B' Z).hom ≫ (α_ A' Z B').inv := by
  calc
    _ = 𝟙 ((A ⊗ Z) ⊗ B) ⊗≫ (β_ A Z).hom ▷ B ⊗≫ Z ◁ g ⊗≫ (β_ A' Z).inv ▷ B' ⊗≫
          𝟙 ((A' ⊗ Z) ⊗ B') := by monoidal
    _ = 𝟙 ((A ⊗ Z) ⊗ B) ⊗≫ A ◁ (β_ B Z).inv ⊗≫ g ▷ Z ⊗≫ A' ◁ (β_ B' Z).hom ⊗≫
          𝟙 ((A' ⊗ Z) ⊗ B') := braiding_passage g Z
    _ = _ := by monoidal

variable {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C} {μ : Type*} [Fintype μ]
  {a034 a023 a012 a234 a124 a014 x y : C}

/-- A positive and a negative simplex contracted over their even faces, the three triangles
between these summed over the family. -/
theorem sum_fifteenJPos_mul_fifteenJNeg (hJ : IsCompleteSimpleFamily k J)
    (E4 : ∀ a013 a123, Frame k (a023 ⊗ a012) (J a123 ⊗ J a013) μ)
    (E2 : ∀ a013 a134, Frame k (a034 ⊗ J a013) (J a134 ⊗ a014) μ)
    (E0 : ∀ a134 a123, Frame k (J a134 ⊗ J a123) (a234 ⊗ a124) μ)
    (D3 : a124 ⊗ a014 ⟶ x ⊗ a012) (D1 : a234 ⊗ x ⟶ a034 ⊗ a023)
    (U1 : a034 ⊗ a023 ⟶ a234 ⊗ y) (U3 : y ⊗ a012 ⟶ a124 ⊗ a014) :
    ∑ a134, ∑ a123, ∑ a013, (qdim k (J a134) * qdim k (J a123) * qdim k (J a013)) *
      ∑ i0, ∑ i2, ∑ i4,
        fifteenJPos k ((E4 a013 a123).vec i4) ((E2 a013 a134).vec i2) ((E0 a134 a123).vec i0)
          D3 D1 *
        fifteenJNeg k U1 U3 ((E0 a134 a123).dual i0) ((E2 a013 a134).dual i2)
          ((E4 a013 a123).dual i4) =
      familyDimension k J *
        traceScalar k ((a034 ⊗ a023) ⊗ a012) (through U1 U3 ≫ backThrough D3 D1) := by
  set Q : (a234 ⊗ a124) ⊗ a014 ⟶ a034 ⊗ a023 ⊗ a012 :=
    (α_ a234 a124 a014).hom ≫ backThrough D3 D1 ≫ (α_ a034 a023 a012).hom with hQ
  set U : a034 ⊗ a023 ⊗ a012 ⟶ (a234 ⊗ a124) ⊗ a014 :=
    (α_ a034 a023 a012).inv ≫ through U1 U3 ≫ (α_ a234 a124 a014).inv with hU
  let Γ : ∀ a134 a123, (J a134 ⊗ a014) ⊗ J a123 ⟶ (J a134 ⊗ J a123) ⊗ a014 := fun a134 a123 =>
    (α_ (J a134) a014 (J a123)).hom ≫ J a134 ◁ (β_ a014 (J a123)).hom ≫
      (α_ (J a134) (J a123) a014).inv
  let Γ' : ∀ a134 a123, (J a134 ⊗ J a123) ⊗ a014 ⟶ (J a134 ⊗ a014) ⊗ J a123 := fun a134 a123 =>
    (α_ (J a134) (J a123) a014).hom ≫ J a134 ◁ (β_ a014 (J a123)).inv ≫
      (α_ (J a134) a014 (J a123)).inv
  have hpos : ∀ a134 a123 a013 (g4 : a023 ⊗ a012 ⟶ J a123 ⊗ J a013)
      (g2 : a034 ⊗ J a013 ⟶ J a134 ⊗ a014) (g0 : J a134 ⊗ J a123 ⟶ a234 ⊗ a124),
      fifteenJPos k g4 g2 g0 D3 D1 = traceScalar k _ ((Γ a134 a123 ≫ g0 ▷ a014 ≫ Q) ≫
        backThrough (g4 ≫ (β_ (J a013) (J a123)).inv) g2) := by
    intro a134 a123 a013 g4 g2 g0
    rw [traceScalar_comp_comm, fifteenJPos, ← traceScalar_apply]
    congr 1
    rw [reassoc_of% (crossing_passage g2 (J a123))]
    simp [backThrough, hQ, Γ]
  have hneg : ∀ a134 a123 a013 (f4 : J a123 ⊗ J a013 ⟶ a023 ⊗ a012)
      (f2 : J a134 ⊗ a014 ⟶ a034 ⊗ J a013) (f0 : a234 ⊗ a124 ⟶ J a134 ⊗ J a123),
      fifteenJNeg k U1 U3 f0 f2 f4 = traceScalar k _ (U ≫ f0 ▷ a014 ≫ Γ' a134 a123 ≫
        through f2 ((β_ (J a013) (J a123)).hom ≫ f4)) := by
    intro a134 a123 a013 f4 f2 f0
    rw [fifteenJNeg, ← traceScalar_apply]
    congr 1
    rw [reassoc_of% (crossing_passage f2 (J a123))]
    simp [through, hU, Γ']
  have hinner : ∀ a134 a123 (g0 : J a134 ⊗ J a123 ⟶ a234 ⊗ a124)
      (f0 : a234 ⊗ a124 ⟶ J a134 ⊗ J a123),
      ∑ a013, qdim k (J a013) * ∑ i2, ∑ i4,
        fifteenJPos k ((E4 a013 a123).vec i4) ((E2 a013 a134).vec i2) g0 D3 D1 *
          fifteenJNeg k U1 U3 f0 ((E2 a013 a134).dual i2) ((E4 a013 a123).dual i4) =
        traceScalar k _ (U ≫ (f0 ≫ g0) ▷ a014 ≫ Q) := by
    intro a134 a123 g0 f0
    have h := sum_trace_through_smul hJ (fun a013 => (E2 a013 a134).symm)
      (fun a013 => (E4 a013 a123).symm.map
        (Linear.homCongr k (β_ (J a013) (J a123)).symm (Iso.refl (a023 ⊗ a012)))
        (Linear.homCongr k (Iso.refl (a023 ⊗ a012)) (β_ (J a013) (J a123)).symm).toLinearMap
        (fun a b => by
          simp only [LinearEquiv.coe_coe, Linear.homCongr_apply, Iso.refl_inv, Iso.refl_hom,
            Iso.symm_hom, Iso.symm_inv, Category.id_comp, Category.comp_id]
          rw [traceScalar_comp_comm ((β_ (J a013) (J a123)).hom ≫ a)]
          simp [traceScalar_comp_comm a]))
      (Γ a134 a123 ≫ g0 ▷ a014 ≫ Q)
    have h' := congrArg (fun m => traceScalar k _ (U ≫ f0 ▷ a014 ≫ Γ' a134 a123 ≫ m)) h
    have hΓ : Γ' a134 a123 ≫ Γ a134 a123 = 𝟙 _ := by simp [Γ, Γ']
    simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, smul_eq_mul] at h'
    rw [reassoc_of% hΓ] at h'
    rw [comp_whiskerRight, Category.assoc (f0 ▷ a014), ← h']
    simp [hpos, hneg, Frame.map, Frame.symm, Linear.homCongr_apply]
  calc _ = ∑ a134, ∑ a123, (qdim k (J a134) * qdim k (J a123)) * ∑ i0,
        traceScalar k _ (U ≫ ((E0 a134 a123).dual i0 ≫ (E0 a134 a123).vec i0) ▷ a014 ≫ Q) := by
        refine Finset.sum_congr rfl fun a134 _ => Finset.sum_congr rfl fun a123 _ => ?_
        simp only [← hinner, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
    _ = familyDimension k J * traceScalar k _ (U ≫ Q) := by
        have h := congrArg (fun m => traceScalar k _ (U ≫ m ▷ a014 ≫ Q))
          (sum_bubble hJ (a234 ⊗ a124) E0)
        simpa [Preadditive.sum_comp, Preadditive.comp_sum, sum_whiskerRight] using h
    _ = _ := by
        rw [hU, hQ, Category.assoc, traceScalar_comp_comm]
        simp

end CraneYetter.Bridge

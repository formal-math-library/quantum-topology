/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.Sliding
import Canon.Lemmas.DefectTQFT.GModular.KirbyColour
import Canon.Lemmas.TensorCat.GCentre.Extend
import Canon.Lemmas.TensorCat.GCentre.Segment
import Canon.Lemmas.TensorCat.PivotalDim

/-!
# The average at a vertex of the weights of a coupon

A weight of a coupon gives for the labels `t` of one degree morphisms `S t ⊗ A ⟶ S t ⊗ B`, and so
a family natural in all objects.  Its average over the labels pushed across a vertex is the
identity beside one morphism `A ⟶ B`, the weighted sum of the left partial traces: averaged
weights are weights of morphisms.

## Main results

* `FieldTheoryResults.SurgeryHQFT.sum_leftPartialTrace_slide`: the average at an object of any degree.
-/

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Semisimple Pivotal
open CategoryTheory.PivotalCategoryB (scalarDim)
open DefectTQFT

universe w w' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

attribute [local instance] PivotalCategoryB.leftDualPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C] {γ : Grading G C}

/-- **The average at a vertex**: for a family natural in all objects, the sum over a
representative family `r` of degree `b` of the left partial traces of its values at the
`r j ⊗ U`, weighted by the dimensions, is `U` beside the weighted sum over a representative
family `s` of degree `b * g`, for `U` of degree `g`. -/
theorem sum_leftPartialTrace_slide (hγ : γ.IsGFusion k) {a b g : G} {n m : ℕ}
    {s : Fin n → C} {r : Fin m → C} (hs : γ.IsRepresentativeSimples k a s)
    (hr : γ.IsRepresentativeSimples k b r) (hbg : b * g = a) {U : C} (hU : γ.component g U)
    {A B : C} (M : ∀ W : C, W ⊗ A ⟶ W ⊗ B)
    (hM : ∀ {W W' : C} (f : W ⟶ W'), f ▷ A ≫ M W' = M W ≫ f ▷ B) :
    ∑ j, scalarDim k (r j) • leftPartialTrace (r j) ((r j)ᘁ : C)
        ((α_ (r j) U A).inv ≫ M (r j ⊗ U) ≫ (α_ (r j) U B).hom) =
      U ◁ ∑ i, scalarDim k (s i) • leftPartialTrace (s i) ((s i)ᘁ : C) (M (s i)) := by
  classical
  have hunit := hγ.unit_end
  have h1 : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 := Grading.id_ne_zero_of_end_bijective hunit
  have hd : ∀ X : C, Pivotal.rightTrace X (Xᘁ : C) (𝟙 X) = scalarDim k X • 𝟙 (𝟙_ C) :=
    PivotalCategoryB.rightTrace_leftDualPairing_id_of_isSpherical k hunit
  have hne : ∀ {c : G} {l : ℕ} {t : Fin l → C} (_ : γ.IsRepresentativeSimples k c t) (i : Fin l),
      scalarDim k (t i) ≠ 0 := fun {c l t} ht i h => by
    refine hγ.rightTrace_id_ne_zero (t i) ((t i)ᘁ : C) (Grading.id_ne_zero_of_end_bijective
      (ht.end_scalar i)) (Grading.GCentre.exists_eq_smul ht i) ?_
    rw [hd, h, zero_smul]
  let D : ∀ j, Decomposition s (r j ⊗ U) := fun j =>
    (hs.nonempty_decomposition (hbg ▸ γ.tensor_mem (hr.mem j) hU)).some
  have hD' : ∀ i, Nonempty (Decomposition (fun j => ((r j)ᘁ : C)) (U ⊗ ((s i)ᘁ : C))) := by
    intro i
    obtain ⟨l, T, hT⟩ := hγ.exists_simples b⁻¹
    obtain ⟨e, he⟩ := KirbyColour.exists_equiv_dual hr (hγ := hγ) hT
    have hX : γ.component b⁻¹ (U ⊗ ((s i)ᘁ : C)) := by
      have h := γ.tensor_mem hU (γ.of_exactPairing_right (s i) ((s i)ᘁ : C) (hs.mem i))
      rwa [← hbg, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul] at h
    exact ⟨(hT.nonempty_decomposition hX).some.mapIso e.symm fun p =>
      eqToIso (congrArg T (e.apply_symm_apply p).symm) ≪≫ (he _).1.some.symm⟩
  let D' := fun i => (hD' i).some
  have hext : ∀ j, M (r j ⊗ U) =
      ∑ i, ∑ t, (D j).proj i t ▷ A ≫ M (s i) ≫ (D j).incl i t ▷ B := fun j => by
    calc M (r j ⊗ U) = (∑ i, ∑ t, (D j).proj i t ≫ (D j).incl i t) ▷ A ≫ M (r j ⊗ U) := by
          rw [(D j).sum_proj_incl, id_whiskerRight, Category.id_comp]
      _ = _ := by
          simp only [sum_whiskerRight, Preadditive.sum_comp, comp_whiskerRight, Category.assoc, hM]
  simp only [hext]
  exact sum_leftPartialTrace_extension s (fun i => ((s i)ᘁ : C)) r (fun j => ((r j)ᘁ : C)) h1
    (fun i => scalarDim k (s i)) (fun i => hd _) (fun j => scalarDim k (r j)) (fun j => hd _)
    (hne hs) (hne hr) (Grading.GCentre.exists_eq_smul hs) (fun i i' h f => hs.eq_zero i i' h f)
    (fun j => scalarEnd_dual (r j) ((r j)ᘁ : C) (Grading.GCentre.exists_eq_smul hr j))
    (fun j j' h f =>
      (homOrthogonal_dual (X' := fun p => ((r p)ᘁ : C)) hr.homOrthogonal).eq_zero h f) U
    (fun j i => (D j).incl i) (fun j i => (D j).proj i) (fun j => (D j).sum_proj_incl)
    (fun i j => (D' i).incl j) (fun i j => (D' i).proj j) (fun i => (D' i).sum_proj_incl) A
    fun i => M (s i)

end FieldTheoryResults.SurgeryHQFT

end

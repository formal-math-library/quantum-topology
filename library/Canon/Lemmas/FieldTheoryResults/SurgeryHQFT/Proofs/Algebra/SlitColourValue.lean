/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.InducedAbsorption
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.DrawnColours

/-!
# The value of a presentation over the colours of slits

In the centre of a graded fusion category the simple colours of a component of the link, weighted
by their dimensions, can be replaced by the inductions of `x i ⊗ (y j)ᘁ` for two colours of a slit,
and the colour of an arc can be split by partial isometries through such inductions.  So the value
of a presentation is a sum over colours of slits.

## Main results

* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.sum_drawnTrace_induced`: the slit colours of the link.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.value_eq_sum_slit_colours`: the value.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction Module DefectTQFT DefectTQFT.SurgeryHQFT HQFT
open CategoryTheory.PivotalCategoryB (scalarDim)

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] {γ : Grading G C} {Z : BraidedGCrossed k G γ.GCentre}
  {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling Z φ} (Q : SurgeryPresentation P)
  {m : ℕ} {S₁ : Fin m → C} (h₁ : γ.IsRepresentativeSimples k 1 S₁)
  [∀ V : C, HasBiproduct (summand S₁ (Grading.GCentre.duals S₁) V)]

omit [IsSpherical C] in
/-- The degree of a slit coloured by the two families. -/
theorem component_slit (hZ : ∀ g A, Z.grading.component g A ↔ γ.component g A.1) {a b g : G}
    {x y : C} (hx : γ.component a x) (hy : γ.component b y) (hg : g = a * b⁻¹) :
    Z.grading.component g (Grading.GCentre.induced h₁ (x ⊗ (yᘁ : C))) :=
  (hZ _ _).2 (component_induced_tensor_rightDual h₁ hx hy hg)

/-- **The slit colours of the link**: the inductions of `x i ⊗ (y j)ᘁ`, weighted by both
dimensions, give for every component the dimension of the neutral component times the simple
colours of its degree. -/
theorem sum_drawnTrace_induced (hγ : γ.IsGFusion k)
    (hZ : ∀ g A, Z.grading.component g A ↔ γ.component g A.1) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    Z.IsGModular → ∀ {N : G → ℕ} {R : ∀ a, Fin (N a) → γ.GCentre}
      (hR : ∀ a, Z.grading.IsRepresentativeSimples k a (R a)) {M : G → ℕ}
      {y : ∀ a, Fin (M a) → C} (hy : ∀ a, γ.IsRepresentativeSimples k a (y a))
      {e e' : Fin Q.components → G} (he : ∀ c, Q.linkDegree c = e c * (e' c)⁻¹)
      {A : P.graph.Arc → γ.GCentre}
      (hA : ∀ a, Z.grading.component (P.colouring.degree a) (A a))
      (f : ∀ c, rowObj Z A (P.colouring.inputs c) ⟶ rowObj Z A (P.colouring.outputs c)),
    ∑ i : ∀ c, Fin (M (e c)), ∑ j : ∀ c, Fin (M (e' c)),
        (∏ c, scalarDim k (y (e c) (i c))) * (∏ c, scalarDim k (y (e' c) (j c))) *
          Q.drawnTrace hA
            (B := fun c => Grading.GCentre.induced h₁ (y (e c) (i c) ⊗ ((y (e' c) (j c))ᘁ : C)))
            (fun c => component_slit h₁ hZ ((hy _).mem _) ((hy _).mem _) (he c)) f =
      (∑ i, scalarDim k (S₁ i) ^ 2) ^ Q.components *
        ∑ l : ∀ c, Fin (N (Q.linkDegree c)), (∏ c, scalarDim k (R _ (l c))) *
          Q.drawnTrace hA (B := fun c => R _ (l c)) (fun c => (hR _).mem (l c)) f := by
  classical
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  intro hmod N R hR M y hy e e' he A hA f
  have hfin := hmod.1.finite_hom
  set D := ∑ i, scalarDim k (S₁ i) ^ 2
  let F : (∀ c, Fin (N (Q.linkDegree c))) → k := fun l =>
    Q.drawnTrace hA (B := fun c => R _ (l c)) (fun c => (hR _).mem (l c)) f
  let B : ∀ c, Fin (M (e c)) × Fin (M (e' c)) → γ.GCentre := fun c q =>
    Grading.GCentre.induced h₁ (y (e c) q.1 ⊗ ((y (e' c) q.2)ᘁ : C))
  have hB : ∀ c q, Z.grading.component (Q.linkDegree c) (B c q) := fun c q =>
    component_slit h₁ hZ ((hy _).mem _) ((hy _).mem _) (he c)
  -- one choice of slit colours, split into simple objects
  have hsplit : ∀ q : ∀ c, Fin (M (e c)) × Fin (M (e' c)),
      Q.drawnTrace hA (fun c => hB c (q c)) f =
        ∑ l, (∏ c, (finrank k (R _ (l c) ⟶ B c (q c)) : k)) * F l := fun q => by
    choose r s p p' htot hqp hne using fun c => KirbyColour.exists_splitting (hR _) (hB c (q c))
    rw [Q.drawnTrace_eq_sum hmod.1.unit_end hA (fun c => hB c (q c)) f (M := fun _ => Unit)
      (U := fun a _ => A a) (fun a _ => hA a) (fun _ _ => 𝟙 _) (fun _ _ => 𝟙 _) (by simp) (by simp)
      (by simp) (M' := fun c => Fin (r c)) (W := fun c l => R _ (s c l))
      (fun c l => (hR _).mem _) p p' htot hqp, Fintype.sum_unique]
    simp only [rowMap_id, Category.id_comp, Category.comp_id]
    rw [← Finset.sum_fiberwise Finset.univ fun (l : ∀ c, Fin (r c)) c => s c (l c)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F l) fun κ hκ => by
      obtain rfl := (Finset.mem_filter.1 hκ).2
      rfl, Finset.sum_const, nsmul_eq_mul]
    refine congrArg (· * F l) ?_
    simp only [fun c => KirbyColour.finrank_hom_splitting (hR _) (htot c) (hqp c) (hne c) (l c),
      ← Nat.cast_prod, ← Fintype.card_piFinset]
    congr 2
    ext κ
    simp [funext_iff]
  rw [← Fintype.sum_prod_type', ← (Equiv.arrowProdEquivProdArrow _ _ _).sum_comp]
  calc ∑ q : ∀ c, Fin (M (e c)) × Fin (M (e' c)),
        (∏ c, scalarDim k (y (e c) (q c).1)) * (∏ c, scalarDim k (y (e' c) (q c).2)) *
          Q.drawnTrace hA (fun c => hB c (q c)) f
      = ∑ l, (∏ c, ∑ u : Fin (M (e c)) × Fin (M (e' c)),
          scalarDim k (y (e c) u.1) * scalarDim k (y (e' c) u.2) *
            (finrank k (R _ (l c) ⟶ B c u) : k)) * F l := by
        simp only [hsplit, Finset.mul_sum, Fintype.prod_sum, Finset.sum_mul,
          Finset.prod_mul_distrib, ← mul_assoc]
        rw [Finset.sum_comm]
    _ = D ^ Q.components * ∑ l, (∏ c, scalarDim k (R _ (l c))) * F l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← mul_assoc, show D ^ Q.components = ∏ _c : Fin Q.components, D by simp,
          ← Finset.prod_mul_distrib]
        refine congrArg (· * F l) (Finset.prod_congr rfl fun c _ => ?_)
        rw [scalarDim_gCentre_eq hγ, Fintype.sum_prod_type,
          ← sum_scalarDim_mul_finrank_induced_tensor_rightDual hγ h₁ (hy _) (hy _) (R _ (l c))
            (by rw [← he c]; exact (hZ _ _).1 ((hR _).mem _))]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [KirbyColour.finrank_hom_comm (hR _) (hB c (i, j)) (l c)]

/-- **The value over the colours of slits**: with the colours of the arcs split by partial
isometries through objects `U` and the link coloured by the inductions of two colours. -/
theorem value_eq_sum_slit_colours (hγ : γ.IsGFusion k)
    (hZ : ∀ g A, Z.grading.component g A ↔ γ.component g A.1)
    (hdim : ∑ i, scalarDim k (S₁ i) ^ 2 ≠ 0) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    Z.IsGModular → ∀ {N : G → ℕ} {R : ∀ a, Fin (N a) → γ.GCentre}
      (hR : ∀ a, Z.grading.IsRepresentativeSimples k a (R a)) {M : G → ℕ}
      {y : ∀ a, Fin (M a) → C} (hy : ∀ a, γ.IsRepresentativeSimples k a (y a))
      {e e' : Fin Q.components → G} (he : ∀ c, Q.linkDegree c = e c * (e' c)⁻¹)
      {L : P.graph.Arc → Type} [∀ a, Fintype (L a)] {U : ∀ a, L a → γ.GCentre}
      (hU : ∀ a l, Z.grading.component (P.colouring.degree a) (U a l))
      (p : ∀ a l, P.colouring.colour a ⟶ U a l) (q : ∀ a l, U a l ⟶ P.colouring.colour a)
      (_hsum : ∀ a, ∑ l, p a l ≫ q a l = 𝟙 _)
      (_hp : ∀ a l, p a l ≫ q a l ≫ p a l = p a l) (_hq : ∀ a l, q a l ≫ p a l ≫ q a l = q a l),
    Q.value (∑ i, scalarDim k (S₁ i) ^ 2) N R (fun a => (hR a).mem) =
      (∑ i, scalarDim k (S₁ i) ^ 2) ^ (-(2 * Q.components : ℤ) - 1) *
        ∑ i : ∀ c, Fin (M (e c)), ∑ j : ∀ c, Fin (M (e' c)),
          (∏ c, scalarDim k (y (e c) (i c))) * (∏ c, scalarDim k (y (e' c) (j c))) *
            ∑ κ : ∀ a, L a, Q.drawnTrace (fun a => hU a (κ a))
              (B := fun c => Grading.GCentre.induced h₁ (y (e c) (i c) ⊗ ((y (e' c) (j c))ᘁ : C)))
              (fun c => component_slit h₁ hZ ((hy _).mem _) ((hy _).mem _) (he c))
              (fun c => rowMap Z (P.colouring.inputs c) (fun _ a => q a (κ a)) ≫
                P.colouring.hom c ≫ rowMap Z (P.colouring.outputs c) fun _ a => p a (κ a)) := by
  classical
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  intro hmod N R hR M y hy e e' he L _ U hU p q hsum hp hq
  set D := ∑ i, scalarDim k (S₁ i) ^ 2 with hD
  have hu : Function.Bijective (algebraMap k (End (𝟙_ γ.GCentre))) := hmod.1.unit_end
  rw [value_eq_sum_drawnTrace]
  have harc : ∀ (B : Fin Q.components → γ.GCentre)
      (hB : ∀ c, Z.grading.component (Q.linkDegree c) (B c)),
      Q.drawnTrace P.colouring.colour_mem hB P.colouring.hom =
        ∑ κ : ∀ a, L a, Q.drawnTrace (fun a => hU a (κ a)) hB
          (fun c => rowMap Z (P.colouring.inputs c) (fun _ a => q a (κ a)) ≫
            P.colouring.hom c ≫ rowMap Z (P.colouring.outputs c) fun _ a => p a (κ a)) :=
    fun B hB => by
    rw [Q.drawnTrace_eq_sum hu P.colouring.colour_mem hB P.colouring.hom hU p q hsum hp hq
      (M' := fun _ => Unit) (W := fun c _ => B c) (fun c _ => hB c) (fun _ _ => 𝟙 _)
      (fun _ _ => 𝟙 _) (by simp) (by simp)]
    exact Finset.sum_congr rfl fun κ _ => Fintype.sum_unique _
  simp only [← harc]
  rw [Q.sum_drawnTrace_induced h₁ hγ hZ hmod hR hy he P.colouring.colour_mem P.colouring.hom,
    ← hD, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ hdim]
  congr 2
  ring

end FieldTheoryResults.SurgeryHQFT.SurgeryPresentation

end

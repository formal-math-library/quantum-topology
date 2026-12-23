/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.CentreAnomaly
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.InducedAbsorption

/-!
# The surgery value of the centre as a sum over the colours of a page

The value of a presentation for the centre of a graded fusion category and the dimension of its
neutral component is a sum over the colours of a page of the book of the presentation: two colours
for each component and six on the rim, with their dimensions as weights, of the linear traces of
the closing morphism of the braid on invariant vectors.

## Main results

* `DefectTQFT.SurgeryHQFT.component_rowObj`: the degree of a row.
* `DefectTQFT.SurgeryHQFT.scalarTrace_gCentre`: traces in the centre are those below.
* `DefectTQFT.SurgeryHQFT.xSurgeryValue_gCentre_eq_sum_page`: the value as a sum over page colours.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat CategoryTheory.Semisimple
open CenterInduction
open CategoryTheory.PivotalCategoryB (scalarDim scalarTrace)

universe w w' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

/-- A row has the product of the degrees of its strands as degree. -/
theorem component_rowObj {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
    {ι : Type} {d : ι → G} {V : ι → C} (hV : ∀ c, S.grading.component (d c) (V c)) :
    ∀ r : List (G × ι), S.grading.component (r.map (strandDegree d)).prod (rowObj S V r)
  | [] => S.grading.unit_mem
  | a :: r => by
    rw [List.map_cons, List.prod_cons]
    exact S.grading.tensor_mem (S.map_component a.1 (d a.2) _ (hV a.2)) (component_rowObj S hV r)

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  {γ : Grading G C}

omit [IsAlgClosed k] in
/-- The trace of an endomorphism of the centre is that of the morphism below. -/
theorem scalarTrace_gCentre (hγ : γ.IsGFusion k) {A : γ.GCentre} (T : A ⟶ A) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    scalarTrace k T = scalarTrace k T.f := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  refine hγ.unit_end.1 ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact (smul_scalarTrace_gCentre hγ T).trans
    (endScalar_smul_id_eq hγ.unit_end (PivotalCategoryB.leftTrace T.f)).symm

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G}
  {d : ReshetikhinTuraev.Component w → G} (ht : wordRow d w (slotRow w t) = slotRow w t)

/-- **The surgery value over the colours of a page**: with the degrees `e c` and `e' c` of the two
colours of a component and the degrees `ε` of the six sides of the rim, which together with the
row of slots multiply to one. -/
theorem xSurgeryValue_gCentre_eq_sum_page [IsIdempotentComplete C] (hγ : γ.IsGFusion k) {N₁ : ℕ}
    {S₁ : Fin N₁ → C} (h₁ : γ.IsRepresentativeSimples k 1 S₁)
    [∀ V : C, HasBiproduct (summand S₁ (Grading.GCentre.duals S₁) V)]
    (hdim : ∑ i, scalarDim k (S₁ i) ^ 2 ≠ 0)
    (cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    let Z := Grading.Crossing.structure' hγ.anchor cr
    ∀ {N : G → ℕ} {R : ∀ a, Fin (N a) → γ.GCentre}
      (hR : ∀ a, Z.grading.IsRepresentativeSimples k a (R a)) {M : G → ℕ}
      {y : ∀ a, Fin (M a) → C} (hy : ∀ a, γ.IsRepresentativeSimples k a (y a))
      {e e' : ReshetikhinTuraev.Component w → G} (he : ∀ c, d c = e c * (e' c)⁻¹) (ε : Fin 6 → G)
      (_hε : (List.ofFn ε).prod * ((slotRow w t).map (strandDegree d)).prod = 1),
    xSurgeryValue k Z (∑ i, scalarDim k (S₁ i) ^ 2) N R (fun a => (hR a).mem) w t d ht =
      (∑ i, scalarDim k (S₁ i) ^ 2) ^
          (-(6 + 2 * (Fintype.card (ReshetikhinTuraev.Component w) : ℤ))) *
        ∑ i : ∀ c, Fin (M (e c)), ∑ j : ∀ c, Fin (M (e' c)),
          (∏ c, scalarDim k (y (e c) (i c))) * (∏ c, scalarDim k (y (e' c) (j c))) *
            ∑ r : ∀ p, Fin (M (ε p)), (∏ p, scalarDim k (y (ε p) (r p))) *
              LinearMap.trace k _ (Linear.rightComp k (𝟙_ C)
                (Autonomous.listObj (fun x : Σ a, Fin (M a) => y x.1 x.2)
                    (List.ofFn fun p => ⟨ε p, r p⟩) ◁
                  (closingHom Z ht (V := fun c => Grading.GCentre.induced h₁
                      (y (e c) (i c) ⊗ ((y (e' c) (j c))ᘁ : C)))
                    fun c => component_induced_tensor_rightDual h₁ ((hy _).mem (i c))
                      ((hy _).mem (j c)) (he c)).f)) := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  intro Z N R hR M y hy e e' he ε hε
  have hmod : Z.IsGModular := isGModular_gCentre hγ h₁ hdim cr
  set D := ∑ i, scalarDim k (S₁ i) ^ 2 with hD
  have hV := fun (i : ∀ c, Fin (M (e c))) (j : ∀ c, Fin (M (e' c))) c =>
    component_induced_tensor_rightDual h₁ ((hy _).mem (i c)) ((hy _).mem (j c)) (he c)
  -- the rim gives the coloured trace
  have hrim : ∀ i j, ∑ r : ∀ p, Fin (M (ε p)), (∏ p, scalarDim k (y (ε p) (r p))) *
      LinearMap.trace k _ (Linear.rightComp k (𝟙_ C)
        (Autonomous.listObj (fun x : Σ a, Fin (M a) => y x.1 x.2)
          (List.ofFn fun p => ⟨ε p, r p⟩) ◁
            (closingHom Z ht (hV i j)).f)) =
      D ^ 5 * colouredBraidTrace Z w t d _ (hV i j) ht := fun i j => by
    refine (sum_trace_rightComp_listObj (n := 5) hγ h₁ hy ε ?_ _).trans
      (congrArg (D ^ 5 * ·) (scalarTrace_gCentre hγ (closingHom Z ht (hV i j))).symm)
    have hmem := component_rowObj Z (hV i j) (slotRow w t)
    rw [eq_inv_of_mul_eq_one_right hε] at hmem
    exact hmem
  simp only [hrim, mul_left_comm _ (D ^ 5), ← Finset.mul_sum]
  rw [sum_colouredBraidTrace_induced_tensor_rightDual ht hγ Z (fun _ _ => Iff.rfl) h₁ hmod hR hy he,
    xSurgeryValue, show neutralGaussSum Z (R 1) (fun i => (hR 1).mem i) false = D from
      neutralGaussSum_gCentre hγ h₁ hdim cr (hR 1) false, ← hD]
  simp only [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hdim]
  congr 2
  push_cast
  ring

end DefectTQFT.SurgeryHQFT

end

/-
Substitution in connected closed cube families.
-/
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.DefectTQFT.Proofs.RT.Surgery.CubeLinearity
import Canon.DefectTQFT.Proofs.RT.Surgery.CubeModel
import Canon.DefectTQFT.Proofs.RT.Surgery.GraphValue
import Canon.DGGPR.Proofs.Local.CommonPresentation

/-!
# Substitution in connected closed cube families

A linear relation between the Reshetikhin–Turaev values of expressions is one between the surgery
invariants of the members of a connected closed cube family that shows them: common surgery
presentations reduce it to linearity in a cube.

## Main results

* `DefectTQFT.RT.exists_graphInvariants_sum_eq_zero`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

universe w v

namespace DefectTQFT.RT

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Substitution in a connected family.** -/
theorem exists_graphInvariants_sum_eq_zero (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) {ι : Type w} [Fintype ι] [Nonempty ι]
    {X Y : FreeMonoidalCategory (C × Bool)} {E : ι → RibbonDiagramB C X Y} (c : ι → k)
    (hsum : ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0)
    {P : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    (h : IsCubeFamily P E) (hc : ∀ a, ConnectedSpace (P a).toBordismB.carrier)
    (Tc : ∀ a, InManifold C (P a).toBordismB.orientation) (hTc : ∀ a, (P a).HasClosedGraph (Tc a)) :
    ∃ (n : ℤ) (z : ι → k), (∀ a, (P a).weight = n ∧
      ReshetikhinTuraev.IsGraphInvariant k θ D (Tc a) 0 (z a)) ∧ ∑ a, c a * z a = 0 := by
  classical
  obtain ⟨B, χ₀, U₀, rest₀, n, hin⟩ := h
  obtain ⟨M, hM, T, χ, U, rest, hUo, hcU, hχ, hinj, hor, hr₁, hr₂, hT, hTz⟩ :=
    exists_cubeModel (θ := θ) (D := D) ⟨hin.isOpen, hin.contMDiffOn, hin.injOn, hin.preservesAt⟩
      hin.column_subset hin.rest_ribbons hin.rest_coupons hin.member hc Tc hTc
  obtain ⟨m, L, Tb, φ, G, κ, Dr, δ, hG, hDr, hpic, hoff, hsame⟩ :=
    exists_cubePresentation M E T hUo hcU hχ hinj hor hr₁ hr₂ hT
  have := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  choose G' hG' using fun (a : ι) (col : Fin m → TensorCat.SimpleClass C) =>
    (G a).exists_isRecolouring_of_annular (κ a) (hG a).2.1 (fun j => ((hG a).2.2.1 j).1)
      fun j => (col j).out
  choose E' hE' using fun a col => (G' a col).exists_isPresentedBy_expression
  let F : ι → (Fin m → TensorCat.SimpleClass C) → k :=
    fun a col => TensorCat.endScalar k (RibbonDiagramB.eval θ (E' a col))
  have hev : ∀ a col, RibbonDiagramB.eval θ (E' a col) = F a col • 𝟙 (𝟙_ C) :=
    fun a col => (TensorCat.endScalar_smul_id_eq hu _).symm
  refine ⟨n, fun a => ReshetikhinTuraev.surgeryFactor k θ D ((L.linkingMatrix fun j =>
      (Tb.corePair j).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature m *
        ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * F a col,
    fun a => ⟨(hTz a).1, (hTz a).2 _ ⟨⟨hθ, fun X _ =>
      TensorCat.IsLocallyFinite.bijective_algebraMap_end k X⟩, hD, inferInstance, m, L, Tb, φ,
      G a, κ a, F a, hG a, fun col => ⟨G' a col, E' a col, hG' a col, hE' a col, hev a col⟩,
      by rw [SkeinStructure.IsGraphInvariant.anomalyFactor_zero, one_mul]⟩⟩, ?_⟩
  simp only [mul_left_comm (c _), ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun col _ => ?_
  simp only [mul_left_comm (c _), ← Finset.mul_sum]
  rw [sum_mul_recolouring_eq_zero hθ.1.2 hu E c hsum G κ Dr hDr hpic hoff hsame
    (F := fun a => F a col) fun a => ⟨G' a col, E' a col, hG' a col, hE' a col, hev a col⟩,
    mul_zero]

end DefectTQFT.RT

end

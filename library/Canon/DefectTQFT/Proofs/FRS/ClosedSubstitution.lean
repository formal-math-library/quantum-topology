/-
Numbers of closed cube families in a theory, and the vectors of fillings that differ in a cube.
-/
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.DefectTQFT.Proofs.FRS.VectorReplacement
import Canon.DefectTQFT.Proofs.RT.Surgery.Substitution
import Canon.DGGPR.Proofs.Local.FamilyParts

/-!
# Substitution in a Reshetikhin–Turaev theory

The number of a closed cobordism is multiplicative on gluings over the empty surface, and on a
connected one it is the surgery invariant of its graph.  So a linear relation between the
evaluations of expressions is one between the numbers of all closed cube families that show them,
and hence between the vectors of all cube families of fillings that show them.

## Main results

* `DefectTQFT.RTTheory.closedValue_of_isGluing`: numbers multiply.
* `DefectTQFT.RTTheory.sum_mul_closedValue_eq_zero`: substitution in closed cube families.
* `DefectTQFT.RTTheory.sum_smul_vector_eq_zero_of_eval`,
  `DefectTQFT.RTTheory.vector_eq_of_eval_eq`: substitution in fillings.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB

noncomputable section

universe w v u

namespace DefectTQFT.RTTheory

section

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (Z : RTTheory k θ D)

/-- The map of a closed cobordism multiplies the vector of the empty surface by its number. -/
theorem map_unit_eq_smul (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) :
    (Z.map X).hom (Z.unit.hom.hom (1 : k)) =
      closedValue Z.map Z.unit X • Z.unit.hom.hom (1 : k) := by
  have e : ∀ x, Z.unit.hom.hom (Z.unit.inv.hom x) = x := fun x =>
    congrArg (fun f => f.hom x) Z.unit.inv_hom_id
  refine (e _).symm.trans ?_
  have h : Z.unit.inv.hom ((Z.map X).hom (Z.unit.hom.hom (1 : k))) =
      closedValue Z.map Z.unit X • (1 : k) := (mul_one _).symm
  rw [h, map_smul]

/-- Numbers of closed cobordisms multiply under gluing over the empty surface. -/
theorem closedValue_of_isGluing
    {M N X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} (h : M.IsGluing N X) :
    closedValue Z.map Z.unit X = closedValue Z.map Z.unit M * closedValue Z.map Z.unit N := by
  have e : fillingVector Z.map Z.unit M =
      closedValue Z.map Z.unit M • Z.unit.hom.hom (1 : k) := Z.map_unit_eq_smul M
  rw [closedValue, Z.vector_of_isGluing h, e, map_smul, map_smul, smul_eq_mul]
  rfl

/-- The number of a connected closed cobordism is the surgery invariant of its graph. -/
theorem exists_closedValue_eq
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : ConnectedSpace X.toBordismB.carrier) :
    ∃ T : InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
      ∀ z, ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z →
        closedValue Z.map Z.unit X =
          ReshetikhinTuraev.anomalyFactor k θ D X.weight * z := by
  obtain ⟨T, hT, -, hz⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
  refine ⟨T, hT, fun z h => ?_⟩
  have e := congrArg (fun f => f.hom (1 : k)) (hz z h)
  exact Eq.trans e (mul_one _)

end

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  {ι : Type w} [Fintype ι] {X Y : FreeMonoidalCategory (C × Bool)}
  {E : ι → RibbonDiagramB C X Y}

/-- **Substitution in closed cube families.**  A relation between the evaluations of the
expressions is one between the numbers of the members. -/
theorem sum_mul_closedValue_eq_zero (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (c : ι → k)
    (hsum : ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0)
    {V : ι → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}
    (h : IsCubeFamily V E) : ∑ a, c a * closedValue Z.map Z.unit (V a) = 0 := by
  cases isEmpty_or_nonempty ι
  · exact Finset.sum_eq_zero fun a _ => isEmptyElim a
  obtain ⟨P, Q, hP, hPQ⟩ := h.exists_parts
  choose T hT hval using fun a => Z.exists_closedValue_eq (P a) (hPQ a).1
  obtain ⟨n, z, hz, h0⟩ :=
    RT.exists_graphInvariants_sum_eq_zero hθ hD c hsum hP (fun a => (hPQ a).1) T hT
  calc ∑ a, c a * closedValue Z.map Z.unit (V a)
      = ∑ a, (ReshetikhinTuraev.anomalyFactor k θ D n * closedValue Z.map Z.unit Q) *
          (c a * z a) := Finset.sum_congr rfl fun a _ => by
        rw [Z.closedValue_of_isGluing (hPQ a).2.1, hval a (z a) (hz a).2, (hz a).1]
        ring
    _ = 0 := by rw [← Finset.mul_sum, h0, mul_zero]

/-- **Substitution in fillings.**  A relation between the evaluations of the expressions is one
between the vectors of every cube family of fillings that shows them. -/
theorem sum_smul_vector_eq_zero_of_eval (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (c : ι → k)
    (hsum : ∑ a, c a • RibbonDiagramB.eval θ (E a) = 0) {S : DecoratedSurface C}
    {W : ι → DecoratedCobordism DecoratedSurface.empty S} (h : IsCubeFamily W E) :
    ∑ a, c a • fillingVector Z.map Z.unit (W a) = 0 :=
  Z.sum_smul_vector_eq_zero h c fun _ hV => Z.sum_mul_closedValue_eq_zero hθ hD c hsum hV

/-- **Equal evaluations give equal vectors.** -/
theorem vector_eq_of_eval_eq (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) {E : Fin 2 → RibbonDiagramB C X Y}
    (hE : RibbonDiagramB.eval θ (E 0) = RibbonDiagramB.eval θ (E 1)) {S : DecoratedSurface C}
    {W : Fin 2 → DecoratedCobordism DecoratedSurface.empty S} (h : IsCubeFamily W E) :
    fillingVector Z.map Z.unit (W 0) = fillingVector Z.map Z.unit (W 1) := by
  have := Z.sum_smul_vector_eq_zero_of_eval hθ hD ![1, -1]
    (by simp [Fin.sum_univ_two, hE]) h
  simpa [Fin.sum_univ_two, add_neg_eq_zero] using this

end DefectTQFT.RTTheory

end

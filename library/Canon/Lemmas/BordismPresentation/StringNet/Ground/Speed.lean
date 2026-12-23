import Canon.Lemmas.BordismPresentation.StringNet.Chain.Refinement
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Comparison

/-!
# The operator of a cylinder and the speed of the paths

Two decompositions with the same combinatorial map whose paths differ in their speed alone have the
operator of the product as the operator of the cylinder between them.

## Main results

* `BordismPresentation.StringNets.isCylinderOperator_of_extends_id`
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat BordismPresentation.StringNet Function
open Set hiding inclusion
open scoped Manifold

universe w s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- Extensions compose. -/
theorem extends_trans {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
    {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
    {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}} {Δ : CellDecomposition σ M base}
    {Δ₁ : CellDecomposition σ M₁ base₁} {Δ₂ : CellDecomposition σ M₂ base₂} {ι : D → D₁}
    {κ : D₁ → D₂} (h : Extends Δ Δ₁ ι) (h' : Extends Δ₁ Δ₂ κ) : Extends Δ Δ₂ (κ ∘ ι) := fun x => by
  obtain ⟨φ, h0, hm, hc, hI, hφ⟩ := h x
  obtain ⟨χ, h0', hm', hc', hI', hχ⟩ := h' (ι x)
  exact ⟨φ ∘ χ, (congrArg φ h0').trans h0, hm.comp hm' hI', hc.comp hc' hI', hI.comp hI',
    fun t ht => (hφ _ (hI' ht)).trans (hχ t ht)⟩

/-- A surface without darts has one decomposition. -/
theorem decomposition_eq_of_isEmpty [IsEmpty D] (Δ Δ₁ : CellDecomposition σ M base) : Δ = Δ₁ := by
  have : IsEmpty V := ⟨fun v => isEmptyElim (M.vert_surjective v).choose⟩
  have : IsEmpty F := ⟨fun f => isEmptyElim (M.face_surjective f).choose⟩
  obtain ⟨p, a, c, -⟩ := Δ
  obtain ⟨p', a', c', -⟩ := Δ₁
  obtain rfl : p = p' := funext isEmptyElim
  obtain rfl : a = a' := funext isEmptyElim
  obtain rfl : c = c' := funext isEmptyElim
  rfl

variable [T2Space S] {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]

/-- **The speed of the paths does not matter**: if the paths of two decompositions with one map
differ in their speed alone, the operator of the cylinder between them is that of the product. -/
theorem isCylinderOperator_of_extends_id
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    {Δ Δ₁ : CellDecomposition σ M base} (o : _root_.StringNet.Orientation M)
    (h₁ : Extends Δ₁ Δ id) :
    IsCylinderOperator k r Dg Δ o Δ₁ o (_root_.StringNet.cylinderStateSum k M o base r) := by
  cases isEmpty_or_nonempty D
  · obtain rfl := decomposition_eq_of_isEmpty Δ Δ₁
    exact .product Δ o
  -- both come from a decomposition with a vertex put on one edge
  obtain ⟨b⟩ := (inferInstance : Nonempty D)
  obtain ⟨L, -⟩ := exists_layout_of_decomposition Δ
  obtain ⟨V₂, E₂, F₂, M₂, h, -⟩ := L.exists_insertVertex b (u := 1 / 2)
    ⟨by norm_num, by norm_num⟩ (Q := 2 * 4) (by norm_num) fit_half
  obtain ⟨Δ₂, hΔ⟩ := exists_finer_of_vertexErasure Δ h
    ⟨_, _root_.StringNet.face_liftBase h base.2⟩
  have ho := _root_.StringNet.liftOrientation_apply h o
  have hb := _root_.StringNet.liftBase_face h base.2
  have key : ∀ Δ' : CellDecomposition σ M base, Extends Δ' Δ₂ Sum.inl →
      IsCylinderOperator k r Dg Δ o Δ' o
        (_root_.StringNet.eraseVertexStateSum k h ho hb base.2 r Dg ∘ₗ
          _root_.StringNet.addVertexStateSum k h ho hb base.2 r Dg) := fun Δ' hΔ' =>
    .glue (.addVertex h ho hb hΔ) (.eraseVertex h ho hb hΔ')
  obtain ⟨_, _, -, -, -, -, -, -, hop⟩ := groundSpace_cellDecomposition r Dg Δ o
  rw [(hop M o base Δ).1.unique (.product Δ o) (key Δ hΔ)]
  exact key Δ₁ (extends_trans h₁ hΔ)

end BordismPresentation.StringNets

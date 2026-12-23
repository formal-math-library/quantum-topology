import Canon.DefectTQFT.TuraevViroOrbifold
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.Assembly
import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.CMP.GaugeLaws

/-!
# The orbifold theories of a spherical datum are Turaev–Viro theories

With the comparison of colourings for `Φ` and `Ψ`, what remains of the comparison of an orbifold
theory with the Turaev–Viro theory is that it carries the state sum of the dual of a triangulated
bordism to that of the triangulation.

* `DefectTQFT.exists_isTuraevViroTQFT_and_iso_of`
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u v₁ u₁

namespace DefectTQFT

open Comparison

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] [TensorCat.IsSphericalFusion k C] {n : ℕ}
  {S : Fin n → C} {hS : ∀ i, IsSimpleObject k (S i)}
  {Z : DefectObj (_root_.trivialRTData k) ⥤ ModuleCat.{u} k} [Z.Braided] {A : OrbifoldDatum Z}

/-- An orbifold theory of the datum of a spherical fusion category is its Turaev–Viro theory and
the only one, when the comparison carries the state sum of the dual of a triangulated bordism to
that of the triangulation. -/
theorem exists_isTuraevViroTQFT_and_iso_of [IsAlgClosed k]
    (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0)
    (hZ : Prebordism.IsTrivialRTTheory Z) {K : TransferMaps k} (hK : IsStateSumTransfer K)
    (hA : _root_.IsSphericalOrbifoldDatum S hS A.toOrbifoldLabels)
    {Δ : A.toOrbifoldLabels.Decoration}
    (hM : ∀ (ψ : Fin n → kˣ) (φ : kˣ),
      (∀ i, PivotalCategoryB.dim (S i) = ((ψ i : k) ^ 2) • 𝟙 (𝟙_ C)) →
      (φ : k) ^ 2 * IsAdditiveSpherical.categoryDim k C = 1 →
      (A.toOrbifoldLabels.label 2 : trivialRTLabel k 3) = ULift.up φ →
      (A.toOrbifoldLabels.label 1 : trivialRTLabel k 2) = sphericalSurface ψ φ →
      (A.toOrbifoldLabels.label 0 : trivialRTLabel k 1) = sphericalLine S ψ φ →
      IsSphericalPointLabel S hS ψ φ 1 A.toOrbifoldLabels.pos →
      IsSphericalPointLabel S hS ψ φ (-1) A.toOrbifoldLabels.neg →
      ∀ {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
        {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
        (t : BordismTriangulation W τ₁ τ₂) (μ : ObjectMarking (Δ.obj τ₁).complex)
        (ν : ObjectMarking (Δ.obj τ₂).complex)
        (d : DefectTQFT.Decoration (Δ.bordism t).complex (Δ.bordism t).inMap (Δ.bordism t).outMap
          μ ν),
        d.stateSumMap = ofColourings hS ψ φ τ₂ (Δ.obj τ₂).complex ∘ₗ
          Matrix.mulVecLin (t.stateSum (simples hS)) ∘ₗ
            toColourings hS ψ φ τ₁ (Δ.obj τ₁).complex)
    {T : BordismB.TQFT 2 (ModuleCat.{u} k)} (hT : IsOrbifoldTheory A T) :
    IsTuraevViroTQFT (simples hS) T ∧
      ∀ T' : BordismB.TQFT 2 (ModuleCat.{u} k),
        IsTuraevViroTQFT (simples hS) T' → Nonempty (T ≅ T') := by
  obtain ⟨-, -, -, ψ, φ, hψ, hφ, hA2, hA1, hA0, hpos, hneg⟩ := hA
  have h := isTuraevViroTQFT_of_comparison hS_ne hS_all hdim hZ hK
    (fun W μ ν => nonempty_decoration W.isDecorated μ ν) hT
    (fun τ => toColourings hS ψ φ τ (Δ.obj τ).complex)
    (fun τ => ofColourings hS ψ φ τ (Δ.obj τ).complex)
    (fun τ h => toColourings_ofColourings_of_eq (Δ.obj_complex τ) hA1 hA0 h)
    (hM ψ φ hψ hφ hA2 hA1 hA0 hpos hneg)
    (fun τ g c hg =>
      toColourings_empty_of_isEmpty (Δ.obj_complex τ) g c (numVertices_eq_zero_of_unit τ) hg)
    (fun f₁ f₂ hsum hf hN μ₁ μ₂ ν g g₁ g₂ hg ca cb cc ha hb =>
      toColourings_mul hA0 Δ f₁ f₂ hsum hf hN μ₁ μ₂ ν g g₁ g₂ hg ca cb cc ha hb)
  exact ⟨h, fun T' hT' => h.nonempty_iso_of_isTuraevViroTQFT hT'⟩

end DefectTQFT

end

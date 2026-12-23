import Canon.Lemmas.BordismPresentation.StringNet.Chain.Chain
import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerNormal
import Canon.Lemmas.BordismPresentation.StringNet.Closed.FilledIn
import Canon.Lemmas.BordismPresentation.StringNet.Closed.FixedVectors
import Canon.Lemmas.BordismPresentation.StringNet.Closed.PlaquetteConj
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Central
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Transfer
import Canon.Lemmas.BordismPresentation.StringNet.Moves.EraseEdge
import Canon.Lemmas.BordismPresentation.StringNet.Moves.EraseVertex
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Invariant
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realisation

/-!
# String nets of a surface and normal forms

The string nets in normal form on a cell decomposition drawn on a surface are the string nets of
the surface without the vertices, and this carries the theorem on normal forms to the string
nets of the surface.

## Main results

* `BordismPresentation.StringNets.exists_realisationEquiv`: string nets in normal form are those
  of the punctured surface.
* `BordismPresentation.StringNets.groundSpace_cellDecomposition`: the theorem of the ground
  space at one decomposition, with the uniqueness of the operator of the cylinder.
-/

universe w v u t s

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat BordismPresentation.StringNet
open Set hiding inclusion
open scoped Manifold

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- In a spherical fusion category the endomorphisms of the unit are central. -/
theorem isUnitCentral_of_isSphericalFusion (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSphericalFusion k C] :
    IsUnitCentral C :=
  isUnitCentral_of_surjective k (IsFusion.unit_end (k := k) (C := C)).surjective

omit [CharZero k] in
/-- The string nets in normal form are those of the surface without the vertices, by dual
graphs. -/
theorem exists_realisationEquiv (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M) :
    ∃ Φ : _root_.StringNet.space k C M o base.1 ≃ₗ[k] NetSpace k C σ (range Δ.point)ᶜ,
      IsRealisation k Δ o Φ.toLinearMap := by
  have hC : IsUnitCentral C := isUnitCentral_of_isSphericalFusion k
  obtain ⟨χ, hχ⟩ := exists_invariant (k := k) hC Δ o
  exact exists_isRealisation_equiv hC χ hχ

omit [CharZero k] in
/-- The comparison carries the loop operators of the vertices to the operators of the punctures. -/
theorem isPlaquette_of_realisation (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M)
    (Φ : _root_.StringNet.space k C M o base.1 ≃ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
    (hΦ : IsRealisation k Δ o Φ.toLinearMap) (p : V) :
    IsPlaquette k (range Δ.point) (Δ.point p)
      (Φ.toLinearMap ∘ₗ _root_.StringNet.plaquette k (C := C) M o base.1 p ∘ₗ
        Φ.symm.toLinearMap) := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have hC : IsUnitCentral C := isUnitCentral_of_isSphericalFusion k
  obtain ⟨χ, hχ⟩ := exists_invariant (k := k) hC Δ o
  exact isPlaquette_conj_plaquette Φ hC hΦ
    (fun _ _ h => netClass_eq_of_isNormalAt Φ hC hΦ χ (fun G z => hχ G fun _ => z) h)
    fun _ _ _ hG A => exists_isNormalAt_loopAt hC hG p A

/-- The comparison goes over to the closed surface. -/
theorem exists_closedEquiv_of_realisation (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M)
    (Φ : _root_.StringNet.space k C M o base.1 ≃ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
    (hΦ : IsRealisation k Δ o Φ.toLinearMap) :
    ∃ Φc : _root_.StringNet.closedSpace k C M o base.1 ≃ₗ[k] NetSpace k C σ univ,
      inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ Φ.toLinearMap =
        Φc.toLinearMap ∘ₗ _root_.StringNet.toClosed k C M o base.1 :=
  exists_closedSpace_equiv Δ o Φ (isPlaquette_of_realisation Δ o Φ hΦ)

/-- The comparison of string nets with normal forms gives the theorem of the ground space for
every decomposition of a surface. -/
theorem groundSpace_cellDecomposition
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M) :
    ∃ (π : _root_.StringNet.stateSpace k C M o base →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
      (B : V → Module.End k (NetSpace k C σ (range Δ.point)ᶜ)),
      IsDualGraphMap k Δ o r π ∧ (∀ p, IsPlaquette k (range Δ.point) (Δ.point p) (B p)) ∧
      Function.Bijective π ∧
      ((∀ p, IsIdempotentElem (B p)) ∧ (∀ p q, Commute (B p) (B q)) ∧
        (∀ L : List V, L.Nodup → (∀ p, p ∈ L) →
          π ∘ₗ _root_.StringNet.cylinderStateSum k M o base r = (L.map B).prod ∘ₗ π) ∧
        ⨅ p, LinearMap.ker (B p - 1) =
          (LinearMap.range (_root_.StringNet.cylinderStateSum k M o base r)).map π) ∧
      Function.Bijective (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ
        (⨅ p, LinearMap.ker (B p - 1)).subtype) ∧
      (Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π)) ∘ₗ
          _root_.StringNet.cylinderStateSum k M o base r =
        Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π) ∧
      ∀ {D' V' E' F' : Type t} [Finite D'] (M' : CombinatorialMapB D' V' E' F')
        (o' : {o : D' → Bool // ∀ d, o (M'.flip d) = !o d})
        (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
        (Δ' : CellDecomposition σ M' base'),
        (∃! f, IsCylinderOperator k r Dg Δ o Δ' o' f) ∧
        ∀ f, IsCylinderOperator k r Dg Δ o Δ' o' f →
          ∀ π' : _root_.StringNet.stateSpace k C M' o' base' →ₗ[k]
              NetSpace k C σ (range Δ'.point)ᶜ,
            IsDualGraphMap k Δ' o' r π' →
            (Dg.1⁻¹ ^ Nat.card V' •
                (inclusion k σ (subset_univ (range Δ'.point)ᶜ) ∘ₗ π')) ∘ₗ f =
              Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π) := by
  refine groundSpace_of_realisations (fun Δ o => exists_realisationEquiv Δ o)
    (fun Δ o => exists_closedEquiv_of_realisation Δ o)
    (fun Δ o => isPlaquette_of_realisation Δ o)
    (fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} Δ₁ _ {_ _} h ho hb hE Φ₁ Φ₂ h₁ h₂ => ?_)
    (fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ _ {_ _} h ho hd hd' hb hE Φ₁ Φ₂ h₁ h₂ =>
      inclusion_comp_eraseEdgeNet h ho hd hd' hb hE Φ₁ h₁ Φ₂ h₂)
    r Dg Δ (fun Δ' o' => exists_isCylinderOperator k r Dg Δ o Δ' o')
  obtain ⟨Φ, hΦ⟩ := exists_realisationEquiv (k := k) (C := C) Δ₁ _
  obtain ⟨Φc, hc⟩ := exists_closedEquiv_of_realisation Δ₁ _ Φ hΦ
  exact inclusion_comp_eraseVertexNet_of_closed h ho hb hE Φ₁ h₁ Φ₂ h₂ Φc.toLinearMap
    (h₁.unique hΦ ▸ hc)

end BordismPresentation.StringNets

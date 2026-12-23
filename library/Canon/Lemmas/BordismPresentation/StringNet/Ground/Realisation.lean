import Canon.BordismPresentation.StringNet.Operators
import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualGraph
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.StringNet.DualGraphMap
import Canon.Lemmas.StringNet.StateSpace
import Canon.StringNet.DualGraphMap

/-!
# Realisations of the normal forms by dual graphs

A linear map from the string nets in normal form to the string nets of the punctured surface is a
realisation when it sends the data of a dual graph to the class of that graph. There is at most
one, and it carries the map from the state space in normal form to the map of the dual graphs.

## Main results

* `BordismPresentation.StringNets.IsRealisation.unique`: there is at most one realisation.
* `BordismPresentation.StringNets.IsRealisation.isDualGraphMap`: the map of the dual graphs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set TensorCat
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The map sends the normal form of every dual graph to the class of that graph. -/
def IsRealisation (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M)
    (Φ : _root_.StringNet.space k C M o base.1 →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ) : Prop :=
  ∀ X ψ G, IsDualGraph Δ o X ψ G →
    netClass k σ (Finsupp.single G 1) = Φ (_root_.StringNet.mk k M o base.1 X ψ)

variable {k} {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}
  {Φ Φ' : _root_.StringNet.space k C M o base.1 →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ}

/-- There is at most one realisation. -/
theorem IsRealisation.unique [T2Space S] (h : IsRealisation k Δ o Φ)
    (h' : IsRealisation k Δ o Φ') : Φ = Φ' := by
  refine Submodule.linearMap_qext (_root_.StringNet.relations k C M o base.1)
    (Finsupp.lhom_ext fun g a => ?_)
  obtain ⟨X, ψ⟩ := g
  obtain ⟨G, hG⟩ := exists_isDualGraph Δ o X ψ
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (a • ·) ((h X ψ G hG).symm.trans (h' X ψ G hG))

variable [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C]
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}}

/-- A realisation carries a labelled vector to the product of the roots times the class of the
dual graph. -/
theorem IsRealisation.apply_puncturedDualGraphMap (h : IsRealisation k Δ o Φ)
    (l : E → SimpleClass C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ _root_.StringNet.boundaryWord M o base.1 (fun e => (l e).out) f)
    (G : ColouredGraph C σ (range Δ.point)ᶜ) (hG : IsDualGraph Δ o (fun e => (l e).out) ψ G) :
    Φ (_root_.StringNet.puncturedDualGraphMap k M o base r
        (_root_.StringNet.labelIncl k C M o base.1 l
          (PiTensorProduct.tprod k ψ : _root_.StringNet.labelSpace k C M o base.1 l))) =
      (∏ᶠ e : E, r.1 (l e)) • netClass k σ (Finsupp.single G 1) :=
  (congrArg Φ (_root_.StringNet.weightedDualGraphMap_labelIncl_labelTprod r.1 l ψ)).trans
    ((map_smul Φ _ _).trans (congrArg _ (h _ ψ G hG).symm))

/-- **The map of the dual graphs** is the map in normal form followed by a realisation. -/
theorem IsRealisation.isDualGraphMap [T2Space S] (h : IsRealisation k Δ o Φ) :
    IsDualGraphMap k Δ o r (Φ ∘ₗ _root_.StringNet.puncturedDualGraphMap k M o base r) :=
  fun l ψ => ⟨exists_isDualGraph Δ o _ ψ, fun G hG => h.apply_puncturedDualGraphMap l ψ G hG⟩

/-- A map of the dual graphs is the map in normal form followed by the realisation. -/
theorem IsRealisation.eq_of_isDualGraphMap (h : IsRealisation k Δ o Φ)
    {π : _root_.StringNet.stateSpace k C M o base →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ}
    (hπ : IsDualGraphMap k Δ o r π) :
    π = Φ ∘ₗ _root_.StringNet.puncturedDualGraphMap k M o base r := by
  refine _root_.StringNet.stateSpace_hom_ext fun l ψ => ?_
  obtain ⟨⟨G, hG⟩, he⟩ := hπ l ψ
  exact (he G hG).trans (h.apply_puncturedDualGraphMap l ψ G hG).symm

end BordismPresentation.StringNets

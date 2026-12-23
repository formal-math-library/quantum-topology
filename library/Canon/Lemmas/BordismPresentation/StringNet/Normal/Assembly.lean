import Canon.BordismPresentation.StringNet.Decomposition
import Canon.BordismPresentation.StringNet.Space
import Canon.StringNet.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Topology.Order.Basic

/-!
# From an invariant and a realisation to the normal form

Let every element of the string-net space of a surface without the vertices of a cell
decomposition come from the normal forms through dual graphs, and let some linear invariant with
values in germs of normal forms take each dual graph to the constant germ of its data.  Then the
normal forms are the string-net space, and all dual graphs with the same data have one class.

## Main result

* `BordismPresentation.StringNets.germ_apply_normalForm`, `exists_normalFormEquiv`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {o : _root_.StringNet.Orientation M} {α : Type*} {l : Filter α} [l.NeBot]

omit [l.NeBot] in
/-- An invariant that takes the class of some graph with each datum to the constant germ of the
datum takes the image of every normal form to its constant germ. -/
theorem germ_apply_normalForm
    (Φ : _root_.StringNet.space k C M o base.1 →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
    (χ : NetSpace k C σ (range Δ.point)ᶜ →ₗ[k] l.Germ (_root_.StringNet.space k C M o base.1))
    (hreal : ∀ X ψ, ∃ G, netClass k σ (Finsupp.single G 1) =
        Φ (_root_.StringNet.mk k M o base.1 X ψ) ∧
      χ (netClass k σ (Finsupp.single G 1)) = (↑(_root_.StringNet.mk k M o base.1 X ψ) : l.Germ _))
    (z : _root_.StringNet.space k C M o base.1) :
    χ (Φ z) = (↑z : l.Germ (_root_.StringNet.space k C M o base.1)) := by
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective (_root_.StringNet.relations k C M o base.1) z
  induction c using Finsupp.induction_linear with
  | zero => exact (congrArg χ (map_zero Φ)).trans (map_zero χ)
  | add a b ha hb =>
    rw [map_add]
    refine (congrArg χ (map_add Φ _ _)).trans ((map_add χ _ _).trans ?_)
    rw [ha, hb]
    rfl
  | single g a =>
    obtain ⟨X, ψ⟩ := g
    obtain ⟨G, he, hG⟩ := hreal X ψ
    have hmk : (_root_.StringNet.relations k C M o base.1).mkQ (Finsupp.single ⟨X, ψ⟩ a) =
        a • _root_.StringNet.mk k M o base.1 X ψ :=
      (congrArg _ (Finsupp.smul_single_one (⟨X, ψ⟩ : _root_.StringNet.Graph C M o base.1) a).symm
        ).trans (map_smul _ _ _)
    rw [hmk]
    refine (congrArg χ (map_smul Φ _ _)).trans ((map_smul χ _ _).trans ?_)
    rw [← he, hG]
    rfl

/-- Normal forms and string nets agree, given an onto realisation `Φ` by dual graphs and an
invariant `χ` that recovers the data of every dual graph. -/
theorem exists_normalFormEquiv
    (Φ : _root_.StringNet.space k C M o base.1 →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
    (hΦ : Surjective Φ)
    (hreal : ∀ X ψ, ∃ G, IsDualGraph Δ o X ψ G ∧
      netClass k σ (Finsupp.single G 1) = Φ (_root_.StringNet.mk k M o base.1 X ψ))
    (χ : NetSpace k C σ (range Δ.point)ᶜ →ₗ[k] l.Germ (_root_.StringNet.space k C M o base.1))
    (hχ : ∀ X ψ G, IsDualGraph Δ o X ψ G →
      χ (netClass k σ (Finsupp.single G 1)) =
          (↑(_root_.StringNet.mk k M o base.1 X ψ) : l.Germ _)) :
    ∃ Φ : _root_.StringNet.space k C M o base.1 ≃ₗ[k] NetSpace k C σ (range Δ.point)ᶜ,
      ∀ X ψ G, IsDualGraph Δ o X ψ G →
        netClass k σ (Finsupp.single G 1) = Φ (_root_.StringNet.mk k M o base.1 X ψ) := by
  have key : ∀ z, χ (Φ z) = (↑z : l.Germ (_root_.StringNet.space k C M o base.1)) :=
    germ_apply_normalForm Φ χ fun X ψ =>
      let ⟨G, hG, he⟩ := hreal X ψ
      ⟨G, he, hχ X ψ G hG⟩
  have hinj : Injective Φ := fun x y h => Germ.const_inj.1 (by rw [← key x, ← key y, h])
  refine ⟨LinearEquiv.ofBijective Φ ⟨hinj, hΦ⟩, fun X ψ G hG => ?_⟩
  obtain ⟨z, hz⟩ := hΦ (netClass k σ (Finsupp.single G 1))
  show netClass k σ (Finsupp.single G 1) = Φ _
  rw [← hz]
  exact congrArg Φ (Germ.const_inj.1 (by rw [← key z, hz, hχ X ψ G hG]))

end BordismPresentation.StringNets

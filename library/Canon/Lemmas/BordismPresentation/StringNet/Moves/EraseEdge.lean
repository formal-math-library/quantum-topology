import Canon.BordismPresentation.StringNet.Operators
import Canon.Lemmas.BordismPresentation.StringNet.Moves.EdgeReplace

/-!
# Erasing an edge commutes with reading normal forms as string nets

For a drawn erasure of an edge the map that colours dual graphs followed by filling in the
vertices does not change when a graph is first read for the decomposition without the edge.

## Main result

* `BordismPresentation.StringNets.inclusion_comp_eraseEdgeNet`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory BordismPresentation.StringNet
open Set hiding inclusion
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {Δ' : CellDecomposition σ M' base'} {ι : D' → D} {d : D}
  {o : _root_.StringNet.Orientation M} {o' : _root_.StringNet.Orientation M'}

/-- **Drawn erasures of edges commute with the string-net classes.** -/
theorem inclusion_comp_eraseEdgeNet (hM : M.IsEdgeErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base.1 (M.face d) = d)
    (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hb : ∀ f, ι (base'.1 f) = (M.rot⁻¹ * M.flip) d ∨
      base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
    (hE : Extends Δ' Δ ι)
    (Φ : _root_.StringNet.space k C M o base.1 →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
    (hΦ : ∀ X ψ G, IsDualGraph Δ o X ψ G →
      netClass k σ (Finsupp.single G 1) = Φ (_root_.StringNet.mk k M o base.1 X ψ))
    (Φ' : _root_.StringNet.space k C M' o' base'.1 →ₗ[k] NetSpace k C σ (range Δ'.point)ᶜ)
    (hΦ' : ∀ X ψ G, IsDualGraph Δ' o' X ψ G →
      netClass k σ (Finsupp.single G 1) = Φ' (_root_.StringNet.mk k M' o' base'.1 X ψ)) :
    inclusion k σ (subset_univ _) ∘ₗ Φ' ∘ₗ
        _root_.StringNet.eraseEdgeNet k C hM ho hd hd' hb base'.2 =
      inclusion k σ (subset_univ _) ∘ₗ Φ := by
  have hincl : ∀ {U : Set S} (G : ColouredGraph C σ U),
      inclusion k σ (subset_univ U) (netClass k σ (Finsupp.single G 1)) = netClass k σ
          (Finsupp.single (G.ofSubset (subset_univ U)) 1) :=
    fun G => inclusion_netClass _ G
  refine _root_.StringNet.hom_ext fun X ψ => ?_
  obtain ⟨G, G', hG, hG', he⟩ := exists_isDualGraph_eraseEdge k hM ho hd hd' hb hE X ψ
  simp only [LinearMap.comp_apply, _root_.StringNet.eraseEdgeNet]
  rw [← hΦ X ψ G hG, hincl]
  refine (congrArg (inclusion k σ (subset_univ _)) ?_).trans ((hincl G').trans he.symm)
  exact (congrArg Φ' (_root_.StringNet.lift_mk _ _ _ _ X ψ)).trans (hΦ' _ _ G' hG').symm

end BordismPresentation.StringNets

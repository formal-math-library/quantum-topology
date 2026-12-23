import Canon.Lemmas.BordismPresentation.StringNet.Ground.Realisation
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Assembly
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualClass
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Onto

/-!
# Normal forms are the string nets of the punctured surface

The realisation by dual graphs is onto.  When some linear invariant reads the normal forms of
graphs at the small heights, it is an equivalence that sends the normal form of every dual graph to
the class of that graph: a dual graph is normal with its own data at every small height.

## Main results

* `BordismPresentation.StringNets.exists_isRealisation_equiv`: the comparison.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M}

/-- **The comparison of normal forms with string nets**, given an invariant that reads normal
forms. -/
theorem exists_isRealisation_equiv (hC : IsUnitCentral C)
    (χ : NetSpace k C σ (range Δ.point)ᶜ →ₗ[k]
      (𝓝[>] (0 : ℝ)).Germ (_root_.StringNet.space k C M o base.1))
    (hread : ∀ (G : ColouredGraph C σ (range Δ.point)ᶜ)
      (z : ℝ → _root_.StringNet.space k C M o base.1),
      (∀ᶠ η in 𝓝[>] (0 : ℝ), IsNormalAt k Δ o G.toGraphData η (z η)) →
        χ (netClass k σ (Finsupp.single G 1)) = ↑z) :
    ∃ Φ : _root_.StringNet.space k C M o base.1 ≃ₗ[k] NetSpace k C σ (range Δ.point)ᶜ,
      IsRealisation k Δ o Φ.toLinearMap :=
  exists_normalFormEquiv (realise k Δ o) (realise_surjective Δ o)
    (fun X ψ => exists_isDualGraph_realise Δ o X ψ) χ
    fun _ _ G hG => hread G (fun _ => _) (eventually_isNormalAt hC hG)

end BordismPresentation.StringNets

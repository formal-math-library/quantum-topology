import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Final
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Local

/-!
# The invariant of string nets with values in germs of normal forms

The germ of the normal forms kills the null combinations of every disc off the vertices, so it is
a linear map on the string-net space; it reads the normal forms of every graph.

## Main result

* `BordismPresentation.StringNets.exists_invariant`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- **The invariant**: a linear map of the string nets off the vertices to the germs of normal
forms reads the normal forms of every graph at small heights. -/
theorem exists_invariant (hC : IsUnitCentral C) (Δ : CellDecomposition σ M base)
    (o : _root_.StringNet.Orientation M) :
    ∃ χ : NetSpace k C σ (range Δ.point)ᶜ →ₗ[k]
        Germ (𝓝[>] (0 : ℝ)) (_root_.StringNet.space k C M o base.1),
      ∀ (G : ColouredGraph C σ (range Δ.point)ᶜ) (z : ℝ → _root_.StringNet.space k C M o base.1),
        (∀ᶠ η in 𝓝[>] (0 : ℝ), IsNormalAt k Δ o G.toGraphData η (z η)) →
          χ (netClass k σ (Finsupp.single G 1)) = ↑z := by
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  let f := fun G : ColouredGraph C σ (range Δ.point)ᶜ => normalGerm k Δ o G.toGraphData
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination k f) (Submodule.span_le.2 ?_),
    fun G z hG => ?_⟩
  · rintro c ⟨n, x, G, L, h, y, hd, hy, hag, hsum, rfl⟩
    have hkill : KillsNullGraphs k f h :=
      (isLocallyNull_normalGerm (k := k) (o := o) hC hd).killsNullGraphs hC
        (hd.mono (subset_univ _)) (finite_range _) fun z hz hzP => absurd hzP (hd.mapsTo hz)
    simpa [map_sum] using hkill x G L y hag hy hsum
  · refine (Submodule.liftQ_apply _ _ _).trans ?_
    rw [Finsupp.linearCombination_single, one_smul]
    exact normalGerm_eq hC G hG

end BordismPresentation.StringNets

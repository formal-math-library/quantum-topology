import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.SameGraph

/-!
# Every string net comes from the normal forms

Every coloured graph has the class of one with one vertex at every centre, which is the central
dual graph of its data.

## Main results

* `BordismPresentation.StringNets.realise_surjective`: the realisation is onto.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M)

/-- **The string nets of a cell decomposition come from the normal forms.** -/
theorem realise_surjective : Function.Surjective (realise k Δ o : _ →ₗ[k] NetSpace k C σ _) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro x -
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ x
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | single G a =>
    obtain ⟨η, hη, G', A, ψ, hcls, H⟩ := exists_isCentred (k := k) Δ o G
    rw [← Finsupp.smul_single_one, map_smul]
    exact Submodule.smul_mem _ _ ⟨_, (realise_mk Δ o A ψ).trans
      ((H.netClass_eq k hη).trans hcls.symm)⟩

end BordismPresentation.StringNets

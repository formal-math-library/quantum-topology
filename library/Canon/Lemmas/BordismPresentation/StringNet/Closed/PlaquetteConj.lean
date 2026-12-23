import Canon.Lemmas.BordismPresentation.StringNet.Closed.PlaquetteExists
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Realisation
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Assembly
import Canon.Lemmas.BordismPresentation.StringNet.Normal.DualClass
import Canon.StringNet.Plaquette

/-!
# The plaquettes of normal forms are the operators of the punctures

A graph whose normal form is one vector at all small heights has the class that a realisation
gives to that vector.  When some loop addition to every dual graph has the normal form with the
loop added, up to the class, a realisation carries the plaquette of a vertex to the operator of
that puncture.

## Main results

* `BordismPresentation.StringNets.netClass_eq_of_isNormalAt`: classes are read off normal forms.
* `BordismPresentation.StringNets.isPlaquette_conj_plaquette`: plaquettes are carried to `B_p`.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base}
  {o : _root_.StringNet.Orientation M}
  (Φ : _root_.StringNet.space k C M o base.1 ≃ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)

/-- **Classes are read off normal forms**, when some linear invariant reads the normal forms of
all graphs. -/
theorem netClass_eq_of_isNormalAt (hC : IsUnitCentral C)
    (hΦ : IsRealisation k Δ o Φ.toLinearMap)
    (χ : NetSpace k C σ (range Δ.point)ᶜ →ₗ[k]
      (𝓝[>] (0 : ℝ)).Germ (_root_.StringNet.space k C M o base.1))
    (hχ : ∀ (G : ColouredGraph C σ (range Δ.point)ᶜ) z,
      (∀ᶠ η in 𝓝[>] (0 : ℝ), IsNormalAt k Δ o G.toGraphData η z) →
        χ (netClass k σ (Finsupp.single G 1)) =
            (↑z : (𝓝[>] (0 : ℝ)).Germ (_root_.StringNet.space k C M o base.1)))
    {G : ColouredGraph C σ (range Δ.point)ᶜ} {z : _root_.StringNet.space k C M o base.1}
    (h : ∀ᶠ η in 𝓝[>] (0 : ℝ), IsNormalAt k Δ o G.toGraphData η z) :
    netClass k σ (Finsupp.single G 1) = Φ z := by
  have key := germ_apply_normalForm Φ.toLinearMap χ fun X ψ =>
    let ⟨G₀, hG₀⟩ := exists_isDualGraph Δ o X ψ
    ⟨G₀, hΦ X ψ G₀ hG₀, hχ G₀ _ (eventually_isNormalAt hC hG₀)⟩
  obtain ⟨y, hy⟩ := Φ.surjective (netClass k σ (Finsupp.single G 1))
  rw [← hy]
  exact congrArg Φ (Germ.const_inj.1 (by rw [← key y, LinearEquiv.coe_coe, hy, hχ G z h]))

/-- **A realisation carries the plaquette of a vertex to the operator of that puncture**, when
some loop addition to every dual graph reads as the loop in normal form. -/
theorem isPlaquette_conj_plaquette [Finite (SimpleClass C)] (hC : IsUnitCentral C)
    (hΦ : IsRealisation k Δ o Φ.toLinearMap)
    (hread : ∀ (G : ColouredGraph C σ (range Δ.point)ᶜ) z,
      (∀ᶠ η in 𝓝[>] (0 : ℝ), IsNormalAt k Δ o G.toGraphData η z) → netClass k σ
          (Finsupp.single G 1) = Φ z)
    {p : V}
    (hcorner : ∀ X ψ G, IsDualGraph Δ o X ψ G → ∀ A : C, ∃ G₂ : ColouredGraph C σ (range Δ.point)ᶜ,
      (∀ G', IsLoopAround (Δ.point p) A G G' → netClass k σ (Finsupp.single G' 1) = netClass k σ
          (Finsupp.single G₂ 1)) ∧
        ∀ᶠ η in 𝓝[>] (0 : ℝ), IsNormalAt k Δ o G₂.toGraphData η
          (_root_.StringNet.loops k M o base.1 (_root_.StringNet.loopAt p A)
            (_root_.StringNet.mk k M o base.1 X ψ))) :
    IsPlaquette k (range Δ.point) (Δ.point p)
      (Φ.toLinearMap ∘ₗ _root_.StringNet.plaquette k (C := C) M o base.1 p ∘ₗ
        Φ.symm.toLinearMap) := by
  have := Fintype.ofFinite (SimpleClass C)
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  obtain ⟨B, hB⟩ := exists_isPlaquette (k := k) (σ := σ) hC (Set.finite_range Δ.point)
    (Set.mem_range_self p)
  suffices h : B ∘ₗ Φ.toLinearMap =
      Φ.toLinearMap ∘ₗ _root_.StringNet.plaquette k (C := C) M o base.1 p by
    convert hB using 1
    rw [← LinearMap.comp_assoc, ← h, LinearMap.comp_assoc, LinearEquiv.comp_symm,
      LinearMap.comp_id]
  refine Submodule.linearMap_qext (_root_.StringNet.relations k C M o base.1)
    (Finsupp.lhom_ext fun g a => ?_)
  obtain ⟨X, ψ⟩ := g
  obtain ⟨G, hG⟩ := exists_isDualGraph Δ o X ψ
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  refine congrArg (a • ·) ?_
  show B (Φ.toLinearMap (_root_.StringNet.mk k M o base.1 X ψ)) =
    Φ.toLinearMap (_root_.StringNet.plaquette k M o base.1 p (_root_.StringNet.mk k M o base.1 X ψ))
  choose G₂ hG₂ hn using fun i : SimpleClass C => hcorner X ψ G hG i.out
  choose G₁ hG₁ using (hB G).1
  rw [← hΦ X ψ G hG, (hB G).2 G₁ hG₁, _root_.StringNet.plaquette]
  simp only [finsum_eq_sum_of_fintype, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
    map_sum, LinearEquiv.coe_coe]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _
    ((hG₂ i _ (hG₁ i)).trans (hread _ _ (hn i))))

end BordismPresentation.StringNets

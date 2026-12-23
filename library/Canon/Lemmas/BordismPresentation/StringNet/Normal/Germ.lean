import Canon.Lemmas.BordismPresentation.StringNet.Normal.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Recolour
import Canon.Lemmas.BordismPresentation.StringNet.Value.Unique
import Mathlib.Order.Filter.Germ.Basic

/-!
# The germ of the normal forms

The normal form of a graph at small heights is a germ at `0+`, which is linear in the colour of
every vertex inside a polygon.

## Main definitions and results

* `BordismPresentation.StringNets.normalGerm`: the germ of the normal forms of a graph.
* `BordismPresentation.StringNets.sum_normalGerm_recolour`: linearity in the colour of a vertex.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M)

open Classical in
/-- A normal form of the graph at the height, and `0` where it has none. -/
noncomputable def normalValue (G : GraphData C S) (η : ℝ) :
    _root_.StringNet.space k C M o base.1 :=
  if h : ∃ z, IsNormalAt k Δ o G η z then h.choose else 0

/-- The germ at `0+` of the normal forms of a graph. -/
noncomputable def normalGerm (G : GraphData C S) :
    Germ (𝓝[>] (0 : ℝ)) (_root_.StringNet.space k C M o base.1) :=
  ↑(normalValue k Δ o G)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- With central endomorphisms of the unit values are unique. -/
theorem valuesUnique (hC : IsUnitCentral C) {U U' : Set S} (G : ColouredGraph C σ U') :
    ValuesUnique σ U G.toGraphData :=
  fun _ _ _ _ hd hv hv' => HasValue.eq hC G hd isPiece_unitSquare hv hv'

variable {k Δ o}

/-- The germ is that of every family of normal forms. -/
theorem normalGerm_eq (hC : IsUnitCentral C) (G : ColouredGraph C σ (range Δ.point)ᶜ)
    {z : ℝ → _root_.StringNet.space k C M o base.1}
    (h : ∀ᶠ η in 𝓝[>] (0 : ℝ), IsNormalAt k Δ o G.toGraphData η (z η)) :
    normalGerm k Δ o G.toGraphData = ↑z := by
  refine Germ.coe_eq.2 ?_
  filter_upwards [h, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η hη hη'
  have hex : ∃ z', IsNormalAt k Δ o G.toGraphData η z' := ⟨_, hη⟩
  rw [normalValue, dif_pos hex]
  exact IsNormalAt.eq G (valuesUnique hC G) hη' hex.choose_spec hη

/-- The germ is a normal form at small heights. -/
theorem eventually_isNormalAt_normalValue (G : ColouredGraph C σ (range Δ.point)ᶜ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsNormalAt k Δ o G.toGraphData η (normalValue k Δ o G.toGraphData η) := by
  filter_upwards [eventually_exists_isNormalAt Δ k o G] with η hη
  rw [normalValue, dif_pos hη]
  exact hη.choose_spec

/-- The relations of colours at a vertex in a polygon pass to the germs. -/
theorem sum_normalGerm_recolour (hC : IsUnitCentral C) (G : ColouredGraph C σ (range Δ.point)ᶜ)
    (v : Fin G.numVertices) {f : F} (hv : G.vertex v ∈ Δ.cell f '' openUnitSquare) {n : ℕ}
    (a : Fin n → k) (α : Fin n → (𝟙_ C ⟶ lineObj (G.ends v))) (h0 : ∑ i, a i • α i = 0) :
    ∑ i, a i • normalGerm k Δ o (recolourGraph G v (α i)).toGraphData = 0 := by
  classical
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∑ i, a i • normalValue k Δ o
      (recolour G.toGraphData v (α i)) η = 0 := by
    filter_upwards [eventually_isNormalAt_normalValue (k := k) (o := o) G,
      eventually_isNormalAt_recolour (k := k) (o := o) G v hv,
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η hη hlin hη'
    obtain ⟨z, hz, hsum⟩ := hlin _ hη a α h0
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have hex : ∃ z', IsNormalAt k Δ o (recolour G.toGraphData v (α i)) η z' := ⟨_, hz i⟩
    rw [normalValue, dif_pos hex]
    exact IsNormalAt.eq (recolourGraph G v (α i)) (valuesUnique hC _) hη' hex.choose_spec (hz i)
  simp only [normalGerm, ← Germ.coe_smul]
  rw [← Germ.coe_coeAddHom, ← map_sum, Germ.coe_coeAddHom]
  refine Germ.coe_eq.2 ?_
  filter_upwards [hev] with η hη
  simpa [Finset.sum_apply] using hη

/-- Graphs with the same normal forms at small heights have one germ. -/
theorem normalGerm_congr (hC : IsUnitCentral C) (G G' : ColouredGraph C σ (range Δ.point)ᶜ)
    (h : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z, IsNormalAt k Δ o G.toGraphData η z →
      IsNormalAt k Δ o G'.toGraphData η z) :
    normalGerm k Δ o G.toGraphData = normalGerm k Δ o G'.toGraphData := by
  refine (normalGerm_eq hC G' ?_).symm
  filter_upwards [eventually_isNormalAt_normalValue (k := k) (o := o) G, h] with η hη h'
  exact h' _ hη

end BordismPresentation.StringNets

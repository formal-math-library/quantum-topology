/-
Orientations of the fibres of tubes around open subsets and points.
-/
import Canon.Lemmas.ComplementaryLemmas.MorseChoices.Line

/-!
# Orientations of the fibres of tubes

The signs of the local system `ω_{T/Y}` in the two extreme cases: for an open subset `Y` the fibres
of a tube are points and all signs are `1`, and for a point `Y` of the line a tube has one fibre.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas

section Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The tangent cone of a neighbourhood spans the tangent space. -/
theorem span_chartTangentCone {Y : Set M} {x : M} (hY : Y ∈ 𝓝 x) :
    Submodule.span ℝ (chartTangentCone I Y x) = ⊤ := by
  have h : (extChartAt I x).symm ⁻¹' Y ∩ (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    inter_mem ((continuousAt_extChartAt_symm x).preimage_mem_nhds
      (by rwa [extChartAt_to_inv])) (extChartAt_target_mem_nhds x)
  rw [chartTangentCone, tangentConeAt_of_mem_nhds h, Submodule.span_univ]

variable [IsManifold I 1 M] {Y T V : Set M} {ι : Type*} {O : ι → Set M}

/-- The fibres of a tube around an open subset `Y` are points: all signs are `1`. -/
theorem IsRelativeOrientation.eq_one_of_isOpen {s : ι → ι → M → ℝ} (hY : IsOpen Y) (hV : V ⊆ T)
    (h : IsRelativeOrientation I Y T V O s) {i j : ι} {x : M} (hx : x ∈ V ∩ O i ∩ O j) :
    s i j x = 1 := by
  obtain ⟨π, c, e, ⟨-, hπ, -⟩, -, he, hs⟩ := h
  obtain ⟨hli, hc⟩ := he i x hx.1
  rw [span_chartTangentCone (hY.mem_nhds (hπ (hV hx.1.1)).2)] at hc
  have h0 : IsEmpty (Fin c) := ⟨fun k => hli.ne_zero k <| (Submodule.mem_bot ℝ).1 <|
    eq_bot_of_isCompl_top hc ▸ Submodule.subset_span (mem_range_self k)⟩
  obtain ⟨A, hA, -⟩ := hs i j x hx
  rw [hA, Matrix.det_isEmpty]
  simp

/-- For a tube inside an open subset `Y` the signs `1` are those of the local system. -/
theorem isRelativeOrientation_of_isOpen (hY : IsOpen Y) (hT : T ⊆ Y) (hV : V ⊆ T) :
    IsRelativeOrientation I Y T V O fun _ _ _ => 1 := by
  refine ⟨id, 0, fun _ _ => Fin.elim0, ⟨continuousOn_id, fun x hx => ⟨hx, hT hx⟩, fun _ _ => rfl⟩,
    fun _ k => k.elim0, fun i x hx => ⟨linearIndependent_empty_type, ?_⟩,
    fun i j x _ => ⟨1, by simp, fun k => k.elim0⟩⟩
  rw [id, span_chartTangentCone (hY.mem_nhds (hT (hV hx.1))), range_eq_empty, Submodule.span_empty]
  exact isCompl_bot_top

end Open

/-- A tube around the origin of the line has one fibre, oriented by `1`. -/
theorem Line.isRelativeOrientation_origin {T V : Set ℝ} (hT : 0 ∈ T) {ι : Type*} {O : ι → Set ℝ} :
    IsRelativeOrientation 𝓘(ℝ, ℝ) {0} T V O fun _ _ _ => 1 := by
  have h0 : Submodule.span ℝ (chartTangentCone 𝓘(ℝ, ℝ) ({0} : Set ℝ) 0) = ⊥ :=
    Submodule.span_eq_bot.2 fun v hv =>
      eq_zero_of_mem_chartTangentCone ⟨univ, univ_mem, inter_subset_right⟩ hv
  refine ⟨fun _ => 0, 1, fun _ _ _ => 1, ⟨continuousOn_const, fun x _ => ⟨hT, rfl⟩,
    fun x hx => hx.2.symm⟩, fun _ _ => continuousOn_const, fun i x _ => ⟨?_, ?_⟩,
    fun i j x _ => ⟨1, by simp, fun k => ?_⟩⟩
  · exact LinearIndependent.of_subsingleton 0 one_ne_zero
  · rw [h0, range_const, show Submodule.span ℝ {(1 : ℝ)} = ⊤ from Ideal.span_singleton_one]
    exact isCompl_top_bot
  · rw [Subsingleton.elim k 0]
    simp

end ComplementaryLemmas

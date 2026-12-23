import Canon.Lemmas.BordismPresentation.StringNet.Marked.Local
import Canon.Lemmas.BordismPresentation.StringNet.Marked.ReadingEdge
import Canon.Lemmas.BordismPresentation.StringNet.Marked.ReadingLocal
import Canon.Lemmas.BordismPresentation.StringNet.Normal.CellLocal

/-!
# The germ of the normal forms of graphs with marked points

The normal forms of a graph with marked points at small heights are a germ at `0+`, which is local
on the cells.  So it is a linear function of string nets with marked points.

## Main definitions and results

* `BordismPresentation.StringNets.HasMarkedGerm`: the normal forms at small heights.
* `BordismPresentation.StringNets.markedGerm`: their germ.
* `BordismPresentation.StringNets.isCellLocal_markedGerm`: it is local on the cells.
* `BordismPresentation.StringNets.exists_markedGermMap`: the linear function.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  (Δ : CellDecomposition σ M base) {o : _root_.StringNet.Orientation M} {Φ : Set F} {Y : Φ → C}
  {N : Type z} (cls : ∀ X : E → C, (∀ f, lineObj (markLine Y f) ⟶
    _root_.StringNet.boundaryWord M o base.1 X f) → N)

/-- The graph `G` has marked points and the normal forms `z η` at all small heights, read with one
of its trimmed graphs. -/
def HasMarkedGerm (G : ColouredGraph C σ univ) (z : ℝ → N) : Prop :=
  IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData ∧
    ∃ (D₀ : Set S) (H : ColouredGraph C σ (range Δ.point)ᶜ), IsClosed D₀ ∧ IsTrimmed Δ Φ D₀ G H ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), IsMarkedNormalAt Δ cls G.toGraphData H.toGraphData η (z η)

open Classical in
/-- The germ at `0+` of the normal forms of a graph with marked points, and zero for other
graphs. -/
noncomputable def markedGerm [Zero N] (G : ColouredGraph C σ univ) : Germ (𝓝[>] (0 : ℝ)) N :=
  if h : ∃ z, HasMarkedGerm Δ cls G z then ↑h.choose else 0

variable {Δ cls}

/-- The normal forms of a graph at small heights have one germ. -/
theorem HasMarkedGerm.eq (hC : IsUnitCentral C) {G : ColouredGraph C σ univ} {z z' : ℝ → N}
    (h : HasMarkedGerm Δ cls G z) (h' : HasMarkedGerm Δ cls G z') :
    (↑z : Germ (𝓝[>] (0 : ℝ)) N) = ↑z' := by
  obtain ⟨-, D₁, H₁, c₁, t₁, n₁⟩ := h
  obtain ⟨-, D₂, H₂, c₂, t₂, n₂⟩ := h'
  refine Germ.coe_eq.2 ?_
  filter_upwards [n₁, n₂, eventually_isBandValue_of_isTrimmed isClosed_empty (by simp)
    (agreeOutside_self G ∅) c₂ c₁ t₂ t₁, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with η a b c d using IsMarkedNormalAt.eq hC G H₁ d a b c

/-- The germ is that of every family of normal forms. -/
theorem markedGerm_eq [Zero N] (hC : IsUnitCentral C) {G : ColouredGraph C σ univ} {z : ℝ → N}
    (h : HasMarkedGerm Δ cls G z) : markedGerm Δ cls G = ↑z := by
  have hex : ∃ z, HasMarkedGerm Δ cls G z := ⟨z, h⟩
  rw [markedGerm, dif_pos hex]
  exact hex.choose_spec.eq hC h

omit [T2Space S] in
/-- Other graphs have no germ. -/
theorem markedGerm_eq_zero [Zero N] {G : ColouredGraph C σ univ}
    (h : ¬ IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData) :
    markedGerm Δ cls G = 0 :=
  dif_neg fun ⟨_, hz⟩ => h hz.1

/-- **Graphs with marked points have normal forms** at small heights. -/
theorem exists_hasMarkedGerm
    (hΦ : ∀ f f' : Φ, M.vert (base.1 f) = M.vert (base.1 f') → f = f')
    {G : ColouredGraph C σ univ}
    (hG : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData) :
    ∃ z, HasMarkedGerm Δ cls G z := by
  obtain ⟨D₀, hD, -, H, -, hH, -⟩ :=
    exists_isTrimmed hΦ hG hG isClosed_empty (empty_disjoint _) (agreeOutside_self G ∅)
  obtain ⟨z, hz⟩ := (eventually_exists_isMarkedNormalAt (cls := cls) hG hD hH).choice
  exact ⟨z, hG, D₀, H, hD, hH, hz⟩

omit [PivotalCategoryB C] [T2Space S] in
/-- Graphs that agree outside a closed set off the vertices of the decomposition have the same
marked points. -/
theorem isMarkedGraph_iff_of_agreeOutside {G G' : ColouredGraph C σ univ} {K : Set S}
    (hK : IsClosed K) (hKP : Disjoint K (range Δ.point)) (ha : G.AgreeOutside G'.toGraphData K) :
    IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData ↔
      IsMarkedGraph (range Δ.point) (slantArc Δ) Y G'.toGraphData :=
  have hv : ∀ f : Φ, slantArc Δ f 0 ∈ range Δ.point := fun f => ⟨_, (slantArc_zero Δ f).symm⟩
  ⟨fun h => h.of_agreeOutside hv hK hKP ha, fun h => h.of_agreeOutside hv hK hKP ha.symm⟩

variable {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [AddCommGroup N] [Module k N]

/-- **The germ is local on the cells.** -/
theorem isCellLocal_markedGerm (hC : IsUnitCentral C) (hcls : SlidesAlong o base.1 cls)
    (hlin : LinearInFaces k cls)
    (hΦ : ∀ f f' : Φ, M.vert (base.1 f) = M.vert (base.1 f') → f = f') :
    IsCellLocal k Δ (markedGerm Δ cls) where
  recolour G v f hv n a α hα := by
    have hvP : Disjoint {G.vertex v} (range Δ.point) := by
      obtain ⟨w, hw, hwv⟩ := hv
      exact disjoint_singleton_left.2 (hwv ▸ fun h => Δ.cell_notMem f w hw (.inl h))
    have hmark : ∀ i, IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData ↔
        IsMarkedGraph (range Δ.point) (slantArc Δ) Y (recolourGraph G v (α i)).toGraphData :=
      fun i => isMarkedGraph_iff_of_agreeOutside isClosed_singleton hvP (by
        have := agreeOutside_recolour G v (G.vertexColour v) (α i) (K := {G.vertex v}) (.inl rfl)
        rwa [recolour_self] at this)
    by_cases hG : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData
    · obtain ⟨z₀, -, D₀, H, hD, hH, hz₀⟩ := exists_hasMarkedGerm (cls := cls) hΦ hG
      choose z hz using fun i => exists_hasMarkedGerm (cls := cls) hΦ ((hmark i).1 hG)
      have hz' := fun i => (hz i).2
      choose D' H' hD' hH' hn using hz'
      simp only [markedGerm_eq hC (hz _), ← Germ.coe_smul]
      rw [← Germ.coe_coeAddHom, ← map_sum, Germ.coe_coeAddHom]
      refine Germ.coe_eq.2 ?_
      filter_upwards [hz₀, eventually_isMarkedNormalAt_recolour hlin G v hv hD hH a α hα hD' hH',
        eventually_all.2 hn, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η h₁ h₂ h₃ hη
      obtain ⟨z', hz', h0⟩ := h₂ _ h₁
      have e : ∀ i, z i η = z' i := fun i =>
        IsMarkedNormalAt.eq hC _ (H' i) hη (h₃ i) (hz' i) fun _ _ _ _ h => h
      simpa [Finset.sum_apply, e] using h0
    · simp [markedGerm_eq_zero fun h => hG ((hmark _).2 h)]
  cell f A hA hsub G G' L y ha hy hy' := by
    have hK := isClosed_image_piece ((isPlaneChart_cell Δ f).disc A hA hsub) isPiece_unitSquare
    have hKP : Disjoint ((Δ.cell f ∘ A) '' unitSquare) (range Δ.point) := disjoint_left.2 <| by
      rintro _ ⟨w, hw, rfl⟩ hp
      exact Δ.cell_notMem f _ (hsub (mem_image_of_mem A hw)) (.inl hp)
    have hmark := isMarkedGraph_iff_of_agreeOutside (Y := Y) hK hKP ha
    by_cases hG : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData
    · obtain ⟨z, hz⟩ := exists_hasMarkedGerm (cls := cls) hΦ hG
      obtain ⟨-, -, D', H', hD', hH', -⟩ := exists_hasMarkedGerm (cls := cls) hΦ (hmark.1 hG)
      obtain ⟨-, D₀, H, hD, hH, hn⟩ := id hz
      rw [markedGerm_eq hC hz, markedGerm_eq hC ⟨hmark.1 hG, D', H', hD', hH', ?_⟩]
      filter_upwards [hn, eventually_isMarkedNormalAt_of_cell hC hA hsub ha hy hy' hD hD' hH hH']
        with η h₁ h₂ using h₂ _ h₁
    · rw [markedGerm_eq_zero hG, markedGerm_eq_zero (mt hmark.2 hG)]
  kite d a b h hbox A hA hsub G G' L y ha hy hy' := by
    have hsub' : A '' unitSquare ⊆ edgeRhombus := hsub.trans fun z hz =>
      hbox ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have hK := isClosed_image_piece ((isPlaneChart_edgeKite Δ d).disc A hA hsub') isPiece_unitSquare
    have hKP : Disjoint ((edgeKite Δ d ∘ A) '' unitSquare) (range Δ.point) := disjoint_left.2 <| by
      rintro _ ⟨w, hw, rfl⟩
      exact edgeKite_notMem_point Δ d (hsub' (mem_image_of_mem A hw))
    have hmark := isMarkedGraph_iff_of_agreeOutside (Y := Y) hK hKP ha
    by_cases hG : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData
    · obtain ⟨D₀, hD, H, H', hH, hH', hn⟩ :=
        exists_isMarkedNormalAt_of_kite hC hcls hΦ d hbox hG (hmark.1 hG) hA hsub ha hy hy'
      obtain ⟨z, hz⟩ := hn.choice
      rw [markedGerm_eq hC ⟨hG, D₀, H, hD, hH, hz.mono fun _ h => h.1⟩,
        markedGerm_eq hC ⟨hmark.1 hG, D₀, H', hD, hH', hz.mono fun _ h => h.2⟩]
    · rw [markedGerm_eq_zero hG, markedGerm_eq_zero (mt hmark.2 hG)]

/-- **The germ as a linear function** of string nets with marked points. -/
theorem exists_markedGermMap (hC : IsUnitCentral C) (hcls : SlidesAlong o base.1 cls)
    (hlin : LinearInFaces k cls)
    (hΦ : ∀ f f' : Φ, M.vert (base.1 f) = M.vert (base.1 f') → f = f') {P : Set S}
    (hP : P = range Δ.point) (v : Φ → ℝ → S) :
    ∃ χ : MarkedSpace k σ P v Y →ₗ[k] Germ (𝓝[>] (0 : ℝ)) N,
      ∀ G z, HasMarkedGerm Δ cls G.1 z → χ (markedMk k G) = ↑z := by
  refine ⟨(markedNull k σ P v Y).liftQ
    (Finsupp.linearCombination k fun G => markedGerm Δ cls G.1) (Submodule.span_le.2 ?_),
    fun G z hz => ?_⟩
  · rintro _ ⟨n, x, G, L, h, y, hd, hv, ha, h0, rfl⟩
    have key : KillsNullGraphs k (markedGerm Δ cls) h := fun {n} =>
      (isCellLocal_markedGerm hC hcls hlin hΦ).killsNullGraphs hC (empty_subset _) compl_empty.symm
        (hP ▸ hd)
    have := key x (fun i => (G i).1) L y ha hv h0
    simpa [map_sum] using this
  · refine (Submodule.liftQ_apply _ _ _).trans ?_
    rw [Finsupp.linearCombination_single, one_smul, markedGerm_eq hC hz]

end BordismPresentation.StringNets

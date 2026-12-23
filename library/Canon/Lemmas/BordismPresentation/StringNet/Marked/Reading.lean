import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Trim
import Canon.Lemmas.BordismPresentation.StringNet.Normal.LocalEdge
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Evaluation

/-!
# The normal form of a graph with marked points at a height

At a small height a graph with marked points is read in the shrunk polygons, and a trimmed graph
is read in the bands: so the edge from a marked point counts in its polygon alone, where it comes
first and is bent to the source of the vertex.

## Main definitions and results

* `BordismPresentation.StringNets.markLine`: the source of the vertex of a face.
* `BordismPresentation.StringNets.IsMarkedNormalAt`: the normal form at a height.
* `BordismPresentation.StringNets.IsMarkedNormalAt.eq`: it is unique.
* `BordismPresentation.StringNets.eventually_isBandValue_of_isTrimmed`: trimmed graphs have the same
  readings in the bands at small heights.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Autonomous
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w w' z s v u t

section Discs

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- **A closed set in the open polygons** misses the bands at all small heights. -/
theorem eventually_disjoint_bandDisc [T2Space S] (Δ : CellDecomposition σ M base) {K : Set S}
    (hK : IsClosed K) (hKo : ∀ x ∈ K, ∃ f, x ∈ Δ.cell f '' openUnitSquare) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, Disjoint (bandDisc Δ η d '' unitSquare) K := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hrim : ∀ f, unitSquare ∩ Δ.cell f ⁻¹' K ⊆ openUnitSquare := fun f z hz => by
    by_contra hzo
    obtain ⟨f', w, hw, e⟩ := hKo _ hz.2
    obtain ⟨t, ht, rfl⟩ := exists_rim_eq ⟨hz.1, hzo⟩
    obtain ⟨j, a, ha, rfl⟩ := exists_part_time (length_walk_pos (base := base) f) ht
    rw [Δ.cell_rim f j a (Ico_subset_Icc_self ha)] at e
    exact Δ.cell_notMem f' w hw (.inr (mem_iUnion.2 ⟨_, a, Ico_subset_Icc_self ha, e.symm⟩))
  have hc : ∀ f, IsCompact (unitSquare ∩ Δ.cell f ⁻¹' K) := fun f =>
    isCompact_unitSquare.of_isClosed_subset ((continuousOn_cell Δ f).preimage_isClosed_of_isClosed
      isCompact_unitSquare.isClosed hK) inter_subset_left
  filter_upwards [eventually_all.2 fun f => eventually_inner Δ f (hc f) (hrim f)] with η hη d
  refine disjoint_left.2 fun x hx hxK => ?_
  obtain ⟨f, w, hw, rfl⟩ := hKo x hxK
  exact disjoint_left.1 ((hη f).2.2.1 d) hx ⟨w, ⟨openUnitSquare_subset hw, hxK⟩, rfl⟩

end Discs

section Words

variable {ι : Type w} {κ : Type w'} {C : Type u} [Category.{v} C] [MonoidalCategory C] {o : ι → C}
  {s t : κ → List ι}

/-- Fixed letters before the first block alone stay before the morphisms on the blocks. -/
theorem blockLift_prefix (m : κ → List ι) (g : ∀ x, listObj o (s x) ⟶ listObj o (t x)) :
    ∀ (l : List κ), (∀ y ∈ l.tail, m y = []) →
      HEq (blockLift (o := o) (s := fun y => m y ++ s y) (t := fun y => m y ++ t y)
          (fun y => inWord (o := o) (m y) [] (by simp) (by simp) (g y)) l)
        (inWord (o := o) (L := (l.head?.elim [] m) ++ l.flatMap s)
          (L' := (l.head?.elim [] m) ++ l.flatMap t) (l.head?.elim [] m) [] (by simp) (by simp)
          (blockLift g l)) := by
  intro l
  induction l with
  | nil =>
    intro _
    refine heq_of_eq ?_
    simp only [blockLift]
    exact (inWord_id_self _ _ _ _).symm
  | cons x l ih =>
    intro hm
    have hl : ∀ y ∈ l, m y = [] := hm
    have e : l.head?.elim [] m = [] := by
      cases l with
      | nil => rfl
      | cons y l => exact hl y List.mem_cons_self
    have ih' := ih fun y hy => hl y (List.mem_of_mem_tail hy)
    have fs : ∀ r : κ → List ι, (l.flatMap fun y => m y ++ r y) = l.flatMap r := fun r =>
      List.flatMap_congr fun y hy => by rw [hl y hy, List.nil_append]
    have hb : HEq (blockLift (o := o) (s := fun y => m y ++ s y) (t := fun y => m y ++ t y)
        (fun y => inWord (o := o) (m y) [] (by simp) (by simp) (g y)) l) (blockLift g l) := by
      refine ih'.trans ?_
      have key : ∀ (a : List ι), a = [] → HEq (inWord (o := o) (L := a ++ l.flatMap s)
          (L' := a ++ l.flatMap t) a [] (by simp) (by simp) (blockLift g l)) (blockLift g l) := by
        rintro _ rfl
        exact heq_of_eq ((inWord_whole _ _ _).trans (by simp))
      exact key _ e
    simp only [blockLift, List.head?_cons, Option.elim_some]
    rw [inWord_of_comp (m x) [] (by simp) (by simp)
      (inWord (o := o) [] (l.flatMap s) rfl rfl (g x)), inWord_nest, inWord_nest, inWord_nest]
    refine inWord_comp_heq _ _ (by simp [fs]) (by simp [fs]) (by simp [fs]) (by simp) (by simp [fs])
      _ _ _ _ _ ?_
    refine (heq_of_eq (LetterPairing.inWord_congr_heq (m x ++ t x) [] (fs s) (fs t) hb _ _
      (by simp [fs]) (by simp [fs]))).trans ?_
    exact inWord_heq _ _ (by simp [fs]) (by simp [fs]) rfl rfl _ _ _ _ _

end Words

variable {C : Type u} {D V E F : Type t} {Φ : Set F}

open scoped Classical in
/-- The source of the vertex of a face: the edge from the marked point, if there is one. -/
noncomputable def markLine (Y : Φ → C) (f : F) : List (C × Bool) :=
  if h : f ∈ Φ then [(Y ⟨f, h⟩, true)] else []

/-- At the vertex the edge from the marked point comes in. -/
theorem markEnds_eq_oppositeLine (Y : Φ → C) (f : F) :
    markEnds Y f = oppositeLine (markLine Y f) := by
  unfold markEnds markLine
  split <;> rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] [Finite D] {σ : SurfaceOrientation S}
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M} {Y : Φ → C} {N : Type z}

variable (Δ) in
/-- The normal form of a graph `G` with marked points, trimmed to `H`, at the height `η` is `z`, a
value of the function `cls` of dual graphs. -/
def IsMarkedNormalAt (cls : ∀ X : E → C, (∀ f, lineObj (markLine Y f) ⟶
    _root_.StringNet.boundaryWord M o base.1 X f) → N) (G H : GraphData C S) (η : ℝ) (z : N) :
    Prop :=
  ∃ (T B : E → List (C × Bool))
    (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine (B e) ++ oppositeLine (T e)))
    (φ : ∀ f, 𝟙_ C ⟶ lineObj (oppositeLine (markLine Y f) ++
      (_root_.StringNet.walk M (base.1 f)).flatMap (sideWord o T B))),
    (∀ d, o.1 d = true →
      IsBandValue H (bandDisc Δ η d) (B (M.edge d)) (T (M.edge d)) (c (M.edge d))) ∧
    (∀ f, IsFaceValue G (faceDisc Δ η f) _ (φ f)) ∧
    z = sidesValue o cls T B c fun f => linePairing.bend (markLine Y f) rfl (φ f)

variable {cls : ∀ X : E → C, (∀ f, lineObj (markLine Y f) ⟶
  _root_.StringNet.boundaryWord M o base.1 X f) → N} {η : ℝ} {U : Set S}

/-- **The normal form at a height is unique**, for trimmed graphs with the same bands. -/
theorem IsMarkedNormalAt.eq (hC : IsUnitCentral C) (G : ColouredGraph C σ U)
    (H : ColouredGraph C σ (range Δ.point)ᶜ) {H' : GraphData C S}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {z z' : N}
    (hz : IsMarkedNormalAt Δ cls G.toGraphData H.toGraphData η z)
    (hz' : IsMarkedNormalAt Δ cls G.toGraphData H' η z')
    (hH : ∀ d B T c, IsBandValue H' (bandDisc Δ η d) B T c →
      IsBandValue H.toGraphData (bandDisc Δ η d) B T c) : z = z' := by
  obtain ⟨T, B, c, φ, hb, hf, rfl⟩ := hz
  obtain ⟨T', B', c', φ', hb', hf', rfl⟩ := hz'
  have key : ∀ e, B e = B' e ∧ T e = T' e ∧ HEq (c e) (c' e) := fun e => by
    obtain ⟨d, rfl, hd⟩ := exists_positive_dart o e
    exact IsBandValue.eq H (valuesUnique hC H) (isEmbeddedDisc_bandDisc Δ hη d) (hb d hd)
      (hH _ _ _ _ (hb' d hd))
  obtain rfl : B = B' := funext fun e => (key e).1
  obtain rfl : T = T' := funext fun e => (key e).2.1
  obtain rfl : c = c' := funext fun e => eq_of_heq (key e).2.2
  obtain rfl : φ = φ' := funext fun f => eq_of_heq
    (IsFaceValue.eq G (valuesUnique hC G) (isEmbeddedDisc_faceDisc Δ hη f) (hf f) (hf' f))
  rfl

omit [T2Space S] in
/-- A point of a trimmed graph on the beginning of an edge from a marked point is in a polygon. -/
theorem mem_cell_of_slantArc {x : S} (hx : ∃ f : Φ, ∃ t ∈ Ico (0 : ℝ) 1, slantArc Δ f t = x)
    (hP : x ∉ range Δ.point) : ∃ f, x ∈ Δ.cell f '' openUnitSquare := by
  obtain ⟨f, t, ht, rfl⟩ := hx
  have ht0 : 0 < t := ht.1.lt_of_ne' <| by
    rintro rfl
    exact hP (slantArc_zero Δ f ▸ mem_range_self _)
  refine ⟨f, t • cornerPoint, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩ <;> simp [cornerPoint] <;>
    linarith [ht.2]

/-- **Trimmed graphs have the same readings in the bands** at small heights, if the graphs agree
outside a closed set in the open polygons. -/
theorem eventually_isBandValue_of_isTrimmed {G G' : ColouredGraph C σ univ} {K : Set S}
    (hK : IsClosed K) (hKo : ∀ x ∈ K, ∃ f, x ∈ Δ.cell f '' openUnitSquare)
    (ha : G.AgreeOutside G'.toGraphData K) {H H' : ColouredGraph C σ (range Δ.point)ᶜ}
    {D₁ D₂ : Set S} (h₁ : IsClosed D₁) (h₂ : IsClosed D₂) (hH : IsTrimmed Δ Φ D₁ G H)
    (hH' : IsTrimmed Δ Φ D₂ G' H') :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d B T c, IsBandValue H.toGraphData (bandDisc Δ η d) B T c →
      IsBandValue H'.toGraphData (bandDisc Δ η d) B T c := by
  have hR : IsClosed (D₁ ∪ K ∪ D₂) := (h₁.union hK).union h₂
  have hag : H.toGraphData.AgreeOutside H'.toGraphData (D₁ ∪ K ∪ D₂) :=
    AgreeOutside.trans (agreeOutside_mono (subset_union_left.trans subset_union_left)
      hH.agree.symm) (AgreeOutside.trans
        (agreeOutside_mono (subset_union_right.trans subset_union_left) ha)
        (agreeOutside_mono subset_union_right hH'.agree))
  have key : ∀ {G G' : ColouredGraph C σ univ} {H H' : ColouredGraph C σ (range Δ.point)ᶜ}
      {D₁ D₂ : Set S}, IsClosed D₁ → IsTrimmed Δ Φ D₁ G H → IsTrimmed Δ Φ D₂ G' H' →
      G.AgreeOutside G'.toGraphData K → ∀ x ∈ D₁ ∪ K ∪ D₂, x ∈ H.support →
        ∃ f, x ∈ Δ.cell f '' openUnitSquare := by
    intro G G' H H' D₁ D₂ h₁ hH hH' ha x hx hs
    by_cases x₁ : x ∈ D₁
    · exact mem_cell_of_slantArc (hH.right x x₁ hs) (support_subset_part H hs)
    by_cases x₂ : x ∈ K
    · exact hKo x x₂
    exact mem_cell_of_slantArc (hH'.left x (hx.resolve_left (by simp [x₁, x₂]))
      (support_sdiff_subset hK ha.1 ⟨support_sdiff_subset h₁ hH.agree.2 ⟨hs, x₁⟩, x₂⟩))
      (support_subset_part H hs)
  have hL : IsClosed ((D₁ ∪ K ∪ D₂) ∩ (H.support ∪ H'.support)) :=
    hR.inter ((isCompact_support H).isClosed.union (isCompact_support H').isClosed)
  have hLo : ∀ x ∈ (D₁ ∪ K ∪ D₂) ∩ (H.support ∪ H'.support),
      ∃ f, x ∈ Δ.cell f '' openUnitSquare := by
    rintro x ⟨hx, hs | hs⟩
    · exact key h₁ hH hH' ha x hx hs
    · refine key h₂ hH' hH ha.symm x ?_ hs
      rwa [union_comm, ← union_assoc, union_right_comm]
  filter_upwards [eventually_disjoint_bandDisc Δ hL hLo] with η hη d B T c hb
  exact hb.of_agreeOutside H' hL (AgreeOutside.of_support hag (fun x hx => ⟨hx.2, .inl hx.1⟩)
    fun x hx => ⟨hx.2, .inr hx.1⟩) (hη d)

end BordismPresentation.StringNets

import Canon.Lemmas.BordismPresentation.StringNet.Normal.FrameRim
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Recolour

/-!
# Bands and frames as squares

At a good height a band has a value as a square with legs on its bottom and top alone.  A value of
such a square is the reading of the band, and readings pass to graphs that agree outside a closed
set off the disc.

## Main results

* `BordismPresentation.StringNets.IsClearAt.exists_bandSquare`: the value of a band.
* `BordismPresentation.StringNets.IsSquareValue.bandValue`: the reading of a band.
* `BordismPresentation.StringNets.IsFaceValue.of_agreeOutside`,
  `IsBandValue.of_agreeOutside`: readings of graphs that agree.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} {h : ℂ → S}

/-- **A square with legs on the bottom and the top is a band.** -/
theorem IsSquareValue.bandValue {G : GraphData C S} {b t B T : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (b ++ ([] ++ (t ++ [])))} (H : IsSquareValue G h b [] t [] c)
    (hb : b = oppositeLine B) (ht : t = oppositeLine T) :
    IsBandValue G h B T (c ≫ castLine (by rw [hb, ht]; simp)) := by
  obtain ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩ := H
  obtain rfl := List.map_eq_nil_iff.1 er
  obtain rfl := List.map_eq_nil_iff.1 el
  have hR := hs.isRimList
  simp only [List.append_nil, List.nil_append] at hR
  exact ⟨Lb, Lt, hR, fun x hx => (hs.bottom x hx).1, fun x hx => (hs.top x hx).1,
    eb.trans hb, et.trans ht, hasValue_congr hv (by simp) _ _
      ((comp_castLine_heq _ _).trans (comp_castLine_heq _ _).symm)⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {K : Set S}

/-- A reading of a polygon off a closed set is one of every graph that agrees outside it. -/
theorem IsFaceValue.of_agreeOutside {G : ColouredGraph C σ U} (G' : ColouredGraph C σ U')
    (hK : IsClosed K) (ha : G.toGraphData.AgreeOutside G'.toGraphData K)
    (hdis : Disjoint (h '' unitSquare) K) {ℓ : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj ℓ}
    (H : IsFaceValue G.toGraphData h ℓ c) : IsFaceValue G'.toGraphData h ℓ c :=
  H.imp fun _ _ hv => hasValue_of_agreeOutside hK ha hv isPiece_unitSquare hdis

/-- A reading of a band off a closed set is one of every graph that agrees outside it. -/
theorem IsBandValue.of_agreeOutside {G : ColouredGraph C σ U} (G' : ColouredGraph C σ U')
    (hK : IsClosed K) (ha : G.toGraphData.AgreeOutside G'.toGraphData K)
    (hdis : Disjoint (h '' unitSquare) K) {B T : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (oppositeLine B ++ oppositeLine T)}
    (H : IsBandValue G.toGraphData h B T c) : IsBandValue G'.toGraphData h B T c :=
  H.imp fun _ _ hv => hasValue_of_agreeOutside hK ha hv isPiece_unitSquare hdis

variable [T2Space S] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base} {η : ℝ}
  {G : ColouredGraph C σ (range Δ.point)ᶜ}

/-- **A band at a good height is a square**: the crossings of the reversed dart are on its bottom
and those of the dart on its top, seen from the other side. -/
theorem IsClearAt.exists_bandSquare (H : IsClearAt Δ G.toGraphData η)
    {W : D → List (ℝ × (C × Bool))} (hW : ∀ d, IsSideList Δ G η d (W d)) (d : D) :
    ∃ c, IsSquareValue G.toGraphData (bandDisc Δ η d)
      (oppositeLine ((W (M.flip d)).map Prod.snd)) [] (oppositeLine ((W d).map Prod.snd)) [] c := by
  have hd := isEmbeddedDisc_bandDisc Δ H.mem d
  obtain ⟨L, c, hL, hv⟩ := exists_rimValue G hd (H.isTransverse_bandDisc d)
  obtain rfl := IsSideList.eq_band H hW (hasLegs_of_hasValue G hd hv isPiece_unitSquare) hL
  have hS := isSideLegs_lines H.mem (hW (M.flip d)).sorted (hW d).sorted (hW _).mem (hW _).mem
  exact ⟨c ≫ castLine (by simp [oppositeLine, Function.comp_def, List.map_reverse]), _, [], _, [],
    hS, by simp [oppositeLine, Function.comp_def, List.map_reverse], rfl,
    by simp [oppositeLine, Function.comp_def, List.map_reverse], rfl,
    hasValue_congr hv (by simp) _ _ (comp_castLine_heq _ _).symm⟩

end BordismPresentation.StringNets

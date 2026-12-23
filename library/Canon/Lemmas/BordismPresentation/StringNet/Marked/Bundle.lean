import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Local
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Bundle

/-!
# One strand across each edge, away from a cut

A graph that, outside a closed set away from all thin bands round the edges, agrees with a graph off
the corners has the value under every local function of a graph with one straight strand across
each edge, which only differs from it in the bands.

## Main definitions and results

* `BordismPresentation.StringNets.IsBundledOff`: one straight strand across each edge.
* `BordismPresentation.StringNets.exists_isBundledOff`: such a graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w w' s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {D V E F : Type t} [Finite D] {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)
  (o : _root_.StringNet.Orientation M)

/-- Within the height `η / 4` of the skeleton the graph is, outside `K`, one straight strand of
colour `A e` across every edge `e` at its middle, from the left to the right of the positive dart.
-/
structure IsBundledOff (K : Set S) (G : GraphData C S) (η : ℝ) (A : E → C) : Prop where
  strand : ∀ d, ∃ (e : Fin G.numEdges) (ψ : ℝ → ℝ), G.colour e = A (M.edge d) ∧
    StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧ MapsTo ψ (Icc 0 1) (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, G.germ (e, o.1 d) (ψ t) = edgeKite Δ d ⟨1 / 2, η * (1 - t) / 2⟩
  middle : ∀ d, ∀ v ∈ Icc (0 : ℝ) (η / 4), ∀ u ∈ Icc v (1 - v),
    edgeKite Δ d ⟨u, v⟩ ∈ G.support → edgeKite Δ d ⟨u, v⟩ ∈ K ∨
      u = 1 / 2 ∧ edgeKite Δ d ⟨u, v⟩ ∉ range G.vertex

variable [T2Space S] [PivotalCategoryB C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {X : Type w'} [AddCommGroup X] [Module k X] {U : Set S} {f : ColouredGraph C σ U → X}

/-- **Bundling the strands across every edge**, away from a cut. -/
theorem exists_isBundledOff (hf : IsLocalIn k (range Δ.point)ᶜ f) (hU : (range Δ.point)ᶜ ⊆ U)
    (G : ColouredGraph C σ U) (G₀ : ColouredGraph C σ (range Δ.point)ᶜ) {K : Set S}
    (hK : IsClosed K) (hag : G.AgreeOutside G₀.toGraphData K)
    (hKd : ∀ η ∈ Ioo (0 : ℝ) (1 / 4), ∀ d, Disjoint (bandDisc Δ η d '' unitSquare) K)
    {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ η ∈ Ioo (0 : ℝ) (1 / 4), η < η₀ ∧ ∃ (G' : ColouredGraph C σ U) (A : E → C), f G = f G' ∧
      G.AgreeOutside G'.toGraphData (⋃ d, bandDisc Δ η d '' unitSquare) ∧
      IsBundledOff Δ o K G'.toGraphData η A := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have := Fintype.ofFinite E
  obtain ⟨η, ⟨H, hmargin⟩, hη⟩ := (((eventually_isClearAt Δ G₀).and (eventually_margin Δ G₀)).and
    (Ioo_mem_nhdsGT hη₀)).exists
  choose W hW using H.exists_sideList
  set dd : E → D := fun e => M.flip (positiveDart o e) with hdd
  set h : E → ℂ → S := fun e => bandDisc Δ η (dd e)
  have hedge : ∀ e, M.edge (dd e) = e := fun e =>
    ((M.edge_eq_iff _ _).2 (.inr rfl)).symm.trans (positiveDart_spec o e).1
  have hd : ∀ e, IsEmbeddedDisc σ (range Δ.point)ᶜ (h e) := fun e =>
    isEmbeddedDisc_bandDisc Δ H.mem _
  have hdis : ∀ e e', e ≠ e' → Disjoint (h e '' unitSquare) (h e' '' unitSquare) := fun e e' hne =>
    disjoint_bandDisc Δ H.mem (by rwa [hedge, hedge])
  have hcl : ∀ e, IsClosed (h e '' unitSquare) := fun e =>
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc (hd e))).isClosed
  have hsub : ∀ e, h e '' unitSquare ⊆ ⋃ d, bandDisc Δ η d '' unitSquare := fun e =>
    subset_iUnion (fun d => bandDisc Δ η d '' unitSquare) (dd e)
  have hval : ∀ e, ∃ (Lb Lt : List (Leg C)) (c : 𝟙_ C ⟶ legsObj (Lb ++ Lt)),
      IsSideLegs Lb [] Lt [] ∧ HasValue G.toGraphData (h e) unitSquare (Lb ++ Lt) c := by
    intro e
    obtain ⟨L, c, hL, hv⟩ := exists_rimValue G₀ (hd e) (H.isTransverse_bandDisc (dd e))
    obtain rfl := IsSideList.eq_band H hW (hasLegs_of_hasValue G₀ (hd e) hv isPiece_unitSquare) hL
    exact ⟨_, _, c, isSideLegs_lines H.mem (hW _).sorted (hW _).sorted (hW _).mem (hW _).mem,
      hasValue_of_agreeOutside hK ⟨hag.2, hag.1⟩ hv isPiece_unitSquare (hKd η H.mem _)⟩
  choose Lb Lt c hS hv using hval
  set A : E → C := fun e => lineObj ((Lt e).map Leg.colour)
  have key : ∀ T : Finset E, ∃ G' : ColouredGraph C σ U, f G = f G' ∧
      G.AgreeOutside G'.toGraphData (⋃ d, bandDisc Δ η d '' unitSquare) ∧
      (∀ e ∈ T, IsSplitBand G'.toGraphData (h e) (A e)) ∧
      (∀ e ∉ T, HasValue G'.toGraphData (h e) unitSquare (Lb e ++ Lt e) (c e)) ∧
      G'.support ⊆ G.support ∪ ⋃ e, h e '' unitSquare := by
    intro T
    induction T using Finset.induction with
    | empty => exact ⟨G, rfl, agreeOutside_self _ _, fun e he => absurd he (Finset.notMem_empty e),
        fun e _ => hv e, subset_union_left⟩
    | @insert e T he ih =>
      obtain ⟨G₁, hcls, hag₁, hdone, htodo, hsupp⟩ := ih
      obtain ⟨G₂, ha, hsplit, hv₂⟩ := exists_splitBand G₁ ((hd e).mono hU) (hS e) (htodo e he)
      refine ⟨G₂, hcls.trans (hf.eq_of_hasValue (hd e) (htodo e he) hv₂ ha),
        AgreeOutside.trans hag₁ (agreeOutside_mono (hsub e) ha),
        fun e' he' => ?_, fun e' he' => ?_, fun y hy => ?_⟩
      · rcases Finset.mem_insert.1 he' with rfl | he'
        · exact hsplit
        · exact (hdone e' he').of_agreeOutside (hcl e) ha
            (hdis e' e fun h' => he (h' ▸ he'))
      · rw [Finset.mem_insert, not_or] at he'
        exact hasValue_of_agreeOutside (hcl e) ha (htodo e' he'.2) isPiece_unitSquare
          (hdis e' e he'.1)
      · by_cases hye : y ∈ h e '' unitSquare
        · exact .inr (mem_iUnion.2 ⟨e, hye⟩)
        · exact hsupp (support_sdiff_subset (hcl e) ha.2 ⟨hy, hye⟩)
  obtain ⟨G', hcls, hag', hdone, -, hsupp⟩ := key Finset.univ
  replace hdone : ∀ e, IsSplitBand G'.toGraphData (h e) (A e) := fun e =>
    hdone e (Finset.mem_univ e)
  obtain ⟨h0, h4⟩ := H.mem
  refine ⟨η, H.mem, hη.2, G', A, hcls, hag', fun d => ?_, fun d v hv u hu hs => ?_⟩
  · have hkite : ∀ x ∈ Icc (0 : ℝ) 1,
        edgeKite Δ d ⟨1 / 2, η * x⟩ = bandDisc Δ η d ⟨1 / 2, (1 + x) / 2⟩ := by
      intro x _
      rw [bandDisc, Function.comp_apply, bandAffine_apply]
      congr 1
      apply Complex.ext <;> dsimp only <;> ring
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) / 2 ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    cases hb : o.1 d
    · obtain ⟨e, ψ, hA, pm, pc, pI, pg⟩ := (hdone (M.edge d)).strand_upper
      refine ⟨e, ψ, hA, pm, pc, pI, fun t ht => (pg t ht).trans ?_⟩
      rw [mul_div_assoc, hkite _ (hpt t ht)]
      simp only [h, dd, positiveDart_edge, hb, Bool.false_eq_true, if_false, M.flip_flip]
      congr 1
      apply Complex.ext <;> simp
      ring
    · obtain ⟨e, ψ, hA, pm, pc, pI, pg⟩ := (hdone (M.edge d)).strand_lower
      refine ⟨e, ψ, hA, pm, pc, pI, fun t ht => (pg t ht).trans ?_⟩
      rw [mul_div_assoc, hkite _ (hpt t ht)]
      simp only [h, dd, positiveDart_edge, hb, if_true]
      rw [bandDisc_flip Δ H.mem d (mid_mem_unitSquare ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      congr 1
      apply Complex.ext <;> simp <;> ring
  by_cases hKs : edgeKite Δ d ⟨u, v⟩ ∈ K
  · exact .inl hKs
  right
  -- a point low in the strip lies in the band of its edge
  obtain ⟨e, w, hw, hwe⟩ : ∃ e, edgeKite Δ d ⟨u, v⟩ ∈ h e '' unitSquare := by
    rcases hsupp hs with hs' | hs'
    · have hu' := hmargin d v ⟨hv.1, by linarith [hv.2]⟩ u hu
        (support_sdiff_subset hK hag.1 ⟨hs', hKs⟩)
      refine ⟨M.edge d, ?_⟩
      have hm : edgeKite Δ d ⟨u, v⟩ ∈ bandDisc Δ η d '' unitSquare := by
        refine ⟨⟨(u - 2 * η) / (1 - 4 * η), (v / η + 1) / 2⟩,
          ⟨⟨div_nonneg (by linarith [hu'.1]) (by linarith),
            (div_le_one (by linarith)).2 (by linarith [hu'.2])⟩,
            show 0 ≤ (v / η + 1) / 2 by have := hv.1; positivity,
            show (v / η + 1) / 2 ≤ 1 by
              have : v / η ≤ 1 := (div_le_one h0).2 (by linarith [hv.2])
              linarith⟩, ?_⟩
        rw [bandDisc, Function.comp_apply, bandAffine_apply]
        have : (1 - 4 * η) ≠ 0 := by linarith
        congr 1
        apply Complex.ext <;> simp
        · rw [mul_div_cancel₀ _ this]
          ring
        · field_simp
          ring
      show _ ∈ bandDisc Δ η (M.flip (positiveDart o (M.edge d))) '' unitSquare
      rw [image_bandDisc_flip Δ H.mem, positiveDart_edge]
      split_ifs
      · exact hm
      · rwa [image_bandDisc_flip Δ H.mem]
    · exact mem_iUnion.1 hs'
  -- there it is in the middle
  have hw4 : |(bandAffine η w).im| < 1 / 4 := (abs_bandAffine_im_le h0.le hw).trans_lt h4
  have hrh := bandAffine_mem H.mem hw
  have hin : (⟨u, v⟩ : ℂ) ∈ edgeRhombus := by
    refine ⟨?_, ?_⟩ <;> rw [abs_of_nonneg (show (0 : ℝ) ≤ (⟨u, v⟩ : ℂ).im from hv.1)]
    · refine hu.1.lt_of_ne fun e' => edgeKite_ray_ne Δ ⟨hv.1, by linarith [hv.2]⟩ (.inl e'.symm)
        hrh hw4 hwe.symm
    · have hlt : u < 1 - v := hu.2.lt_of_ne fun e' =>
        edgeKite_ray_ne Δ ⟨hv.1, by linarith [hv.2]⟩ (.inr e') hrh hw4 hwe.symm
      show v < 1 - u
      linarith
  have hcoord : (bandAffine η w).im = v ∧ (bandAffine η w).re = u ∨
      (bandAffine η w).im = -v ∧ (bandAffine η w).re = 1 - u := by
    rcases eq_or_flip_of_edgeKite_eq Δ hrh hin hwe with ⟨-, e'⟩ | ⟨-, e'⟩
    · exact .inl (by simp [e'])
    · refine .inr ?_
      obtain ⟨e1, e2⟩ := Complex.ext_iff.1 e'
      simp at e1 e2
      constructor <;> linarith
  rw [bandAffine_apply] at hcoord
  have hwim : 1 / 4 < w.im ∧ w.im < 3 / 4 := by
    rcases hcoord with ⟨e1, -⟩ | ⟨e1, -⟩ <;> constructor <;>
      nlinarith [hv.1, hv.2]
  obtain ⟨hnv, hre⟩ := (hdone e).middle (hd e).injOn hw hwim.1 hwim.2
  refine ⟨?_, hwe ▸ hnv⟩
  have := hre (hwe.symm ▸ hs)
  rcases hcoord with ⟨-, e2⟩ | ⟨-, e2⟩ <;>
  · rw [this] at e2
    simp at e2
    linarith

end BordismPresentation.StringNets

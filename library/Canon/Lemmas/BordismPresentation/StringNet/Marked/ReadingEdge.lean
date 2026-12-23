import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowPieces
import Canon.Lemmas.BordismPresentation.StringNet.Marked.CommonLines
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Heights
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Reading

/-!
# Normal forms of graphs with marked points are local at the edges

Graphs with marked points have normal forms at all small heights.  If they agree outside a
parallelogram in the kite of an edge and have one value there, they have one normal form: the
morphisms of the windows at the edge come after the ends at the marked points.

## Main results

* `BordismPresentation.StringNets.eventually_exists_isMarkedNormalAt`: existence.
* `BordismPresentation.StringNets.exists_isMarkedNormalAt_of_kite`: locality at an edge.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Autonomous
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- **Morphisms on the blocks after a fixed line** follow the value bent at the line. -/
theorem bend_blockLift_prefix {κ : Type w} {m s t : κ → List (C × Bool)} {B : List (C × Bool)}
    (g : ∀ x, lineObj (s x) ⟶ lineObj (t x)) {l : List κ} (hm : ∀ x ∈ l.tail, m x = [])
    (hB : l.head?.elim [] m = oppositeLine B)
    (ν : 𝟙_ C ⟶ lineObj (l.flatMap fun x => m x ++ s x))
    (hs : (l.flatMap fun x => m x ++ s x) = oppositeLine B ++ l.flatMap s)
    (ht : (l.flatMap fun x => m x ++ t x) = oppositeLine B ++ l.flatMap t) :
    linePairing.bend B rfl ((ν ≫ blockLift (fun x => inWord (o := lineLetter) (m x) []
      (show m x ++ s x = m x ++ (s x ++ []) by simp)
      (show m x ++ t x = m x ++ (t x ++ []) by simp) (g x)) l) ≫ castLine ht) =
      linePairing.bend B rfl (ν ≫ castLine hs) ≫ blockLift g l := by
  refine Eq.trans (congrArg (linePairing.bend B rfl) (eq_of_heq ((comp_castLine_heq _ ht).trans
    (comp_heq hs ht (comp_castLine_heq ν hs).symm ?_))))
    (bend_comp_top (ν ≫ castLine hs) (blockLift g l) (by simp) (by simp))
  exact (blockLift_prefix m g l hm).trans (inWord_heq _ _ (congrArg (· ++ l.flatMap s) hB)
    (congrArg (· ++ l.flatMap t) hB) hB rfl _ _ _ _ _)

/-- Bending does not see equalities of the rest of the line. -/
theorem bend_castLine_heq {B V V' L : List (C × Bool)} (e : V = V') (x : 𝟙_ C ⟶ lineObj L)
    (p : L = oppositeLine B ++ V) (p' : L = oppositeLine B ++ V') :
    HEq (linePairing.bend B rfl (x ≫ castLine p)) (linePairing.bend B rfl (x ≫ castLine p')) := by
  subst e
  rfl

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M} {Φ : Set F} {Y : Φ → C}
  {N : Type z} {cls : ∀ X : E → C, (∀ f, lineObj (markLine Y f) ⟶
    _root_.StringNet.boundaryWord M o base.1 X f) → N}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The lines along a polygon with the edges from the marked points, given dart by dart. -/
theorem flatMap_markCrossing_positive {pos : E → D}
    (hpos : ∀ e, M.edge (pos e) = e ∧ o.1 (pos e) = true) (Y : Φ → C) (η : ℝ) (f : F)
    (W : D → List (C × Bool)) :
    ((_root_.StringNet.walk M (base.1 f)).flatMap fun d =>
        (markCrossing base Y η d).map Prod.snd ++ W d) =
      oppositeLine (markLine Y f) ++ (_root_.StringNet.walk M (base.1 f)).flatMap
        (sideWord o (fun e => W (pos e)) fun e => W (M.flip (pos e))) := by
  rw [flatMap_markCrossing, markEnds_eq_oppositeLine, sideWord_positive hpos]

variable [Preadditive C]

/-- **A graph with marked points has normal forms** at all small heights. -/
theorem eventually_exists_isMarkedNormalAt {G : ColouredGraph C σ univ}
    (hG : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData)
    {H : ColouredGraph C σ (range Δ.point)ᶜ} {D₀ : Set S} (hD : IsClosed D₀)
    (hH : IsTrimmed Δ Φ D₀ G H) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ z, IsMarkedNormalAt Δ cls G.toGraphData H.toGraphData η z := by
  filter_upwards [eventually_isSideList_marked hG hD hH, eventually_isClearAt Δ H]
    with η ⟨Gc, hlist⟩ Hc
  choose W hW using Hc.exists_sideList
  choose pos hpos using exists_positive_dart o
  choose c hc using Hc.exists_bandSquare hW
  have hface : ∀ f, ∃ φ, IsFaceValue G.toGraphData (faceDisc Δ η f)
      (oppositeLine (markLine Y f) ++ (_root_.StringNet.walk M (base.1 f)).flatMap
        (sideWord o (fun e => (W (pos e)).map Prod.snd)
          fun e => (W (M.flip (pos e))).map Prod.snd)) φ := fun f => by
    obtain ⟨φ, hφ⟩ := IsSideList.exists_faceValue Gc (fun d => hlist d _ (hW d)) f
    refine ⟨_, hφ.congr ?_ (comp_castLine_heq φ ?_).symm⟩ <;>
    · simp only [List.map_append]
      exact flatMap_markCrossing_positive hpos Y η f fun d => (W d).map Prod.snd
  choose φ hφ using hface
  refine ⟨_, _, _, fun e => c (pos e) ≫ castLine (by simp), φ, fun d hd => ?_, hφ, rfl⟩
  exact (congrArg (fun p => bandDisc Δ η p) (positive_edge hpos hd)) ▸
    (hc (pos (M.edge d))).bandValue rfl rfl

/-- **Locality at an edge**: graphs with marked points that agree outside a parallelogram in the
kite of an edge and have one value there are trimmed to graphs with common normal forms at small
heights. -/
theorem exists_isMarkedNormalAt_of_kite (hC : IsUnitCentral C) (hcls : SlidesAlong o base.1 cls)
    (hΦ : ∀ f f' : Φ, M.vert (base.1 f) = M.vert (base.1 f') → f = f') (d : D) {a b h : ℝ}
    (hbox : Icc a b ×ℂ Icc (-h) h ⊆ edgeRhombus) {G G' : ColouredGraph C σ univ}
    (hG : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G.toGraphData)
    (hG' : IsMarkedGraph (range Δ.point) (slantArc Δ) Y G'.toGraphData) {A : ℂ →ᵃ[ℝ] ℂ}
    (hA : 0 < LinearMap.det A.linear) (hsub : A '' unitSquare ⊆ Ioo a b ×ℂ Ioo (-h) h)
    (ha : G.AgreeOutside G'.toGraphData ((edgeKite Δ d ∘ A) '' unitSquare))
    {L : List (Leg C)} {y : 𝟙_ C ⟶ legsObj L}
    (hy : HasValue G.toGraphData (edgeKite Δ d ∘ A) unitSquare L y)
    (hy' : HasValue G'.toGraphData (edgeKite Δ d ∘ A) unitSquare L y) :
    ∃ D₀, IsClosed D₀ ∧ ∃ H H' : ColouredGraph C σ (range Δ.point)ᶜ,
      IsTrimmed Δ Φ D₀ G H ∧ IsTrimmed Δ Φ D₀ G' H' ∧ ∀ᶠ η in 𝓝[>] (0 : ℝ),
        ∃ z, IsMarkedNormalAt Δ cls G.toGraphData H.toGraphData η z ∧
          IsMarkedNormalAt Δ cls G'.toGraphData H'.toGraphData η z := by
  obtain ⟨d', a', b', δ, A', hd, hA', hsub', e, hab, hh, hδ, hha, hhb⟩ :=
    exists_positive_kite Δ o d hbox hA hsub
  rw [e.image_eq] at ha
  replace hy := hasValue_congr_map hy isPiece_unitSquare e
  replace hy' := hasValue_congr_map hy' isPiece_unitSquare e
  clear e hsub hA hbox
  -- the box, off the vertices
  have hbox : Icc (a' - δ) (b' + δ) ×ℂ Icc (-(h + δ)) (h + δ) ⊆ edgeRhombus := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hz
    exact ⟨by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith⟩
  have hKc : IsClosed (edgeKite Δ d' '' (Icc (a' - δ) (b' + δ) ×ℂ Icc (-(h + δ)) (h + δ))) := by
    have him := image_boxMap (a₁ := a' - δ) (a₂ := b' + δ) (b₁ := -(h + δ)) (b₂ := h + δ)
      (by linarith) (by linarith)
    rw [← him, ← image_comp]
    refine (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc
      ((isPlaneChart_edgeKite Δ d').disc _ ?_ (him.trans_subset hbox)))).isClosed
    rw [det_boxMap]
    exact mul_pos (by linarith) (by linarith)
  have hKP : Disjoint (edgeKite Δ d' '' (Icc (a' - δ) (b' + δ) ×ℂ Icc (-(h + δ)) (h + δ)))
      (range Δ.point) := disjoint_left.2 <| by
    rintro _ ⟨z, hz, rfl⟩
    exact edgeKite_notMem_point Δ d' (hbox hz)
  have hsubK : (edgeKite Δ d' ∘ A') '' unitSquare ⊆
      edgeKite Δ d' '' (Icc (a' - δ) (b' + δ) ×ℂ Icc (-(h + δ)) (h + δ)) := by
    rw [image_comp]
    refine image_mono (hsub'.trans fun z hz => ?_)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hz
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  obtain ⟨D₀, hD, hDK, H, H', hH, hH', hag⟩ :=
    exists_isTrimmed hΦ hG hG' hKc hKP (agreeOutside_mono hsubK ha)
  refine ⟨D₀, hD, H, H', hH, hH', ?_⟩
  have haH := hag _ hsubK ha
  have hmark : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x, ∀ y ∈ markCrossing base Y η x, y.1 < h + 2 * δ := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x : D,
        (1 + 3 / 2 * (_root_.StringNet.walk M x).length) * η < h + 2 * δ :=
      eventually_all.2 fun x => ((Continuous.tendsto' (by fun_prop) (0 : ℝ) (0 : ℝ)
        (by simp)).eventually (Iio_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
    filter_upwards [this] with η hη x y hy
    unfold markCrossing at hy
    split at hy
    · rw [List.mem_singleton.1 hy]
      exact hη x
    · cases hy
  obtain ⟨Gf, hGf⟩ : ∃ Gf : Bool → ColouredGraph C σ univ, Gf = fun i => bif i then G else G' :=
    ⟨_, rfl⟩
  obtain ⟨Hf, hHf⟩ : ∃ Hf : Bool → ColouredGraph C σ (range Δ.point)ᶜ,
      Hf = fun i => bif i then H else H' := ⟨_, rfl⟩
  have hoff : ∀ {G : ColouredGraph C σ univ} {H : ColouredGraph C σ (range Δ.point)ᶜ},
      IsTrimmed Δ Φ D₀ G H → HasValue G.toGraphData (edgeKite Δ d' ∘ A') unitSquare L y →
      HasValue H.toGraphData (edgeKite Δ d' ∘ A') unitSquare L y := fun hH hy =>
    hasValue_of_agreeOutside hD hH.agree hy isPiece_unitSquare (hDK.symm.mono_left hsubK)
  filter_upwards [eventually_isSideList_marked hG hD hH, eventually_isSideList_marked hG' hD hH',
    eventually_isClearAt Δ H, eventually_isClearAt Δ H', Ioo_mem_nhdsGT (lt_min hδ hh), hmark]
    with η h₁ h₁' h₂ h₂' hη hm
  have Hc : ∀ i, IsClearAt Δ (Hf i).toGraphData η := fun i => by cases i <;> simpa [hHf]
  choose W hW using fun i x => (Hc i).exists_sideList x
  choose pos hpos using exists_positive_dart o
  obtain ⟨W', c', ν, hcom⟩ := exists_common_lines hC Gf Hf true
    (fun i => by cases i <;> simp only [hGf, cond_true, cond_false]; exacts [h₁'.1, h₁.1]) Hc
    (m := markCrossing base Y η) (fun i x => by
      cases i
      · simpa [hGf] using h₁'.2 x _ (by simpa [hHf] using hW false x)
      · simpa [hGf] using h₁.2 x _ (by simpa [hHf] using hW true x)) hW d' hd hA' hab
    (hη.2.trans_le (min_le_right _ _)) (hη.2.trans_le (min_le_left _ _)) hha hhb hsub' hm hD
    hDK.symm (fun i => by cases i <;> simp only [hGf, hHf, cond_true, cond_false]; exacts
      [hH'.agree, hH.agree]) (fun i => by
        cases i <;> simp only [hGf, cond_true, cond_false]; exacts [ha, agreeOutside_self G _])
    (fun i => by
      cases i <;> simp only [hHf, cond_true, cond_false]; exacts [haH, agreeOutside_self H _])
    (L := L) (y := y) (fun i => by
      cases i <;> simp only [hHf, cond_true, cond_false]; exacts [hoff hH' hy', hoff hH hy]) hpos
  choose g c φ hb hc hf using hcom
  have hword : ∀ (W : D → List (C × Bool)) f,
      ((_root_.StringNet.walk M (base.1 f)).flatMap fun x =>
        (markCrossing base Y η x).map Prod.snd ++ W x) =
      oppositeLine (markLine Y f) ++ (_root_.StringNet.walk M (base.1 f)).flatMap W := fun W f => by
    rw [flatMap_markCrossing, markEnds_eq_oppositeLine]
  have hnormal : ∀ i, IsMarkedNormalAt Δ cls (Gf i).toGraphData (Hf i).toGraphData η
      (sidesValue o cls (fun e => W' (pos e)) (fun e => W' (M.flip (pos e))) c' fun f =>
        linePairing.bend (markLine Y f) rfl
          (ν f ≫ castLine (flatMap_markCrossing_positive hpos Y η f W'))) := fun i => by
    refine ⟨fun e => (W i (pos e)).map Prod.snd, fun e => (W i (M.flip (pos e))).map Prod.snd, c i,
      fun f => φ i f ≫ castLine
        (flatMap_markCrossing_positive hpos Y η f fun x => (W i x).map Prod.snd),
      fun x hx => ?_, fun f => (hf i f).1.congr
        (flatMap_markCrossing_positive hpos Y η f fun x => (W i x).map Prod.snd)
        (comp_castLine_heq _ _).symm, ?_⟩
    · exact (congrArg (fun p => bandDisc Δ η p) (positive_edge hpos hx)) ▸ hb i (M.edge x)
    · refine (sidesValue_of_step hcls hpos (g i) (c i) c' (hc i) _ _
        (fun f => linePairing.bend (markLine Y f) rfl (ν f ≫ castLine (hword W' f)))
        (fun f => bend_castLine_heq (by rw [sideWord_positive hpos]) _ _ _) fun f => ?_).symm
      refine (bend_castLine_heq (by rw [sideWord_positive hpos fun x => (W i x).map Prod.snd]) _ _
        (hword (fun x => (W i x).map Prod.snd) f)).trans (heq_of_eq ?_)
      rw [(hf i f).2]
      refine bend_blockLift_prefix (g i) (fun x hx => ?_) ?_ (ν f) _ _
      · rw [markCrossing_eq_nil Y η hx, List.map_nil]
      · rw [walk_base_eq_cons, List.head?_cons, Option.elim_some, map_markCrossing_base,
          markEnds_eq_oppositeLine]
  exact ⟨_, by simpa [hGf, hHf] using hnormal true, by simpa [hGf, hHf] using hnormal false⟩

end BordismPresentation.StringNets

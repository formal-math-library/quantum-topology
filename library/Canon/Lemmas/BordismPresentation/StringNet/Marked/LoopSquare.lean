import Canon.Lemmas.BordismPresentation.StringNet.Invariance.LinearGerm
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopProjector

/-!
# Loops round a marked point along the rims of one square

Adding a small loop round a marked point is a linear map, and the loop may be as small as one likes.
In every disc round the marked point there is a square in which the graphs of a spanning set are the
edge from the point only, and the map is known when it is known for these graphs and one loop along
the rim of a smaller copy of the square. A homeomorphism that is fixed off the disc carries a large
part of the disc to this square.

## Main results

* `BordismPresentation.StringNets.exists_loopSquare_of_span`: the square.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set Filter Topology
open _root_.BordismPresentation.StringNet
open _root_.StringNet (extendedSpace extendedMk extendedLoops loopAt discSource boundaryWord)
open scoped Manifold

universe w s v u t

section Shrunk

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- A small copy of a small copy of a disc. -/
theorem shrunkDisc_shrunkDisc (h : ℂ → S) (r r' : ℝ) :
    shrunkDisc (shrunkDisc h r) r' = shrunkDisc h (r * r') := by
  rw [shrunkDisc, shrunkDisc, shrunkDisc, AffineMap.homothety_mul]
  rfl

/-- A loop along the rim of a small copy of a small copy of a disc. -/
theorem isCrossLoop_shrunkDisc {h : ℂ → S} {τ r r' : ℝ} {y : Center C} {A : C}
    {G G' : GraphData C S} :
    IsCrossLoop (shrunkDisc h r) τ r' y A G G' ↔ IsCrossLoop h τ (r * r') y A G G' := by
  have e : shrunkDisc h r squareCentre = h squareCentre := congrArg h (by simp)
  constructor <;> rintro ⟨h1, h2, h3⟩
  · rw [shrunkDisc_shrunkDisc] at h1 h2 h3
    exact ⟨h1, h2, e ▸ h3⟩
  · refine ⟨?_, ?_, ?_⟩ <;> rw [shrunkDisc_shrunkDisc]
    exacts [h1, h2, e.symm ▸ h3]

/-- In the disc `h` the graph `G` is the edge from the centre only: this edge has the colour `X`,
runs along the path `γ` and leaves the disc straight up. -/
structure IsLegIn [Preadditive C] (h : ℂ → S) (γ : ℝ → S) (X : C) (G : GraphData C S) : Prop where
  /-- The vertex at the centre and the edge. -/
  exists_leg : ∃ (p : Fin G.numVertices) (e : Fin G.numEdges), G.vertex p = h squareCentre ∧
    G.halfEdges p = [(e, true)] ∧ G.vertexColour p = 0 ∧ G.colour e = X ∧ G.edge e = γ ∧
      ∀ w, G.vertex w ∈ h '' unitSquare → w = p
  /-- There is nothing else in the disc. -/
  support_subset : G.support ∩ h '' unitSquare ⊆ h '' segment ℝ squareCentre (rim (5 / 8))

end Shrunk

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : _root_.StringNet.Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  (Δ : CellDecomposition σ M base)
  (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
  [IsAlgClosed k] [CharZero k] [IsSpherical C] [IsFusion k C]

include hΦ in
/-- A small loop round a marked point of a graph in normal form. How small it has to be does not
depend on the graph. -/
theorem eventually_crossLoop_eq (hC : IsUnitCentral C) {f : {f | (Y f).isSome}} {h : ℂ → S}
    {time place : D → ℝ} {τ q : ℝ} (hh : IsLegSquare Δ f h time place τ q) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (A : C) T, AddsCrossLoop k Δ f A T → ∀ (X : E → C)
      (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f)
      (G L : MarkedGraph σ (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ)
        (discColour Y)), G.1.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ) →
      IsCrossLoop h τ r ((Y f).get f.2) A G.1.toGraphData L.1.toGraphData →
        markedMk k L = T (markedMk k G) := by
  filter_upwards [markedMk_crossLoop (k := k) (o := o) hΦ hC hh, Ioc_mem_nhdsGT one_pos]
    with r h1 hr A T hT X ψ G L hG hL
  have hGQ : IsMarkedGraph (range Δ.point) (markedArc Δ) (discColour Y) G.1.toGraphData :=
    hG ▸ isMarkedGraph_markedDualData Δ o X _ _
  have hLQ : IsMarkedGraph (range Δ.point) (markedArc Δ) (discColour Y) L.1.toGraphData := by
    refine ⟨L.2.leg, fun x hx hxL => ?_⟩
    by_cases hxB : x ∈ shrunkDisc h r '' unitSquare
    · have := (hh.shrink hr).inter_points.subset ⟨hxB, hx⟩
      exact ⟨f, (markedArc_zero Δ f).trans (mem_singleton_iff.1 this).symm⟩
    · exact hGQ.mem_range x hx (mem_support_of_agreeOutside
        (isCompact_unitSquare.image_of_continuousOn
          (continuousOn_disc (hh.shrink hr).disc)).isClosed ⟨hL.agree.2, hL.agree.1⟩ hxB hxL)
  have h2 := h1 A X ψ ⟨L.1, hLQ⟩ (hG ▸ hL)
  rw [← markedFill_mk Δ hΦ X ψ G hG, hT.apply_markedFill Δ hΦ hC]
  exact (markedInclusion_markedMk (range_markedArc_subset Δ) ⟨L.1, hLQ⟩).symm.trans
    (congrArg _ h2)

omit [T2Space S] in
/-- **In a turned copy of a disc** round a marked point the edge from this point starts straight
up. -/
theorem exists_turn_leg_up {Φ : Set F} (f : Φ) {g : ℂ → S} {U : Set S} (hg : IsEmbeddedDisc σ U g)
    (hgp : g squareCentre = Δ.point (M.vert (base.1 f))) :
    ∃ d : ℂ, d ≠ 0 ∧ ∃ ρ > (0 : ℝ),
      MapsTo (scaledMap squareCentre (LinearMap.mulLeft ℝ d) ρ) unitSquare unitSquare ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), markedArc Δ f t ∈
        (g ∘ scaledMap squareCentre (LinearMap.mulLeft ℝ d) ρ) ''
          segment ℝ squareCentre (⟨1 / 2, 1⟩ : ℂ) := by
  obtain ⟨ε, hε, w, hw⟩ := exists_straight_path hg (isPLPath_markedArc Δ f) (t := 0) (d := 1)
    (by simp [uIcc_of_le]) squareCentre_mem ((markedArc_zero Δ f).trans hgp.symm)
  simp only [mul_one, zero_add] at hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    have h := (hw ε ⟨hε.1.le, le_rfl⟩).2
    rw [smul_zero, add_zero, hgp] at h
    exact Δ.cell_notMem f _ (smul_squareCentre_mem (s := ε) ⟨hε.1, by linarith [hε.2]⟩)
      (.inl ⟨_, h.symm⟩)
  obtain ⟨d, rfl⟩ : ∃ d : ℂ, d * ⟨0, 1 / 2⟩ = w :=
    ⟨w / ⟨0, 1 / 2⟩, div_mul_cancel₀ _ fun h => by simpa using congrArg Complex.im h⟩
  have hsq : unitSquare ∈ 𝓝 squareCentre :=
    mem_of_superset (isOpen_openUnitSquare.mem_nhds squareCentre_mem) openUnitSquare_subset
  obtain ⟨ρ, hmaps, hρ⟩ := ((eventually_mapsTo_scaledMap (LinearMap.mulLeft ℝ d) hsq).and
    self_mem_nhdsWithin).exists
  refine ⟨d, left_ne_zero_of_mul hw0, ρ, hρ,
    hmaps.mono_left (unitSquare_subset_ball.trans Metric.ball_subset_closedBall), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε.1, Ioc_mem_nhdsGT hρ] with t ht ht'
  have h1 : t / ρ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1.le (le_of_lt hρ), (div_le_one hρ).2 ht'.2⟩
  have h2 : scaledMap squareCentre (LinearMap.mulLeft ℝ d) ρ
      (AffineMap.lineMap squareCentre (⟨1 / 2, 1⟩ : ℂ) (t / ρ)) =
        squareCentre + t • (d * ⟨0, 1 / 2⟩) := by
    rw [AffineMap.lineMap_apply_module', add_comm _ squareCentre, scaledMap_apply,
      LinearMap.mulLeft_apply, mul_smul_comm, smul_smul, mul_div_cancel₀ _ (ne_of_gt hρ),
      show (⟨1 / 2, 1⟩ : ℂ) - squareCentre = ⟨0, 1 / 2⟩ by
        apply Complex.ext <;> norm_num [squareCentre]]
  rw [(hw t (Ioc_subset_Icc_self ht)).2, ← h2, segment_eq_image_lineMap]
  exact mem_image_of_mem (g ∘ scaledMap squareCentre (LinearMap.mulLeft ℝ d) ρ)
    (mem_image_of_mem _ h1)

include hΦ in
/-- **A square round a marked point in which loops of all sizes count**: when some graphs in normal
form span the string nets off the marked points, then in every disc round a marked point there is a
square in which these graphs are the edge from the point only. A linear map that takes each of them
to itself with a loop along the rim of some smaller copy of the square adds small loops to all
graphs. -/
theorem exists_loopSquare_of_span (hC : IsUnitCentral C) {W : Set (MarkedGraph σ
      (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ) (discColour Y))}
    (hspan : Submodule.span k (markedMk k '' W) = ⊤)
    (hW : ∀ G ∈ W, ∃ (X : E → C) (ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f),
      G.1.toGraphData = markedDualData Δ o X (discColour Y) (centreColour ψ))
    (f : {f | (Y f).isSome}) {g₀ : ℂ → S} (hg₀ : IsEmbeddedDisc σ univ g₀)
    (hgp₀ : g₀ squareCentre = Δ.point (M.vert (base.1 f))) :
    ∃ (h : ℂ → S) (time place : D → ℝ) (q : ℝ), IsLegSquare Δ f h time place (5 / 8) q ∧
      MapsTo h unitSquare (g₀ '' unitSquare) ∧
      (∃ R : ℂ ≃ₜ ℂ, IsPlaneAut R ∧ ∀ z ∈ collarBox, h z = g₀ (R z)) ∧
      (∀ G ∈ W, IsLegIn h (markedArc Δ f) (discColour Y f) G.1.toGraphData ∧
        ∀ A, ∀ r ∈ Ioc (0 : ℝ) 1, ∃ L : MarkedGraph σ
          (range fun f : {f | (Y f).isSome} => markedArc Δ f 0) (markedArc Δ) (discColour Y),
            IsCrossLoop h (5 / 8) r ((Y f).get f.2) A G.1.toGraphData L.1.toGraphData) ∧
      ∀ (A : C) T, (∀ G ∈ W, ∃ r ∈ Ioc (0 : ℝ) 1, ∃ L,
        IsCrossLoop h (5 / 8) r ((Y f).get f.2) A G.1.toGraphData L.1.toGraphData ∧
          markedMk k L = T (markedMk k G)) → AddsCrossLoop k Δ f A T := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hP := (finite_range Δ.point).subset (range_markedArc_subset Δ (Φ := {f | (Y f).isSome}))
  -- a square in which the edge from the marked point runs straight up
  obtain ⟨d, hd, ρ₀, hρ₀, hmaps, hup⟩ := exists_turn_leg_up Δ f hg₀ hgp₀
  set g := g₀ ∘ scaledMap squareCentre (LinearMap.mulLeft ℝ d) ρ₀ with hgdef
  have hgw : ∀ w, g (squareCentre + w) = g₀ (squareCentre + ρ₀ • (d * w)) := fun w =>
    congrArg g₀ (scaledMap_apply _ _ _ _)
  have hg : IsEmbeddedDisc σ univ g := by
    refine isEmbeddedDisc_comp_affine hg₀ _ ?_ hmaps
    have h1 : (scaledMap squareCentre (LinearMap.mulLeft ℝ d) ρ₀).linear =
        ρ₀ • LinearMap.mulLeft ℝ d := by simp [scaledMap]
    have h2 : 0 < LinearMap.det (LinearMap.mulLeft ℝ d) := by
      simpa [similarity] using det_similarity_linear_pos hd 0
    rw [h1, LinearMap.det_smul]
    positivity
  have hgp : g squareCentre = Δ.point (M.vert (base.1 f)) := by
    rw [← hgp₀]
    simpa using hgw 0
  obtain ⟨a, ha, hsq⟩ := exists_isLegSquare_box Δ f hg hgp hup.frequently le_rfl
    (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl le_rfl one_pos (zero_add 1)
  obtain ⟨ρ, ⟨time, place, q', H⟩, hρ⟩ := (hsq.and (Ioc_mem_nhdsGT one_pos)).exists
  set h₀ := shrunkDisc (g ∘ boxMap (1 / 2 - a) (1 / 2 + a) 0 1) ρ with hh₀
  have hh₀O : MapsTo h₀ unitSquare (g₀ '' unitSquare) := fun z hz => by
    have h1 := mem_image_of_mem (boxMap (1 / 2 - a) (1 / 2 + a) 0 1)
      (homothety_mem_unitSquare (Ioc_subset_Icc_self hρ) hz)
    rw [image_boxMap (by linarith [ha.1]) one_pos] at h1
    exact mem_image_of_mem g₀ (hmaps ⟨⟨by linarith [h1.1.1, ha.2], by linarith [h1.1.2, ha.2]⟩,
      h1.2⟩)
  have hh₀w : ∀ w, h₀ (squareCentre + w) =
      g₀ (squareCentre + (ρ * ρ₀) • (d * stretch (2 * a) w)) := fun w => by
    have e : boxMap (1 / 2 - a) (1 / 2 + a) 0 1 (squareCentre + ρ • w) =
        squareCentre + ρ • stretch (2 * a) w := by
      rw [boxMap_apply, stretch_apply]
      apply Complex.ext <;> simp [squareCentre]
      ring
    rw [hh₀, shrunkDisc, Function.comp_apply, Function.comp_apply, homothety_squareCentre,
      add_sub_cancel_left, e, hgw, mul_smul_comm, smul_smul, mul_comm ρ₀]
  have hgerm : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ R : ℂ ≃ₜ ℂ, IsPlaneAut R ∧
      ∀ z ∈ collarBox, shrunkDisc h₀ r z = g₀ (R z) := by
    have hρ' := mul_pos hρ.1 hρ₀
    have ht : Tendsto (fun r : ℝ => r * (ρ * ρ₀)) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const (ρ * ρ₀)).tendsto' 0 0
        (zero_mul _)).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun r hr => mul_pos hr hρ'⟩
    filter_upwards [ht.eventually ((isPlaneGerm_id.stretch_comp (a := 2 * a)
      ⟨by linarith [ha.1], by linarith [ha.2]⟩).mul_comp hd)] with r ⟨R, hR, hRw⟩
    refine ⟨R, hR, fun z hz => ?_⟩
    obtain ⟨w, rfl⟩ : ∃ w, z = squareCentre + w := ⟨z - squareCentre, by ring⟩
    rw [hRw w hz, shrunkDisc, Function.comp_apply, homothety_squareCentre, add_sub_cancel_left,
      hh₀w, map_smul, mul_smul_comm, smul_smul, mul_comm (ρ * ρ₀)]
    rfl
  -- a graph in normal form near the marked point
  obtain ⟨G₀, hG₀, -⟩ := exists_markedFill_mk (k := k) (o := o) Δ hΦ (fun _ => 𝟙_ C) fun _ => 0
  obtain ⟨r₀, hr₀, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
    (eventually_crossLoop_eq (k := k) (o := o) Δ hΦ hC H)
  obtain ⟨r₁, ⟨⟨h2, -, -, hray, hvert, -⟩, h3⟩, hR⟩ := (((eventually_ray hP H.disc
    (H.centre.trans (markedArc_zero Δ f).symm) H.leg_place.1
    (fun s hs => H.leg s ⟨hs.1, by linarith [hs.2]⟩) G₀).and (Ioc_mem_nhdsGT hr₀)).and hgerm).exists
  have hr₁ : r₁ ∈ Ioc (0 : ℝ) 1 := ⟨h2.1, by linarith [h2.2]⟩
  have hh := H.shrink hr₁
  refine ⟨_, time, _, _, hh, fun z hz => hh₀O (homothety_mem_unitSquare
    (Ioc_subset_Icc_self hr₁) hz), hR, ?_, fun A T hT => ?_⟩
  · intro G hG
    obtain ⟨X, ψ, hG⟩ := hW G hG
    have e₁ : G.1.support = G₀.1.support ∧ range G.1.vertex = range G₀.1.vertex := by
      rw [hG, hG₀]
      exact ⟨rfl, rfl⟩
    obtain ⟨p, e, hp, hpe, hpc, hec, hee⟩ : ∃ (p : Fin G.1.numVertices) (e : Fin G.1.numEdges),
        G.1.vertex p = markedArc Δ f 0 ∧ G.1.halfEdges p = [(e, true)] ∧ G.1.vertexColour p = 0 ∧
          G.1.colour e = discColour Y f ∧ G.1.edge e = markedArc Δ f := by
      rw [hG]
      exact ⟨markedVertexNumber M _ (.inr f), markedEdgeNumber M _ (.inr f),
        by simp [markedDualData], by simp [markedDualData, markedHalfEdges],
        by rw [markedDualData_vertexColour]; simp [markedVertexColour],
        by simp [markedDualData], by simp [markedDualData]⟩
    have hp' := hp.trans ((markedArc_zero Δ f).trans hh.centre.symm)
    refine ⟨⟨⟨p, e, hp', hpe, hpc, hec, hee, fun w hw => ?_⟩, ?_⟩, fun A r hr => ?_⟩
    · obtain ⟨z, hz, hzw⟩ := hw
      obtain ⟨w', hw'⟩ := e₁.2.subset (mem_range_self w)
      refine G.1.vertex_injective (hzw.symm.trans (.trans ?_ hp'.symm))
      rw [hvert z (unitSquare_subset_pullBox hz) w' (hw'.trans hzw.symm)]
    · rintro _ ⟨hx, z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hray z (unitSquare_subset_pullBox hz) (e₁.1 ▸ hx)
      refine mem_image_of_mem _ ?_
      rw [segment_eq_image_lineMap]
      exact ⟨2 * y, ⟨by linarith, by linarith [hz.2.2]⟩, by
        rw [lineMap_squareCentre_rim]; congr 1; ring⟩
    · have hz : ∀ x ∈ shrunkDisc h₀ (r₁ * r) '' unitSquare, ∃ z ∈ unitSquare,
          x = shrunkDisc h₀ r₁ z := by
        rintro _ ⟨z, hz, rfl⟩
        refine ⟨_, homothety_mem_unitSquare (Ioc_subset_Icc_self hr) hz, ?_⟩
        rw [← shrunkDisc_shrunkDisc]
        rfl
      refine (exists_isCrossLoop_of_ray (κ := q') (ε := 1) (r := r₁ * r) (G := G)
        (y := (Y f).get f.2) H.disc (H.centre.trans (markedArc_zero Δ f).symm)
        H.leg_time.choose_spec (by simp [discColour]) A hp hpe hec H.leg_place.1 ⟨one_pos, le_rfl⟩
        (by linarith [H.leg_place.2]) (fun s hs => hee ▸ H.leg s ⟨hs.1, by linarith [hs.2]⟩)
        ⟨mul_pos hr₁.1 hr.1, by nlinarith [hr.1, hr.2, h2.1, h2.2]⟩ (fun x hx hxP => ?_)
        fun x hx hxG => ?_).imp fun L hL => isCrossLoop_shrunkDisc.2 hL
      · obtain ⟨z, hz, rfl⟩ := hz x hx
        exact (hh.inter_points.subset ⟨mem_image_of_mem _ hz, range_markedArc_subset Δ hxP⟩).trans
          (markedArc_zero Δ f).symm
      · obtain ⟨z, hz, rfl⟩ := hz x hx
        obtain ⟨y, hy, rfl⟩ := hray z (unitSquare_subset_pullBox hz) (e₁.1 ▸ hxG)
        refine ⟨2 * r₁ * y, ⟨mul_nonneg (by linarith [hr₁.1]) hy, by
          nlinarith [hz.2.2, h2.1, h2.2]⟩, congrArg h₀ ?_⟩
        rw [lineMap_squareCentre_rim, homothety_squareCentre]
        apply Complex.ext <;> simp [squareCentre]
        ring
  · obtain ⟨T₀, hT₀, -⟩ := exists_addsCrossLoop (k := k) (o := o) Δ hΦ hC f A
    have : T = T₀ := by
      refine LinearMap.ext_on hspan ?_
      rintro _ ⟨G, hG, rfl⟩
      obtain ⟨r, hr, L, hL, hLT⟩ := hT G hG
      obtain ⟨X, ψ, hG⟩ := hW G hG
      rw [← hLT]
      exact h1 ⟨mul_pos hr₁.1 hr.1, by nlinarith [hr.1, hr.2, h3.1, h3.2]⟩ A T₀ hT₀ X ψ G L hG
        (isCrossLoop_shrunkDisc.1 hL)
    exact this ▸ hT₀

end BordismPresentation.StringNets

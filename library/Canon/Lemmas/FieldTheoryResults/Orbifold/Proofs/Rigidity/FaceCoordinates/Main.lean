/-
Regular coordinates of graphs of dual shape.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeStep
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.ModelChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.PushStep
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.RegularCharts
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.TracedExists

/-!
# Graphs of dual shape have regular coordinates

A graph of dual shape is traced in the coordinates of its triangulation.  Its crossings are pushed
to the barycentres, the coordinates are changed at all faces at once, and the result is smoothed
along the graph: these are regular coordinates.  So dual graphs have the figures of their systems.

Route: the changes at the free faces have disjoint supports, so on each end their tracks compose
to one track whose last map is the combined change.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.hasRegularCoordinates`: the coordinates.
* `FieldTheoryResults.Orbifold.Rigidity.hasFigures`: dual graphs have the figures of their systems.
-/

open Set Function Filter Metric CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum
open FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

/-- **Tracks of changes with disjoint supports** compose to a track whose last map is each change
on its support and rests where all do. -/
theorem exists_track_of_disjoint {C : Type*} {F : DecoratedSurface C} {X ι : Type*} [Fintype ι]
    {c : F.surface.carrier → X} (hc : Injective c) {E : X → X} (e : ι → X ≃ X) (L : ι → Set X)
    (hoff : ∀ i, ∀ x ∉ L i, e i x = x) (hdisj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (hEq : ∀ i, EqOn E (e i) (L i)) (hrest : ∀ y, (∀ i, c y ∉ L i) → E (c y) = c y)
    {q : ι → ℝ → F.surface.carrier → F.surface.carrier} (hq : ∀ i, IsSmoothingTrack F (q i))
    (he : ∀ i y, e i (c y) = c (q i 1 y)) :
    ∃ Q, IsSmoothingTrack F Q ∧ ∀ y, E (c y) = c (Q 1 y) := by
  classical
  have hstay : ∀ i x, x ∈ L i → e i x ∈ L i := fun i x hx => by
    by_contra h
    exact h (((e i).injective (hoff i _ h)).symm ▸ hx)
  suffices h : ∀ s : Finset ι, ∃ Q, IsSmoothingTrack F Q ∧ ∀ y,
      ((∀ i ∈ s, c y ∉ L i) → Q 1 y = y) ∧ ∀ i ∈ s, c y ∈ L i → c (Q 1 y) = e i (c y) by
    obtain ⟨Q, hQ, hQy⟩ := h Finset.univ
    refine ⟨Q, hQ, fun y => ?_⟩
    by_cases h : ∃ i, c y ∈ L i
    · obtain ⟨i, hi⟩ := h
      rw [hEq i hi, (hQy y).2 i (Finset.mem_univ i) hi]
    · rw [hrest y (not_exists.1 h), (hQy y).1 fun i _ => not_exists.1 h i]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .refl F, fun y => ⟨fun _ => rfl, fun i hi => absurd hi (by simp)⟩⟩
  | insert i s his ih =>
    obtain ⟨Q, hQ, hQy⟩ := ih
    refine ⟨_, (hq i).comp hQ, fun y => ⟨fun h => ?_, fun j hj hjy => ?_⟩⟩
    · show q i 1 (Q 1 y) = y
      rw [(hQy y).1 fun j hj => h j (Finset.mem_insert_of_mem hj)]
      exact hc ((he i y).symm.trans (hoff i _ (h i (Finset.mem_insert_self i s))))
    · show c (q i 1 (Q 1 y)) = e j (c y)
      rw [← he]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · rw [(hQy y).1 fun m hm hmy =>
          disjoint_left.1 (hdisj j m fun e => his (e ▸ hm)) hjy hmy]
      · rw [(hQy y).2 j hj hjy]
        exact hoff i _ (disjoint_left.1 (hdisj j i fun e => his (e ▸ hj)) (hstay j _ hjy))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- A bordism without tetrahedra has regular coordinates. -/
theorem hasRegularCoordinates_of_isEmpty (hG : IsDualShape t G ribbonAt couponAt)
    (he : ∀ _ : Fin (orbifoldSystem t).card, False) :
    HasRegularCoordinates G ribbonAt couponAt := by
  obtain ⟨κ, z, n, v, μ, hT, -⟩ := exists_isTracedBy hG
  have hB : Homeomorph.refl W.carrier '' (𝓡∂ (2 + 1)).boundary W.carrier =
      (𝓡∂ (2 + 1)).boundary W.carrier := image_id _
  refine hasRegularCoordinates_of_axes (hB := hB) hG
    (IsSmoothingTrack.refl (halfDualSurface D S τ))
    (IsSmoothingTrack.refl (halfDualSurface D S' τ'))
    (fun _ => rfl) (fun _ => rfl)
    (fun a => (he a.1).elim)
    (fun a => (he a).elim) (fun a => (he a).elim) (fun a => (he a.1).elim)
    (fun a => (he a.1).elim) (κ := κ) (z := z) (n := n) (v := v) (μ := μ)
    { hT with
      coupon := fun _ a => (he a).elim
      point := fun _ a => (he a.1).elim
      velocity := fun _ a => (he a.1).elim
      framing := fun _ a => (he a.1).elim }
    (fun a => (he a.1).elim) (fun a => (he a.1).elim) fun a => (he a.1).elim

/-- The signs of the tetrahedra stay under a change that rests at a point of each. -/
theorem preservesAt_of_change {P : W.carrier ≃ₜ W.carrier}
    {hP : P '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier}
    (hC1 : ∀ a, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron)
    (hbij : ∀ a, ∀ p ∈ closedTetrahedron, Bijective (mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1))
      (((orbifoldSystem t).map P hP).chart a) closedTetrahedron p))
    (hrest : ∀ k, ∃ q ∈ openTetrahedron,
      ((orbifoldSystem t).map P hP).chart k =ᶠ[𝓝 q] (orbifoldSystem t).chart k)
    (a : Fin (orbifoldSystem t).card) {y : ℝ × ℝ × ℝ} (hy : y ∈ openTetrahedron) :
    (if (orbifoldSystem t).positive a then
        Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        W.orientation (((orbifoldSystem t).map P hP).chart a) y := by
  obtain ⟨q, hq, hev⟩ := hrest a
  have hnh : ∀ p ∈ openTetrahedron, closedTetrahedron ∈ 𝓝 p := fun p hp =>
    mem_of_superset (isOpen_openTetrahedron.mem_nhds hp) fun x hx =>
      ⟨fun i => (hx i).le, sum_bary x⟩
  refine Manifold.Orientation.PreservesAt.of_isPreconnected convex_openTetrahedron.isPreconnected
    (fun p hp => (hC1 a).contMDiffAt (hnh p hp)) (fun p hp => ?_) hq
    ((preservesAt_orbifoldChart a hq).congr_of_eventuallyEq hev.symm) hy
  have h := hbij a p ⟨fun i => (hp i).le, sum_bary p⟩
  rwa [mfderivWithin_of_mem_nhds (hnh p hp)] at h

/-- **A graph of dual shape has regular coordinates.** -/
theorem hasRegularCoordinates (hG : IsDualShape t G ribbonAt couponAt) :
    HasRegularCoordinates G ribbonAt couponAt := by
  classical
  obtain ⟨κ, z, n, v, μ, hT₀, hend₀, hfree₀⟩ := exists_isTracedBy hG
  by_cases hn : G.nhd.Nonempty
  swap
  · exact hasRegularCoordinates_of_isEmpty hG fun k => hn (hT₀.nonempty_nhd (k, 0))
  obtain ⟨P, hP, z₁, n₁, hPB, hC1, hbij, hrest, hT, hend⟩ :=
    exists_push_traced hG (fun a => contMDiffOn_orbifoldChart a)
      (fun a p hp => bijective_mfderivWithin_orbifoldChart a hp) hT₀ hend₀ hfree₀
  set T := (orbifoldSystem t).map P hP with hTdef
  obtain ⟨r₀, hr₀, hr₀12, hface⟩ := exists_faceStep hG hC1 hbij
    (fun a _ hy => preservesAt_of_change hC1 hbij hrest a hy) hT hend hn
  obtain ⟨r₁, hr₁, hr₁12, hquarter, -⟩ :=
    exists_supportRadius T (K := fun _ => ∅) (fun _ => isCompact_empty) fun _ => empty_subset _
  set r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have hr12 : r < 1 / 12 := (min_le_right _ _).trans_lt hr₁12
  have hq : ∀ j : Fin 4, ∀ w ∈ closedBall (0 : ℝ × ℝ × ℝ) r,
      faceDiffeo j w ∈ quarterRegion j := fun j w hw =>
    hquarter j w (closedBall_subset_closedBall (min_le_right _ _) hw)
  choose e he zf nf μf qi qo δ hchg hqi hqo hin hout hδ hgerm hleg using
    fun a : {a : Fin (orbifoldSystem t).card × Fin 4 // (orbifoldSystem t).mate a = none} =>
      exists_freeFaceChange hG hPB hC1 hbij hT hend hn a.2 hr
  have hmono : ∀ a, groupSupport T r a ⊆ groupSupport T r₀ a := fun a => by
    have h : ∀ b, faceSupport T r b ⊆ faceSupport T r₀ b := fun b => image_mono
      (inter_subset_inter_left _ (closedBall_subset_closedBall (min_le_left _ _)))
    exact union_subset_union (h a) (iUnion₂_mono fun b _ => h b)
  let ea : Fin (orbifoldSystem t).card × Fin 4 → W.carrier ≃ₜ W.carrier := fun a =>
    if h : (orbifoldSystem t).mate a = none then e ⟨a, h⟩ else .refl _
  let za : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ := fun a =>
    if h : (orbifoldSystem t).mate a = none then zf ⟨a, h⟩ else z₁ a
  let na : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ × ℝ × ℝ := fun a =>
    if h : (orbifoldSystem t).mate a = none then nf ⟨a, h⟩ else n₁ a
  let μa : Fin (orbifoldSystem t).card × Fin 4 → ℝ → ℝ := fun a =>
    if h : (orbifoldSystem t).mate a = none then μf ⟨a, h⟩ else μ a
  obtain ⟨E, hE, z', n', μ', hEeq, hErest, hC1', hreg, hsew, hT', haxis⟩ :=
    hface ea za na μa fun a ha => by
      have h := hchg ⟨a, ha⟩
      simp only [ea, za, na, μa, dif_pos ha]
      exact ⟨fun x hx => h.off x fun hx' => hx (hmono a hx'), h.boundary, h.chart, h.parameter,
        h.isAxisTrace⟩
  have hEeq' : ∀ a : {a : Fin (orbifoldSystem t).card × Fin 4 //
      (orbifoldSystem t).mate a = none}, EqOn E (e a) (groupSupport T r a.1) := fun a x hx => by
    rw [hEeq a.1 a.2 (hmono _ hx)]
    simp only [ea, dif_pos a.2]
  have hdisj : ∀ a b : {a : Fin (orbifoldSystem t).card × Fin 4 //
      (orbifoldSystem t).mate a = none}, a ≠ b →
      Disjoint (groupSupport T r a.1) (groupSupport T r b.1) := fun a b hab => by
    rw [disjoint_iff_inter_eq_empty]
    by_contra h
    rcases disjoint_groupSupport T hr12 hq (nonempty_iff_ne_empty.2 h) with h | h
    · exact hab (Subtype.ext h.symm)
    · rw [show T.mate a.1 = none from a.2] at h
      exact Option.some_ne_none _ h.symm
  have hErest' : ∀ x ∈ (𝓡∂ (2 + 1)).boundary W.carrier,
      (∀ a : {a : Fin (orbifoldSystem t).card × Fin 4 // (orbifoldSystem t).mate a = none},
        x ∉ groupSupport T r a.1) → E x = x := fun x hx hxr => by
    by_cases h : ∀ a, (orbifoldSystem t).mate a = none → x ∉ groupSupport T r₀ a
    · exact hErest x hx h
    · obtain ⟨a, ha, hxa⟩ := (by simpa using h : ∃ a, (orbifoldSystem t).mate a = none ∧
        x ∈ groupSupport T r₀ a)
      rw [hEeq a ha hxa]
      simp only [ea, dif_pos ha]
      exact (hchg ⟨a, ha⟩).off x (hxr ⟨a, ha⟩)
  obtain ⟨Q, hQ, hQE⟩ := exists_track_of_disjoint (F := halfDualSurface D S τ)
    (c := W.inEnd) (E := E)
    (fun y y' h => congrArg Prod.snd (W.injective_inCollar h)) (fun a => (e a).toEquiv)
    (fun a => groupSupport T r a.1) (fun a => (hchg a).off) hdisj hEeq'
    (fun y hy => hErest' _ (BordismB.inEnd_mem_boundary W y) hy) hqi hin
  obtain ⟨Q', hQ', hQE'⟩ := exists_track_of_disjoint (F := halfDualSurface D S' τ')
    (c := W.outEnd) (E := E)
    (fun y y' h => congrArg Prod.snd (W.injective_outCollar h)) (fun a => (e a).toEquiv)
    (fun a => groupSupport T r a.1) (fun a => (hchg a).off) hdisj hEeq'
    (fun y hy => hErest' _ (BordismB.outEnd_mem_boundary W y) hy) hqo hout
  set f := P.trans E with hfdef
  have hf : f '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier := by
    rw [hfdef, show ⇑(P.trans E) = E ∘ P from rfl, image_comp, hP, hE]
  have hchart : ((orbifoldSystem t).map f hf).chart = (T.map E hE).chart := funext fun a =>
    funext fun p => ((orbifoldSystem t).chart_map f hf a p).trans
      ((T.chart_map E hE a p).trans (congrArg E ((orbifoldSystem t).chart_map P hP a p))).symm
  have hnear : ∀ a : {a : Fin (orbifoldSystem t).card × Fin 4 //
      (orbifoldSystem t).mate a = none}, ∀ x y s : ℝ, |x| < r → |y| < r → 0 ≤ s → s < r →
      ((orbifoldSystem t).map f hf).chart a.1.1 (inward a.1.2 x y s) =
        e a (T.chart a.1.1 (inward a.1.2 x y s)) := fun a x y s hx hy hs hs' => by
    refine (congrFun (congrFun hchart _) _).trans ((T.chart_map E hE _ _).trans
      (hEeq' a (Or.inl ⟨(x, y, s), ⟨?_, hs⟩, rfl⟩)))
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    simp only [max_le_iff, Real.norm_eq_abs, abs_of_nonneg hs]
    exact ⟨hx.le, hy.le, hs'.le⟩
  refine hasRegularCoordinates_of_axes (hB := hf) hG hQ hQ' (fun y => ?_) (fun y => ?_)
    (fun a ha => ?_) (fun a => ?_) (fun a y hy => ?_) (fun a b hab => ?_) (fun a ha => ?_)
    (hchart ▸ hT') (fun a => (haxis a).1.axis) (fun a b hab => (haxis a).2 b hab)
    fun a => (haxis a).1.finish_eq
  · show E (P _) = _
    rw [hPB _ (BordismB.inEnd_mem_boundary W _)]
    exact hQE y
  · show E (P _) = _
    rw [hPB _ (BordismB.outEnd_mem_boundary W _)]
    exact hQE' y
  · have h : (fun w : ℝ × ℝ => ((orbifoldSystem t).map f hf).chart a.1 (inward a.2 w.1 w.2 0))
        =ᶠ[𝓝 0] fun w => (T.map (e ⟨a, ha⟩) (he _)).chart a.1 (inward a.2 w.1 w.2 0) := by
      filter_upwards [eventually_abs_lt hr] with w hw
      exact (hnear ⟨a, ha⟩ w.1 w.2 0 hw.1 hw.2 le_rfl hr).trans (T.chart_map _ _ _ _).symm
    exact (legFrame_eq_of_germ (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ')
      (V := W) (T := (orbifoldSystem t).map f hf) (T' := T.map (e ⟨a, ha⟩) (he _)) (a := a) (b := a)
      h).trans (hleg ⟨a, ha⟩)
  · rw [hchart]
    exact hC1' a
  · rw [hchart]
    exact hreg a y hy
  · rw [show ((orbifoldSystem t).map f hf).sew a b = (T.map E hE).sew a b from funext fun w =>
      ((orbifoldSystem t).sew_map f hf a b w).trans
        ((T.sew_map E hE a b w).trans (congrArg E ((orbifoldSystem t).sew_map P hP a b w))).symm]
    exact hsew a b hab
  · refine ⟨min (δ ⟨a, ha⟩) r, lt_min (hδ _) hr, (hgerm ⟨a, ha⟩).imp ?_ ?_⟩ <;>
      exact fun ⟨g, hg0, hg⟩ => ⟨g, hg0, fun x y s hx hy hs hs' =>
        (hnear ⟨a, ha⟩ x y s (hx.trans_le (min_le_right _ _)) (hy.trans_le (min_le_right _ _)) hs
          (hs'.trans_le (min_le_right _ _))).trans (hg x y s (hx.trans_le (min_le_left _ _))
            (hy.trans_le (min_le_left _ _)) hs (hs'.trans_le (min_le_left _ _)))⟩

/-- **Dual graphs have the figures of their systems.** -/
theorem hasFigures {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
    {r : k} (Z : RTTheory k θ r) (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) : HasFigures D Z :=
  hasFigures_of_regularCoordinates Z hθ hr fun hG => hasRegularCoordinates hG

end FieldTheoryResults.Orbifold.Rigidity

end

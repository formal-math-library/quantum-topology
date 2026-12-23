/-
Relations between the maps of coloured systems that share a model ball, for colours in any
universe.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementMaps
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndTracks
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.LocalReplacement

/-!
# Copies of a model ball in a coloured system

A coloured system of tetrahedra in a bordism has a map once its free faces are differentiable in
the ends near their barycentres and the marked points match.  This passes between the systems
that contain the copies of one model ball, and a relation between the values of the drawings of
the ball is one between their maps.  The colours may lie in any universe and need no grading.

## Main definitions

* `FieldTheoryResults.Orbifold.HasSmoothEnds V d`: differentiable free faces with matching marked points.

## Main results

* `FieldTheoryResults.Orbifold.HasSmoothEnds.exists_isGraphMap`: such a system has a map.
* `FieldTheoryResults.Orbifold.HasSmoothEnds.of_placement`: copies of a ball share this property.
* `FieldTheoryResults.Orbifold.exists_isGraphMap_relation`: relations between drawings give relations
  between maps.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open BordismB RibbonGraphB DGGPR DGGPR.Spanning Manifold DefectTQFT DefectTQFT.TetraSystem

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}

/-- The free faces of a coloured system are continuously differentiable in the ends near their
barycentres, and the marked points match there. -/
structure HasSmoothEnds {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (d : T.DualData C) : Prop where
  /-- The free faces are differentiable. -/
  free_smooth : ∀ a, T.mate a = none →
    (∃ g₀ : ℝ × ℝ → S.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 0,
        T.chart a.1 (TetraSystem.inward a.2 z.1 z.2 0) = V.inEnd (g₀ z)) ∨
    ∃ g₀ : ℝ × ℝ → S'.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 0,
        T.chart a.1 (TetraSystem.inward a.2 z.1 z.2 0) = V.outEnd (g₀ z)
  /-- The marked points match. -/
  marksMatch : d.MarksMatch

variable [RightRigidCategory C]

/-- An oriented system with differentiable, matching ends has a map in every graph functor. -/
theorem HasSmoothEnds.exists_isGraphMap {K : Type*} [Category K] {obj : DecoratedSurface C → K}
    (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C}
    (hT : T.IsOriented V.orientation) (hd : HasSmoothEnds d) (n : ℤ) :
    ∃ f, d.IsGraphMap map n f := by
  obtain ⟨e, hB, q, q', hq, hq', hin, hout, hore, hleg, hsm⟩ :=
    exists_smoothing_tracks hT hd.free_smooth hd.marksMatch.bottom hd.marksMatch.top
  exact DualData.exists_isGraphMap hq hq' hin hout (hore T hT) hsm
    (hd.marksMatch.map_of_legFrame_eq e hB hleg)

variable {ι : Type} {l m : ℕ} {M : ModelBall C ι l}
  (P : M.Placement V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m)

/-- The free faces of copies of a ball are placed faces that are glued to none. -/
theorem exists_place_of_mate_eq_none (i : ι) {a : Fin (P.system i).card × Fin 4}
    (ha : (P.system i).mate a = none) : ∃ x, a = P.place i x ∧ P.glue x = none := by
  rcases P.exists_place_or_inner i a with ⟨x, rfl⟩ | ⟨b, b', hb, rfl⟩
  · rw [P.mate_place, Option.map_eq_none_iff] at ha
    exact ⟨x, rfl, ha⟩
  · rw [P.mate_inner i b b' hb] at ha
    exact absurd ha (Option.some_ne_none _)

/-- The free faces of copies of a ball have the same germs at the barycentres. -/
theorem eventuallyEq_place (i i' : ι) (x : Fin l ⊕ (Fin m × Fin 4)) :
    (fun z : ℝ × ℝ => (P.system i).chart (P.place i x).1
      (inward (P.place i x).2 z.1 z.2 0)) =ᶠ[𝓝 0] fun z => (P.system i').chart
        (P.place i' x).1 (inward (P.place i' x).2 z.1 z.2 0) := by
  have hz : Tendsto (fun z : ℝ × ℝ => (z.1, z.2, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [hz.eventually (P.eventually_faceMap_place i i' x)] with z hz
  have := hz le_rfl
  simp only [TetraSystem.faceMap, TetraSystem.faceDiffeo_apply] at this
  exact this

/-- Matching marked points pass between the copies of a ball. -/
theorem marksMatch_of_placement {i : ι} (hd : (P.data i).MarksMatch) (i' : ι) :
    (P.data i').MarksMatch := by
  have hnone : ∀ i x, P.glue x = none → (P.system i).mate (P.place i x) = none := fun i x hx => by
    rw [P.mate_place, hx, Option.map_none]
  refine hd.of_germs (fun b hb => ?_) fun a ha => ?_
  · obtain ⟨x, rfl, hx⟩ := exists_place_of_mate_eq_none P i' hb
    exact ⟨P.place i x, hnone i x hx, P.obj_place i i' x, P.outgoing_place i i' x,
      eventuallyEq_place P i i' x⟩
  · obtain ⟨x, rfl, hx⟩ := exists_place_of_mate_eq_none P i ha
    exact ⟨P.place i' x, hnone i' x hx, eventuallyEq_place P i i' x⟩

/-- Copies of a ball share differentiable, matching ends. -/
theorem HasSmoothEnds.of_placement {i : ι} (hd : HasSmoothEnds (P.data i)) (i' : ι) :
    HasSmoothEnds (P.data i') := by
  refine ⟨fun a ha => ?_, marksMatch_of_placement P hd.marksMatch i'⟩
  obtain ⟨x, rfl, hx⟩ := exists_place_of_mate_eq_none P i' ha
  rcases hd.free_smooth (P.place i x) (by rw [P.mate_place, hx, Option.map_none]) with
    ⟨g, h₁, h₂, h₃⟩ | ⟨g, h₁, h₂, h₃⟩
  · exact Or.inl ⟨g, h₁, h₂, (eventuallyEq_place P i' i x).trans h₃⟩
  · exact Or.inr ⟨g, h₁, h₂, (eventuallyEq_place P i' i x).trans h₃⟩

end FieldTheoryResults.Orbifold

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface} {ι : Type} {l m : ℕ}
  {M : ModelBall C ι l}

/-- **A relation between the drawings of a ball is one between the maps of the coloured systems
that contain copies of it.** -/
theorem exists_isGraphMap_relation [Fintype ι] (Z : RTTheory k θ D)
    (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ) (c : ι → k)
    (hsum : ∑ i, c i • (M.drawing i).presentedVal hθ.1.2 M.isCentred_bottom M.isCentred_top = 0)
    (P : M.Placement V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m)
    (hor : ∀ i, (P.system i).IsOriented V.orientation) {i₀ : ι}
    (hd : HasSmoothEnds (P.data i₀)) (n : ℤ) :
    ∃ f : ι → (Z.obj S ⟶ Z.obj S'),
      (∀ i, (P.data i).IsGraphMap Z.map n (f i)) ∧ ∑ i, c i • f i = 0 := by
  obtain ⟨e, hB, q, q', hq, hq', hin, hout, hore, hleg, hsm⟩ :=
    exists_smoothing_tracks (hor i₀) hd.free_smooth hd.marksMatch.bottom hd.marksMatch.top
  obtain ⟨h, hh, ⟨F, -, -, hF, hfix⟩, hr, χ, U, rest, hχ, hcU, hr₁, hr₂, hfig⟩ :=
    (P.mapHomeomorph e hB).exists_column (fun i => hore _ (hor i)) i₀ hsm
  have hid : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, h x = x := fun x hx =>
    congrArg Prod.snd ((hF x).symm.trans (hfix 1 x hx))
  have hmatch : (((P.data i₀).map e hB).map h hh).MarksMatch := by
    refine (hd.marksMatch.map_of_legFrame_eq e hB hleg).map_of_legFrame_eq h hh fun a ha =>
      legFrame_eq_of_germ ?_
    rcases hsm a ha with ⟨g, -, hg⟩ | ⟨g, -, hg⟩ <;> filter_upwards [hg] with z hz <;>
      refine (chart_map _ h hh _ _).trans ((congrArg h hz).trans (Eq.trans ?_ hz.symm))
    exacts [hid _ (BordismB.inEnd_mem_boundary V _), hid _ (BordismB.outEnd_mem_boundary V _)]
  have hds : ∀ i, ((((P.mapHomeomorph e hB).mapHomeomorph h hh).data i)).MarksMatch :=
    marksMatch_of_placement ((P.mapHomeomorph e hB).mapHomeomorph h hh) hmatch
  choose G hG _ using fun i =>
    ((((P.data i).map e hB).map h hh).ribbons (hr i) (hds i)).exists_cobordismGraph
  have hB' : e.trans h '' (𝓡∂ (2 + 1)).boundary V.carrier =
      (𝓡∂ (2 + 1)).boundary V.carrier := by
    show (h ∘ e) '' _ = _
    rw [image_comp, hB, hh]
  refine ⟨fun i => Z.map ⟨V, G i, n⟩, fun i => ⟨e.trans h, hB', q, q', hr i, hds i, G i, hq, hq',
    fun y => ?_, fun y => ?_, hG i, rfl⟩, ?_⟩
  · show h (e _) = _
    rw [hin, hid _ (BordismB.inEnd_mem_boundary V _)]
  · show h (e _) = _
    rw [hout, hid _ (BordismB.outEnd_mem_boundary V _)]
  refine Local.sum_smul_map_eq_zero Z M.isCentred_bottom M.isCentred_top hθ hD M.drawing
    M.drawing_upright hsum (W := fun i => ⟨V, G i, n⟩) (B := V) (n := n) hχ hcU hr₁ hr₂ fun i =>
      ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl V, rfl, ?_⟩
  exact ((BordismFigure.map_id_eq (G i).figure).trans (hG i)).trans (hfig i (hds i))

end FieldTheoryResults.Orbifold

end

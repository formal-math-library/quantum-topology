/-
The linear maps of systems that contain copies of a model ball.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.MapSubstitution
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PlacementColumn
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMap
import Canon.Lemmas.CGP.VoidGluing

/-!
# Relations between the maps of copies of a model ball

A linear relation between the values of the drawings of a model ball is one between the maps of
the coloured systems that contain copies of its systems: one isotopy makes all of them regular
with dual graphs in one column, where the substitution of drawings applies.

## Main definitions

* `DefectTQFT.ModelBall.Placement.mapHomeomorph`: copies carried by a homeomorphism.

## Main results

* `DefectTQFT.TetraSystem.DualData.MarksMatch.of_germs`: marked points match on systems with the
  same free faces.
* `DefectTQFT.ModelBall.Placement.exists_isGraphMap_sum_smul_eq_zero`: the relation.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open BordismB RibbonGraphB DGGPR DGGPR.Spanning Manifold

noncomputable section

universe v u

namespace DefectTQFT

namespace TetraSystem

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S S' : DecoratedSurface C}
  {V : BordismB S.surface S'.surface}
  {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}

omit [Category.{v} C] [MonoidalCategory C] in
/-- Free faces with the same germs at the barycentre have the same framed ends of the legs. -/
theorem legFrame_eq_of_germ {a : Fin T.card × Fin 4} {b : Fin T'.card × Fin 4}
    (h : (fun z : ℝ × ℝ => T.chart a.1 (inward a.2 z.1 z.2 0)) =ᶠ[𝓝 0]
      fun z => T'.chart b.1 (inward b.2 z.1 z.2 0)) :
    T.legFrame a 1 = T'.legFrame b 1 :=
  (legFrame_one h).trans (legFrame_one .rfl).symm

/-- Marked points that match on one system match on a system with corresponding free faces: the
same germs at the barycentres, colours and directions. -/
theorem DualData.MarksMatch.of_germs {d : T.DualData C} {d' : T'.DualData C} (hd : d.MarksMatch)
    (hto : ∀ b, T'.mate b = none → ∃ a, T.mate a = none ∧ d.obj a = d'.obj b ∧
      T.outgoing a = T'.outgoing b ∧ (fun z : ℝ × ℝ => T.chart a.1 (inward a.2 z.1 z.2 0))
        =ᶠ[𝓝 0] fun z => T'.chart b.1 (inward b.2 z.1 z.2 0))
    (hfrom : ∀ a, T.mate a = none → ∃ b, T'.mate b = none ∧
      (fun z : ℝ × ℝ => T.chart a.1 (inward a.2 z.1 z.2 0))
        =ᶠ[𝓝 0] fun z => T'.chart b.1 (inward b.2 z.1 z.2 0)) :
    d'.MarksMatch where
  free b hb := by
    obtain ⟨a, ha, hobj, hout, hg⟩ := hto b hb
    rw [← hobj, ← hout, ← legFrame_eq_of_germ hg]
    exact hd.free a ha
  bottom p hp := by
    obtain ⟨a, ha, hp'⟩ := hd.bottom p hp
    obtain ⟨b, hb, hg⟩ := hfrom a ha
    exact ⟨b, hb, (congrArg Bundle.TotalSpace.proj (legFrame_eq_of_germ hg)).symm.trans hp'⟩
  top p hp := by
    obtain ⟨a, ha, hp'⟩ := hd.top p hp
    obtain ⟨b, hb, hg⟩ := hfrom a ha
    exact ⟨b, hb, (congrArg Bundle.TotalSpace.proj (legFrame_eq_of_germ hg)).symm.trans hp'⟩

end TetraSystem

namespace ModelBall.Placement

open TetraSystem

section Map

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {n m : ℕ} {M : ModelBall C ι n} {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
  {B : Set W} {B' : Set W'}

/-- Copies of a model ball carried by a homeomorphism. -/
def mapHomeomorph (P : M.Placement W B m) (e : W ≃ₜ W') (hB : e '' B = B') :
    M.Placement W' B' m where
  system i := (P.system i).map e hB
  embed := (e : C(W, W')).comp P.embed
  injOn_embed := e.injective.comp_injOn P.injOn_embed
  embed_notMem y hy h := P.embed_notMem y hy (e.injective.mem_set_image.1 (hB.symm ▸ h))
  inner := P.inner
  outside := P.outside
  range_outside := P.range_outside
  cell_inner i t y := congrArg e (P.cell_inner i t y)
  positive_inner := P.positive_inner
  cell_outside i i' x := congrArg ((e : C(W, W')).comp ·) (P.cell_outside i i' x)
  positive_outside := P.positive_outside
  mate_inner := P.mate_inner
  glue := P.glue
  mate_place := P.mate_place
  data i := (P.data i).map e hB
  obj_inner := P.obj_inner
  coupon_inner := P.coupon_inner
  obj_outside := P.obj_outside
  coupon_outside := P.coupon_outside

end Map

section Relation

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
  {ι : Type} [Fintype ι] {l m : ℕ} {M : ModelBall C ι l}
  (c : ι → k)
  (hsum : ∑ i, c i • (M.drawing i).presentedVal hθ.1.2 M.isCentred_bottom M.isCentred_top = 0)
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  (P : M.Placement V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier) m)

include hD hsum in
/-- **A relation between drawings is one between the maps of the systems that contain them.**
The smoothing of one system at the free faces serves all of them. -/
theorem exists_isGraphMap_sum_smul_eq_zero {e : V.carrier ≃ₜ V.carrier}
    {hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    {q : ℝ → S.surface.carrier → S.surface.carrier}
    {q' : ℝ → S'.surface.carrier → S'.surface.carrier}
    (hq : IsSmoothingTrack S q) (hq' : IsSmoothingTrack S' q')
    (hin : ∀ y, e (V.inEnd y) = V.inEnd (q 1 y))
    (hout : ∀ y, e (V.outEnd y) = V.outEnd (q' 1 y))
    (hor : ∀ i, ((P.system i).map e hB).IsOriented V.orientation) (i₀ : ι)
    (hfree : ∀ a, (P.system i₀).mate a = none →
      (∃ g : ℝ × ℝ → S.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0,
          ((P.system i₀).map e hB).chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
      ∃ g : ℝ × ℝ → S'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0,
          ((P.system i₀).map e hB).chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z))
    (hd : ((P.data i₀).map e hB).MarksMatch) (n : ℤ) :
    ∃ f : ι → (Z.obj S ⟶ Z.obj S'),
      (∀ i, (P.data i).IsGraphMap Z.map n (f i)) ∧ ∑ i, c i • f i = 0 := by
  set P' := P.mapHomeomorph e hB
  obtain ⟨h, hh, ⟨F, -, -, hF, hfix⟩, hr, χ, U, rest, hχ, hcU, hr₁, hr₂, hfig⟩ :=
    P'.exists_column hor i₀ hfree
  have hid : ∀ x ∈ (𝓡∂ (2 + 1)).boundary V.carrier, h x = x := fun x hx =>
    congrArg Prod.snd ((hF x).symm.trans (hfix 1 x hx))
  have hd₀ : ((P'.data i₀).map h hh).MarksMatch := by
    refine DualData.MarksMatch.map_of_legFrame_eq hd h hh fun a ha => legFrame_eq_of_germ ?_
    rcases hfree a ha with ⟨g, -, hg⟩ | ⟨g, -, hg⟩ <;> filter_upwards [hg] with z hz <;>
      refine (chart_map _ h hh _ _).trans ((congrArg h hz).trans (Eq.trans ?_ hz.symm))
    exacts [hid _ (BordismB.inEnd_mem_boundary V _), hid _ (BordismB.outEnd_mem_boundary V _)]
  -- the free faces of all the systems correspond
  have hplace : ∀ i a, (P'.system i).mate a = none →
      ∃ x, a = P'.place i x ∧ P'.glue x = none := by
    intro i a ha
    rcases P'.exists_place_or_inner i a with ⟨x, rfl⟩ | ⟨b, b', hb, rfl⟩
    · rw [P'.mate_place, Option.map_eq_none_iff] at ha
      exact ⟨x, rfl, ha⟩
    · rw [P'.mate_inner i b b' hb] at ha
      exact absurd ha (Option.some_ne_none _)
  have hgerm : ∀ i i' x, (fun z : ℝ × ℝ => ((P'.system i).map h hh).chart (P'.place i x).1
      (inward (P'.place i x).2 z.1 z.2 0)) =ᶠ[𝓝 0] fun z => ((P'.system i').map h hh).chart
        (P'.place i' x).1 (inward (P'.place i' x).2 z.1 z.2 0) := by
    intro i i' x
    have hz : Tendsto (fun z : ℝ × ℝ => (z.1, z.2, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [hz.eventually (P'.eventually_faceMap_place i i' x)] with z hz
    have := hz le_rfl
    simp only [TetraSystem.faceMap, TetraSystem.faceDiffeo_apply] at this
    rw [chart_map, chart_map]
    exact congrArg h this
  have hds : ∀ i, ((P'.data i).map h hh).MarksMatch := fun i => by
    refine hd₀.of_germs (fun b hb => ?_) fun a ha => ?_
    · obtain ⟨x, rfl, hx⟩ := hplace i b hb
      refine ⟨P'.place i₀ x, ?_, P'.obj_place i₀ i x, P'.outgoing_place i₀ i x, hgerm i₀ i x⟩
      show (P'.system i₀).mate _ = none
      rw [P'.mate_place, hx, Option.map_none]
    · obtain ⟨x, rfl, hx⟩ := hplace i₀ a ha
      refine ⟨P'.place i x, ?_, hgerm i₀ i x⟩
      show (P'.system i).mate _ = none
      rw [P'.mate_place, hx, Option.map_none]
  choose G hG _ using fun i =>
    (((P'.data i).map h hh).ribbons (hr i) (hds i)).exists_cobordismGraph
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
  refine Z.sum_smul_map_drawings_eq_zero M.isCentred_bottom M.isCentred_top hθ hD M.drawing
    M.drawing_upright c hsum (B := V) (n := n) hχ hcU hr₁ hr₂ fun i =>
      ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl V, rfl, ?_⟩
  exact ((BordismFigure.map_id_eq (G i).figure).trans (hG i)).trans (hfig i (hds i))

end Relation

end ModelBall.Placement

end DefectTQFT

end

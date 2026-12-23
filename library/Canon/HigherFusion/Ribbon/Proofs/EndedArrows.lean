import Canon.HigherFusion.Ribbon.Proofs.EndedStandard
import Canon.HigherFusion.Ribbon.Proofs.IsoNerveData

/-!
# The classes of arrows between standard vertices

A vertex at rest next to both ends whose faces are vertical lines over unit points of the middle
line is, read in the box, a family ended at those configurations; the morphism of the arrow is its
class, conjugated by the changes of straightenings at the two faces.  Edges with degenerate faces
do not change the morphism.

## Main definitions

* `HigherFusion.Ribbon.standardArrow`: a vertex at rest as an arrow of the model.

## Main results

* `HigherFusion.Ribbon.hasConfig_of_endedFace`: the configurations at the ends of such a vertex.
* `HigherFusion.Ribbon.isEnded_standardArrow`: it is ended at them.
* `HigherFusion.Ribbon.arrowHom_standardArrow`: the morphism is the class in the box.
* `HigherFusion.Ribbon.arrowHom_eq_of_fibreJoined`: joined arrows have the same morphism.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherCat SSet

noncomputable section

namespace HigherFusion.Ribbon

attribute [local instance] inhabitedExtSimplexZero

variable {m₀ m₁ m : ℕ}

/-- A vertex at rest at the standard level as an arrow of the model. -/
abbrev standardArrow {a : OrientedTangSimplex (fun _ => 1) 0}
    (ha : a ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌)) :
    (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋0⦌ :=
  ⟨a.reindex (endedSelect (n := ⦋1⦌) OrderHom.id), reindex_endedSelect_mem _ ha⟩

/-- The configuration of a vertex at an end, from that of its face. -/
theorem hasConfig_of_endedFace {a : OrientedTangSimplex (fun _ => 1) 0}
    (ha : a ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌)) {j : Fin 2}
    {Q : PointConfig m} (hQ : Q.IsUnitLine)
    (hj : (endedFace j).app _ (standardArrow ha) = configVertex j Q) :
    HasConfig a (ExtSimplex.vertex 0) j Q := by
  have h := hasConfig_configVertex_line j hQ.1 hQ.2
  rw [← hj, endedFace_app_reindex j (L := op ⦋0⦌) ha] at h
  exact h.of_reindex (keepsFrame_endedSelect j)

/-- Next to an end where a vertex rests it is the vertical lines over its configuration there. -/
theorem isAlong_endBand {a : OrientedTangSimplex (fun _ => 1) 0}
    (ha : a ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌)) {j : Fin 2}
    (hb : IsRestedOn a (endBand j)) {Q : PointConfig m}
    (hQ : HasConfig a (ExtSimplex.vertex 0) j Q) :
    Q.IsAlong (endBand j) (chartFamily boxChart (a.spatial fun _ : Fin 2 => 0).M)
      (readTangent (a.spatial fun _ : Fin 2 => 0) boxChart)
      (readFraming (a.spatial fun _ : Fin 2 => 0) boxChart) := by
  set e := a.spatial fun _ : Fin 2 => 0
  obtain ⟨haI, -⟩ : a.I = constGrid endedGrid 0 ∧ ∀ i, IsRestedOn a
      (Ioo ((endedGrid 2).a i default) ((endedGrid 2).b i default)) := ha
  have heI : e.I = constGrid endedGrid 1 :=
    (congrArg (fun J : ∀ _ : Fin 3, IntSimplex 1 0 => fun i => (J i).spatial fun _ : Fin 2 => 0)
      haI).trans (constGrid_spatial endedGrid _)
  have hQe : HasConfig e (ExtSimplex.vertex 0) j Q :=
    HasConfig.to_spatial (by rwa [ExtSimplex.map_vertex])
  set D := restAt e.I (ExtSimplex.vertex 0) j
  have hD : IsPathChart e.I D := (isReading_restAt e.I _ j).toIsPathChart
  have hB : IsPathChart e.I boxChart := heI ▸ isPathChart_boxChart
  have hP : Q.IsAlong (Ioo (-1) 2) (chartFamily D e.M) (readTangent e D) (readFraming e D) := hQe
  have hJ : IsOpen (endBand j) := by fin_cases j <;> exact isOpen_Ioo
  have hband : endBand j ⊆ Ioo (-1) 2 := by
    fin_cases j
    exacts [Ioo_subset_Ioo le_rfl (by norm_num), Ioo_subset_Ioo (by norm_num) le_rfl]
  have hc : endMiddle j ∈ endBand j := by
    fin_cases j <;> simp [endMiddle, endBand] <;> norm_num
  have htot : ∀ y : EuclideanThree × ℝ,
      boxTotal D y = (0, ![y.1 0, y.1 1, endMiddle j], ExtSimplex.vertex 0) ∧
        pathFactor D y = ![1, 1, 0] := fun y => by
    obtain ⟨hf, m0, m1⟩ := sweep_endedGrid (l := 1) (ExtSimplex.vertex 0)
    have hm : middle (constGrid endedGrid 1 2) j (ExtSimplex.vertex 0) = endMiddle j := by
      fin_cases j
      · exact m0.trans (by simp [endMiddle]; norm_num)
      · exact m1.trans (by simp [endMiddle])
    constructor
    · refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
      show boxCoord D i y = _
      fin_cases i <;> simp [D, boxCoord, restAt, heI, hm, fun i => (hf i).1, fun i => (hf i).2]
      ring
    · funext i
      fin_cases i <;> simp [D, pathFactor, restAt, heI, fun i => (hf i).2]
  have hmap : ∀ y : EuclideanThree × ℝ,
      Total.map (fun _ : Fin 2 => (0 : Fin 1)) (boxTotal D y) =
        setHeight (0, y.1.ofLp, default) (endMiddle j) := fun y => by
    rw [(htot y).1]
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))
    show (![y.1 0, y.1 1, endMiddle j] : Fin 3 → ℝ) i = Function.update y.1.ofLp 2 _ i
    fin_cases i <;> simp
  have hz : ∀ y : EuclideanThree × ℝ, height y.1 ∈ endBand j →
      ((0, y.1.ofLp, default) : Total 0 3 0).2.1 2 ∈ endBand j := fun y hy => hy
  have hmem : ∀ y : EuclideanThree × ℝ, height y.1 ∈ endBand j →
      (y ∈ chartFamily boxChart e.M ↔ y ∈ chartFamily D e.M) := fun y hy => by
    refine and_congr ?_ Iff.rfl
    show Total.map _ (boxTotal boxChart y) ∈ a.M ↔ Total.map _ (boxTotal D y) ∈ a.M
    rw [boxTotal_boxChart, map_boxPoint, hmap]
    refine ⟨fun h => ((hb _ h (hz y hy)).2.2 _ hc).1, fun h => ?_⟩
    have h' := ((hb _ h (by rw [setHeight_height]; exact hc)).2.2 _ (hz y hy)).1
    rwa [setHeight_setHeight, setHeight_self] at h'
  have hrows : ∀ y ∈ chartFamily D e.M, height y.1 ∈ endBand j →
      chartRow boxChart (tangleRows e) y = chartRow D (tangleRows e) y := by
    intro y hy hyJ
    have hy' : y ∈ chartFamily boxChart e.M := (hmem y hyJ).2 hy
    have hb' : boxPoint y ∈ e.M := boxTotal_boxChart y ▸ hy'.1
    have hza : (0, y.1.ofLp, default) ∈ a.M := map_boxPoint _ y ▸ hb'
    have h1 : tangleRows e (boxPoint y) = tangleRows a (0, y.1.ofLp, default) := by
      rw [tangleRows_spatial _ a hb', map_boxPoint]
    have h2 : tangleRows e (boxTotal D y) = tangleRows a (0, y.1.ofLp, default) := by
      rw [tangleRows_spatial _ a hy.1, hmap]
      funext r i
      simp only [tangleRows, ((hb _ hza (hz y hyJ)).2.2 _ hc).2]
    rw [chartRow_boxChart, h1]
    funext r i
    rw [chartRow, h2, (htot y).2]
    fin_cases i <;> simp
    simpa using hb.rows_two hza (hz y hyJ) r
  refine ⟨fun y hy => (hmem y hy).trans (hP.1 y (hband hy)), fun y hy hh i hi => ?_⟩
  obtain ⟨e₁, e₂⟩ := readFields_congr_slab (σ := e) (σ' := e) hD hB hJ hmem hrows
    ((hmem y hh).1 hy) hh
  rw [e₁, e₂]
  exact hP.2 y ((hmem y hh).1 hy) (hband hh) i hi

variable {Q₀ : PointConfig m₀} {Q₁ : PointConfig m₁}

/-- **A standard arrow is ended at its configurations.** -/
theorem isEnded_standardArrow {a : OrientedTangSimplex (fun _ => 1) 0}
    (ha : a ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌))
    (hb : ∀ j, IsRestedOn a (endBand j))
    (h₀ : HasConfig a (ExtSimplex.vertex 0) 0 Q₀) (h₁ : HasConfig a (ExtSimplex.vertex 0) 1 Q₁) :
    IsEnded (chartFamily boxChart (a.spatial fun _ : Fin 2 => 0).M)
      (readTangent (a.spatial fun _ : Fin 2 => 0) boxChart)
      (readFraming (a.spatial fun _ : Fin 2 => 0) boxChart) Q₀ Q₁ := by
  have heI : (a.spatial fun _ : Fin 2 => 0).I = constGrid endedGrid 1 :=
    (congrArg (fun J : ∀ _ : Fin 3, IntSimplex 1 0 => fun i => (J i).spatial fun _ : Fin 2 => 0)
      ha.1).trans (constGrid_spatial endedGrid _)
  exact ⟨(isNormalRows_tangleRows _).isRawFamily (heI ▸ isPathChart_boxChart) rfl,
    isAlong_endBand ha (hb 0) h₀, isAlong_endBand ha (hb 1) h₁⟩

/-- The selection back to the standard level keeps the frames. -/
theorem keepsFrame_endedBack : KeepsFrame (k' := fun _ => 1) endedBack := fun i => by
  fin_cases i <;> exact ⟨rfl, rfl⟩

/-- **The morphism of a standard arrow** is its class in the box, conjugated by the changes of
straightenings at its faces. -/
theorem arrowHom_standardArrow {a : OrientedTangSimplex (fun _ => 1) 0}
    (ha : a ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌))
    {x y : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0}
    (hs : edgeSource (tangleColumn ⦋1⦌ ⦋1⦌) (standardArrow ha).1 = x)
    (ht : edgeTarget (tangleColumn ⦋1⦌ ⦋1⦌) (standardArrow ha).1 = y)
    (hx : HasConfig x (ExtSimplex.vertex 0) 0 Q₀) (hy : HasConfig y (ExtSimplex.vertex 0) 0 Q₁)
    {S₀ : Straightening Q₀} {S₁ : Straightening Q₁} {f : TangleB.FramedHom S₀.word S₁.word}
    (hf : IsEndsClass (chartFamily boxChart (a.spatial fun _ : Fin 2 => 0).M)
      (readTangent (a.spatial fun _ : Fin 2 => 0) boxChart)
      (readFraming (a.spatial fun _ : Fin 2 => 0) boxChart) S₀ S₁ 0 f) :
    arrowHom (standardArrow ha).1 hs ht =
      (changeIso hx S₀).hom ≫ f ≫ (changeIso hy S₁).inv := by
  set σ : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋1⦌) 0 := (standardArrow ha).1
  have heI : (a.spatial fun _ : Fin 2 => 0).I = constGrid endedGrid 1 :=
    (congrArg (fun J : ∀ _ : Fin 3, IntSimplex 1 0 => fun i => (J i).spatial fun _ : Fin 2 => 0)
      ha.1).trans (constGrid_spatial endedGrid _)
  have h := JoinsPlaces.of_spatial (JoinsPlaces.of_boxChart heI hf)
  rw [ExtSimplex.map_vertex] at h
  have hback : a = σ.reindex endedBack := by
    show a = (a.reindex _).reindex _
    rw [OrientedTangSimplex.reindex_comp, show (fun i => (endedSelect (n := ⦋1⦌) OrderHom.id i).comp
      (endedBack i)) = fun _ => OrderHom.id from funext fun i => by fin_cases i <;> rfl,
      OrientedTangSimplex.reindex_id]
  rw [hback] at h
  have h' : JoinsPlaces σ (ExtSimplex.vertex 0) (ExtSimplex.vertex 0) 0 1 S₀ S₁ f :=
    h.of_reindex keepsFrame_endedBack (Fin.zero_le _)
  exact (isPlaceHom_arrowHom σ hs ht).unique (IsPlaceHom.change ((placeVertex_arrow σ).1.trans hs)
    ((placeVertex_arrow σ).2.trans ht) (Fin.zero_le _) hx hy h')

/-- A face of an arrow of the model is its end. -/
theorem edgeEnd_eq (j : Fin 2) (a : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋0⦌)
    {x : (endedModel ⦋0⦌ (endSelection j) : SSet.{0}) _⦋0⦌} (hx : (endedFace j).app _ a = x) :
    ((tangleColumn ⦋1⦌ ⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) a.1 = x.1 :=
  hx ▸ rfl

/-- **Joined arrows have the same faces and the same morphism.** -/
theorem arrowHom_eq_of_fibreJoined {a a' : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋0⦌}
    (h : FibreJoined (endedFace 0) (endedFace 1) a a') :
    (endedFace 0).app _ a' = (endedFace 0).app _ a ∧
      (endedFace 1).app _ a' = (endedFace 1).app _ a ∧
      ∀ {x y} (hs : edgeSource (tangleColumn ⦋1⦌ ⦋1⦌) a.1 = x)
        (ht : edgeTarget (tangleColumn ⦋1⦌ ⦋1⦌) a.1 = y)
        (hs' : edgeSource (tangleColumn ⦋1⦌ ⦋1⦌) a'.1 = x)
        (ht' : edgeTarget (tangleColumn ⦋1⦌ ⦋1⦌) a'.1 = y),
        arrowHom a.1 hs ht = arrowHom a'.1 hs' ht' := by
  induction h with
  | rel b b' h =>
    obtain ⟨ε, h₁, h₂⟩ := h
    have e₁ : (endedFace 0).app _ b' = (endedFace 0).app _ b := by
      have := (ε.map (endedFace 0)).tgt_eq
      rw [Edge.map_edge, h₁] at this
      exact this.symm.trans (Edge.id _).tgt_eq
    have e₂ : (endedFace 1).app _ b' = (endedFace 1).app _ b := by
      have := (ε.map (endedFace 1)).tgt_eq
      rw [Edge.map_edge, h₂] at this
      exact this.symm.trans (Edge.id _).tgt_eq
    refine ⟨e₁, e₂, fun {x y} hs ht hs' ht' => ?_⟩
    subst hs ht
    have hn := (tangleLevelData ⦋1⦌ ⦋1⦌).hom_natural (ε.map (endedModel ⦋1⦌ OrderHom.id).ι)
      rfl rfl hs' ht' (Edge.id _) (Edge.id _) ?_ ?_
    · exact (Category.comp_id _).symm.trans ((congrArg (arrowHom b.1 rfl rfl ≫ ·)
        ((tangleLevelData ⦋1⦌ ⦋1⦌).iso_id _).symm).trans (hn.trans
          ((congrArg (· ≫ arrowHom b'.1 hs' ht') ((tangleLevelData ⦋1⦌ ⦋1⦌).iso_id _)).trans
            (Category.id_comp _))))
    · exact (congrArg Subtype.val h₁).symm
    · exact (congrArg Subtype.val h₂).symm
  | refl b => exact ⟨rfl, rfl, fun _ _ _ _ => rfl⟩
  | symm b b' _ ih => exact ⟨ih.1.symm, ih.2.1.symm, fun hs ht hs' ht' =>
    (ih.2.2 hs' ht' hs ht).symm⟩
  | trans b b' b'' _ _ ih ih' =>
    refine ⟨ih'.1.trans ih.1, ih'.2.1.trans ih.2.1, fun {x y} hs ht hs' ht' => ?_⟩
    have hm : edgeSource (tangleColumn ⦋1⦌ ⦋1⦌) b'.1 = x :=
      (edgeEnd_eq 0 b' ih.1).trans ((edgeEnd_eq 0 b rfl).symm.trans hs)
    have hm' : edgeTarget (tangleColumn ⦋1⦌ ⦋1⦌) b'.1 = y :=
      (edgeEnd_eq 1 b' ih.2.1).trans ((edgeEnd_eq 1 b rfl).symm.trans ht)
    exact (ih.2.2 hs ht hm hm').trans (ih'.2.2 hm hm' hs' ht')

end HigherFusion.Ribbon

end

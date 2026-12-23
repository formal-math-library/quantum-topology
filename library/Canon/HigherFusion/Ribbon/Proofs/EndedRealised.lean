import Canon.HigherFusion.Ribbon.Proofs.EndedArrows

/-!
# A class in the box as an arrow between standard vertices

A family ended at unit points of the middle line gives, at the parameter zero, a vertex at rest next
to both ends whose faces are the standard vertices of these points and whose class in the box is the
class of the member.

## Main results

* `HigherFusion.Ribbon.exists_standardArrow_of_isEndsClass`.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherCat
open scoped Matrix

noncomputable section

namespace HigherFusion.Ribbon

attribute [local instance] inhabitedExtSimplexZero

variable {m₀ m₁ : ℕ} {Q₀ : PointConfig m₀} {Q₁ : PointConfig m₁}
  {M : Set (EuclideanThree × ℝ)} {v ν : EuclideanThree × ℝ → EuclideanThree}

/-- Next to an end the member over zero is the vertical lines over the configuration there. -/
theorem IsRawFamily.spatial_toSimplex_endBand (hM : IsRawFamily M v ν) {j : Fin 2} {m : ℕ}
    {Q : PointConfig m} (hQ : Q.IsAlong (endBand j) M v ν) {z : Total 0 3 0}
    (hz : z.2.1 2 ∈ endBand j) :
    (z ∈ (hM.toSimplex.spatial fun _ : Fin 1 => 0).M ↔ z ∈ (configSimplex Q).M) ∧
      (z ∈ (hM.toSimplex.spatial fun _ : Fin 1 => 0).M →
        tangleRows (hM.toSimplex.spatial fun _ : Fin 1 => 0) z = tangleRows (configSimplex Q) z) :=
          by
  set y : EuclideanThree × ℝ := (WithLp.toLp 2 z.2.1, 0)
  have hy : totalBox (Total.map (fun _ : Fin 1 => (0 : Fin 2)) z) = y := by
    rw [map_const_totalBox]
    simp [y]
  have hband : endBand j ⊆ Ioo (-1 : ℝ) 2 := by
    fin_cases j
    exacts [Ioo_subset_Ioo le_rfl (by norm_num), Ioo_subset_Ioo (by norm_num) le_rfl]
  have hmem : z ∈ (hM.toSimplex.spatial fun _ : Fin 1 => 0).M ↔ y ∈ M := by
    show totalBox _ ∈ M ↔ _
    rw [hy]
  have hiff : y ∈ M ↔ ∃ i, (z.2.1 0, z.2.1 1) = Q.point i := by
    rw [hQ.1 y hz]
    refine exists_congr fun i => ⟨fun h => ?_, fun h => PiLp.ext fun a => ?_⟩
    · have h1 := congrArg (fun w : EuclideanThree => w.ofLp) h
      simp only [PointConfig.above, ofLp_toBox_symm] at h1
      exact Prod.ext (congrFun h1 0) (congrFun h1 1)
    · simp only [PointConfig.above, ofLp_toBox_symm]
      fin_cases a
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
      · rfl
  refine ⟨hmem.trans (hiff.trans ⟨fun h => mem_configSimplex.2 ⟨hband hz, h⟩,
    fun h => (mem_configSimplex.1 h).2⟩), fun h => ?_⟩
  obtain ⟨i, hi⟩ := hiff.1 (hmem.1 h)
  have hyi : y.1 = Q.above i (height y.1) := PiLp.ext fun a => by
    simp only [PointConfig.above, ofLp_toBox_symm]
    fin_cases a
    · exact congrArg Prod.fst hi
    · exact congrArg Prod.snd hi
    · rfl
  obtain ⟨hv, hν⟩ := hQ.2 y (hmem.1 h) hz i hyi
  rw [tangleRows_configSimplex (mem_configSimplex.2 ⟨hband hz, i, hi⟩) hi,
    tangleRows_spatial _ hM.toSimplex h, hM.tangleRows_toSimplex h, hy, hv, hν, configRows,
    ofLp_toBox_symm]
  congr 1
  funext a
  fin_cases a <;> simp [ofLp_toBox_symm]

/-- **A class as an arrow between standard vertices.** -/
theorem exists_standardArrow_of_isEndsClass (h₀ : Q₀.IsUnitLine) (h₁ : Q₁.IsUnitLine)
    {S₀ : Straightening Q₀} {S₁ : Straightening Q₁}
    {f : TangleB.FramedHom S₀.word S₁.word} (hf : IsEndsClass M v ν S₀ S₁ 0 f) :
    ∃ (a : OrientedTangSimplex (fun _ => 1) 0)
      (ha : a ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌)),
      (∀ x ∈ a.M, IsCanonicalRows (tangleRows a x)) ∧ (∀ j, IsRestedOn a (endBand j)) ∧
      (endedFace 0).app _ (standardArrow ha) = configVertex 0 Q₀ ∧
      (endedFace 1).app _ (standardArrow ha) = configVertex 1 Q₁ ∧
      IsEndsClass (chartFamily boxChart (a.spatial fun _ : Fin 2 => 0).M)
        (readTangent (a.spatial fun _ : Fin 2 => 0) boxChart)
        (readFraming (a.spatial fun _ : Fin 2 => 0) boxChart) S₀ S₁ 0 f := by
  have hM := hf.1.toIsRawFamily
  set τ := hM.toSimplex
  set a := τ.spatial fun _ : Fin 1 => 0
  have haI : a.I = constGrid endedGrid 0 := constGrid_spatial endedGrid _
  have k₀ := fun (z : Total 0 3 0) (h : z.2.1 2 ∈ endBand 0) =>
    hM.spatial_toSimplex_endBand (j := 0) hf.1.along₀ h
  have k₁ := fun (z : Total 0 3 0) (h : z.2.1 2 ∈ endBand 1) =>
    hM.spatial_toSimplex_endBand (j := 1) hf.1.along₁ h
  have hcfg : ∀ {m : ℕ} (Q : PointConfig m) (j : Fin 2), IsRestedOn (configSimplex Q) (endBand j) :=
    fun Q j => (Q.stillMoves.isRestedOn_toSimplex_upright Q.isUpright_stillMoves (by
      fin_cases j
      exacts [Ioo_subset_Ioo le_rfl (by norm_num), Ioo_subset_Ioo (by norm_num) le_rfl])).spatial _
  have hb : ∀ j, IsRestedOn a (endBand j) := fun j => by
    fin_cases j
    exacts [(hcfg Q₀ 0).congr k₀, (hcfg Q₁ 1).congr k₁]
  have hint : ∀ j : Fin 2,
      Ioo ((endedGrid 2).a j default) ((endedGrid 2).b j default) ⊆ endBand j := fun j => by
    fin_cases j <;> simp [endedGrid, endBand] <;> apply Ioo_subset_Ioo <;> norm_num
  have ha : a ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌) := by
    refine ⟨haI, fun i x hx hxH => ?_⟩
    obtain ⟨hc, hv, ht⟩ := hb i x hx (hint i hxH)
    exact ⟨hc, hv, fun t htH => ht t (hint i htH)⟩
  have hface : ∀ (j : Fin 2) {m : ℕ} (Q : PointConfig m),
      (∀ z : Total 0 3 0, z.2.1 2 ∈ endBand j → (z ∈ a.M ↔ z ∈ (configSimplex Q).M) ∧
        (z ∈ a.M → tangleRows a z = tangleRows (configSimplex Q) z)) →
      (endedFace j).app _ (standardArrow ha) = configVertex j Q := fun j {m} Q hk => by
    refine Subtype.ext ((endedFace_app_reindex j (L := op ⦋0⦌) ha).trans ?_)
    refine OrientedTangSimplex.reindex_congr _ (haI.trans (configSimplex_I Q).symm)
      fun x hx => hk x (hint j ?_)
    rw [haI] at hx
    exact ((mem_boxFamily_endSelection j (q := x.2)).1 hx).2.2
  refine ⟨a, ha, fun x hx => ?_, hb, hface 0 Q₀ k₀, hface 1 Q₁ k₁, ?_⟩
  · rw [tangleRows_spatial _ τ hx, hM.tangleRows_toSimplex hx]
    exact isCanonicalRows_canonicalRows (hM.cross_fields_ne hx)
  -- the class: the member over zero, read twice
  set e := a.spatial fun _ : Fin 2 => 0
  set D := gridPath (ExtSimplex.vertex (0 : Fin 2)) Prod.snd fun _ => 1
  have hD : IsPathChart τ.I D := isPathChart_gridPath_snd _
  have heI : e.I = constGrid endedGrid 1 :=
    (congrArg (fun J : ∀ _ : Fin 3, IntSimplex 1 0 => fun i => (J i).spatial fun _ : Fin 2 => 0)
      haI).trans (constGrid_spatial endedGrid _)
  have hv0 : ExtSimplex.vertex (0 : Fin 2) = intervalPoint 0 := ExtSimplex.ext (funext fun i => by
    fin_cases i <;> simp [intervalPoint, ExtSimplex.vertex])
  have htot : ∀ y : EuclideanThree × ℝ, Total.map (fun _ : Fin 1 => (0 : Fin 2))
      (Total.map (fun _ : Fin 2 => (0 : Fin 1)) (boxTotal boxChart y)) = boxTotal D y := fun y => by
    rw [boxTotal_boxChart, map_boxPoint, boxTotal_gridPath]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
    · fin_cases i <;> rfl
    · exact (congrArg (ExtSimplex.map fun _ : Fin 1 => (0 : Fin 2))
        (Subsingleton.elim _ (ExtSimplex.vertex 0))).trans (ExtSimplex.map_vertex _ _)
  have hfam : chartFamily boxChart e.M = chartFamily D τ.M := Set.ext fun y => and_congr (by
    show Total.map _ (Total.map _ _) ∈ τ.M ↔ _
    rw [htot]) Iff.rfl
  have hfields := readFields_congr (σ := τ) (σ' := e) (D := D) (D' := boxChart) hfam fun y hy => by
    have hm : boxTotal boxChart y ∈ e.M := (hfam.symm.subset hy).1
    rw [chartRow_boxChart, ← boxTotal_boxChart, tangleRows_spatial _ a hm,
      tangleRows_spatial _ τ hm, htot]
    funext r i
    simp only [chartRow, D, pathFactor_gridPath]
    fin_cases i <;> simp
  have hzero : ∀ x : EuclideanThree, ((x, (0 : ℝ)) ∈ chartFamily boxChart e.M ↔ (x, (0 : ℝ)) ∈ M) ∧
      ((x, (0 : ℝ)) ∈ chartFamily boxChart e.M →
        readTangent e boxChart (x, 0) = readTangent τ boxChart (x, 0) ∧
          readFraming e boxChart (x, 0) = readFraming τ boxChart (x, 0)) := fun x => by
    have hk := (isNormalRows_tangleRows τ).rowFields_congr
      (hM.toSimplex_I ▸ isPathChart_boxChart : IsPathChart τ.I boxChart) hD rfl
      (g := fun _ => 0) isOpen_univ (x := x) (u := 0) (fun w u _ => by
        rw [boxTotal_boxChart, boxTotal_gridPath]
        refine ⟨Prod.ext rfl (Prod.ext (funext fun i => ?_) hv0), funext fun i => ?_⟩
        · fin_cases i <;> rfl
        · rw [pathFactor_gridPath, pathFactor_boxChart]
          fin_cases i <;> rfl) (mem_univ _)
    refine ⟨?_, fun h => ?_⟩
    · rw [hfam, hk.1, hM.chartFamily_toSimplex]
    · have h' : (x, (0 : ℝ)) ∈ chartFamily D τ.M := hfam.subset h
      exact ⟨(hfields _ h').1.trans (hk.2 h').1, (hfields _ h').2.trans (hk.2 h').2⟩
  refine hf.congr_mod (isEnded_standardArrow ha hb (hasConfig_of_endedFace ha h₀ (hface 0 Q₀ k₀))
    (hasConfig_of_endedFace ha h₁ (hface 1 Q₁ k₁))) (fun x _ => (hzero x).1.symm)
    (fun x hx _ => ?_) (fun x hx _ => ?_)
  · obtain ⟨⟨c, hc, e₁⟩, -⟩ := hM.readFields_toSimplex hx
    exact ⟨c, hc, ((hzero x).2 ((hzero x).1.2 hx)).1.trans e₁⟩
  · obtain ⟨-, s, e₂⟩ := hM.readFields_toSimplex hx
    exact ⟨s, ((hzero x).2 ((hzero x).1.2 hx)).2.trans e₂⟩

end HigherFusion.Ribbon

end

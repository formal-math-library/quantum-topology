import Canon.Lemmas.HigherFusion.Ribbon.EndedMotion
import Canon.HigherFusion.Ribbon.Proofs.EndedArrows

/-!
# Vertices with one class are joined

A motion with fixed ends between members of families in the box is an edge at rest whose faces are
degenerate and whose ends are determined by the members.  So canonical vertices with the same
standard faces and the same class are joined by three edges.

## Main results

* `HigherFusion.Ribbon.IsRawFamily.spatial_toSimplex_congr`: matching members give equal ends.
* `HigherFusion.Ribbon.fibreJoined_of_isEndsClass`: vertices with one class are joined.
-/

open CategoryTheory Simplicial Opposite Set Filter Topology Function HigherBord HigherCat SSet
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

attribute [local instance] inhabitedExtSimplexZero

variable {m n : ℕ} {Q₀ : PointConfig m} {Q₁ : PointConfig n} {G G' : Set (EuclideanThree × ℝ)}
  {s o s' o' : EuclideanThree × ℝ → EuclideanThree}

/-- The intervals of a degenerate edge over the standard intervals. -/
theorem spatial_const_I {a : OrientedTangSimplex (fun _ => 1) 0}
    (haI : a.I = constGrid endedGrid 0) :
    (a.spatial fun _ : Fin 2 => 0).I = constGrid endedGrid 1 :=
  (congrArg (fun J : ∀ _ : Fin 3, IntSimplex 1 0 => fun i => (J i).spatial fun _ : Fin 2 => 0)
    haI).trans (constGrid_spatial endedGrid _)

/-- A degenerate edge is read as a family that does not depend on the parameter. -/
theorem isStill_reading_spatial_const {a : OrientedTangSimplex (fun _ => 1) 0}
    (haI : a.I = constGrid endedGrid 0) :
    IsStill (chartFamily boxChart (a.spatial fun _ : Fin 2 => 0).M)
      (readTangent (a.spatial fun _ : Fin 2 => 0) boxChart)
      (readFraming (a.spatial fun _ : Fin 2 => 0) boxChart) := by
  set e := a.spatial fun _ : Fin 2 => 0
  set D := gridPath (ExtSimplex.vertex (0 : Fin 2)) Prod.snd fun _ => 1
  have hD : IsPathChart e.I D := spatial_const_I haI ▸ isPathChart_gridPath_snd _
  have htot : ∀ y : EuclideanThree × ℝ, Total.map (fun _ : Fin 2 => (0 : Fin 1))
      (boxTotal boxChart y) = Total.map (fun _ : Fin 2 => (0 : Fin 1)) (boxTotal D y) := fun y => by
    rw [boxTotal_boxChart, map_boxPoint, boxTotal_gridPath]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))
    fin_cases i <;> rfl
  have hfam : chartFamily boxChart e.M = chartFamily D e.M := Set.ext fun y => and_congr (by
    show Total.map _ _ ∈ a.M ↔ Total.map _ _ ∈ a.M
    rw [htot]) Iff.rfl
  have hfields := readFields_congr (σ := e) (σ' := e) (D := D) (D' := boxChart) hfam fun y hy => by
    have hm : boxTotal boxChart y ∈ e.M := (hfam.symm.subset hy).1
    rw [chartRow_boxChart, ← boxTotal_boxChart, tangleRows_spatial _ a hm, htot,
      ← tangleRows_spatial _ a hy.1]
    funext r i
    simp only [chartRow, D, pathFactor_gridPath]
    fin_cases i <;> simp [e]
  have key : ∀ x u u', ((x, u) ∈ chartFamily boxChart e.M ↔ (x, u') ∈ chartFamily boxChart e.M) ∧
      ((x, u) ∈ chartFamily boxChart e.M →
        readTangent e boxChart (x, u) = readTangent e boxChart (x, u') ∧
          readFraming e boxChart (x, u) = readFraming e boxChart (x, u')) := fun x u u' => by
    have hk := (isNormalRows_tangleRows e).rowFields_congr hD hD rfl (g := fun _ => u')
      isOpen_univ (x := x) (u := u)
      (fun z w _ => by simp [D, boxTotal_gridPath, pathFactor_gridPath, paramHeight_apply])
      (mem_univ _)
    refine ⟨by rw [hfam]; exact hk.1, fun h => ?_⟩
    have h₁ := hfam.subset h
    obtain ⟨e₁, e₂⟩ := hfields _ h₁
    obtain ⟨f₁, f₂⟩ := hfields _ (hk.1.1 h₁)
    exact ⟨e₁.trans ((hk.2 h₁).1.trans f₁.symm), e₂.trans ((hk.2 h₁).2.trans f₂.symm)⟩
  exact ⟨fun x u u' => (key x u u').1, fun x u u' h => ((key x u u').2 h).1,
    fun x u u' h => ((key x u u').2 h).2⟩

namespace IsRawFamily

variable (hG : IsRawFamily G s o)
include hG

/-- **Matching members give equal ends.** -/
theorem spatial_toSimplex_congr (hG' : IsRawFamily G' s' o') (b b' : Fin 2)
    (h : SlicesMatch G s o ((b : ℕ) : ℝ) G' s' o' ((b' : ℕ) : ℝ)) :
    hG.toSimplex.spatial (fun _ : Fin 1 => b) = hG'.toSimplex.spatial (fun _ : Fin 1 => b') := by
  have hmem : ∀ z : Total 0 3 0, z ∈ (hG.toSimplex.spatial fun _ : Fin 1 => b).M ↔
      z ∈ (hG'.toSimplex.spatial fun _ : Fin 1 => b').M := fun z => by
    show totalBox _ ∈ G ↔ totalBox _ ∈ G'
    rw [map_const_totalBox, map_const_totalBox]
    exact h.mem_iff _
  refine OrientedTangSimplex.eq_of_rows
    ((constGrid_spatial endedGrid _).trans (constGrid_spatial endedGrid _).symm) hmem fun z hz => ?_
  have hz' := (hmem z).1 hz
  rw [tangleRows_spatial _ _ hz, tangleRows_spatial _ _ hz', hG.tangleRows_toSimplex hz,
    hG'.tangleRows_toSimplex hz', map_const_totalBox, map_const_totalBox]
  have hy : (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ)) ∈ G := map_const_totalBox b z ▸ hz
  obtain ⟨c, hc, ev⟩ := h.tangent _ hy
  obtain ⟨r, eν⟩ := h.framing _ hy
  rw [ev, eν]
  exact (canonicalRows_smul_add hc r).symm

/-- An end matching a canonical vertex is that vertex. -/
theorem spatial_toSimplex_eq_vertex {a : OrientedTangSimplex (fun _ => 1) 0}
    (haI : a.I = constGrid endedGrid 0) (hac : ∀ x ∈ a.M, IsCanonicalRows (tangleRows a x))
    (b : Fin 2) (h : SlicesMatch G s o ((b : ℕ) : ℝ)
      (chartFamily boxChart (a.spatial fun _ : Fin 2 => 0).M)
      (readTangent (a.spatial fun _ : Fin 2 => 0) boxChart)
      (readFraming (a.spatial fun _ : Fin 2 => 0) boxChart) 0) :
    hG.toSimplex.spatial (fun _ : Fin 1 => b) = a := by
  have hst := isStill_reading_spatial_const haI
  refine hG.spatial_toSimplex_eq haI hac b (fun x => (h.mem_iff x).trans (hst.mem_iff _ _ _))
    fun x hx => ?_
  have hx₀ := (h.mem_iff x).1 hx
  obtain ⟨c, hc, ev⟩ := h.symm.tangent x hx₀
  obtain ⟨r, eν⟩ := h.symm.framing x hx₀
  rw [← hst.tangent_eq x 0 ((b : ℕ) : ℝ) hx₀, ← hst.framing_eq x 0 ((b : ℕ) : ℝ) hx₀]
  exact ⟨⟨c, hc, ev⟩, r, eν⟩

/-- Over heights where a family is vertical lines, its edge has their rows. -/
theorem toSimplex_isAlong {J : Set ℝ} (hJ : J ⊆ Ioo (-1) 2) {Q : PointConfig m}
    (hQ : Q.IsAlong J G s o) {x : Total 0 3 1} (hx : x.2.1 2 ∈ J) :
    (x ∈ hG.toSimplex.M ↔ x ∈ ((configSimplex Q).spatial fun _ : Fin 2 => 0).M) ∧
      (x ∈ hG.toSimplex.M → tangleRows hG.toSimplex x =
        tangleRows ((configSimplex Q).spatial fun _ : Fin 2 => 0) x) := by
  have hpt : ∀ i, (totalBox x).1 = Q.above i (height (totalBox x).1) ↔
      (x.2.1 0, x.2.1 1) = Q.point i := fun i => by
    refine ⟨fun h => ?_, fun h => PiLp.ext fun a => ?_⟩
    · have h1 := congrArg (fun w : EuclideanThree => w.ofLp) h
      simp only [PointConfig.above, ofLp_toBox_symm] at h1
      exact Prod.ext (congrFun h1 0) (congrFun h1 1)
    · simp only [PointConfig.above, ofLp_toBox_symm]
      fin_cases a
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
      · rfl
  have hiff : x ∈ hG.toSimplex.M ↔ x ∈ ((configSimplex Q).spatial fun _ : Fin 2 => 0).M := by
    rw [hG.mem_toSimplex, hQ.1 (totalBox x) hx]
    show _ ↔ Total.map _ x ∈ (configSimplex Q).M
    exact ⟨fun ⟨i, hi⟩ => mem_configSimplex.2 ⟨hJ hx, i, (hpt i).1 hi⟩,
      fun h => (mem_configSimplex.1 h).2.imp fun i hi => (hpt i).2 hi⟩
  refine ⟨hiff, fun h => ?_⟩
  have hy : totalBox x ∈ G := h
  obtain ⟨i, hi⟩ := (hQ.1 (totalBox x) hx).1 hy
  obtain ⟨hv, hν⟩ := hQ.2 _ hy hx i hi
  have h' := hiff.1 h
  rw [hG.tangleRows_toSimplex hy, tangleRows_spatial _ _ h',
    tangleRows_configSimplex (z := Total.map _ x) h' ((hpt i).1 hi), hv, hν, configRows,
    ofLp_toBox_symm]
  congr 1
  funext a
  fin_cases a <;> simp [ofLp_toBox_symm]

/-- The lines below and above the box give rest at both intervals of heights. -/
theorem toSimplex_mem_restedIntervals (h₀ : Q₀.IsAlong (Ioo (-1) 0) G s o)
    (h₁ : Q₁.IsAlong (Ioo 1 2) G s o) :
    hG.toSimplex ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋1⦌) := by
  have hcfg : ∀ {k : ℕ} (Q : PointConfig k) {H : Set ℝ}, H ⊆ Ioo (-1) 2 →
      IsRestedOn ((configSimplex Q).spatial fun _ : Fin 2 => 0) H := fun Q _ hH =>
    ((Q.stillMoves.isRestedOn_toSimplex_upright Q.isUpright_stillMoves hH).spatial _).spatial _
  have hlo : Ioo (-1 : ℝ) 0 ⊆ Ioo (-1) 2 := Ioo_subset_Ioo le_rfl (by norm_num)
  have hhi : Ioo (1 : ℝ) 2 ⊆ Ioo (-1) 2 := Ioo_subset_Ioo (by norm_num) le_rfl
  refine ⟨rfl, fun j => ?_⟩
  fin_cases j
  · have hH : Ioo ((endedGrid 2).a 0 default) ((endedGrid 2).b 0 default) = Ioo (-1 : ℝ) 0 := by
      simp [endedGrid]
    exact hH ▸ (hcfg Q₀ hlo).congr fun x hx => hG.toSimplex_isAlong hlo h₀ hx
  · have hH : Ioo ((endedGrid 2).a 1 default) ((endedGrid 2).b 1 default) = Ioo (1 : ℝ) 2 := by
      simp [endedGrid]
    exact hH ▸ (hcfg Q₁ hhi).congr fun x hx => hG.toSimplex_isAlong hhi h₁ hx

/-- The face at an end is the degenerate edge of the lines there. -/
theorem endedFace_toSimplex (j : Fin 2) {k : ℕ} {Q : PointConfig k}
    (hQ : Q.IsAlong (Ioo ((endedGrid 2).a j default) ((endedGrid 2).b j default)) G s o)
    (hε : hG.toSimplex ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋1⦌)) :
    (endedFace j).app _ ⟨hG.toSimplex.reindex (endedSelect (n := ⦋1⦌) OrderHom.id),
      reindex_endedSelect_mem _ hε⟩ = (Edge.id (configVertex j Q)).edge := by
  refine Subtype.ext ((endedFace_app_reindex j hε).trans ?_)
  rw [id_edge_val]
  show _ = ((configSimplex Q).reindex _).spatial _
  rw [OrientedTangSimplex.spatial_reindex]
  refine OrientedTangSimplex.reindex_congr _ (spatial_const_I (configSimplex_I Q)).symm fun x hx =>
    hG.toSimplex_isAlong (fun t ht => ?_) hQ ?_
  · fin_cases j <;> simp [endedGrid] at ht <;> constructor <;> linarith [ht.1, ht.2]
  · rw [hG.toSimplex_I] at hx
    exact height_mem_of_mem_reindex (g := endedSelect (endSelection j)) (fun _ => rfl) hx

end IsRawFamily

/-- A motion with fixed ends joins its ends. -/
theorem IsRawFamily.fibreStep_standardArrow {Q₀ : PointConfig m} {Q₁ : PointConfig n}
    (hG : IsRawFamily G s o) (h₀ : Q₀.IsAlong (Ioo (-1) 0) G s o)
    (h₁ : Q₁.IsAlong (Ioo 1 2) G s o) {p q : OrientedTangSimplex (fun _ => 1) 0}
    (hp : p ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌))
    (hq : q ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌))
    (ep : hG.toSimplex.spatial (fun _ : Fin 1 => 0) = p)
    (eq : hG.toSimplex.spatial (fun _ : Fin 1 => 1) = q) :
    FibreStep (endedFace 0) (endedFace 1) (standardArrow hp) (standardArrow hq) := by
  have hε := hG.toSimplex_mem_restedIntervals h₀ h₁
  obtain ⟨u, hu⟩ := exists_edge_endedModel hε (standardArrow hp) (standardArrow hq)
    (by rw [ep]) (by rw [eq])
  have hue : u.edge = (⟨hG.toSimplex.reindex (endedSelect (n := ⦋1⦌) OrderHom.id),
      reindex_endedSelect_mem _ hε⟩ : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋1⦌) :=
    Subtype.ext hu
  have key : ∀ (j : Fin 2) {k : ℕ} (Q : PointConfig k),
      Q.IsAlong (Ioo ((endedGrid 2).a j default) ((endedGrid 2).b j default)) G s o →
      (endedFace j).app _ u.edge = (Edge.id ((endedFace j).app _ (standardArrow hp))).edge := by
    intro j k Q hQ
    have h := (congrArg ((endedFace j).app _) hue).trans (hG.endedFace_toSimplex j hQ hε)
    have hv : (endedFace j).app _ (standardArrow hp) = configVertex j Q := by
      have := (u.map (endedFace j)).src_eq
      rw [Edge.map_edge, h] at this
      exact this.symm.trans (Edge.id _).src_eq
    rw [h, hv]
  refine ⟨u, key 0 Q₀ ?_, key 1 Q₁ ?_⟩
  · simpa [endedGrid] using h₀
  · simpa [endedGrid] using h₁

/-- An end of the edge of a family with fixed ends is at rest. -/
theorem IsRawFamily.spatial_mem_restedIntervals {Q₀ : PointConfig m} {Q₁ : PointConfig n}
    (hG : IsRawFamily G s o) (h₀ : Q₀.IsAlong (Ioo (-1) 0) G s o)
    (h₁ : Q₁.IsAlong (Ioo 1 2) G s o) (b : Fin 2) :
    hG.toSimplex.spatial (fun _ : Fin 1 => b) ∈
      (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌) :=
  (restedIntervals endedLevel endedGrid).map
    (SimplexCategory.mkHom (OrderHom.const (Fin 1) b)).op (hG.toSimplex_mem_restedIntervals h₀ h₁)

/-- **Vertices with one class are joined.** -/
theorem fibreJoined_of_isEndsClass (h₀ : Q₀.IsUnitLine) (h₁ : Q₁.IsUnitLine)
    {a a' : OrientedTangSimplex (fun _ => 1) 0}
    (ha : a ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌))
    (ha' : a' ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌))
    (hc : ∀ x ∈ a.M, IsCanonicalRows (tangleRows a x))
    (hc' : ∀ x ∈ a'.M, IsCanonicalRows (tangleRows a' x))
    {f : TangleB.FramedHom h₀.1.straightening.word h₁.1.straightening.word}
    (hf : IsEndsClass (chartFamily boxChart (a.spatial fun _ : Fin 2 => 0).M)
      (readTangent (a.spatial fun _ : Fin 2 => 0) boxChart)
      (readFraming (a.spatial fun _ : Fin 2 => 0) boxChart)
      h₀.1.straightening h₁.1.straightening 0 f)
    (hf' : IsEndsClass (chartFamily boxChart (a'.spatial fun _ : Fin 2 => 0).M)
      (readTangent (a'.spatial fun _ : Fin 2 => 0) boxChart)
      (readFraming (a'.spatial fun _ : Fin 2 => 0) boxChart)
      h₀.1.straightening h₁.1.straightening 0 f) :
    FibreJoined (endedFace 0) (endedFace 1) (standardArrow ha) (standardArrow ha') := by
  obtain ⟨μ, μ', ⟨G₁, s₁, o₁, g₁, b₁, t₁, p₁, q₁⟩, ⟨G₂, s₂, o₂, g₂, b₂, t₂, p₂, q₂⟩,
      ⟨G₃, s₃, o₃, g₃, b₃, t₃, p₃, q₃⟩⟩ :=
    exists_fixedEndsMotion h₀.1 h₁.1 (isStill_reading_spatial_const ha.1)
      (isStill_reading_spatial_const ha'.1) hf hf'
  have e₁ : g₁.toSimplex.spatial (fun _ : Fin 1 => 0) = a :=
    g₁.spatial_toSimplex_eq_vertex ha.1 hc 0 (by simpa using p₁)
  have e₃ : g₃.toSimplex.spatial (fun _ : Fin 1 => 0) = a' :=
    g₃.spatial_toSimplex_eq_vertex ha'.1 hc' 0 (by simpa using p₃)
  have e₁₂ : g₂.toSimplex.spatial (fun _ : Fin 1 => 0) = g₁.toSimplex.spatial fun _ : Fin 1 => 1 :=
    g₂.spatial_toSimplex_congr g₁ 0 1 (by simpa using p₂.trans q₁.symm)
  have e₂₃ : g₂.toSimplex.spatial (fun _ : Fin 1 => 1) = g₃.toSimplex.spatial fun _ : Fin 1 => 1 :=
    g₂.spatial_toSimplex_congr g₃ 1 1 (by simpa using q₂.trans q₃.symm)
  have hm₁ := g₁.spatial_mem_restedIntervals b₁ t₁ 1
  have hm₃ := g₃.spatial_mem_restedIntervals b₃ t₃ 1
  exact .trans _ (standardArrow hm₁) _ (.rel _ _ (g₁.fibreStep_standardArrow b₁ t₁ ha hm₁ e₁ rfl))
    (.trans _ (standardArrow hm₃) _
      (.rel _ _ (g₂.fibreStep_standardArrow b₂ t₂ hm₁ hm₃ e₁₂ e₂₃))
      (.symm _ _ (.rel _ _ (g₃.fibreStep_standardArrow b₃ t₃ ha' hm₃ e₃ rfl))))

end HigherFusion.Ribbon

end

import Canon.HigherFusion.Ribbon.Proofs.EndedFaces
import Canon.Lemmas.HigherFusion.Ribbon.LineEnds

/-!
# Vertices of a face are configurations

A vertex at rest of a face of the model between two configurations is the vertical lines over its
configuration, and moving points that stand over the heights give edges of the face.  Over unit
speeds on the middle line the configuration is read back as it is.

## Main definitions

* `HigherFusion.Ribbon.PointConfig.stillMoves`, `HigherFusion.Ribbon.EndMoves.configAt`: standing
  points and the configuration of moving points at a parameter.
* `HigherFusion.Ribbon.configSimplex P`: the vertical lines over a configuration.
* `HigherFusion.Ribbon.configVertex j P`: the same as a vertex of the face at the end `j`.

## Main results

* `HigherFusion.Ribbon.nonempty_edge_configVertex`: moving points give edges.
* `HigherFusion.Ribbon.exists_eq_configVertex`: every vertex of a face is vertical lines over its
  configuration.
* `HigherFusion.Ribbon.hasConfig_configVertex_line`: over unit speeds on the middle line the
  configuration is read back.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherCat
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

attribute [local instance] inhabitedExtSimplexZero

variable {m : ℕ}

/-- Points that stand still. -/
def PointConfig.stillMoves (P : PointConfig m) : EndMoves m where
  point i _ := P.point i
  frame i _ := P.frame i
  speed i _ := P.speed i
  point_contDiff _ := contDiff_const
  frame_continuous _ := continuous_const
  speed_continuous _ := continuous_const
  frame_ne i _ := P.frame_ne i
  speed_ne i _ := P.speed_ne i
  point_injective _ := P.point_injective
  point_mem i _ := P.point_mem i

/-- The configuration of moving points at the height zero and a parameter. -/
def EndMoves.configAt (Γ : EndMoves m) (u : ℝ) : PointConfig m where
  point i := Γ.point i (0, u)
  frame i := Γ.frame i (0, u)
  speed i := Γ.speed i u
  point_injective := Γ.point_injective (0, u)
  point_mem i := Γ.point_mem i (0, u)
  frame_ne i := Γ.frame_ne i (0, u)
  speed_ne i := Γ.speed_ne i u

/-- The moving points stand over the heights. -/
def EndMoves.IsUpright (Γ : EndMoves m) : Prop :=
  ∀ i h u, Γ.point i (h, u) = Γ.point i (0, u) ∧ Γ.frame i (h, u) = Γ.frame i (0, u)

/-- Standing points stand over the heights. -/
theorem PointConfig.isUpright_stillMoves (P : PointConfig m) : P.stillMoves.IsUpright :=
  fun _ _ _ => ⟨rfl, rfl⟩

/-- The rows of a vertical line. -/
def configRows (P : PointConfig m) (i : Fin m) : Fin 2 → Fin 3 → ℝ :=
  canonicalRows ![0, 0, P.speed i] ![(P.frame i).1, (P.frame i).2, 0]

/-- The rows of a vertical line have no vertical component. -/
theorem configRows_two (P : PointConfig m) (i : Fin m) (j : Fin 2) : configRows P i j 2 = 0 := by
  have h := canonicalRows_dot_direction (w := ![0, 0, P.speed i])
    (n := ![(P.frame i).1, (P.frame i).2, 0]) j
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, zero_add] at h
  exact (mul_eq_zero.1 h).resolve_right (P.speed_ne i)

/-- The components of a vector given in the box. -/
theorem ofLp_toBox_symm (a b c : ℝ) : (toBox.symm (a, b, c)).ofLp = ![a, b, c] := rfl

namespace EndMoves

variable (Γ : EndMoves m) (hΓ : Γ.IsUpright)
include hΓ

/-- The points of the edge of upright moving points. -/
theorem mem_toSimplex_upright {x : Total 0 3 1} :
    x ∈ Γ.isRawFamily.toSimplex.M ↔
      x.2.1 2 ∈ Ioo (-1 : ℝ) 2 ∧ ∃ i, (x.2.1 0, x.2.1 1) = Γ.point i (0, x.2.2.1 1) := by
  rw [IsRawFamily.mem_toSimplex]
  refine and_congr Iff.rfl (exists_congr fun i => ?_)
  have hp := (hΓ i (height (totalBox x).1) (totalBox x).2).1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg (fun y : EuclideanThree × ℝ => y.1.ofLp) h
    simp only [EndMoves.lift, ofLp_toBox_symm, hp] at h1
    exact Prod.ext (congrFun h1 0) (congrFun h1 1)
  · refine Prod.ext (PiLp.ext fun a => ?_) rfl
    simp only [EndMoves.lift, ofLp_toBox_symm, hp]
    fin_cases a
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
    · rfl

/-- The rows of the edge of upright moving points. -/
theorem tangleRows_toSimplex_upright {x : Total 0 3 1} (hx : x ∈ Γ.isRawFamily.toSimplex.M)
    {i : Fin m} (hi : (x.2.1 0, x.2.1 1) = Γ.point i (0, x.2.2.1 1)) :
    tangleRows Γ.isRawFamily.toSimplex x = configRows (Γ.configAt (x.2.2.1 1)) i := by
  have hp := fun h => (hΓ i h (totalBox x).2)
  have hl : totalBox x = Γ.lift i (height (totalBox x).1, (totalBox x).2) := by
    refine Prod.ext (PiLp.ext fun a => ?_) rfl
    simp only [EndMoves.lift, ofLp_toBox_symm, (hp (height (totalBox x).1)).1]
    fin_cases a
    · exact congrArg Prod.fst hi
    · exact congrArg Prod.snd hi
    · rfl
  rw [Γ.isRawFamily.tangleRows_toSimplex hx, hl, EndMoves.field_lift, EndMoves.field_lift,
    EndMoves.velocity_of_const (c := Γ.point i (0, (totalBox x).2)) (fun h => (hp h).1),
    EndMoves.normalVector, (hp (height (totalBox x).1)).2, configRows, ofLp_toBox_symm]
  congr 1
  funext a
  fin_cases a
  all_goals simp [EndMoves.configAt, ofLp_toBox_symm]
  rfl

/-- The edge of upright moving points rests on all heights. -/
theorem isRestedOn_toSimplex_upright {H : Set ℝ} (hH : H ⊆ Ioo (-1) 2) :
    IsRestedOn Γ.isRawFamily.toSimplex H := by
  intro x hx _
  obtain ⟨-, i, hi⟩ := (Γ.mem_toSimplex_upright hΓ).1 hx
  have hr := Γ.tangleRows_toSimplex_upright hΓ hx hi
  refine ⟨?_, funext fun j => ?_, fun t ht => ?_⟩
  · rw [Γ.isRawFamily.tangleRows_toSimplex hx]
    exact isCanonicalRows_canonicalRows (Γ.isRawFamily.cross_fields_ne hx)
  · show tangleRows Γ.isRawFamily.toSimplex x j 2 = 0
    rw [hr]
    exact configRows_two _ _ _
  · have hxy : ((setHeight x t).2.1 0, (setHeight x t).2.1 1) = (x.2.1 0, x.2.1 1) :=
      Prod.ext (Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide) t x.2.1)
        (Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide) t x.2.1)
    have hm : setHeight x t ∈ Γ.isRawFamily.toSimplex.M :=
      (Γ.mem_toSimplex_upright hΓ).2 ⟨by rw [setHeight_height]; exact hH ht, i, hxy.trans hi⟩
    refine ⟨hm, ContinuousLinearMap.ext fun w => funext fun j => ?_⟩
    rw [← tangleRows_dotProduct, ← tangleRows_dotProduct, hr,
      Γ.tangleRows_toSimplex_upright hΓ hm (hxy.trans hi)]
    rfl

/-- The edge of upright moving points is at rest. -/
theorem toSimplex_mem_restedIntervals :
    Γ.isRawFamily.toSimplex ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋1⦌) :=
  ⟨rfl, fun j => Γ.isRestedOn_toSimplex_upright hΓ (by
    fin_cases j <;> (simp [endedGrid]; apply Ioo_subset_Ioo <;> norm_num))⟩

/-- The points of an end of the edge. -/
theorem mem_spatial_upright (b : Fin 2) {z : Total 0 3 0} :
    z ∈ (Γ.isRawFamily.toSimplex.spatial fun _ : Fin 1 => b).M ↔
      z.2.1 2 ∈ Ioo (-1 : ℝ) 2 ∧ ∃ i, (z.2.1 0, z.2.1 1) = Γ.point i (0, ((b : ℕ) : ℝ)) := by
  refine (Γ.mem_toSimplex_upright hΓ (x := Total.map _ z)).trans ?_
  rw [show (Total.map (fun _ : Fin 1 => b) z).2.2.1 1 = ((b : ℕ) : ℝ) from
    congrArg Prod.snd (map_const_totalBox b z)]
  rfl

/-- The rows of an end of the edge. -/
theorem tangleRows_spatial_upright (b : Fin 2) {z : Total 0 3 0}
    (hz : z ∈ (Γ.isRawFamily.toSimplex.spatial fun _ : Fin 1 => b).M) {i : Fin m}
    (hi : (z.2.1 0, z.2.1 1) = Γ.point i (0, ((b : ℕ) : ℝ))) :
    tangleRows (Γ.isRawFamily.toSimplex.spatial fun _ : Fin 1 => b) z =
      configRows (Γ.configAt ((b : ℕ) : ℝ)) i := by
  have hu : (Total.map (fun _ : Fin 1 => b) z).2.2.1 1 = ((b : ℕ) : ℝ) :=
    congrArg Prod.snd (map_const_totalBox b z)
  rw [tangleRows_spatial _ _ hz,
    Γ.tangleRows_toSimplex_upright hΓ (x := Total.map _ z) hz (i := i) (by rw [hu]; exact hi), hu]

end EndMoves

/-- The vertical lines over a configuration, with standard intervals. -/
def configSimplex (P : PointConfig m) : OrientedTangSimplex (fun _ => 1) 0 :=
  P.stillMoves.isRawFamily.toSimplex.spatial fun _ : Fin 1 => 0

/-- The vertical lines over a configuration are at rest. -/
theorem configSimplex_mem (P : PointConfig m) :
    configSimplex P ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌) :=
  (restedIntervals endedLevel endedGrid).map
    (SimplexCategory.mkHom (OrderHom.const (Fin 1) (0 : Fin 2))).op
    (P.stillMoves.toSimplex_mem_restedIntervals P.isUpright_stillMoves)

/-- Their intervals. -/
theorem configSimplex_I (P : PointConfig m) : (configSimplex P).I = constGrid endedGrid 0 :=
  constGrid_spatial endedGrid _

/-- Their points. -/
theorem mem_configSimplex {P : PointConfig m} {z : Total 0 3 0} :
    z ∈ (configSimplex P).M ↔
      z.2.1 2 ∈ Ioo (-1 : ℝ) 2 ∧ ∃ i, (z.2.1 0, z.2.1 1) = P.point i :=
  P.stillMoves.mem_spatial_upright P.isUpright_stillMoves 0

/-- Their rows. -/
theorem tangleRows_configSimplex {P : PointConfig m} {z : Total 0 3 0}
    (hz : z ∈ (configSimplex P).M) {i : Fin m} (hi : (z.2.1 0, z.2.1 1) = P.point i) :
    tangleRows (configSimplex P) z = configRows P i :=
  P.stillMoves.tangleRows_spatial_upright P.isUpright_stillMoves 0 hz hi

/-- Configurations with the same points, framings and signs have the same vertical lines. -/
theorem configSimplex_congr {P Q : PointConfig m} (hp : P.point = Q.point)
    (hf : P.frame = Q.frame) (hs : ∀ i, 0 < P.speed i * Q.speed i) :
    configSimplex P = configSimplex Q := by
  refine OrientedTangSimplex.eq_of_rows ((configSimplex_I P).trans (configSimplex_I Q).symm)
    (fun z => by rw [mem_configSimplex, mem_configSimplex, hp]) fun z hz => ?_
  obtain ⟨hh, i, hi⟩ := mem_configSimplex.1 hz
  have hi' : (z.2.1 0, z.2.1 1) = Q.point i := hp ▸ hi
  rw [tangleRows_configSimplex hz hi,
    tangleRows_configSimplex (mem_configSimplex.2 ⟨hh, i, hi'⟩) hi', configRows, configRows, hf]
  have e : ![0, 0, Q.speed i] = (Q.speed i / P.speed i) • ![0, 0, P.speed i] := by
    simp [div_mul_cancel₀ _ (P.speed_ne i)]
  have hc : 0 < Q.speed i / P.speed i := div_pos_iff.2 (by
    rcases mul_pos_iff.1 (hs i) with h | h
    exacts [.inl ⟨h.2, h.1⟩, .inr ⟨h.2, h.1⟩])
  conv_rhs => rw [e, ← add_zero ![(Q.frame i).1, (Q.frame i).2, 0],
    ← zero_smul ℝ ![0, 0, P.speed i]]
  exact (canonicalRows_smul_add hc 0).symm

/-- An end of the edge of upright moving points is the vertical lines over their configuration. -/
theorem EndMoves.spatial_toSimplex_upright (Γ : EndMoves m) (hΓ : Γ.IsUpright) (b : Fin 2) :
    Γ.isRawFamily.toSimplex.spatial (fun _ : Fin 1 => b) =
      configSimplex (Γ.configAt ((b : ℕ) : ℝ)) := by
  refine OrientedTangSimplex.eq_of_rows
    ((constGrid_spatial endedGrid _).trans (configSimplex_I _).symm)
    (fun z => (Γ.mem_spatial_upright hΓ b).trans
      (mem_configSimplex (P := Γ.configAt ((b : ℕ) : ℝ)) (z := z)).symm) fun z hz => ?_
  obtain ⟨hh, i, hi⟩ := (Γ.mem_spatial_upright hΓ b).1 hz
  rw [Γ.tangleRows_spatial_upright hΓ b hz hi,
    tangleRows_configSimplex (mem_configSimplex.2 ⟨hh, i, hi⟩) hi]

/-- The vertical lines over a configuration as a vertex of the face at the end `j`. -/
def configVertex (j : Fin 2) (P : PointConfig m) :
    (endedModel ⦋0⦌ (endSelection j) : SSet.{0}) _⦋0⦌ :=
  ⟨(configSimplex P).reindex (endedSelect (endSelection j)),
    reindex_endedSelect_mem _ (configSimplex_mem P)⟩

/-- **Moving points give edges.** -/
theorem nonempty_edge_configVertex (j : Fin 2) (Γ : EndMoves m) (hΓ : Γ.IsUpright) :
    Nonempty (SSet.Edge (configVertex j (Γ.configAt 0)) (configVertex j (Γ.configAt 1))) := by
  have hmem := Γ.toSimplex_mem_restedIntervals hΓ
  have hend : ∀ b : Fin 2, ∀ u : ℝ, u = ((b : ℕ) : ℝ) →
      (Γ.isRawFamily.toSimplex.spatial fun _ : Fin 1 => b) = configSimplex (Γ.configAt u) :=
    fun b u hu => hu ▸ Γ.spatial_toSimplex_upright hΓ b
  refine ⟨SSet.Edge.mk ⟨_, reindex_endedSelect_mem (endSelection j) hmem⟩ (Subtype.ext ?_)
    (Subtype.ext ?_)⟩
  · refine Eq.trans ?_ (congrArg (OrientedTangSimplex.reindex (endedSelect (endSelection j)))
      (hend 0 0 (by simp)))
    refine (OrientedTangSimplex.spatial_reindex (SimplexCategory.δ (1 : Fin 2)).toOrderHom
      (endedSelect (endSelection j)) Γ.isRawFamily.toSimplex).trans ?_
    exact congrArg (fun f : Fin 1 → Fin 2 => OrientedTangSimplex.reindex _
      (OrientedTangSimplex.spatial f Γ.isRawFamily.toSimplex)) (funext fun i => by fin_cases i; rfl)
  · refine Eq.trans ?_ (congrArg (OrientedTangSimplex.reindex (endedSelect (endSelection j)))
      (hend 1 1 (by simp)))
    refine (OrientedTangSimplex.spatial_reindex (SimplexCategory.δ (0 : Fin 2)).toOrderHom
      (endedSelect (endSelection j)) Γ.isRawFamily.toSimplex).trans ?_
    exact congrArg (fun f : Fin 1 → Fin 2 => OrientedTangSimplex.reindex _
      (OrientedTangSimplex.spatial f Γ.isRawFamily.toSimplex)) (funext fun i => by fin_cases i; rfl)

/-- The boxes of the grid of a face. -/
theorem mem_boxFamily_endSelection (j : Fin 2) {q : (Fin 3 → ℝ) × ExtSimplex 0} :
    q ∈ boxFamily (constGrid (selectedGrid (endSelection j)) 0) ↔
      q.1 0 ∈ Ioo (-1 : ℝ) 2 ∧ q.1 1 ∈ Ioo (-2 : ℝ) 2 ∧
        q.1 2 ∈ Ioo ((endedGrid 2).a j default) ((endedGrid 2).b j default) := by
  rw [mem_boxFamily_constGrid, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp [selectedGrid, endedSelect, IntSimplex.reindex, endedGrid]
  rfl

/-- The vertical lines in a face have the grid of the face. -/
theorem reindex_configSimplex_I (j : Fin 2) (P : PointConfig m) :
    (fun i => ((configSimplex P).I i).reindex (endedSelect (endSelection j) i)) =
      constGrid (selectedGrid (endSelection j)) 0 := by
  rw [configSimplex_I]
  rfl

/-- Waiting in a face reads the two horizontal coordinates as they are, at the middle height. -/
theorem boxTotal_restAt_endSelection (j : Fin 2) (y : EuclideanThree × ℝ) :
    boxTotal (restAt (constGrid (selectedGrid (endSelection j)) 0) (ExtSimplex.vertex 0) 0) y =
        (0, ![y.1 0, y.1 1, endMiddle j], ExtSimplex.vertex 0) ∧
      ∀ i, pathFactor (restAt (constGrid (selectedGrid (endSelection j)) 0) (ExtSimplex.vertex 0) 0)
        y i = ![1, 1, 0] i := by
  set G := constGrid (selectedGrid (endSelection j)) 0
  have hg : ∀ p, (G 0).a 0 p = -1 ∧ (G 0).a (Fin.last _) p = 1 ∧ (G 0).b 0 p = 0 ∧
      (G 1).a (Fin.last _) p = 1 ∧ (G 1).b 0 p = -1 ∧
      (G 2).a 0 p + (G 2).b 0 p = 2 * endMiddle j := fun p => by
    simp only [G, constGrid_a, constGrid_b]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (endedGrid 0).a 0 default = -1
      simp [endedGrid]
    · show (endedGrid 0).a 1 default = 1
      simp [endedGrid]
    · show (endedGrid 0).b 0 default = 0
      simp [endedGrid]
    · show (endedGrid 1).a 1 default = 1
      simp [endedGrid]
    · show (endedGrid 1).b 0 default = -1
      simp [endedGrid]
    · show (endedGrid 2).a j default + (endedGrid 2).b j default = _
      fin_cases j
      all_goals simp [endedGrid, endMiddle]
      norm_num
  obtain ⟨-, h01, h02, h11, h12, h2⟩ := hg (ExtSimplex.vertex 0)
  have hs₀ : frameShift (G 0) (ExtSimplex.vertex 0) = 0 := by
    rw [frameShift, h01, h02, Real.smoothTransition.one_of_one_le (by norm_num), sub_self, zero_mul]
  have hs₁ : frameShift (G 1) (ExtSimplex.vertex 0) = 0 := by
    rw [frameShift, h11, h12, Real.smoothTransition.one_of_one_le (by norm_num), sub_self, zero_mul]
  have hl₀ : frameLeft (G 0) (ExtSimplex.vertex 0) = 0 ∧
      frameWidth (G 0) (ExtSimplex.vertex 0) = 1 := by
    simp only [frameLeft, frameWidth, hs₀, h01, h02]
    norm_num
  have hl₁ : frameLeft (G 1) (ExtSimplex.vertex 0) = -1 ∧
      frameWidth (G 1) (ExtSimplex.vertex 0) = 2 := by
    simp only [frameLeft, frameWidth, hs₁, h11, h12]
    norm_num
  refine ⟨Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl), fun i => ?_⟩
  · fin_cases i
    · show frameLeft (G 0) _ + frameWidth (G 0) _ * y.1 0 = y.1 0
      rw [hl₀.1, hl₀.2]
      ring
    · show frameLeft (G 1) _ + frameWidth (G 1) _ * ((y.1 1 + 1) / 2) = y.1 1
      rw [hl₁.1, hl₁.2]
      ring
    · show ((G 2).a 0 _ + (G 2).b 0 _) / 2 = endMiddle j
      rw [h2]
      ring
  · fin_cases i
    · show frameWidth (G 0) _ = 1
      exact hl₀.2
    · show frameWidth (G 1) _ / 2 = 1
      rw [hl₁.2]
      norm_num
    · rfl

/-- **Every vertex of a face is vertical lines** over its configuration. -/
theorem exists_eq_configVertex (j : Fin 2)
    (x : (endedModel ⦋0⦌ (endSelection j) : SSet.{0}) _⦋0⦌) :
    ∃ (n : ℕ) (P : PointConfig n), x = configVertex j P := by
  let σ : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0 := x.1
  obtain ⟨n, P, hP⟩ := exists_hasConfig σ (ExtSimplex.vertex 0) 0
  refine ⟨n, P, Subtype.ext ?_⟩
  obtain ⟨hI, hrest⟩ : σ.I = constGrid (selectedGrid (endSelection j)) 0 ∧ ∀ i, IsRestedOn σ
      (Ioo ((selectedGrid (endSelection j) 2).a i default)
        ((selectedGrid (endSelection j) 2).b i default)) := x.2
  set D := restAt σ.I (ExtSimplex.vertex 0) 0 with hD
  set H := Ioo ((endedGrid 2).a j default) ((endedGrid 2).b j default) with hH
  have hr : IsRestedOn σ H := hrest 0
  have hc : endMiddle j ∈ H := by
    fin_cases j <;> simp [hH, endMiddle, endedGrid] <;> norm_num
  have hH2 : H ⊆ Ioo (-1 : ℝ) 2 := by
    fin_cases j <;> simp [hH, endedGrid] <;> apply Ioo_subset_Ioo <;> norm_num
  have hP' : P.IsAlong (Ioo (-1) 2) (chartFamily D σ.M) (readTangent σ D) (readFraming σ D) := hP
  have hbox : ∀ z : Total 0 3 0, z ∈ σ.M → z.2.1 2 ∈ H := fun z hz => by
    have h := σ.subset_box _ hz
    rw [hI] at h
    exact ((mem_boxFamily_endSelection j).1 h).2.2
  have htot : ∀ z : Total 0 3 0,
      boxTotal D (WithLp.toLp 2 z.2.1, 0) = setHeight z (endMiddle j) := fun z => by
    rw [hD, hI, (boxTotal_restAt_endSelection j _).1]
    refine Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun a => ?_) (Subsingleton.elim _ _))
    fin_cases a <;> simp [setHeight]
  -- a point of the vertex is over a point of the configuration
  have hmem : ∀ z : Total 0 3 0, z.2.1 2 ∈ H → (z ∈ σ.M ↔ ∃ i, (z.2.1 0, z.2.1 1) = P.point i) := by
    intro z hz
    have e : z ∈ σ.M ↔ (WithLp.toLp 2 z.2.1, (0 : ℝ)) ∈ chartFamily D σ.M := by
      have hzh : height (WithLp.toLp 2 z.2.1 : EuclideanThree) = z.2.1 2 := rfl
      refine Iff.trans ?_ (and_iff_left
        (show height (WithLp.toLp 2 z.2.1 : EuclideanThree) ∈ Ioo (-1 : ℝ) 2 by
          rw [hzh]; exact hH2 hz)).symm
      rw [htot]
      refine ⟨fun h => ((hr z h hz).2.2 _ hc).1, fun h => ?_⟩
      have h' := ((hr _ h (by rw [setHeight_height]; exact hc)).2.2 _ hz).1
      rwa [setHeight_setHeight, setHeight_self] at h'
    rw [e, hP'.1 _ (show height (WithLp.toLp 2 z.2.1 : EuclideanThree) ∈ Ioo (-1 : ℝ) 2 from
      hH2 (show z.2.1 2 ∈ H from hz))]
    refine exists_congr fun i => ⟨fun h => ?_, fun h => PiLp.ext fun a => ?_⟩
    · have h1 := congrArg (fun w : EuclideanThree => w.ofLp) h
      simp only [PointConfig.above, ofLp_toBox_symm] at h1
      exact Prod.ext (congrFun h1 0) (congrFun h1 1)
    · simp only [PointConfig.above, ofLp_toBox_symm]
      fin_cases a
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
      · rfl
  refine OrientedTangSimplex.eq_of_rows (hI.trans (reindex_configSimplex_I j P).symm)
    (fun z => ?_) fun z hz => ?_
  · refine ⟨fun hz => ?_, fun hz => ?_⟩
    · refine ⟨mem_configSimplex.2 ⟨hH2 (hbox z hz), (hmem z (hbox z hz)).1 hz⟩, ?_⟩
      have h := σ.subset_box _ hz
      rw [hI, ← reindex_configSimplex_I j P] at h
      exact h
    · obtain ⟨hh, hb⟩ := hz
      rw [mem_preimage, reindex_configSimplex_I j P] at hb
      exact (hmem z ((mem_boxFamily_endSelection j).1 hb).2.2).2 (mem_configSimplex.1 hh).2
  · obtain ⟨i, hi⟩ := (hmem z (hbox z hz)).1 hz
    have hzc : z ∈ (configSimplex P).M := mem_configSimplex.2 ⟨hH2 (hbox z hz), i, hi⟩
    have hw : setHeight z (endMiddle j) ∈ σ.M := ((hr z hz (hbox z hz)).2.2 _ hc).1
    have hwH : (setHeight z (endMiddle j)).2.1 2 ∈ H := by rwa [setHeight_height]
    have hrw : tangleRows σ (setHeight z (endMiddle j)) = tangleRows σ z := funext fun a =>
      funext fun b => congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ => L (Pi.single b 1) a)
        ((hr z hz (hbox z hz)).2.2 _ hc).2
    set y : EuclideanThree × ℝ := (WithLp.toLp 2 z.2.1, 0) with hy'
    have hy : y ∈ chartFamily D σ.M := ⟨by rw [hy', htot]; exact hw, hH2 (hbox z hz)⟩
    have hyi : y.1 = P.above i (height y.1) := PiLp.ext fun a => by
      simp only [PointConfig.above, ofLp_toBox_symm]
      fin_cases a
      · exact congrArg Prod.fst hi
      · exact congrArg Prod.snd hi
      · rfl
    obtain ⟨hv, hν⟩ := hP'.2 y hy (hH2 (hbox z hz)) i hyi
    have hfac : ∀ a, pathFactor D y a = ![1, 1, 0] a := by
      rw [hD, hI]
      exact (boxTotal_restAt_endSelection j y).2
    have hrow : chartRow D (tangleRows σ) y = tangleRows σ z := by
      funext a b
      rw [chartRow, hfac, hy', htot, hrw]
      fin_cases b
      · simp
      · simp
      · simp [hr.rows_two hz (hbox z hz) a]
    refine Eq.trans ?_ (tangleRows_configSimplex hzc hi).symm |>.trans
      (tangleRows_reindex _ _ ?_).symm
    · rw [configRows, ← hrow, ← (isNormalRows_tangleRows σ).canonicalRows_fields
        (isReading_restAt σ.I _ 0).toIsPathChart rfl hy
        (hrow ▸ (hr z hz (hbox z hz)).1) (by simp [restAt]) (by simp [restAt])
        (fun a => by constructor <;> simp [restAt])]
      rw [show rowTangent D σ.toPBordSimplex (tangleRows σ) y = readTangent σ D y from rfl,
        show rowFraming D (tangleRows σ) y = readFraming σ D y from rfl, hv, hν, ofLp_toBox_symm]
      congr 1
      funext a
      fin_cases a <;> simp [ofLp_toBox_symm]
    · refine ⟨hzc, ?_⟩
      have h := σ.subset_box _ hz
      rw [hI, ← reindex_configSimplex_I j P] at h
      exact h

/-- **Unit speeds on the middle line are read back.** -/
theorem hasConfig_configVertex_line (j : Fin 2) {Q : PointConfig m} (hQ : Q.IsLine)
    (hs : ∀ i, Q.speed i = 1 ∨ Q.speed i = -1) :
    HasConfig (k := columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) (configVertex j Q).1 (ExtSimplex.vertex 0) 0 Q := by
  set σ : OrientedTangSimplex (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌) 0 := (configVertex j Q).1
  show Q.IsAlong (Ioo (-1) 2) (chartFamily (restAt σ.I (ExtSimplex.vertex 0) 0) σ.M)
    (readTangent σ (restAt σ.I (ExtSimplex.vertex 0) 0))
    (readFraming σ (restAt σ.I (ExtSimplex.vertex 0) 0))
  have hI : σ.I = constGrid (selectedGrid (endSelection j)) 0 := (configVertex j Q).2.1
  set D := restAt σ.I (ExtSimplex.vertex 0) 0 with hD
  have htot : ∀ y : EuclideanThree × ℝ,
      boxTotal D y = (0, ![y.1 0, y.1 1, endMiddle j], ExtSimplex.vertex 0) ∧
        ∀ a, pathFactor D y a = ![1, 1, 0] a := by
    rw [hD, hI]
    exact boxTotal_restAt_endSelection j
  have hc : endMiddle j ∈ Ioo ((endedGrid 2).a j default) ((endedGrid 2).b j default) ∧
      endMiddle j ∈ Ioo (-1 : ℝ) 2 := by
    fin_cases j <;> simp [endMiddle, endedGrid] <;> norm_num
  have hmem : ∀ y : EuclideanThree × ℝ, height y.1 ∈ Ioo (-1 : ℝ) 2 →
      (y ∈ chartFamily D σ.M ↔ ∃ i, y.1 = Q.above i (height y.1)) := fun y hy => by
    refine (and_iff_left hy).trans ?_
    rw [(htot y).1]
    show _ ∈ ((configSimplex Q).reindex (endedSelect (endSelection j))).M ↔ _
    refine ⟨fun h => ?_, fun ⟨i, hi⟩ => ?_⟩
    · obtain ⟨i, hi⟩ := (mem_configSimplex.1 h.1).2
      refine ⟨i, PiLp.ext fun a => ?_⟩
      simp only [PointConfig.above, ofLp_toBox_symm]
      fin_cases a
      · exact congrArg Prod.fst hi
      · exact congrArg Prod.snd hi
      · rfl
    · have h1 := congrArg (fun w : EuclideanThree => w.ofLp) hi
      simp only [PointConfig.above, ofLp_toBox_symm] at h1
      have e0 : y.1 0 = (Q.point i).1 := congrFun h1 0
      have e1 : y.1 1 = (Q.point i).2 := congrFun h1 1
      refine ⟨mem_configSimplex.2 ⟨hc.2, i, Prod.ext e0 e1⟩, ?_⟩
      rw [mem_preimage, reindex_configSimplex_I j Q]
      refine (mem_boxFamily_endSelection j).2 ⟨?_, ?_, hc.1⟩
      · show y.1 0 ∈ _
        rw [e0]
        exact Ioo_subset_Ioo (by norm_num) (by norm_num) (Q.point_mem i).1
      · show y.1 1 ∈ _
        rw [e1]
        exact Ioo_subset_Ioo (by norm_num) (by norm_num) (Q.point_mem i).2
  refine ⟨hmem, fun y hy hh i hi => ?_⟩
  have hrD := isReading_restAt σ.I (ExtSimplex.vertex 0) (0 : Fin (columnLevel ⦋1⦌ ⦋1⦌ ⦋0⦌ 2 + 1))
  have hr := isNormalRows_tangleRows σ
  -- the rows of a unit vertical line with the standard framing
  have hrow : chartRow D (tangleRows σ) y = ![![Q.speed i, 0, 0], ![0, 1, 0]] := by
    have hw : boxTotal D y ∈ σ.M := hy.1
    have h1 := congrArg (fun w : EuclideanThree => w.ofLp) hi
    simp only [PointConfig.above, ofLp_toBox_symm] at h1
    have hrows : tangleRows σ (boxTotal D y) = configRows Q i := by
      refine (tangleRows_reindex (endedSelect (endSelection j)) (configSimplex Q)
        (show boxTotal D y ∈ ((configSimplex Q).reindex _).M from hw)).trans ?_
      refine tangleRows_configSimplex hw.1 ?_
      rw [(htot y).1]
      exact Prod.ext (congrFun h1 0) (congrFun h1 1)
    funext a b
    rw [chartRow, hrows, (htot y).2, configRows, (hQ i).2]
    rcases hs i with e | e <;> rw [e] <;> fin_cases a <;> fin_cases b <;>
      simp [canonicalRows, cross_apply, dotProduct, Fin.sum_univ_three]
  have hsq : Q.speed i * Q.speed i = 1 := by rcases hs i with e | e <;> simp [e]
  constructor
  · obtain ⟨ht, hone⟩ := (hrD.toIsPathChart.isCurveFamily rfl).unitTangent_spec
      (hr.orientsFibres hrD.toIsPathChart rfl) hy
    set v := readTangent σ D y
    have hph : paramHeight (v, (0 : ℝ)) = v 2 • ((0, 1) : ℝ × ℝ) := by simp [paramHeight_apply]
    have h0 : ∀ a, chartRow D (tangleRows σ) y a ⬝ᵥ v.ofLp = 0 :=
      hr.rows_eq_zero hrD.toIsPathChart rfl hy ht
        (by simp [restAt]) (.inl (by simp [restAt]))
        fun a => ⟨by simp [restAt], by simp [restAt]⟩
    have c0 := h0 0
    have c1 := h0 1
    have c2 : rowCovector D (tangleRows σ) y v = 1 := hone
    rw [rowCovector, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, hrow] at c2
    rw [hrow] at c0 c1
    simp [dotProduct, Fin.sum_univ_three, cross_apply, Q.speed_ne i] at c0 c1 c2
    refine PiLp.ext fun a => ?_
    fin_cases a <;> simp [ofLp_toBox_symm]
    · exact c0
    · exact c1
    · calc v.ofLp 2 = v.ofLp 2 * (Q.speed i * Q.speed i) := by rw [hsq, mul_one]
        _ = Q.speed i := by linear_combination Q.speed i * c2
  · rw [(hQ i).2]
    refine PiLp.ext fun a => ?_
    simp only [readFraming, rowFraming, hrow]
    fin_cases a <;> simp [ofLp_toBox_symm, cross_apply, dotProduct, Fin.sum_univ_three, hsq]

end HigherFusion.Ribbon

end

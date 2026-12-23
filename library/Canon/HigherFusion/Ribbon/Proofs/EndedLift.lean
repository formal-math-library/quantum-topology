import Canon.HigherFusion.Ribbon.Proofs.EndedReading
import Canon.HigherFusion.Ribbon.Proofs.Sweeps

/-!
# Lifting motions of one end

A vertex between two configurations with standard intervals, at rest on a band at one end, and an
edge of configurations at that end that starts or ends at the end of the vertex, give an edge from
the vertex: next to that end the family follows the edge, through a parameter that moves with the
height, and above it is the vertex.  So its face at that end is the given edge and the face at the
other end does not change.

## Main definitions

* `HigherFusion.Ribbon.waitChart c φ`: the path that waits at a height while the parameter moves.

## Main results

* `HigherFusion.Ribbon.exists_edge_lift`: the lift.
* `HigherFusion.Ribbon.exists_edge_canonical`: two edges with degenerate faces bring every vertex
  at rest to one to which the lift applies.
-/

open CategoryTheory Simplicial Opposite Set Filter Topology Function HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

attribute [local instance] inhabitedExtSimplexZero

/-- The path that waits at the height `c` while the parameter moves along `φ`. -/
def waitChart (c : ℝ) (φ : ℝ × ℝ → ℝ) : PathChart 1 where
  level _ := c
  speed _ := 0
  point q := intervalPoint (φ q)
  left j _ := ![0, -1] j
  width j _ := ![1, 2] j

/-- Reading points along a waiting path. -/
theorem boxTotal_waitChart (c : ℝ) (φ : ℝ × ℝ → ℝ) (y : EuclideanThree × ℝ) :
    boxTotal (waitChart c φ) y = setHeight (boxPoint (y.1, φ (paramHeight y))) c := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  show boxCoord (waitChart c φ) i y = Function.update y.1.ofLp 2 c i
  fin_cases i <;> simp [boxCoord, waitChart]
  ring

/-- Rows that kill the vertical are read unchanged along a waiting path. -/
theorem chartRow_waitChart (c : ℝ) (φ : ℝ × ℝ → ℝ) (y : EuclideanThree × ℝ)
    (r : Total 0 3 1 → Fin 2 → Fin 3 → ℝ)
    (h : ∀ j, r (boxTotal (waitChart c φ) y) j 2 = 0) :
    chartRow (waitChart c φ) r y = r (boxTotal (waitChart c φ) y) := by
  funext j i
  fin_cases i <;> simp [chartRow, pathFactor, waitChart]
  exact (h j).symm

section Selection

variable {k' : Fin 3 → ℕ} {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin 2} {j : Fin 2}
  (hg : KeepsFrame (k := fun _ => 1) g) (hj : ∀ a, g 2 a = j)

include hg hj in
/-- A waiting path at a height of the selected interval reads the selected intervals. -/
theorem isPathChart_waitChart {c : ℝ}
    (hc : c ∈ Ioo ((endedGrid 2).a j default) ((endedGrid 2).b j default)) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    IsPathChart (fun i => (constGrid endedGrid 1 i).reindex (g i)) (waitChart c φ) where
  smooth := contDiff_const
  smooth_point := contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_const.sub hφ
    · exact hφ
  smooth_left _ := contDiff_const
  smooth_width _ := contDiff_const
  continuous_speed := continuous_const
  width_pos i _ := by fin_cases i <;> simp [waitChart]
  contains u t _ i := by
    simp only [IntSimplex.reindex, (hg i).1, (hg i).2, constGrid_a, constGrid_b]
    fin_cases i <;> simp [waitChart, endedGrid]
    norm_num
  climb_or_wait u t _ := .inr ⟨rfl, 0, by
    simpa only [waitChart, IntSimplex.reindex, hj, constGrid_a, constGrid_b] using
      Ioo_subset_Icc_self hc⟩
  between u t _ := by
    simpa only [waitChart, IntSimplex.reindex, hj, constGrid_a, constGrid_b] using hc
  waits u t _ _ := ⟨0, by
    simpa only [waitChart, IntSimplex.reindex, hj, constGrid_a, constGrid_b] using
      Ioo_subset_Icc_self hc⟩

omit hg hj in
/-- The heights of the selected boxes. -/
theorem height_mem_of_mem_reindex (hj : ∀ a, g 2 a = j) {q : (Fin 3 → ℝ) × ExtSimplex 1}
    (hq : q ∈ boxFamily fun i => (constGrid endedGrid 1 i).reindex (g i)) :
    q.1 2 ∈ Ioo ((endedGrid 2).a j default) ((endedGrid 2).b j default) := by
  have h := hq 2
  simpa only [IntSimplex.reindex, hj, constGrid_a, constGrid_b, mem_Ioo] using h

end Selection

/-- Over the intervals of heights a family with the curves and rows of one at rest is at rest. -/
theorem _root_.HigherFusion.IsRestedOn.congr {k k' : Fin 3 → ℕ} {l : ℕ}
    {σ : OrientedTangSimplex k l}
    {τ : OrientedTangSimplex k' l} {H : Set ℝ} (hτ : IsRestedOn τ H)
    (h : ∀ x : Total 0 3 l, x.2.1 2 ∈ H →
      (x ∈ σ.M ↔ x ∈ τ.M) ∧ (x ∈ σ.M → tangleRows σ x = tangleRows τ x)) : IsRestedOn σ H := by
  intro x hx hxH
  have hn : ∀ z, z ∈ σ.M → z.2.1 2 ∈ H → σ.normal z = τ.normal z := fun z hz hzH => by
    refine ContinuousLinearMap.ext fun w => funext fun i => ?_
    rw [← tangleRows_dotProduct, ← tangleRows_dotProduct, (h z hzH).2 hz]
  obtain ⟨hc, hv, ht⟩ := hτ x ((h x hxH).1.1 hx) hxH
  refine ⟨(h x hxH).2 hx ▸ hc, by rw [hn x hx hxH, hv], fun t htH => ?_⟩
  obtain ⟨hm, hm'⟩ := ht t htH
  have htH' : (setHeight x t).2.1 2 ∈ H := by rwa [setHeight_height]
  have hmσ := (h _ htH').1.2 hm
  exact ⟨hmσ, by rw [hn _ hmσ htH', hm', hn x hx hxH]⟩

/-- Rows at rest have no vertical components. -/
theorem _root_.HigherFusion.IsRestedOn.rows_two {k : Fin 3 → ℕ} {l : ℕ}
    {σ : OrientedTangSimplex k l} {H : Set ℝ}
    (hσ : IsRestedOn σ H) {x : Total 0 3 l} (hx : x ∈ σ.M) (hxH : x.2.1 2 ∈ H) (j : Fin 2) :
    tangleRows σ x j 2 = 0 := by
  rw [tangleRows, (hσ x hx hxH).2.1]
  rfl

section Glue

variable {M N : Set (EuclideanThree × ℝ)} {v w ν μ : EuclideanThree × ℝ → EuclideanThree}
  {a b : ℝ}

/-- The gluing below the slab, with both fields. -/
theorem glue_spec
    (hMN : M ∩ {y | height y.1 ∈ Ioo a b} = N ∩ {y | height y.1 ∈ Ioo a b})
    (hv : ∀ y ∈ M, height y.1 ∈ Ioo a b → v y = w y ∧ ν y = μ y) (y : EuclideanThree × ℝ) :
    (height y.1 < b → (y ∈ glueSet M N a b ↔ y ∈ M) ∧
      (y ∈ M → glueField v w a b y = v y ∧ glueField ν μ a b y = ν y)) ∧
    (a < height y.1 → (y ∈ glueSet M N a b ↔ y ∈ N) ∧
      (y ∈ N → glueField v w a b y = w y ∧ glueField ν μ a b y = μ y)) := by
  constructor <;> intro h
  · refine ⟨⟨fun hy => ((glueSet_inter_lt hMN).subset ⟨hy, h⟩).1, fun hy => .inl ⟨hy, h⟩⟩,
      fun hy => ?_⟩
    simp only [glueField]
    split_ifs with h'
    · exact ⟨rfl, rfl⟩
    · obtain ⟨e₁, e₂⟩ := hv y hy ⟨by linarith [not_le.1 h'], h⟩
      exact ⟨e₁.symm, e₂.symm⟩
  · refine ⟨⟨fun hy => ((glueSet_inter_gt hMN).subset ⟨hy, h⟩).1, fun hy => .inr ⟨hy, h⟩⟩,
      fun hy => ?_⟩
    simp only [glueField]
    split_ifs with h'
    · exact hv y (hMN.symm.subset ⟨hy, h, by linarith⟩).1 ⟨h, by linarith⟩
    · exact ⟨rfl, rfl⟩

end Glue

/-- The band next to an end. -/
def endBand : Fin 2 → Set ℝ :=
  ![Ioo (-1) (1 / 4), Ioo (3 / 4) 2]

/-- The heights away from the moving part next to an end. -/
def freeSide : Fin 2 → Set ℝ :=
  ![Ioi (1 / 20), Iio (19 / 20)]

/-- The middle height of an end interval. -/
def endMiddle : Fin 2 → ℝ :=
  ![-(1 / 2), 3 / 2]

/-- A weight that is one on an end interval and zero on the free side. -/
def endWeight : Fin 2 → ℝ → ℝ :=
  ![fun t => 1 - Real.smoothTransition (40 * t - 1), fun t => Real.smoothTransition (40 * t - 38)]

/-- Families on the band and on the free side of an end that agree where both live glue. -/
theorem exists_glue_end (j : Fin 2) {M N : Set (EuclideanThree × ℝ)}
    {v w ν μ : EuclideanThree × ℝ → EuclideanThree} (hM : IsRawFamily M v ν)
    (hN : IsRawFamily N w μ)
    (hagree : ∀ y : EuclideanThree × ℝ, height y.1 ∈ endBand j → height y.1 ∈ freeSide j →
      (y ∈ M ↔ y ∈ N) ∧ (y ∈ M → v y = w y ∧ ν y = μ y)) :
    ∃ (G : Set (EuclideanThree × ℝ)) (s o : EuclideanThree × ℝ → EuclideanThree),
      IsRawFamily G s o ∧ ∀ y : EuclideanThree × ℝ,
        (height y.1 ∈ endBand j → (y ∈ G ↔ y ∈ M) ∧ (y ∈ M → s y = v y ∧ o y = ν y)) ∧
        (height y.1 ∈ freeSide j → (y ∈ G ↔ y ∈ N) ∧ (y ∈ N → s y = w y ∧ o y = μ y)) := by
  fin_cases j
  · have hMN : M ∩ {y | height y.1 ∈ Ioo (1 / 20 : ℝ) (1 / 4)} =
        N ∩ {y | height y.1 ∈ Ioo (1 / 20 : ℝ) (1 / 4)} :=
      Set.ext fun y => and_congr_left fun h =>
        (hagree y ⟨by linarith [h.1], h.2⟩ h.1).1
    have hf : ∀ y ∈ M, height y.1 ∈ Ioo (1 / 20 : ℝ) (1 / 4) → v y = w y ∧ ν y = μ y :=
      fun y hy h => (hagree y ⟨by linarith [h.1], h.2⟩ h.1).2 hy
    refine ⟨_, _, _, hM.glue (by norm_num) hMN hN (fun y hy h => (hf y hy h).1)
      (fun y hy h => (hf y hy h).2), fun y => ?_⟩
    obtain ⟨h₁, h₂⟩ := glue_spec hMN hf y
    exact ⟨fun h => h₁ h.2, h₂⟩
  · have hMN : N ∩ {y | height y.1 ∈ Ioo (3 / 4 : ℝ) (19 / 20)} =
        M ∩ {y | height y.1 ∈ Ioo (3 / 4 : ℝ) (19 / 20)} :=
      Set.ext fun y => and_congr_left fun h =>
        (hagree y ⟨h.1, by linarith [h.2]⟩ h.2).1.symm
    have hf : ∀ y ∈ N, height y.1 ∈ Ioo (3 / 4 : ℝ) (19 / 20) → w y = v y ∧ μ y = ν y :=
      fun y hy h => by
        obtain ⟨e, e'⟩ := hagree y ⟨h.1, by linarith [h.2]⟩ h.2
        exact ⟨(e' (e.2 hy)).1.symm, (e' (e.2 hy)).2.symm⟩
    refine ⟨_, _, _, hN.glue (by norm_num) hMN hM (fun y hy h => (hf y hy h).1)
      (fun y hy h => (hf y hy h).2), fun y => ?_⟩
    obtain ⟨h₁, h₂⟩ := glue_spec hMN hf y
    exact ⟨fun h => h₂ h.1, h₁⟩

/-- **Lifting a motion of one end.**  A vertex with standard intervals, at rest on the band at the
end `j` and canonical, and an edge at rest of configurations at that end which has at the
parameter `b` the end of the vertex, give an edge at rest that is the vertex at `b`, has that
face equal to the given edge and the other face degenerate. -/
theorem exists_edge_lift {a : OrientedTangSimplex (fun _ => 1) 0}
    (ha : a ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌))
    (hac : ∀ x ∈ a.M, IsCanonicalRows (tangleRows a x)) {j : Fin 2}
    (haj : IsRestedOn a (endBand j)) {k' : Fin 3 → ℕ}
    {g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin 2} (hg : KeepsFrame (k := fun _ => 1) g)
    (hj : ∀ i, g 2 i = j) {γ : OrientedTangSimplex k' 1}
    (hγI : γ.I = fun i => (constGrid endedGrid 1 i).reindex (g i))
    (hγ : IsRestedOn γ (Ioo ((endedGrid 2).a j default) ((endedGrid 2).b j default))) (b : Fin 2)
    (hb : γ.spatial (fun _ : Fin 1 => b) = a.reindex g) :
    ∃ ε : OrientedTangSimplex (fun _ => 1) 1,
      ε ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋1⦌) ∧
      (∀ x ∈ ε.M, IsCanonicalRows (tangleRows ε x)) ∧
      ε.spatial (fun _ : Fin 1 => b) = a ∧ ε.reindex g = γ ∧
      ∀ (k'' : Fin 3 → ℕ) (f : ∀ i : Fin 3, Fin (k'' i + 1) →o Fin 2), (∀ i, f 2 i ≠ j) →
        ε.reindex f = (a.spatial fun _ : Fin 2 => 0).reindex f := by
  obtain ⟨haI, har⟩ : a.I = constGrid endedGrid 0 ∧ ∀ i, IsRestedOn a
      (Ioo ((endedGrid 2).a i default) ((endedGrid 2).b i default)) := ha
  set e := a.spatial fun _ : Fin 2 => 0
  have heI : e.I = constGrid endedGrid 1 :=
    (congrArg (fun J : ∀ _ : Fin 3, IntSimplex 1 0 => fun i => (J i).spatial fun _ : Fin 2 => 0)
      haI).trans (constGrid_spatial endedGrid _)
  have hec : ∀ x ∈ e.M, IsCanonicalRows (tangleRows e x) := fun x hx =>
    (tangleRows_spatial _ a hx).symm ▸ hac _ hx
  set I : Set ℝ := Ioo ((endedGrid 2).a j default) ((endedGrid 2).b j default) with hI
  set c := endMiddle j with hc'
  have hc : c ∈ I := by fin_cases j <;> simp [hI, hc', endMiddle, endedGrid] <;> norm_num
  have hIband : I ⊆ endBand j := by
    fin_cases j <;> simp [hI, endBand, endedGrid]
    · exact Ioo_subset_Ioo le_rfl (by norm_num)
    · exact Ioo_subset_Ioo (by norm_num) le_rfl
  have hband : endBand j ⊆ Ioo (-1) 2 := by
    fin_cases j <;> simp [endBand] <;> apply Ioo_subset_Ioo <;> norm_num
  have hout : ∀ t ∈ Ioo (-1 : ℝ) 2, t ∈ endBand j ∨ t ∈ freeSide j := by
    intro t ht
    fin_cases j <;> simp [endBand, freeSide]
    · rcases lt_or_ge t (1 / 4) with h | h
      · exact .inl ⟨ht.1, by linarith⟩
      · exact .inr (by linarith)
    · rcases lt_or_ge (3 / 4) t with h | h
      · exact .inl ⟨h, ht.2⟩
      · exact .inr (by linarith)
  have hw : ContDiff ℝ ∞ (endWeight j) ∧ (∀ t ∈ freeSide j, endWeight j t = 0) ∧
      ∀ t ∈ I, endWeight j t = 1 := by
    fin_cases j
    · refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)), fun t ht => ?_, fun t ht => ?_⟩
      · show 1 - Real.smoothTransition _ = (0 : ℝ)
        rw [Real.smoothTransition.one_of_one_le (by linarith [show (1 / 20 : ℝ) < t from ht]),
          sub_self]
      · show 1 - Real.smoothTransition _ = (1 : ℝ)
        simp [hI, endedGrid] at ht
        rw [Real.smoothTransition.zero_of_nonpos (by linarith [ht.2]), sub_zero]
    · refine ⟨Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const), fun t ht => ?_, fun t ht => ?_⟩
      · show Real.smoothTransition _ = (0 : ℝ)
        exact Real.smoothTransition.zero_of_nonpos (by linarith [show t < (19 / 20 : ℝ) from ht])
      · show Real.smoothTransition _ = (1 : ℝ)
        simp [hI, endedGrid] at ht
        exact Real.smoothTransition.one_of_one_le (by linarith [ht.1])
  set φ : ℝ × ℝ → ℝ := fun q => ((b : ℕ) : ℝ) + (q.1 - ((b : ℕ) : ℝ)) * endWeight j q.2 with hφ'
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_const.add ((contDiff_fst.sub contDiff_const).mul (hw.1.comp contDiff_snd))
  set D := waitChart c φ
  have hD : IsPathChart γ.I D := hγI ▸ isPathChart_waitChart hg hj hc hφ
  have hG := (isNormalRows_tangleRows γ).isRawFamily hD rfl
  have hE := (isNormalRows_tangleRows e).isRawFamily (heI ▸ isPathChart_boxChart) rfl
  have heF : ∀ y, y ∈ chartFamily boxChart e.M ↔ boxPoint y ∈ e.M := fun y => by
    rw [chartFamily_boxChart e.toPBordSimplex heI]
    rfl
  -- where the parameter is `b`, the moving family and the vertex agree on the band
  have key : ∀ y : EuclideanThree × ℝ, height y.1 ∈ endBand j →
      φ (paramHeight y) = ((b : ℕ) : ℝ) →
      (y ∈ chartFamily D γ.M ↔ y ∈ chartFamily boxChart e.M) ∧
      (y ∈ chartFamily D γ.M →
        chartRow D (tangleRows γ) y = tangleRows e (boxPoint y)) := by
    intro y hy hyb
    set z₀ : Total 0 3 0 := (0, y.1.ofLp, default) with hz₀
    set z := setHeight z₀ c
    have hz : Total.map (fun _ : Fin 1 => b) z = boxTotal D y := by
      have h2 : totalBox (boxTotal D y) = totalBox (Total.map (fun _ : Fin 1 => b) z) := by
        rw [boxTotal_waitChart, map_const_totalBox, hyb]
        rfl
      simpa only [boxPoint_totalBox] using (congrArg boxPoint h2).symm
    have hze : Total.map (fun _ : Fin 2 => (0 : Fin 1)) (boxPoint y) = z₀ := map_boxPoint _ _
    have hzc : z.2.1 2 ∈ endBand j := by rw [setHeight_height]; exact hIband hc
    have hz0 : z₀.2.1 2 ∈ endBand j := hy
    have hzz : setHeight z (z₀.2.1 2) = z₀ := by rw [setHeight_setHeight, setHeight_self]
    have hmem : y ∈ chartFamily D γ.M ↔ z₀ ∈ a.M := by
      refine (and_iff_left (hband hy)).trans ?_
      rw [← hz]
      show z ∈ (γ.spatial fun _ : Fin 1 => b).M ↔ _
      rw [hb]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact hzz ▸ ((haj z h.1 hzc).2.2 _ hz0).1
      · have hza : z ∈ a.M := ((haj z₀ h hz0).2.2 c (hIband hc)).1
        have hb' := a.subset_box _ hza
        refine ⟨hza, fun i => ?_⟩
        rw [haI] at hb' ⊢
        obtain rfl | hi := eq_or_ne i 2
        · show _ ∈ Ioo _ _
          simpa only [IntSimplex.reindex, hj, constGrid_a, constGrid_b,
            show z.2.1 2 = c from setHeight_height _ _] using hc
        obtain ⟨i, rfl⟩ : ∃ i' : Fin 2, i'.castSucc = i :=
          ⟨⟨i.val, by have := i.isLt; have : i.val ≠ 2 := fun e => hi (Fin.ext e); omega⟩,
            Fin.ext rfl⟩
        show _ ∈ Ioo _ _
        simpa only [IntSimplex.reindex, (hg i).1, (hg i).2, mem_Ioo] using hb' i.castSucc
    have hmem' : y ∈ chartFamily boxChart e.M ↔ z₀ ∈ a.M := by
      rw [heF]
      show Total.map _ _ ∈ a.M ↔ _
      rw [hze]
    refine ⟨hmem.trans hmem'.symm, fun hyG => ?_⟩
    have hz0a := hmem.1 hyG
    have hem : boxPoint y ∈ e.M := (heF y).1 (hmem'.2 hz0a)
    have hrz : tangleRows γ (boxTotal D y) = tangleRows a z₀ := by
      rw [← hz, ← tangleRows_spatial _ γ (hz ▸ hyG.1)]
      have hzg : z ∈ (a.reindex g).M := hb ▸ (hz ▸ hyG.1 : Total.map _ z ∈ γ.M)
      rw [hb, tangleRows_reindex g a hzg]
      funext i i'
      simp only [tangleRows]
      rw [show a.normal z = a.normal z₀ from ((haj z₀ hz0a hz0).2.2 c (hIband hc)).2]
    rw [chartRow_waitChart c φ y (tangleRows γ) fun i => by
      rw [hrz]
      exact haj.rows_two hz0a hz0 i, hrz, tangleRows_spatial _ a hem, hze]
  -- the glued family
  obtain ⟨N, w, μ, hN, hNspec⟩ := exists_glue_end j hG hE (fun y hy hy' => by
    have hfree : IsOpen (endBand j ∩ freeSide j) := by
      fin_cases j
      exacts [isOpen_Ioo.inter isOpen_Ioi, isOpen_Ioo.inter isOpen_Iio]
    have hy'' : height y.1 ∈ endBand j ∩ freeSide j := ⟨hy, hy'⟩
    have hφb : ∀ z : EuclideanThree × ℝ, height z.1 ∈ freeSide j →
        φ (paramHeight z) = ((b : ℕ) : ℝ) := fun z hz => by
      show _ + _ * endWeight j (height z.1) = _
      rw [hw.2.1 _ hz, mul_zero, add_zero]
    refine ⟨(key y hy (hφb y hy')).1, fun hyG => ?_⟩
    obtain ⟨e₁, e₂⟩ := readFields_congr_slab (σ := γ) (σ' := e) (D := D) (D' := boxChart) hD
      (heI ▸ isPathChart_boxChart) hfree
      (fun z hz => (key z hz.1 (hφb z hz.2)).1.symm)
      (fun z hzG hz => (chartRow_boxChart _ z).trans ((key z hz.1 (hφb z hz.2)).2 hzG).symm)
      hyG hy''
    exact ⟨e₁.symm, e₂.symm⟩)
  set ε := hN.toSimplex
  -- the rows of the edge on the free side and where the moving parameter rests
  have hfreeRows : ∀ y : EuclideanThree × ℝ, height y.1 ∈ freeSide j → y ∈ N →
      tangleRows ε (boxPoint y) = tangleRows e (boxPoint y) := by
    intro y hy hyN
    obtain ⟨hm, hf⟩ := (hNspec y).2 hy
    obtain ⟨f₁, f₂⟩ := hf (hm.1 hyN)
    exact hN.tangleRows_toSimplex_eq_box heI hyN ((heF y).1 (hm.1 hyN))
      (hec _ ((heF y).1 (hm.1 hyN))) ⟨1, one_pos, by rw [f₁, one_smul]⟩
      ⟨0, by rw [f₂, zero_smul, add_zero]⟩
  have hbandRows : ∀ y : EuclideanThree × ℝ, height y.1 ∈ endBand j → y ∈ N →
      (y.2 = ((b : ℕ) : ℝ) ∨ height y.1 ∈ I) →
      IsCanonicalRows (chartRow D (tangleRows γ) y) →
      tangleRows ε (boxPoint y) = chartRow D (tangleRows γ) y := by
    intro y hy hyN hyu hcan
    obtain ⟨hm, hf⟩ := (hNspec y).1 hy
    obtain ⟨f₁, f₂⟩ := hf (hm.1 hyN)
    have hd : fderiv ℝ (fun q => (D.point q).1) (paramHeight y) (0, 1) = 0 := by
      have hcst : ∀ᶠ t in 𝓝 (height y.1), φ (y.2, t) = φ (y.2, height y.1) := by
        rcases hyu with h | h
        · exact .of_forall fun t => by simp [hφ', h]
        · filter_upwards [(isOpen_Ioo.mem_nhds h)] with t ht
          simp [hφ', hw.2.2 t ht, hw.2.2 _ h]
      have h₁ := ((hD.smooth_point.differentiable (by simp) (paramHeight y)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (height y.1)
          ((hasDerivAt_const (height y.1) y.2).prodMk (hasDerivAt_id (height y.1))) rfl)
      exact h₁.unique ((hasDerivAt_const (height y.1) (D.point (paramHeight y)).1)
        |>.congr_of_eventuallyEq (hcst.mono fun t ht =>
          congrArg (fun s => (intervalPoint s).1) ht))
    exact hN.tangleRows_toSimplex_eq hD hyN (hm.1 hyN) hcan hd (by simp [D, waitChart])
      (fun i => by constructor <;> simp [D, waitChart]) ⟨1, one_pos, by rw [f₁, one_smul]⟩
      ⟨0, by rw [f₂, zero_smul, add_zero]⟩
  -- on the interval the edge is the given one
  have hface : ∀ x : Total 0 3 1, x.2.1 2 ∈ I →
      (x ∈ ε.M ↔ x ∈ γ.M) ∧ (x ∈ ε.M → tangleRows ε x = tangleRows γ x) := by
    intro x hx
    set y := totalBox x with hy
    have hyH : height y.1 ∈ I := hx
    have hbt : boxTotal D y = setHeight x c := by
      rw [boxTotal_waitChart]
      refine congrArg (setHeight · c) ?_
      show boxPoint (y.1, ((b : ℕ) : ℝ) + (y.2 - ((b : ℕ) : ℝ)) * endWeight j (height y.1)) = x
      rw [hw.2.2 _ hyH, mul_one, add_sub_cancel]
      exact boxPoint_totalBox x
    have hmem : x ∈ ε.M ↔ x ∈ γ.M := by
      refine ((hNspec y).1 (hIband hyH)).1.trans ((and_iff_left (hband (hIband hyH))).trans ?_)
      rw [hbt]
      refine ⟨fun h => ?_, fun h => ((hγ x h hx).2.2 c hc).1⟩
      have h' := ((hγ _ h (by rw [setHeight_height]; exact hc)).2.2 _ hx).1
      rwa [setHeight_setHeight, setHeight_self] at h'
    refine ⟨hmem, fun hxε => ?_⟩
    have hxγ := hmem.1 hxε
    obtain ⟨hcan, -, hs⟩ := hγ x hxγ hx
    have hrow : chartRow D (tangleRows γ) y = tangleRows γ x := by
      have e : tangleRows γ (boxTotal D y) = tangleRows γ x := by
        funext i i'
        simp only [tangleRows, hbt, (hs c hc).2]
      rw [chartRow_waitChart c φ y (tangleRows γ) fun i => by
        rw [e]
        exact hγ.rows_two hxγ hx i, e]
    rw [← boxPoint_totalBox x, hbandRows y (hIband hyH) hxε (.inr hyH) (hrow ▸ hcan), hrow,
      boxPoint_totalBox]
  -- on the other interval it is the vertex
  have hother : ∀ i, i ≠ j → ∀ t ∈ Ioo ((endedGrid 2).a i default) ((endedGrid 2).b i default),
      t ∈ freeSide j := by
    intro i hi t ht
    fin_cases i <;> fin_cases j <;> simp [endedGrid, freeSide] at hi ht ⊢ <;> linarith [ht.1, ht.2]
  have hfree : ∀ x : Total 0 3 1, x.2.1 2 ∈ freeSide j →
      (x ∈ ε.M ↔ x ∈ e.M) ∧ (x ∈ ε.M → tangleRows ε x = tangleRows e x) := fun x hx => by
    refine ⟨((hNspec (totalBox x)).2 hx).1.trans ((heF _).trans (by rw [boxPoint_totalBox])),
      fun hxε => ?_⟩
    rw [← boxPoint_totalBox x]
    exact hfreeRows (totalBox x) hx hxε
  have hrest : ∀ i, IsRestedOn ε (Ioo ((endedGrid 2).a i default) ((endedGrid 2).b i default)) :=
    fun i => by
      rcases eq_or_ne i j with rfl | hi
      · exact hγ.congr hface
      · exact ((har i).spatial _).congr fun x hx => hfree x (hother i hi _ hx)
  refine ⟨ε, ⟨rfl, hrest⟩, fun x hx => ?_, ?_, ?_, fun k'' f hf => ?_⟩
  · rw [hN.tangleRows_toSimplex hx]
    exact isCanonicalRows_canonicalRows (hN.cross_fields_ne hx)
  · -- the end at `b` is the vertex
    have hpt : ∀ z : Total 0 3 0, Total.map (fun _ : Fin 1 => b) z =
        boxPoint (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ)) := fun z => by
      rw [← map_const_totalBox b z, boxPoint_totalBox]
    have hback : ∀ z : Total 0 3 0, Total.map (fun _ : Fin 2 => (0 : Fin 1))
        (boxPoint (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ))) = z := fun z =>
      (map_boxPoint _ _).trans
        (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _)))
    have hslice : ∀ y : EuclideanThree × ℝ, y.2 = ((b : ℕ) : ℝ) → height y.1 ∈ Ioo (-1 : ℝ) 2 →
        (boxPoint y ∈ ε.M ↔ boxPoint y ∈ e.M) ∧
        (boxPoint y ∈ ε.M → tangleRows ε (boxPoint y) = tangleRows e (boxPoint y)) := by
      intro y hyu hy
      rcases hout _ hy with h | h
      · obtain ⟨k₁, k₂⟩ := key y h (by simp [hφ', paramHeight_apply, hyu])
        refine ⟨((hNspec y).1 h).1.trans (k₁.trans (heF y)), fun hyN => ?_⟩
        have hyG := ((hNspec y).1 h).1.1 hyN
        rw [hbandRows y h hyN (.inl hyu) (k₂ hyG ▸ hec _ ((heF y).1 (k₁.1 hyG))), k₂ hyG]
      · exact hfree (boxPoint y) h
    have hheight : ∀ z : Total 0 3 0, Total.map (fun _ : Fin 1 => b) z ∈ ε.M ∨ z ∈ a.M →
        z.2.1 2 ∈ Ioo (-1 : ℝ) 2 := by
      rintro z (h | h)
      · exact (mem_boxFamily_endedGrid.1 (ε.subset_box _ h)).2.2
      · have h' := a.subset_box _ h 2
        rw [haI] at h'
        simpa [endedGrid] using h'
    refine OrientedTangSimplex.eq_of_rows ?_ (fun z => ?_) fun z hz => ?_
    · rw [haI]
      exact constGrid_spatial endedGrid _
    · show Total.map (fun _ : Fin 1 => b) z ∈ ε.M ↔ z ∈ a.M
      constructor
      · intro h
        have h' := (hslice (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ)) rfl (hheight z (.inl h))).1.1
          (hpt z ▸ h)
        exact hback z ▸ h'
      · intro h
        rw [hpt]
        refine (hslice (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ)) rfl (hheight z (.inr h))).1.2 ?_
        show Total.map _ _ ∈ a.M
        rwa [hback]
    · have h' := hslice (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ)) rfl (hheight z (.inl hz))
      have hzε : boxPoint (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ)) ∈ ε.M := hpt z ▸ hz
      rw [tangleRows_spatial _ ε hz, hpt, h'.2 hzε, tangleRows_spatial _ a (h'.1.1 hzε), hback]
  · -- the face at the end is the given edge
    refine OrientedTangSimplex.eq_of_rows hγI.symm (fun x => ?_) fun x hx => ?_
    · refine ⟨fun h => (hface x (height_mem_of_mem_reindex hj h.2)).1.1 h.1, fun h => ?_⟩
      have hb' := γ.subset_box _ h
      rw [hγI] at hb'
      exact ⟨(hface x (height_mem_of_mem_reindex hj hb')).1.2 h, hb'⟩
    · rw [tangleRows_reindex g ε hx, (hface x (height_mem_of_mem_reindex hj hx.2)).2 hx.1]
  · refine OrientedTangSimplex.reindex_congr f heI.symm fun x hx => ?_
    rw [show ε.I = constGrid endedGrid 1 from rfl] at hx
    have h := hx 2
    refine hfree x ?_
    have h0 : x.2.1 2 ∈ Ioo ((endedGrid 2).a (f 2 0) default)
        ((endedGrid 2).b (f 2 (Fin.last _)) default) := by
      simpa only [IntSimplex.reindex, constGrid_a, constGrid_b,
        mem_Ioo] using h
    have hlast : f 2 (Fin.last _) = f 2 0 := by
      have h1 := hf 0
      have h2 := hf (Fin.last _)
      omega
    exact hother _ (hf 0) _ (hlast ▸ h0)

/-- **Normal form of a vertex.**  A vertex at rest is joined by two edges at rest, whose faces at
both ends are degenerate, to a canonical one that rests on the bands at both ends. -/
theorem exists_edge_canonical {a : OrientedTangSimplex (fun _ => 1) 0}
    (ha : a ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌)) :
    ∃ a₁ : OrientedTangSimplex (fun _ => 1) 0, ∃ e₁ e₂ : OrientedTangSimplex (fun _ => 1) 1,
      a₁ ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌) ∧
      (∀ x ∈ a₁.M, IsCanonicalRows (tangleRows a₁ x)) ∧ (∀ j, IsRestedOn a₁ (endBand j)) ∧
      e₁ ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋1⦌) ∧
      e₂ ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋1⦌) ∧
      e₁.spatial (fun _ : Fin 1 => 0) = a ∧
      e₁.spatial (fun _ : Fin 1 => 1) = e₂.spatial (fun _ : Fin 1 => 0) ∧
      e₂.spatial (fun _ : Fin 1 => 1) = a₁ ∧
      ∀ (k' : Fin 3 → ℕ) (f : ∀ i : Fin 3, Fin (k' i + 1) →o Fin 2), (∀ i i', f 2 i = f 2 i') →
        e₁.reindex f = (a.reindex f).spatial (fun _ : Fin 2 => 0) ∧
        e₂.reindex f = (a.reindex f).spatial (fun _ : Fin 2 => 0) := by
  have hsep : ∀ i, IsSeparatedFamily (endedGrid i) := isSeparatedFamily_endedGrid
  obtain ⟨e₁, he₁, he₁0, hband, hface⟩ :=
    exists_edge_rested (K := endedLevel) (v := endedGrid) hsep isRestLevel_endedGrid ha
  set a₀ := e₁.spatial fun _ : Fin 1 => 1
  have ha₀ : a₀ ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌) :=
    (restedIntervals endedLevel endedGrid).map
      (SimplexCategory.mkHom (OrderHom.const (Fin 1) (1 : Fin 2))).op he₁
  have hb₀ : ∀ j, IsRestedOn a₀ (endBand j) := fun j => by
    fin_cases j
    · refine hband (Ioo (-1) (1 / 4)) (0 : Fin 2) isOpen_Ioo ?_ (fun t ht t' ht' => ?_)
        fun t ht => ?_
      · show Ioo _ _ ⊆ Ioo ((endedGrid 2).a 0 default) ((endedGrid 2).b 1 default)
        exact Ioo_subset_Ioo (by simp [endedGrid]) (by simp [endedGrid]; norm_num)
      · rw [restLevel_of_le ht.2.le, restLevel_of_le ht'.2.le]
      · rw [restLevel_of_le ht.2.le]
        show _ ∈ Ioo ((endedGrid 2).a 0 default) ((endedGrid 2).b 0 default)
        simp [endedGrid]
        norm_num
    · refine hband (Ioo (3 / 4) 2) (1 : Fin 2) isOpen_Ioo ?_ (fun t ht t' ht' => ?_)
        fun t ht => ?_
      · show Ioo _ _ ⊆ Ioo ((endedGrid 2).a 0 default) ((endedGrid 2).b 1 default)
        exact Ioo_subset_Ioo (by simp [endedGrid]; norm_num) (by simp [endedGrid])
      · rw [restLevel_of_ge ht.1.le, restLevel_of_ge ht'.1.le]
      · rw [restLevel_of_ge ht.1.le]
        show _ ∈ Ioo ((endedGrid 2).a 1 default) ((endedGrid 2).b 1 default)
        simp [endedGrid]
        norm_num
  let id₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let α : Fin 2 →o Fin 1 := OrderHom.const _ 0
  set e₂ := (a₀.spatial α).straightened id₁
  have hend : ∀ b : Fin 2, e₂.spatial (fun _ : Fin 1 => b) =
      a₀.straightened (SSet.stdSimplex.const 1 b (op ⦋0⦌)) := fun b => by
    refine (OrientedTangSimplex.straightened_spatial (OrderHom.const (Fin 1) b) _ id₁).trans ?_
    rw [← OrientedTangSimplex.spatial_comp,
      show (α : Fin 2 → Fin 1) ∘ (OrderHom.const (Fin 1) b : Fin 1 → Fin 2) = id from
        funext fun i => Subsingleton.elim _ _, OrientedTangSimplex.spatial_id]
    rfl
  set a₁ := e₂.spatial fun _ : Fin 1 => 1
  have hint : ∀ j : Fin 2, IsRestedOn a₀
      (Ioo ((endedGrid 2).a j default) ((endedGrid 2).b j default)) := fun j => ha₀.2 j
  refine ⟨a₁, e₁, e₂, ?_, fun x hx => ?_, fun j => ?_, he₁,
    ⟨((restedIntervals endedLevel endedGrid).map (SimplexCategory.mkHom α).op ha₀).1,
      fun j => ((hint j).spatial α).straightened id₁⟩, he₁0, ?_, rfl, fun k' f hf => ?_⟩
  · simp only [a₁, hend 1]
    exact ⟨ha₀.1, fun j => (hint j).straightened _⟩
  · simp only [a₁, hend 1] at hx ⊢
    exact a₀.isCanonicalRows_straightened hx
  · simp only [a₁, hend 1]
    exact (hb₀ j).straightened _
  · rw [hend 0, OrientedTangSimplex.straightened_const_zero]
  · have h₁ := hface k' f hf
    refine ⟨h₁, ?_⟩
    have h₀ : a₀.reindex f = a.reindex f := by
      rw [← he₁0, ← OrientedTangSimplex.spatial_reindex, ← OrientedTangSimplex.spatial_reindex,
        h₁, ← OrientedTangSimplex.spatial_comp, ← OrientedTangSimplex.spatial_comp]
      rfl
    rw [← h₀, OrientedTangSimplex.spatial_reindex]
    refine OrientedTangSimplex.reindex_congr f rfl fun x hxb => ⟨Iff.rfl, fun hx => ?_⟩
    have hI : (a₀.spatial α).I = constGrid endedGrid 1 :=
      ((restedIntervals endedLevel endedGrid).map (SimplexCategory.mkHom α).op ha₀).1
    have hcan := (((hint (f 2 0)).spatial α) x hx ?_).1
    · funext i i'
      simp only [tangleRows, e₂,
        (a₀.spatial α).straightened_normal_of_canonical id₁ hx hcan]
      rfl
    · refine height_mem_of_mem_reindex (g := f) (fun i => hf i 0) ?_
      rw [show e₂.I = constGrid endedGrid 1 from hI] at hxb
      exact hxb

end HigherFusion.Ribbon

end

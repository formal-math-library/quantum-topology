import Canon.HigherFusion.Ribbon.Proofs.BeadFold
import Canon.Lemmas.HigherFusion.Ribbon.ThirdRow

/-!
# Tubes into standard cells from tubes into the point

A tube into the cell of one point with a gap at each of its points and a height which increases
along it, or rests in an interval, is a tube into a standard cell: the gaps move the squares and
the height replaces the last coordinate.  Its derivative has the plane rows of the tube and as
third row the derivative of the height.

## Main definitions

* `HigherFusion.rowOf L`: the row of a linear functional.
* `HigherFusion.addThird A r`: a matrix with a row added to its third row.
* `HigherFusion.IsGapHeight`: the conditions on gaps and heights.
* `HigherFusion.IsGapHeight.tube`: the tube into the standard cell.

## Main results

* `HigherFusion.IsGapHeight.spaceJacobian_map`: its derivative.
-/

open scoped ContDiff Matrix Topology
open Set Filter HigherBord CategoryTheory

noncomputable section

namespace HigherFusion

/-- The row of a linear functional. -/
def rowOf (L : (Fin 3 → ℝ) →L[ℝ] ℝ) (j : Fin 3) : ℝ :=
  L (Pi.single j 1)

/-- The row represents the functional. -/
theorem rowOf_dotProduct (L : (Fin 3 → ℝ) →L[ℝ] ℝ) (v : Fin 3 → ℝ) : rowOf L ⬝ᵥ v = L v := by
  conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (v j) : Fin 3 → ℝ) = v j • Pi.single j 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The row of no functional. -/
@[simp]
theorem rowOf_zero : rowOf 0 = 0 :=
  rfl

/-- A matrix with a row added to its third row. -/
def addThird (A : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  frameMatrix (planeRows A) (A 2 + r)

/-- The determinant after adding. -/
theorem det_addThird (A : Matrix (Fin 3) (Fin 3) ℝ) (r : Fin 3 → ℝ) :
    (addThird A r).det = A.det + r ⬝ᵥ rowCross (planeRows A) := by
  rw [addThird, det_frameMatrix, add_dotProduct, ← det_frameMatrix, frameMatrix_planeRows]

/-- Adding nothing. -/
@[simp]
theorem addThird_zero (A : Matrix (Fin 3) (Fin 3) ℝ) : addThird A 0 = A := by
  simp [addThird, frameMatrix_planeRows]

/-- Adding is continuous. -/
theorem continuous_addThird :
    Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) => addThird p.1 p.2 := by
  have hrow : Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) => planeRows p.1 :=
    continuous_clm_apply.2 fun v => continuous_pi fun i => by
      simp only [planeRows_apply, Matrix.mulVec, dotProduct]
      fun_prop
  exact continuous_frameMatrix.comp (hrow.prodMk
    (((continuous_apply (2 : Fin 3)).comp continuous_fst).add continuous_snd))

/-- The height is in an interval of the last direction of the standard cell. -/
def RestsAt (len : Fin 3 → ℕ) (z : ℝ) : Prop :=
  ∃ j ≤ len 2, |z - (4 * (j : ℝ) - 2)| ≤ 1

variable {len : Fin 3 → ℕ} {J : Cell}

/-- Gaps and a height on a tube into the cell of one point: the gap is locally constant, the
height is smooth, lies properly inside the box of the standard cell, increases along the tube or
rests in an interval, and rests over the intervals of the source. -/
structure IsGapHeight (len : Fin 3 → ℕ) (g : TubeMap J pointCell)
    (colour : SpacePoint J.dim → Option (GapColour len)) (H : SpacePoint J.dim → ℝ) : Prop where
  isSome : ∀ x ∈ g.U, (colour x).isSome
  colour_eventually : ∀ x ∈ g.U, ∀ᶠ y in 𝓝 x, colour y = colour x
  smooth : ContDiffOn ℝ ∞ (fun v => H (spaceRetract v)) (spaceRetract ⁻¹' g.U)
  bounded : ∀ L ⊆ boxFamily J.I, IsCompact L → ∃ a b, -3 < a ∧ b < 4 * (len 2 : ℝ) - 1 ∧
    ∀ x ∈ g.U, x ∈ L → H x ∈ Icc a b
  nonneg : ∀ x ∈ g.U, 0 ≤ sliceDeriv H x (rowCross (planeRows (spaceJacobian g.ψ x)))
  rests : ∀ x ∈ g.U, sliceDeriv H x (rowCross (planeRows (spaceJacobian g.ψ x))) = 0 →
    RestsAt len (H x) ∧ sliceDeriv H x = 0
  rests_slab : ∀ x ∈ g.U, J.InSlab 2 x →
    RestsAt len (H x) ∧ ∀ v, v 2 = 0 → sliceDeriv H x v = 0

/-- The centre of a gap, if there is one. -/
def centreOf : Option (GapColour len) → Fin 2 → ℝ :=
  fun o => o.elim 0 gapCentre

/-- The map of the tube into the standard cell. -/
def gapMap (g : TubeMap J pointCell) (colour : SpacePoint J.dim → Option (GapColour len))
    (H : SpacePoint J.dim → ℝ) : SpacePoint J.dim → Fin 3 → ℝ :=
  g.U.indicator fun x => ![centreOf (colour x) 0 + g.ψ x 0, centreOf (colour x) 1 + g.ψ x 1, H x]

namespace IsGapHeight

variable {g : TubeMap J pointCell} {colour : SpacePoint J.dim → Option (GapColour len)}
  {H : SpacePoint J.dim → ℝ} (h : IsGapHeight len g colour H)
include h

/-- The gap of a point. -/
theorem exists_eq_some {x : SpacePoint J.dim} (hx : x ∈ g.U) : ∃ σ, colour x = some σ :=
  Option.isSome_iff_exists.1 (h.isSome x hx)

/-- The derivative of the tube into the standard cell. -/
theorem spaceJacobian_map {x : SpacePoint J.dim} (hx : x ∈ g.U) :
    spaceJacobian (gapMap g colour H) x =
      frameMatrix (planeRows (spaceJacobian g.ψ x)) (rowOf (sliceDeriv H x)) := by
  have hH : HasFDerivAt (fun y => H (y, x.2)) (sliceDeriv H x) x.1 :=
    (hasFDerivAt_slice_of_contDiffOn g.isOpen h.smooth hx).differentiableAt.hasFDerivAt
  have hg : ∀ i : Fin 3, HasFDerivAt (fun y => g.ψ (y, x.2) i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ (fun y => g.ψ (y, x.2)) x.1)) x.1 := fun i =>
    hasFDerivAt_pi'.1 (g.differentiableAt_slice hx).hasFDerivAt i
  let D : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi
    ![(ContinuousLinearMap.proj (0 : Fin 3)).comp (fderiv ℝ (fun y => g.ψ (y, x.2)) x.1),
      (ContinuousLinearMap.proj (1 : Fin 3)).comp (fderiv ℝ (fun y => g.ψ (y, x.2)) x.1),
      sliceDeriv H x]
  have he : (fun y => gapMap g colour H (y, x.2)) =ᶠ[𝓝 x.1] fun y =>
      ![centreOf (colour x) 0 + g.ψ (y, x.2) 0, centreOf (colour x) 1 + g.ψ (y, x.2) 1,
        H (y, x.2)] := by
    have hc : Continuous fun y : Fin 3 → ℝ => (y, x.2) := continuous_id.prodMk continuous_const
    filter_upwards [(g.isOpen.preimage hc).mem_nhds (show (x.1, x.2) ∈ g.U from hx),
      (hc.tendsto x.1).eventually (h.colour_eventually x hx)] with y hy hy'
    rw [gapMap, indicator_of_mem (show (y, x.2) ∈ g.U from hy), hy']
  have hD : HasFDerivAt (fun y => ![centreOf (colour x) 0 + g.ψ (y, x.2) 0,
      centreOf (colour x) 1 + g.ψ (y, x.2) 1, H (y, x.2)]) D x.1 := by
    refine hasFDerivAt_pi'.2 fun i => ?_
    fin_cases i
    · exact (hg 0).const_add _
    · exact (hg 1).const_add _
    · exact hH
  rw [spaceJacobian, (hD.congr_of_eventuallyEq he).fderiv, frameMatrix_eq]
  ext i j
  fin_cases i <;> simp [D, LinearMap.toMatrix'_apply, planeRows_apply, spaceJacobian, rowOf]

/-- The vectors under the derivative. -/
theorem spaceJacobian_map_mulVec {x : SpacePoint J.dim} (hx : x ∈ g.U) (v : Fin 3 → ℝ) :
    spaceJacobian (gapMap g colour H) x *ᵥ v = ![(spaceJacobian g.ψ x *ᵥ v) 0,
      (spaceJacobian g.ψ x *ᵥ v) 1, sliceDeriv H x v] := by
  rw [h.spaceJacobian_map hx]
  funext i
  fin_cases i
  · exact (planeRows_apply _ _ 0).symm.trans (congrFun (congrArg (fun L => L v)
      (planeRows_frameMatrix _ _)) 0) |>.trans (planeRows_apply _ _ 0)
  · exact (planeRows_apply _ _ 1).symm.trans (congrFun (congrArg (fun L => L v)
      (planeRows_frameMatrix _ _)) 1) |>.trans (planeRows_apply _ _ 1)
  · exact (congrArg (· ⬝ᵥ v) (frameMatrix_two _ _)).trans (rowOf_dotProduct _ _)

/-- The determinant of the derivative. -/
theorem det_spaceJacobian_map {x : SpacePoint J.dim} (hx : x ∈ g.U) :
    (spaceJacobian (gapMap g colour H) x).det =
      sliceDeriv H x (rowCross (planeRows (spaceJacobian g.ψ x))) := by
  rw [h.spaceJacobian_map hx, det_frameMatrix, rowOf_dotProduct]

/-- The image lies in the strand region. -/
theorem gapMap_mem {x : SpacePoint J.dim} (hx : x ∈ g.U) :
    (gapMap g colour H x, ExtSimplex.map (OrderHom.const _ (0 : Fin 1)) x.2) ∈
      (Cell.standard len).tubeSpace := by
  obtain ⟨σ, hσ⟩ := h.exists_eq_some hx
  obtain ⟨h0, h1, -, -⟩ := mem_tubeSpace_pointCell.1 (g.mapsTo x hx)
  obtain ⟨a, b, ha, hb, hab⟩ :=
    h.bounded {x} (singleton_subset_iff.2 (g.subset hx).1) isCompact_singleton
  refine mem_tubeSpace_standard.2 ⟨⟨σ, fun i => ?_⟩, ?_, ?_⟩ <;>
    simp only [gapMap, indicator_of_mem hx, hσ, centreOf, Option.elim_some]
  · fin_cases i
    · simpa using h0
    · simpa using h1
  · show -3 < H x
    linarith [(hab x hx rfl).1]
  · show H x < 4 * (len 2 : ℝ) - 1
    linarith [(hab x hx rfl).2]

omit h in
/-- Where the height rests the image lies over an interval. -/
theorem gapMap_inSlab {x : SpacePoint J.dim} (hx : x ∈ g.U) (hr : RestsAt len (H x)) :
    (Cell.standard len).InSlab 2
      (gapMap g colour H x, ExtSimplex.map (OrderHom.const _ (0 : Fin 1)) x.2) := by
  refine inSlab_two_standard.2 ?_
  simp only [gapMap, indicator_of_mem hx]
  exact hr

/-- **A tube into the point with gaps and a height is a tube into the standard cell.** -/
theorem isTubeMap :
    IsTubeMap J (Cell.standard len) (OrderHom.const _ 0) g.U (gapMap g colour H) := by
  let K := Cell.standard len
  have he : ∀ x ∈ g.U, gapMap g colour H x =
      ![centreOf (colour x) 0 + g.ψ x 0, centreOf (colour x) 1 + g.ψ x 1, H x] :=
    fun x hx => indicator_of_mem hx _
  have hsm : ContDiffOn ℝ ∞ (fun v => gapMap g colour H (spaceRetract v))
      (spaceRetract ⁻¹' g.U) := fun v hv => by
    have hopen := g.isOpen.preimage (continuous_spaceRetract J.dim)
    have hev : (fun u => gapMap g colour H (spaceRetract u)) =ᶠ[𝓝 v] fun u =>
        ![centreOf (colour (spaceRetract v)) 0 + g.ψ (spaceRetract u) 0,
          centreOf (colour (spaceRetract v)) 1 + g.ψ (spaceRetract u) 1, H (spaceRetract u)] := by
      filter_upwards [hopen.mem_nhds hv, ((continuous_spaceRetract J.dim).tendsto v).eventually
        (h.colour_eventually _ hv)] with u hu hu'
      rw [he _ hu, hu']
    refine (ContDiffAt.congr_of_eventuallyEq ?_ hev).contDiffWithinAt
    have hg := fun i : Fin 3 =>
      (contDiffOn_pi.1 g.smooth i).contDiffAt (hopen.mem_nhds hv)
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact contDiffAt_const.add (hg 0)
    · exact contDiffAt_const.add (hg 1)
    · exact h.smooth.contDiffAt (hopen.mem_nhds hv)
  dsimp only [IsTubeMap]
  refine ⟨g.isOpen, g.subset, fun x hx => indicator_of_notMem hx _, fun x hx => h.gapMap_mem hx,
    hsm, fun x hx w => ?_, fun x hx => ?_, fun x hx hd => ?_, fun x hx hs => ?_,
    fun L hL hLc => ?_, fun L hL hLc V hV hVc => ?_⟩
  · obtain ⟨v, h0, h1⟩ := g.submersion x hx w
    exact ⟨v, by rw [h.spaceJacobian_map_mulVec hx]; exact h0,
      by rw [h.spaceJacobian_map_mulVec hx]; exact h1⟩
  · exact (h.nonneg x hx).trans_eq (h.det_spaceJacobian_map hx).symm
  · obtain ⟨hr, hz⟩ := h.rests x hx ((h.det_spaceJacobian_map hx).symm.trans hd)
    refine ⟨gapMap_inSlab hx hr, fun v => ?_⟩
    rw [h.spaceJacobian_map_mulVec hx, hz]
    rfl
  · obtain ⟨hr, hz⟩ := h.rests_slab x hx hs
    refine ⟨gapMap_inSlab hx hr, fun v hv => ?_, fun w => ?_⟩
    · rw [h.spaceJacobian_map_mulVec hx]
      exact hz v hv
    · obtain ⟨v, hv, h0, h1⟩ := (g.cut x hx hs).2.2 w
      exact ⟨v, hv, by rw [h.spaceJacobian_map_mulVec hx]; exact h0,
        by rw [h.spaceJacobian_map_mulVec hx]; exact h1⟩
  · -- bounded
    let F : GapColour len × (Fin 2 → ℝ) × ℝ → SpacePoint K.dim := fun z =>
      (![gapCentre z.1 0 + z.2.1 0, gapCentre z.1 1 + z.2.1 1, z.2.2], ExtSimplex.vertex 0)
    obtain ⟨a, b, ha, hb, hab⟩ := h.bounded L hL hLc
    refine ⟨F '' (univ ×ˢ (Metric.closedBall 0 1 ×ˢ Icc a b)), ?_,
      (isCompact_univ.prod ((isCompact_closedBall _ _).prod isCompact_Icc)).image ?_,
      fun x hx hxL => ?_⟩
    · rintro _ ⟨⟨σ, u, z⟩, ⟨-, hu, hz⟩, rfl⟩ i
      have hu' : ∀ i : Fin 2, |u i| ≤ 1 := fun i => (Real.norm_eq_abs _).symm.trans_le
        ((norm_le_pi_norm u i).trans (mem_closedBall_zero_iff.1 hu))
      have key : ∀ {n : ℕ} (j : Fin n) (y : ℝ), |y| ≤ 1 →
          4 * (((0 : Fin (n + 1)) : ℕ) : ℝ) - 3 < 4 * ((j : ℕ) : ℝ) + y ∧
            4 * ((j : ℕ) : ℝ) + y < 4 * ((Fin.last n : ℕ) : ℝ) - 1 := fun {n} j y hy => by
        have := Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt j.2)
        push_cast at this
        obtain ⟨h₁, h₂⟩ := abs_le.1 hy
        simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero]
        constructor <;> linarith [((j : ℕ).cast_nonneg : (0 : ℝ) ≤ (j : ℕ))]
      fin_cases i
      · exact key σ.1 (u 0) (hu' 0)
      · exact key σ.2 (u 1) (hu' 1)
      · change 4 * (((0 : Fin (len 2 + 1)) : ℕ) : ℝ) - 3 < z ∧ z < 4 * (len 2 : ℝ) - 1
        simp only [Fin.val_zero, Nat.cast_zero]
        constructor <;> linarith [hz.1, hz.2]
    · refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
      fin_cases i <;> simp <;> fun_prop
    · obtain ⟨σ, hσ⟩ := h.exists_eq_some hx
      obtain ⟨h0, h1, -, -⟩ := mem_tubeSpace_pointCell.1 (g.mapsTo x hx)
      refine ⟨(σ, ![g.ψ x 0, g.ψ x 1], H x), ⟨trivial, mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_), hab x hx hxL⟩,
        Prod.ext ?_ (Subsingleton.elim (α := ExtSimplex 0) _ _)⟩
      · fin_cases i
        · simpa using h0.le
        · simpa using h1.le
      · rw [he x hx, hσ]
        rfl
  · -- proper
    obtain ⟨L', hL', hLc', h'⟩ := g.bounded L hL hLc
    obtain ⟨r, hr, hVr⟩ : ∃ r < (1 : ℝ), ∀ y ∈ V, ∃ σ : GapColour len, ∀ i : Fin 2,
        |y.1 i.castSucc - gapCentre σ i| ≤ r := by
      rcases V.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, one_pos, fun _ hy => hy.elim⟩
      · let d : SpacePoint K.dim → ℝ := fun y => (foldMap y 0) ^ 2 ⊔ (foldMap y 1) ^ 2
        have hd : ContinuousOn d K.tubeSpace := by
          have hc : ContinuousOn (fun y => (foldTube len).ψ y) K.tubeSpace :=
            continuousOn_of_contDiffOn (foldTube len).smooth
          exact ((((continuous_apply (0 : Fin 3)).comp_continuousOn hc).pow 2).sup
            (((continuous_apply (1 : Fin 3)).comp_continuousOn hc).pow 2)).congr fun y hy =>
              congrArg (fun u : Fin 3 → ℝ => u 0 ^ 2 ⊔ u 1 ^ 2)
                (indicator_of_mem hy (foldMap (len := len))).symm
        obtain ⟨y, hy, hmax⟩ := hVc.exists_isMaxOn hne (hd.mono hV)
        obtain ⟨σ, hσ⟩ := (mem_tubeSpace_standard.1 (hV hy)).1
        have hlt : d y < 1 := by
          have hsq : ∀ a : ℝ, |a| < 1 → a ^ 2 < 1 := fun a ha =>
            (sq_lt_one_iff_abs_lt_one a).2 ha
          simp only [d, foldMap_of_inGap hσ, sup_lt_iff]
          exact ⟨hsq _ (hσ 0), hsq _ (hσ 1)⟩
        refine ⟨Real.sqrt (d y), (Real.sqrt_lt' one_pos).2 (by simpa using hlt), fun z hz => ?_⟩
        obtain ⟨τ, hτ⟩ := (mem_tubeSpace_standard.1 (hV hz)).1
        have hdz : foldMap z 0 ^ 2 ⊔ foldMap z 1 ^ 2 ≤ d y := hmax hz
        have hz' := sup_le_iff.1 hdz
        rw [foldMap_of_inGap hτ] at hz'
        refine ⟨τ, fun i => Real.abs_le_sqrt ?_⟩
        fin_cases i
        · exact hz'.1
        · exact hz'.2
    let P : SpacePoint pointCell.dim × (Fin 2 → ℝ) → SpacePoint pointCell.dim := fun z =>
      (![z.2 0, z.2 1, z.1.1 2], z.1.2)
    let V' := P '' (L' ×ˢ {u | ∀ i, |u i| ≤ r})
    have hV'c : IsCompact V' := by
      refine (hLc'.prod ?_).image ?_
      · convert isCompact_Icc (a := fun _ : Fin 2 => -r) (b := fun _ => r) using 1
        ext u
        simp [abs_le, Pi.le_def, forall_and]
      · refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_snd.comp continuous_fst)
        fin_cases i <;> simp <;> fun_prop
    have hV' : V' ⊆ pointCell.tubeSpace := by
      rintro _ ⟨⟨l, u⟩, ⟨hl, hu⟩, rfl⟩
      have hl2 : 4 * ((0 : ℕ) : ℝ) - 3 < l.1 2 ∧ l.1 2 < 4 * ((0 : ℕ) : ℝ) - 1 := hL' hl 2
      norm_num at hl2
      exact mem_tubeSpace_pointCell.2 ⟨(hu 0).trans_lt hr, (hu 1).trans_lt hr,
        by simpa [P] using hl2.1, by simpa [P] using hl2.2⟩
    have hC := g.proper L hL hLc V' hV' hV'c
    have hG : ContinuousOn (fun x => (gapMap g colour H x,
        ExtSimplex.map (OrderHom.const (Fin (J.dim + 1)) (0 : Fin 1)) x.2)) g.U :=
      (continuousOn_of_contDiffOn hsm).prodMk
        ((ExtSimplex.continuous_map _).comp' continuous_snd).continuousOn
    convert hC.of_isClosed_subset ((hG.mono fun x hx => hx.1).preimage_isClosed_of_isClosed
      hC.isClosed hVc.isClosed) inter_subset_left using 1
    ext x
    constructor
    · rintro ⟨hx, hxL, hxV⟩
      refine ⟨⟨hx, hxL, ((g.ψ x, ExtSimplex.map g.param x.2), fun i : Fin 2 => g.ψ x i.castSucc),
        ⟨h' x hx hxL, fun i => ?_⟩, Prod.ext (funext fun i => ?_) rfl⟩, hxV⟩
      · obtain ⟨τ, hτ⟩ := hVr _ hxV
        obtain ⟨σ, hσ⟩ := h.exists_eq_some hx
        have hτσ : τ = σ := by
          refine InGap.unique (y := gapMap g colour H x) (fun i => (hτ i).trans_lt hr) fun i => ?_
          obtain ⟨h0, h1, -, -⟩ := mem_tubeSpace_pointCell.1 (g.mapsTo x hx)
          rw [he x hx, hσ]
          fin_cases i
          · simpa [centreOf] using h0
          · simpa [centreOf] using h1
        have := hτ i
        rw [hτσ] at this
        change |gapMap g colour H x i.castSucc - gapCentre σ i| ≤ r at this
        rw [he x hx, hσ] at this
        fin_cases i <;> simpa [centreOf] using this
      · fin_cases i <;> rfl
    · rintro ⟨⟨hx, hxL, -⟩, hxV⟩
      exact ⟨hx, hxL, hxV⟩

/-- The tube into the standard cell. -/
def tube : TubeMap J (Cell.standard len) :=
  ⟨(OrderHom.const _ 0, g.U, gapMap g colour H), h.isTubeMap⟩

/-- The tube into the standard cell has the domain of the given one. -/
theorem tube_U : h.tube.U = g.U := rfl

end IsGapHeight

end HigherFusion

end

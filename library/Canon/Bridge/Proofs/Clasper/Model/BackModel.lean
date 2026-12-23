/-
The maps back to the box models as maps from star charts to the charts of the other part of the library.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Model
import Canon.Bridge.Proofs.Clasper.Model.BackEnd
import Canon.Bridge.Proofs.Clasper.Model.ForthMaps
import Canon.Lemmas.Clasper.AtlasSqueeze.Planar
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Star

/-!
# The star model of the box models

The maps back to the boxes of nodes, leaves, disk-leaves and edges make a `Clasper.StarModel`: a
star chart goes to the box of its constituent up to the position `103/50` in each slot, and the
boxes around the bands go to the boxes of the edges.

## Main definitions and results

* `Clasper.ModelBridge.backModel`: the star model.
* `Clasper.ModelBridge.backModel_axis`: it keeps the axis of a disk-leaf.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V contDiff_coord)
open Canon.Clasper (Constituent nodeTurn edgeTurn joinMap joint)

/-- The slots used by a constituent. -/
def UsesSlot (k : Constituent) (j : Fin 3) : Prop := k = .node ∨ j = 0

/-- The part of a star chart which goes to the box of its constituent. -/
def backBody (k : Constituent) : Set (ℝ × ℂ) :=
  {z | z ∈ starDomain k ∧ ∀ j, UsesSlot k j → (slotRotInv j z).2.re < 103 / 50}

/-- The map back to the box of a constituent. -/
def kindBack : Constituent → ℝ × ℂ → V
  | .node => nodeBack
  | .leaf => leafBack ∘ planeChart.symm
  | .diskLeaf => endBack ∘ planeChart.symm

/-- The map back to the box of an edge at the end `β`. -/
def dataBack (d : Bool → Constituent × Bool) (β : Bool) : ℝ × ℂ → V :=
  endRead β (d false).1 (d true).1 (d false).2 (d true).2

theorem planeChart_symm_apply (z : ℝ × ℂ) : planeChart.symm z = !₂[z.2.re, z.2.im, z.1] := rfl

theorem slotRotInv_zero' (z : ℝ × ℂ) : slotRotInv 0 z = z := by simp [slotRotInv, slotDir]

theorem endSlotOf_usesSlot (k : Constituent) (j : Fin k.numEnds) : UsesSlot k (endSlotOf k j) := by
  cases k
  · exact Or.inl rfl
  all_goals exact Or.inr (Fin.ext (Nat.lt_one_iff.1 j.isLt))

theorem endSlotOf_eq_zero {k : Constituent} (hk : k ≠ .node) (j : Fin k.numEnds) :
    endSlotOf k j = 0 :=
  (endSlotOf_usesSlot k j).resolve_left hk

theorem re_lt_of_mem_backBody {k : Constituent} {z : ℝ × ℂ} (hz : z ∈ backBody k)
    (j : Fin k.numEnds) : (slotRotInv (endSlotOf k j) z).2.re < 103 / 50 :=
  hz.2 _ (endSlotOf_usesSlot k j)

theorem holeDist_pos {z : ℝ × ℂ} (hz : z ∈ leafDomain) : 0 < holeDist (planeChart.symm z) := by
  have h : 0 < ‖z.2‖ ^ 2 := by have := hz.2; positivity
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  simp only [holeDist, planeChart_symm_apply]
  simp
  rcases eq_or_ne z.2.re 0 with h0 | h0
  · rw [h0] at h ⊢
    have : z.2.im ≠ 0 := fun e => by simp [e] at h
    have hb : (0 : ℝ) < breadth := by norm_num [breadth]
    simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · positivity

/-- A map of space of positive Jacobian, read from the coordinates `(u, v, h)`, preserves
orientation. -/
theorem preservesAt_comp_planeChart_symm {g : V → V} {z : ℝ × ℂ}
    (hg : PosDerivAt g (planeChart.symm z)) :
    stdOr.PreservesAt (Manifold.Orientation.euclidean 3) (g ∘ planeChart.symm) z := by
  have hid : PosDerivAt (id : V → V) (planeChart.symm z) :=
    ⟨ContinuousLinearMap.id ℝ V, hasFDerivAt_id _, by simp⟩
  have hp : (Manifold.Orientation.euclidean 3).PreservesAt stdOr planeChart (planeChart.symm z) :=
    preservesAt_planeChart_comp hid
  obtain ⟨L, hL, hd⟩ := hg
  have hg' : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) g
      (planeChart.symm z) := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (Module.Basis.orientation_reindex _ _).symm
      (Module.Basis.orientation_reindex _ _).symm ?_
    have hfun : (fun i => mfderiv (𝓡 3) (𝓡 3) g (planeChart.symm z)
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
        fun i => L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
      funext i
      rw [mfderiv_eq_fderiv, hL.fderiv]
      rfl
    suffices h : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        fun i => L ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) from
      lt_of_lt_of_eq h (congrArg (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det hfun.symm)
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis] at hd
    rw [Module.Basis.det_apply]
    refine hd.trans_eq (congrArg Matrix.det ?_)
    ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  have hψj : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      ((g ∘ planeChart.symm) ∘ planeChart) (planeChart.symm z) :=
    hg'.congr_of_eventuallyEq (Eventually.of_forall fun p => by simp only [comp_apply,
      ContinuousLinearEquiv.symm_apply_apply])
  have hd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g ∘ planeChart.symm)
      (planeChart (planeChart.symm z)) := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact mdifferentiableAt_iff_differentiableAt.2
      (hL.differentiableAt.comp z planeChart.symm.differentiableAt)
  have := hp.of_comp_right hψj hd' planeChart.differentiableAt.mdifferentiableAt
  rwa [ContinuousLinearEquiv.apply_symm_apply] at this

theorem contDiffOn_kindBack (k : Constituent) : ContDiffOn ℝ ∞ (kindBack k) (backBody k) := by
  cases k
  · exact contDiff_nodeBack.contDiffOn
  · intro z hz
    exact ((contDiff_endBack.contDiffAt.comp _ (contDiffAt_holePush (holeDist_pos hz.1))).comp z
      planeChart.symm.contDiff.contDiffAt).contDiffWithinAt
  · exact (contDiff_endBack.comp planeChart.symm.contDiff).contDiffOn

theorem preservesAt_kindBack (k : Constituent) {z : ℝ × ℂ} (hz : z ∈ backBody k) :
    stdOr.PreservesAt (Manifold.Orientation.euclidean 3) (kindBack k) z := by
  cases k
  · exact preservesAt_comp_planeChart_symm (g := nodeSettle ∘ starBack ∘ armLower)
      (posDerivAt_nodeBack hz.1)
  · exact preservesAt_comp_planeChart_symm (g := leafBack)
      (PosDerivAt.comp (g := endBack) (f := holePush) (posDerivAt_endBack _)
        (posDerivAt_holePush (holeDist_pos hz.1)))
  · exact preservesAt_comp_planeChart_symm (g := endBack) (posDerivAt_endBack _)

theorem injOn_kindBack (k : Constituent) : InjOn (kindBack k) (backBody k) := by
  cases k
  · exact injOn_nodeBack.mono fun z hz => hz.1
  · exact fun z hz z' hz' h =>
      planeChart.symm.injective (injOn_leafBack (holeDist_pos hz.1) (holeDist_pos hz'.1) h)
  · exact (injective_endBack.comp planeChart.symm.injective).injOn

theorem mapsTo_kindBack (k : Constituent) : MapsTo (kindBack k) (backBody k) k.region := by
  intro z hz
  cases k
  · exact nodeBack_mem ⟨hz.1, fun j => hz.2 j (Or.inl rfl)⟩
  all_goals
    have h := hz.2 0 (Or.inr rfl)
    rw [slotRotInv_zero'] at h
  · exact leafBack_mem (holeDist_pos hz.1) (by simpa [planeChart_symm_apply] using h)
  · exact endBack_mem (q := planeChart.symm z) (by simpa [planeChart_symm_apply] using h)

/-- On the start of the box around the band at an end the map at a constituent is the arm. -/
theorem kindBack_arm (k : Constituent) (j : Fin k.numEnds) {q : ℝ × ℂ}
    (hq : slotRot (endSlotOf k j) q ∈ starDomain k) (h : 17 / 10 < q.2.re) :
    kindBack k (slotRot (endSlotOf k j) q) = k.turn j (armCoords k (planeChart.symm q)) := by
  have h0 : 17 / 10 ≤ planeChart.symm q 0 := by simpa [planeChart_symm_apply] using h.le
  cases k
  · show nodeBack _ = nodeTurn (endSlotOf .node j) _
    rw [nodeBack_slotRot]
    refine congrArg _ (nodeBack_arm h0 fun i hi => ?_)
    have hs := isSlender_of_mem (show slotRot (endSlotOf .node j) q ∈ nodeDomain from hq)
      (i + endSlotOf .node j) (0 + endSlotOf .node j) fun e => hi (add_right_cancel e)
    simp only [axial_starBack_armLower, starBack_slotRot, axial_nodeTurn, add_sub_cancel_right]
      at hs
    refine (hs.resolve_right (not_lt.2 ?_)).le
    rw [reach_axial_eq, slotRotInv_zero']
    linarith
  · rw [endSlotOf_eq_zero (k := .leaf) (by decide), slotRot_zero,
      Canon.ClasperModels.turn_eq_self (by decide)]
    exact leafBack_arm h0
  · rw [endSlotOf_eq_zero (k := .diskLeaf) (by decide), slotRot_zero,
      Canon.ClasperModels.turn_eq_self (by decide)]
    exact endBack_arm (k := .diskLeaf) (by decide) h0

/-- A point of a constituent goes beyond `4` along an arm only over the box around its band. -/
theorem re_slotRotInv_of_four_lt {k : Constituent} (j : Fin k.numEnds) {z : ℝ × ℂ}
    (hz : z ∈ backBody k) {r : V} (hr : 4 < r 0) (he : kindBack k z = k.turn j r) :
    17 / 10 < (slotRotInv (endSlotOf k j) z).2.re := by
  have key : ∀ {u s : ℝ}, 4 < axisRun u s → 17 / 10 < u := fun {u s} h => by
    by_contra hu
    have h4 : armRun u ≤ 4 := not_lt.1 fun h' => hu (four_lt_armRun_iff.1 h')
    have h0 : 0 ≤ slotStep u := step_nonneg
    have h1 : slotStep u ≤ 1 := step_le_one
    rw [axisRun] at h
    nlinarith [(abs_lt.1 (abs_settle_lt s)).2]
  cases k
  · have h := congrArg (fun p : V => p (endSlotOf .node j)) he
    simp only [Constituent.turn, nodeTurn, sub_self] at h
    rw [← reach_axial_eq, ← axial_starBack_armLower]
    exact key (hr.trans_le h.ge)
  all_goals
    rw [endSlotOf_eq_zero (by decide), slotRotInv_zero']
    rw [Canon.ClasperModels.turn_eq_self (by decide)] at he
    have h := congrArg (fun p : V => p 0) he
  · set p := planeChart.symm z with hp
    have hd := holeDist_pos hz.1
    have hu : 17 / 10 < holePush p 0 := key (s := holePush p 0)
      (by simpa [kindBack, leafBack, endBack, endSettle, endSolve, ← hp] using hr.trans_le h.ge)
    have hs : 16 / 25 ≤ holeDist p := by
      by_contra hs
      have hM : holeLift (holeDist p) < 16 / 25 := by
        have e : holeLift (16 / 25) = 16 / 25 := mix_eq_right (by norm_num) le_rfl
        exact e ▸ strictMono_of_exists_hasDerivAt exists_hasDerivAt_holeLift (not_le.1 hs)
      rw [← holeDist_holePush hd, holeDist] at hM
      nlinarith [sq_nonneg (holePush p 1 / breadth)]
    rw [holePush_eq_self hs] at hu
    simpa [hp, planeChart_symm_apply] using hu
  · exact key (s := z.2.re)
      (by simpa [kindBack, endBack, endSettle, endSolve, planeChart_symm_apply]
        using hr.trans_le h.ge)

/-- On the start of the box around the band the map of an edge is the arm of the constituent at
that end, joined by the sense there. -/
theorem dataBack_arm (d : Bool → Constituent × Bool) (β : Bool) {q : ℝ × ℂ}
    (h : q.2.re < 103 / 50) :
    dataBack d β q =
      edgeTurn β (joinMap (d β).2 (armCoords (d β).1 (planeChart.symm q))) := by
  set Q := planeChart.symm q with hQ
  have h0 : Q 0 < 103 / 50 := by simpa [hQ, planeChart_symm_apply] using h
  cases β
  · have e := halfBack_arm (d false).1 h0.le
    simp only [dataBack, endRead, Bool.false_eq_true, if_false, ← hQ, edgeBack,
      show Q 0 ≤ 13 / 5 by linarith, if_true, e]
    cases (d false).2 <;> ext i <;> fin_cases i <;> simp [sideTurn, twistSign, edgeTurn, joinMap]
  · have e := halfBack_arm (d true).1 h0.le
    have hf : planeChart.symm (stdFlip ((d false).2 == (d true).2) q) =
        planeFlip ((d false).2 == (d true).2) Q := by
      rw [ContinuousLinearEquiv.symm_apply_eq, planeChart_planeFlip, hQ,
        ContinuousLinearEquiv.apply_symm_apply]
    have hn : ¬ planeFlip ((d false).2 == (d true).2) Q 0 ≤ 13 / 5 := by simp [planeFlip]; linarith
    simp only [dataBack, endRead, if_true, hf, edgeBack, hn, if_false, planeFlip_planeFlip, e]
    cases (d false).2 <;> cases (d true).2 <;> ext i <;> fin_cases i <;>
      simp [sideTurn, boxFlip, twistSign, edgeTurn, joinMap]

theorem armCoords_mem_joint (k : Constituent) {p : V} (h : 17 / 10 < p 0) (h' : p 0 < 103 / 50) :
    armCoords k p ∈ joint := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [armCoords] using (four_lt_armRun_iff.2 h).le
  · simpa [armCoords] using (armRun_lt_six h').le
  all_goals exact abs_le.1 (by simpa [armCoords] using (abs_settle_lt _).le)

/-- **The star model of the box models.** -/
def backModel : StarModel where
  body := backBody
  bodyMap := kindBack
  endMap := dataBack
  twist d := (d false).2 == (d true).2
  isOpen_body k := by
    have hc : ∀ j : Fin 3, Continuous fun z : ℝ × ℂ => (slotRotInv j z).2.re := fun j =>
      Complex.continuous_re.comp (continuous_const.mul continuous_snd)
    have ho : IsOpen (starDomain k) := by
      cases k
      exacts [isOpen_nodeDomain, isOpen_leafDomain, isOpen_diskLeafDomain]
    have e : backBody k = starDomain k ∩
        ⋂ j, {z : ℝ × ℂ | UsesSlot k j → (slotRotInv j z).2.re < 103 / 50} := by
      ext z; simp [backBody]
    rw [e]
    refine ho.inter (isOpen_iInter_of_finite fun j => ?_)
    by_cases hj : UsesSlot k j
    · simpa [hj] using isOpen_lt (hc j) continuous_const
    · simp [hj]
  body_subset k z hz := hz.1
  cover k z hz := by
    by_cases h : ∀ j, UsesSlot k j → (slotRotInv j z).2.re < 103 / 50
    · exact Or.inl ⟨hz, h⟩
    simp only [not_forall, not_lt] at h
    obtain ⟨j, hj, hre⟩ := h
    refine Or.inr ?_
    obtain ⟨j', rfl⟩ : ∃ j' : Fin k.numEnds, endSlotOf k j' = j := by
      cases k
      · exact ⟨j, rfl⟩
      all_goals exact ⟨⟨0, by decide⟩, (hj.resolve_left (by decide)).symm⟩
    refine mem_iUnion.2 ⟨j', slotRotInv (endSlotOf k j') z, ?_, slotRot_slotRotInv _ _⟩
    have hdisc : (|z.1| < 1 ∧ ‖z.2‖ < 3) ∨
        slotRotInv (endSlotOf k j') z ∈ stdStrip := by
      cases k
      · rcases hz with hd | hs
        · exact Or.inl hd
        · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hs
          refine Or.inr ?_
          by_cases hi : i = endSlotOf Constituent.node j'
          · rw [← hi, slotRotInv_slotRot]; exact hw
          · exfalso
            have h1 := (isSlender_of_mem (show slotRot i w ∈ nodeDomain from
              Or.inr (mem_iUnion.2 ⟨i, w, hw, rfl⟩))) i (endSlotOf Constituent.node j') hi
            simp only [axial_starBack_armLower, reach_axial_eq] at h1
            have h2 := re_slotRotInv_le_of_ne (show slotRot i w ∈ nodeDomain from
              Or.inr (mem_iUnion.2 ⟨i, w, hw, rfl⟩)) hi (by linarith)
            rw [slotRotInv_slotRot] at h2
            obtain ⟨-, hw0, -, hw3⟩ := hw
            have e : (slotRotInv (endSlotOf Constituent.node j') (slotRot i w)).2.re ≤
                -w.2.re / 2 + Real.sqrt 3 / 2 * |w.2.im| := by
              have := re_slotRotInv_le (Ne.symm hi) (slotRot i w)
              rw [slotRotInv_slotRot] at this
              linarith
            have h3 : Real.sqrt 3 ≤ 7 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            nlinarith [abs_nonneg w.2.im, Real.sqrt_nonneg 3]
      all_goals
        rw [endSlotOf_eq_zero (by decide), slotRotInv_zero']
      · exact hz.1.imp id id
      · exact hz.imp id id
    rcases hdisc with ⟨h1, h2⟩ | ⟨h1, -, h2, h3⟩
    · set w := slotRotInv (endSlotOf k j') z
      have hn : ‖w.2‖ < 3 := by rwa [norm_slotRotInv_snd]
      have hsq : w.2.re * w.2.re + w.2.im * w.2.im < 9 := by
        have := Complex.sq_norm w.2
        rw [Complex.normSq_apply] at this
        nlinarith [norm_nonneg w.2]
      exact ⟨h1, by linarith, by nlinarith [sq_nonneg w.2.im],
        abs_lt.2 ⟨by nlinarith, by nlinarith⟩⟩
    · exact ⟨h1, by linarith, h2, h3⟩
  contDiffOn_bodyMap := contDiffOn_kindBack
  contDiffOn_endMap d β := (contDiff_endRead _ _ _ _ _).contDiffOn
  preservesAt_bodyMap k _ hz := preservesAt_kindBack k hz
  preservesAt_endMap d β q _ := by
    have hs : ∀ (s : Bool) (p : V), PosDerivAt (sideTurn s) p := fun s p => by
      let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
        { toFun := sideTurn s
          map_add' := fun a b => by ext i; fin_cases i <;> simp [sideTurn] <;> ring
          map_smul' := fun c a => by ext i; fin_cases i <;> simp [sideTurn] <;> ring }
      refine ⟨L, L.hasFDerivAt, ?_⟩
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      cases s <;> simp [L, sideTurn, twistSign, LinearMap.toMatrix_apply]
    set b := (d false).2 == (d true).2
    set G := sideTurn (d false).2 ∘ edgeBack (d false).1 (d true).1 b
    have hG : ∀ p, PosDerivAt G p := fun p =>
      PosDerivAt.comp (hs _ _) (posDerivAt_edgeBack _ _ _ p)
    cases β
    · exact preservesAt_comp_planeChart_symm (g := G) (hG _)
    · refine (preservesAt_comp_planeChart_symm (g := G ∘ planeFlip b)
        (PosDerivAt.comp (hG _) (posDerivAt_planeFlip b _))).congr_of_eventuallyEq
          (Eventually.of_forall fun z => ?_)
      have hf : planeFlip b (planeChart.symm z) = planeChart.symm (stdFlip b z) := by
        rw [eq_comm, ContinuousLinearEquiv.symm_apply_eq, planeChart_planeFlip,
          ContinuousLinearEquiv.apply_symm_apply]
      simp [G, dataBack, endRead, hf, b]
  injOn_bodyMap := injOn_kindBack
  injOn_endMap d β := (injective_endRead _ _ _ _ _).injOn
  mapsTo_bodyMap := mapsTo_kindBack
  mapsTo_endMap d β _ hq := endRead_mem _ _ _ _ _ hq
  mem_endBox k j z hz r hr d β hd β' q hq he hbody := by
    obtain ⟨q', hq', he'⟩ : ∃ q' ∈ stdOverlap,
        dataBack d β q' = edgeTurn β (joinMap (d β).2 r) := by
      cases β <;> cases β'
      · exact ⟨q, hq, he⟩
      · exact ⟨_, stdOverlap_stdFlip_mem _ hq, ((endRead_eq_iff _ _ _ _ _ _).2
          (stdFlip_stdFlip _ _).symm).trans he⟩
      · exact ⟨_, stdOverlap_stdFlip_mem _ hq,
          (((endRead_eq_iff _ _ _ _ q _).2 rfl).symm).trans he⟩
      · exact ⟨q, hq, he⟩
    have hb := (endRead_bounds β (d false).1 (d true).1 (d false).2 (d true).2 hq').1
    have hr4 : 4 < r 0 := by
      rw [show endRead β _ _ _ _ q' = edgeTurn β (joinMap (d β).2 r) from he', abs_lt] at hb
      revert hb
      cases β <;> simp [edgeTurn, joinMap] <;> intros <;> linarith
    have hu := re_slotRotInv_of_four_lt j hz hr4 hbody
    set w := slotRotInv (endSlotOf k j) z with hw
    have hzw : slotRot (endSlotOf k j) w = z := slotRot_slotRotInv _ _
    have harm := kindBack_arm k j (q := w) (by rw [hzw]; exact hz.1) hu
    rw [hzw, hbody] at harm
    have hr' : r = armCoords k (planeChart.symm w) :=
      Canon.Clasper.nodeTurn_injective _ harm
    have hd' : dataBack d β w = dataBack d β q' := by
      rw [dataBack_arm d β (re_lt_of_mem_backBody hz j), hd, ← hr', he']
    exact ⟨q', hq', by rw [← injective_endRead _ _ _ _ _ hd', hzw]⟩
  agree k j q hq hb d β hd := by
    have hlt := re_lt_of_mem_backBody hb j
    rw [slotRotInv_slotRot] at hlt
    refine ⟨armCoords k (planeChart.symm q), armCoords_mem_joint k ?_ ?_,
      kindBack_arm k j hb.1 hq.2.1, ?_⟩
    · simpa [planeChart_symm_apply] using hq.2.1
    · simpa [planeChart_symm_apply] using hlt
    · rw [dataBack_arm d β hlt, hd]
  endMap_eq_iff d q _ q' _ := endRead_eq_iff _ _ _ _ q q'

/-- The star model sends the axis of a disk-leaf's chart, and only it, to the axis. -/
theorem backModel_axis : ∀ p ∈ backModel.body .diskLeaf,
    (backModel.bodyMap .diskLeaf p 0 = 0 ∧ backModel.bodyMap .diskLeaf p 1 = 0) ↔ p.2 = 0 :=
  fun p _ => (endBack_axis (planeChart.symm p)).trans (by
    simp [planeChart_symm_apply, Complex.ext_iff])

end Clasper.ModelBridge

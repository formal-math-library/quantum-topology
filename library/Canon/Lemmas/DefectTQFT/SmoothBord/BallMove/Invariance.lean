/-
Invariance under Pachner moves is invariance under exchanges of functions.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.BallMove.Exchange
import Canon.Lemmas.DefectTQFT.SmoothBord.BallMove.OuterPart
import Canon.Lemmas.DefectTQFT.SmoothBord.LinkedValue

/-!
# Pachner moves and exchanges of functions

Two families of functions on a bordism that differ by an exchange in normal form have duals that
differ in a ball, where they are dual to the two sides of a Pachner move.

## Main results

* `DefectTQFT.IsOuterDual.isCut`: the dual of a family in normal form consists of the dual of one
  side of the move and of the rest.
* `DefectTQFT.DualLabels.IsInvariant.isExchangeInvariant`: a monoidal functor that takes one
  value on the two balls of each Pachner move does not see exchanges.
-/

open Set Filter Topology Metric SignedModel MaximalAtlas Manifold OrientedStratified CategoryTheory
open scoped ContDiff Manifold

noncomputable section

universe u v w v₁ v₂

namespace DefectTQFT

variable {m : ℕ} {L : Fin (m + 2) → Type u} {A : DualLabels L}
  {F : (adjacencyLevel.{u} (m + 1)).Maps L} {X Y : BordismB.ClosedOrientedManifold m}
  {W : BordismB X Y} {V₁ : Type v₁} {V₂ : Type v₂} [Fintype V₁] [LinearOrder V₁] [Fintype V₂]
  [LinearOrder V₂] {l₁ : X.carrier → V₁ → ℝ} {l₂ : Y.carrier → V₂ → ℝ} {N : ℕ}
  {G G' : W.carrier → Fin N → ℝ} {i : Euc (m + 1) → W.carrier} (hi : IsInnerBall W i)
  (hA : A.HasDualModels F)
  (h₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) l₁ x)
  (h₂ : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y.orientation)) l₂ x)
  {q : Fin (m + 3) ↪o Fin N} {p : Fin (m + 3) → Euc (m + 1)} {h : Fin (m + 3) → ℝ}
  (hp : ∀ v, AffineIndependent ℝ fun w : {w : Fin (m + 3) // w ≠ v} => p w)
  (hG : W.IsTransverseFamily l₁ l₂ G) (hr : IsRaised 2 G i q p h)
  (hE : ∀ x, IsTransverseAt (ofOrientation (Manifold.Orientation.euclidean (m + 1)))
    (raisedFunctions p h) x)

namespace IsInnerBall

include hi

section

include hr

/-- In the ball the dual has the strata of the functions of the move. -/
theorem isOrientedIsoAt_dual {z : Euc (m + 1)} (hz : z ∈ ball 0 2) :
    (Stratification.ofLargest ((-1) ^ m) _ _ hE).toHalf.IsOrientedIsoAt
      (hG.dual hA h₁ h₂).strat i z := by
  obtain ⟨φ, hφ, hφi⟩ := hr.exists_isOrientedIsoAt hi hG hE hz
  exact (hφi.toHalf.comp ((hG.exists_isCollared _ h₁ h₂).choose_spec.2.isOrientedIsoAt
    (φ z))).congr hφ.symm

include hE

/-- Near the unit sphere the strata of the dual are products. -/
theorem isOrientedIsoAt_sphereSeam (y : UnitSphere m) :
    ((dualSphere hA hp).strat.prodHalf.comap Gluing.expLine
      (Gluing.isOpenEmbedding_expLine _)).IsOrientedIsoAt (hG.dual hA h₁ h₂).strat (i ∘ sphereSeam)
        (y, 0) := by
  have h1 := isOrientedIsoAt_outerCollar (s := (-1) ^ m) (isTransverseAt_roundSphere hp) hE
    (g := Real.log) (q := Gluing.expLine (y, 0)) (Real.exp_pos 0)
    ((eventually_ne_nhds (Real.exp_ne_zero 0)).mono fun t ht => Real.contDiffAt_log.2 ht)
    (by simp [Gluing.expLine]) (by norm_num [Gluing.expLine])
  refine ((Stratification.isOrientedIsoAt_comap _ _ (Gluing.isOpenEmbedding_expLine _) (y, 0)).comp
    (h1.comp (hi.isOrientedIsoAt_dual hA h₁ h₂ hG hr hE (by simp [Gluing.expLine])))).congr ?_
  have h2 : ∀ᶠ r : UnitSphere m × ℝ in 𝓝 (y, 0), r.2 ≤ 1 / 12 :=
    continuous_snd.continuousAt.eventually (Iic_mem_nhds (by norm_num))
  exact h2.mono fun r hr => congrArg i ((sphereSeam_of_le hr).trans
    (congrArg (fun t => Real.exp t • (r.1 : Euc (m + 1))) (Real.log_exp r.2).symm))

theorem label_sphereSeam (y : UnitSphere m) :
    (hG.dual hA h₁ h₂).label (i (sphereSeam (y, 0))) = (dualSphere hA hp).label y :=
  (A.labelAt_eq (hi.isOrientedIsoAt_sphereSeam hA h₁ h₂ hp hG hr hE y).2).trans
    ((A.labelAt_eq (Stratification.isOrientedIsoAt_comap (dualSphere hA hp).strat.prodHalf
      Gluing.expLine (Gluing.isOpenEmbedding_expLine _) (y, 0)).2).symm.trans
        (A.labelAt_prodHalf fun _ => id))

end

/-- Outside the unit ball the dual has the strata of any family with the same functions there. -/
theorem isOrientedIsoAt_outerPart (hG' : W.IsTransverseFamily l₁ l₂ G')
    (hGG : ∀ y ∉ i '' closedBall 0 (2 / 3), G' y = G y) (hO : IsOpen (outerPart i))
    (x : outerPart i) :
    (Stratification.ofLargest ((-1) ^ m) _ _
      (isTransverseAt_outerAtlas hG hO)).toHalf.IsOrientedIsoAt
      (hG'.dual hA h₁ h₂).strat (fun x => innerVal (X := W.carrier) x.1) x := by
  have h1 : ∀ᶠ y in 𝓝 x, G' (innerVal y.1) = G (innerVal y.1) :=
    ((isOpenEmbedding_innerVal.continuous.comp continuous_subtype_val).continuousAt.eventually
      ((hi.isClosed_image (r := 2 / 3) (by norm_num)).isOpen_compl.mem_nhds fun h => x.2
        (image_mono (closedBall_subset_closedBall (by norm_num)) h))).mono fun y hy => hGG _ hy
  exact (isOrientedIsoAt_ofLargest (isTransverseAt_outerAtlas hG hO) hG'.isTransverseAt
    (isIsoAt_comap _ _ hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph x)
    (strictMono_id.strictMonoOn _)
    ((congrArg largest h1.self_of_nhds).trans Finset.image_id.symm) (μ := 1)
    (h1.mono fun y hy => ⟨continuousAt_const, one_pos, fun v _ w _ => by simp [hy]⟩)).toHalf.comp
      ((hG'.exists_isCollared _ h₁ h₂).choose_spec.2.isOrientedIsoAt x.1)

end IsInnerBall

/-- The decorated bordism `U` is the dual of the functions `G` outside the unit ball `i`. -/
structure IsOuterDual (i : Euc (m + 1) → W.carrier) (G : W.carrier → Fin N → ℝ)
    (U : DecoratedBord ((closedDual hA h₁).sum (dualSphere hA hp)) (closedDual hA h₂))
    (j : U.carrier → W.carrier) : Prop where
  continuous : Continuous j
  injective : Function.Injective j
  range_eq : range j = (i '' ball 0 1)ᶜ
  isIsoAt : ∀ {G'} (hG' : W.IsTransverseFamily l₁ l₂ G'),
    (∀ y ∉ i '' closedBall 0 (2 / 3), G' y = G y) → ∀ y ∈ U.strat.interior,
      U.strat.IsIsoAt (hG'.dual hA h₁ h₂).strat j y ∧ (hG'.dual hA h₁ h₂).label (j y) = U.label y
  exists_in : ∃ δ > 0, ∀ y t, j (U.inCollar.toFun (.inl y, t)) = lowCollar W.inCollar δ (y, t)
  apply_seam : ∀ y t, j (U.inCollar.toFun (.inr y, t)) = i (sphereSeam (y, t))
  exists_out : ∃ δ > 0, ∀ r, j (U.outCollar.toFun r) = lowCollar W.outCollar δ r

include hi hG hr hE in
theorem exists_isOuterDual : ∃ U j, IsOuterDual hA h₁ h₂ hp i G U j := by
  have hO := hi.isOpen_outerPart
  have := hi.compactSpace_compl
  obtain ⟨δ, hδ, c, d, hc, hcl, hcr, hd⟩ := hi.exists_isCollared hA h₁ h₂ hp hG hr hE hO
  refine ⟨.ofLargest hA (fun x => ?_) (fun _ => rfl) _ hc
    (hi.isFrontierFinite hA h₁ h₂ hp hG hr hδ (fun _ => rfl) hc hcl hcr hd), Subtype.val,
    continuous_subtype_val, Subtype.val_injective, Subtype.range_val, fun hG' hGG y hy => ?_,
    ⟨δ, hδ, hcl⟩, hcr, δ, hδ, hd⟩
  · rcases x with x | x
    · exact (A.labelAt_eq (Stratification.isOrientedIsoAt_inl x).2).symm
    · exact (A.labelAt_eq (Stratification.isOrientedIsoAt_inr x).2).symm
  · obtain ⟨x, rfl⟩ := hc.interior_strat.le hy
    have h3 := (hc.isOrientedIsoAt x).of_comp_right (g := Subtype.val)
      (hi.isOrientedIsoAt_outerPart hA h₁ h₂ hG hG' hGG hO x)
    exact ⟨h3.2, A.labelAt_eq h3.2⟩

theorem coe_ballCollar {r : UnitSphere m × ℝ} (hr : -(1 / 12) ≤ r.2) (h0 : r.2 ≤ 0) :
    (ballCollar (r.1, ⟨-r.2, neg_nonneg.2 h0⟩) : Euc (m + 1)) = sphereSeam r := by
  change Real.exp (-SmoothReparam.shrink (1 / 3) (-r.2)) • (r.1 : Euc (m + 1)) = sphereSeam r
  rw [SmoothReparam.shrink_of_le (by norm_num) (by linarith), sphereSeam_of_le (by linarith),
    neg_neg]

theorem coe_ballCollar_zero (y : UnitSphere m) :
    (ballCollar (y, halfLineZero) : Euc (m + 1)) = sphereSeam (y, 0) := by
  rw [← coe_ballCollar (by norm_num) le_rfl]
  exact congrArg (fun t => (ballCollar (y, t) : Euc (m + 1))) (Subtype.ext neg_zero.symm)

variable {hA h₁ h₂ hp}

/-- **The dual of a family in normal form** consists of the dual of one side of the Pachner move and
of the rest, which is the same for all families with the same functions outside the ball. -/
theorem IsOuterDual.isCut {U : DecoratedBord ((closedDual hA h₁).sum (dualSphere hA hp))
      (closedDual hA h₂)} {j : U.carrier → W.carrier} (hU : IsOuterDual hA h₁ h₂ hp i G' U j)
    (hi : IsInnerBall W i) (hG : W.IsTransverseFamily l₁ l₂ G) (hr : IsRaised 2 G i q p h)
    (hE : ∀ x, IsTransverseAt (ofOrientation (Manifold.Orientation.euclidean (m + 1)))
      (raisedFunctions p h) x) (hGG : ∀ y ∉ i '' closedBall 0 (2 / 3), G y = G' y) :
    LabelledBord.IsCut (hG.dual hA h₁ h₂).toLabelledBord (dualBall hA hp hE).toLabelledBord
      U.toLabelledBord (fun x => i x.1) j (i ∘ sphereSeam) := by
  have hb (x : closedBall (0 : Euc (m + 1)) 1) : x.1 ∈ ball 0 2 :=
    closedBall_subset_ball one_lt_two x.2
  have hleft (x : ball (0 : Euc (m + 1)) 1) :=
    ((isCollared_closedBall hA hp hE).isOrientedIsoAt x).of_comp_right (g := fun x => i x.1)
      ((isOrientedIsoAt_ofLargest_comp (isTransverseAt_ballAtlas hE) hE
        (isIsoAt_comap _ _ isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph x)).toHalf.comp
        (hi.isOrientedIsoAt_dual hA h₁ h₂ hG hr hE (ball_subset_ball one_le_two x.2)))
  obtain ⟨hδ, -⟩ := (hG.exists_isCollared ((-1) ^ m) h₁ h₂).choose_spec
  obtain ⟨ε, hε, hin⟩ := hU.exists_in
  obtain ⟨ε', hε', hout⟩ := hU.exists_out
  exact
  { continuous_left := continuous_iff_continuousAt.2 fun x => (hi.isLocalDiffeomorphAt _
      (hb x)).contMDiffAt.continuousAt.comp continuous_subtype_val.continuousAt
    continuous_right := hU.continuous
    injective_left := fun x y hxy => Subtype.ext (hi.injOn (hb x) (hb y) hxy)
    injective_right := hU.injective
    cover := fun x => by
      by_cases hx : x ∈ i '' ball 0 1
      · obtain ⟨z, hz, rfl⟩ := hx
        exact .inl ⟨⟨z, ball_subset_closedBall hz⟩, rfl⟩
      · exact .inr (hU.range_eq.ge hx)
    eq_iff := fun x y => by
      refine ⟨fun hxy => ?_, fun ⟨z, hx, hy⟩ => ?_⟩
      · obtain ⟨z, hz⟩ := exists_ballCollar_eq (x := x) fun hx =>
          hU.range_eq.le ⟨y, rfl⟩ ⟨x.1, hx, hxy⟩
        refine ⟨z, hz.symm, hU.injective (hxy.symm.trans ?_)⟩
        exact (congrArg (fun x => i x.1) hz).symm.trans
          ((congrArg i (coe_ballCollar_zero z)).trans (hU.apply_seam z halfLineZero).symm)
      · exact (congrArg (fun x => i x.1) hx).trans ((congrArg i (coe_ballCollar_zero z)).trans
          ((hU.apply_seam z halfLineZero).symm.trans (congrArg j hy).symm))
    isIsoAt_left := fun x hx => by
      obtain ⟨x, rfl⟩ := (isCollared_closedBall hA hp hE).interior_strat.le hx
      exact (hleft x).2
    isIsoAt_right := fun y hy => (hU.isIsoAt hG hGG y hy).1
    isOrientedIsoAt := hi.isOrientedIsoAt_sphereSeam hA h₁ h₂ hp hG hr hE
    eq_left := fun z => by
      have h1 : ∀ᶠ r : UnitSphere m × ℝ in 𝓝 (z, 0), -(1 / 12) ≤ r.2 :=
        continuous_snd.continuousAt.eventually (Ici_mem_nhds (by norm_num))
      exact h1.mono fun r hr h0 => (congrArg i (coe_ballCollar hr h0)).symm
    eq_right := fun z => .of_forall fun r hr => (hU.apply_seam r.1 ⟨r.2, hr⟩).symm
    exists_in := ⟨_, lt_min (div_pos hε four_pos) (div_pos hδ four_pos), fun y t ht =>
      (hin y t).trans ((lowCollar_of_le hε (ht.le.trans (min_le_left _ _))).trans
        (lowCollar_of_le hδ (ht.le.trans (min_le_right _ _))).symm)⟩
    exists_out := ⟨_, lt_min (div_pos hε' four_pos) (div_pos hδ four_pos), fun r hr =>
      (hout r).trans ((lowCollar_of_le hε' (hr.le.trans (min_le_left _ _))).trans
        (lowCollar_of_le hδ (hr.le.trans (min_le_right _ _))).symm)⟩
    label_left := fun x hx => by
      obtain ⟨x, rfl⟩ := (isCollared_closedBall hA hp hE).interior_strat.le hx
      exact A.labelAt_eq (hleft x).2
    label_right := fun y hy => (hU.isIsoAt hG hGG y hy).2
    label_seam := hi.label_sphereSeam hA h₁ h₂ hp hG hr hE }

/-- **Exchanges of functions**: a monoidal functor that takes one value on the two balls of each
Pachner move takes one value on the duals of any two families that differ by an exchange in normal
form. -/
theorem DualLabels.IsInvariant.isExchangeInvariant {C : Type v} [Category.{w} C]
    [MonoidalCategory C] {Z : DecoratedClosed F ⥤ C} [Z.Monoidal]
    (hZ : DualLabels.IsInvariant hA Z) (W : BordismB X Y)
    (h₁ : ∀ x, IsTransverseAt (ofOrientation (endOrientation X.orientation)) l₁ x)
    (h₂ : ∀ x, IsTransverseAt (ofOrientation (endOrientation Y.orientation)) l₂ x) :
    IsExchangeInvariant W hA h₁ h₂ Z := by
  intro N i q p c hi hid hp hc hc₀ hcp
  have hi' : IsInnerBall W i :=
    ⟨hi, fun z hz => (hid z hz).1, fun z hz => (hid z hz).2.1, fun z hz => (hid z hz).2.2⟩
  have hE := eventually_isTransverseAt hp hc hc₀ hcp
  have hneg : Tendsto Neg.neg (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => neg_ne_zero.2 (ne_of_gt hs)⟩
  filter_upwards [hZ p c hp hc hc₀ hcp, hE.filter_mono (nhdsWithin_mono _ fun s => ne_of_gt),
    hneg.eventually hE] with s hs hE hE' G G' hG hG' hr hr' hGG
  obtain ⟨U, j, hU⟩ := exists_isOuterDual hi' hA h₁ h₂ hp hG hr hE
  exact DecoratedBord.map_toHom_eq_of_isCut (hU.isCut hi' hG hr hE fun _ _ => rfl)
    (hU.isCut hi' hG' hr' hE' hGG) (hs hE hE')

end DefectTQFT

end

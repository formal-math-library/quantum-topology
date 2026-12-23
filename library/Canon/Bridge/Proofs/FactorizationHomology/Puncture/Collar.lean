/-
The collar of a puncture in the small copy, as a joint joined to the marked interval.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.CollarAssociator
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.TidyPath
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.Transport

/-!
# The collar of a puncture as a joint

For a plane beside a puncture, moved to a small copy of the surface, the plane attached along it
and the push along it form a joint of the surface without the centre of the disc of the chart.  In
the coordinates there the collar is the sector west of the centre, with the axis as its middle
line, and the joint is joined to the marked interval through tidy joints.

## Main definitions

* `FactorizationHomology.Bridge.Puncture.pushMap`: a push along the collar, in the copy.
* `FactorizationHomology.Bridge.Puncture.copyDiscs`: planes of the punctured surface as discs.
* `FactorizationHomology.Bridge.Puncture.collarJoint`: the joint of the collar.

## Main results

* `FactorizationHomology.Bridge.Puncture.exists_tidyPath_collarJoint`.
-/

open Set Metric Topology CategoryTheory
open Canon (SurfaceOrientation DiscEmbeddings PlaneDisc)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

theorem embeddedPlane_planeProd {N : Surface.{u} false} (f : Surface.plane.{u} false ⟶ N)
    (a b : IncreasingMap) (w : ℂ) :
    embeddedPlane (Surface.planeProd a b ≫ f) w = embeddedPlane f ⟨a w.re, b w.im⟩ := by
  rw [embeddedPlane, Surface.Hom.toContinuousMap_comp]
  refine congrArg (Surface.Hom.toContinuousMap f)
    ((ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane ?_))
  refine (Surface.toPlane_forget_map_planeProd _ _ _).trans (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [planePoint_zero, planePoint_one, PlaneMap.prod_apply_zero,
    PlaneMap.prod_apply_one, ModelDisk.toPlane_ofPlane]

namespace Puncture

theorem embeddedPlane_punctureMap {N : Surface.{u} false} (f : Surface.plane.{u} false ⟶ N)
    (w : ℂ) : embeddedPlane (Surface.punctureMap ≫ f) w = embeddedPlane f (collarSector w) := by
  rw [embeddedPlane, Surface.Hom.toContinuousMap_comp]
  refine congrArg (Surface.Hom.toContinuousMap f)
    ((ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane ?_))
  refine (Surface.toPlane_punctureMap _).trans (PiLp.ext fun i => ?_)
  fin_cases i <;>
    simp [planePoint_zero, planePoint_one, ModelDisk.toPlane_ofPlane, collarSector]

variable {M M' : Surface.{u} false} [BoundarylessManifold M.corners M]
  [BoundarylessManifold M'.corners M'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (h : M ≃ₜ M₀)
  {e : Surface.plane.{u} false ⟶ M} {j : M' ⟶ M} {c : Surface.plane.{u} false ⟶ M'}

omit [T2Space M₀] in
/-- The coordinates of the disc of a chart are the squeezed coordinates of the chart. -/
theorem coord_symm_chartDisc (w : ℂ) :
    (chartDisc h e).coord.symm (squeeze 1 w) = h (embeddedPlane e w) := by
  let z : PlaneDisc := ⟨squeeze 1 w, mem_ball_zero_iff.2 (norm_squeeze_one_lt w)⟩
  have hz : spreadDisc z = w :=
    (Homeomorph.symm_apply_eq _).2 (Subtype.ext (congrFun squeeze_one_eq w))
  have e₀ : (chartDisc h e).coord.symm z = (chartDisc h e).1 (0, z) :=
    (chartDisc h e).coord_symm_apply z
  rw [chartDisc_apply, hz] at e₀
  exact e₀

variable (hc : Surface.IsPlaneBesidePuncture e j c)

/-- The punctured surface in the copy. -/
abbrev copyPuncture : M' ≃ₜ ({(chartDisc h e).centrePoint}ᶜ : Set M₀) :=
  punctureHomeomorph h hc.1

/-- Planes of the punctured surface as discs of the copy without the centre. -/
def copyDiscs (r : ℕ) : C(PlanesInto M' r, DiscEmbeddings (punctured (chartDisc h e)) r) :=
  (discsHomeomorph (copyPuncture h hc)
    (isPositiveAt_punctureHomeomorph_iff h hc.1) r : C(_, _)).comp (embeddedDiscs M' r)

theorem copyDiscs_apply {r : ℕ} (g : PlanesInto M' r) (i : Fin r) (z : PlaneDisc) :
    (copyDiscs h hc r g).1 (i, z) = copyPuncture h hc (embeddedPlane (g.1 i) (spreadDisc z)) :=
  rfl

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
/-- The collar in the coordinates at the puncture. -/
theorem coe_copyPuncture_collar (w : ℂ) :
    (copyPuncture h hc (embeddedPlane c w) : M₀) =
      (chartDisc h e).coord.symm (collarCoord w) := by
  rw [show (copyPuncture h hc (embeddedPlane c w) : M₀) =
      h (Surface.Hom.toContinuousMap j (embeddedPlane c w)) from rfl,
    ← embeddedPlane_comp, hc.2, embeddedPlane_punctureMap, collarCoord, coord_symm_chartDisc]

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
theorem coord_copyPuncture_collar (w : ℂ) :
    (copyPuncture h hc (embeddedPlane c w) : M₀) ∈ (chartDisc h e).coord.source ∧
      (chartDisc h e).coord (copyPuncture h hc (embeddedPlane c w)) = collarCoord w := by
  have hm : collarCoord w ∈ (chartDisc h e).coord.target :=
    (chartDisc h e).coord_target.symm ▸ mem_ball_zero_iff.2 (norm_squeeze_one_lt _)
  rw [coe_copyPuncture_collar]
  exact ⟨(chartDisc h e).coord.map_target hm, (chartDisc h e).coord.right_inv hm⟩

theorem collarCoord_im_zero {w : ℂ} (hw : w.im = 0) : (collarCoord w).im = 0 := by
  simp [collarCoord, squeeze_one_im, collarSector, hw]

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
theorem onAxis_copyPuncture_collar {w : ℂ} (hw : w.im = 0) :
    OnAxis (chartDisc h e) (copyPuncture h hc (embeddedPlane c w)) := by
  obtain ⟨hs, he⟩ := coord_copyPuncture_collar h hc w
  exact ⟨hs, he ▸ collarCoord_im_zero hw, he ▸ collarCoord_re_neg w⟩

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
/-- The axis is the middle line of the collar. -/
theorem exists_copyPuncture_eq {x : ({(chartDisc h e).centrePoint}ᶜ : Set M₀)}
    (hx : OnAxis (chartDisc h e) x) :
    ∃ X : ℝ, copyPuncture h hc (embeddedPlane c ⟨X, 0⟩) = x := by
  obtain ⟨hs, hi, hr⟩ := hx
  set q := ((chartDisc h e).coord x).re
  have hq : q ^ 2 < 1 := by
    have := mem_ball_zero_iff.1 ((chartDisc h e).coord_mem_ball hs)
    have := (Complex.abs_re_le_norm ((chartDisc h e).coord x)).trans_lt this
    exact (sq_lt_one_iff_abs_lt_one _).2 this
  have hsq : 0 < √(1 - q ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hq)
  have ha : 0 < -q / √(1 - q ^ 2) := div_pos (neg_pos.2 hr) hsq
  refine ⟨-Real.log (-q / √(1 - q ^ 2)), Subtype.ext ?_⟩
  rw [coe_copyPuncture_collar]
  refine Eq.trans (congrArg _ (Complex.ext ?_ ?_)) ((chartDisc h e).coord.left_inv hs)
  · have hn : 1 + (q / √(1 - q ^ 2)) ^ 2 = (1 - q ^ 2)⁻¹ := by
      rw [div_pow, Real.sq_sqrt (sub_pos.2 hq).le]
      have := (sub_pos.2 hq).ne'
      field_simp
      ring
    change _ = q
    rw [collarCoord, squeeze_one_re, norm_sq_eq]
    simp only [collarSector, Real.arctan_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, neg_neg, Real.exp_log ha]
    simp only [neg_div, neg_neg]
    rw [hn, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ hsq.ne']
  · rw [collarCoord_im_zero (by rfl), hi]

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
theorem re_copyPuncture_le {X Y : ℝ} :
    ((chartDisc h e).coord (copyPuncture h hc (embeddedPlane c ⟨X, 0⟩))).re ≤
        ((chartDisc h e).coord (copyPuncture h hc (embeddedPlane c ⟨Y, 0⟩))).re ↔ X ≤ Y := by
  rw [(coord_copyPuncture_collar h hc _).2, (coord_copyPuncture_collar h hc _).2]
  exact (strictMono_collarCoord_re 0).le_iff_le

variable (hp : Surface.IsProperAtEnd c) (β : IncreasingMap) (hβ : β.FixesNonpos)

/-- A push along the collar, in the copy. -/
def pushMap : C(({(chartDisc h e).centrePoint}ᶜ : Set M₀),
    ({(chartDisc h e).centrePoint}ᶜ : Set M₀)) :=
  ((copyPuncture h hc : C(_, _)).comp
    (Surface.Hom.toContinuousMap (Surface.push c hp β hβ))).comp
      ((copyPuncture h hc).symm : C(_, _))

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
theorem pushMap_copyPuncture (x : M') : pushMap h hc hp β hβ (copyPuncture h hc x) =
    copyPuncture h hc (Surface.Hom.toContinuousMap (Surface.push c hp β hβ) x) := by
  simp [pushMap]

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
theorem pushMap_collar (w : ℂ) :
    pushMap h hc hp β hβ (copyPuncture h hc (embeddedPlane c w)) =
      copyPuncture h hc (embeddedPlane c ⟨β w.re, w.im⟩) := by
  rw [pushMap_copyPuncture, ← embeddedPlane_comp, Surface.comp_push, embeddedPlane_planeProd]
  rfl

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
theorem isOpenEmbedding_pushMap : IsOpenEmbedding (pushMap h hc hp β hβ) :=
  ((copyPuncture h hc).isOpenEmbedding.comp (Surface.Hom.isOpenEmbedding _)).comp
    (copyPuncture h hc).symm.isOpenEmbedding

theorem isPositiveAt_pushMap_comp {k : ℂ → ({(chartDisc h e).centrePoint}ᶜ : Set M₀)} {p : ℂ}
    (hk : (punctured (chartDisc h e)).IsPositiveAt k p) :
    (punctured (chartDisc h e)).IsPositiveAt (fun z => pushMap h hc hp β hβ (k z)) p := by
  have h₁ : (surfaceOrientation M').IsPositiveAt ((copyPuncture h hc).symm ∘ k) p := by
    rw [isPositiveAt_punctureHomeomorph_iff h hc.1]
    exact hk.congr (Filter.Eventually.of_forall fun z =>
      ((copyPuncture h hc).apply_symm_apply _).symm)
  exact (isPositiveAt_punctureHomeomorph_iff h hc.1 _ p).1
    ((isPositiveAt_hom_comp_iff (Surface.push c hp β hβ)).1 h₁)

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
theorem isAxisMap_pushMap : IsAxisMap (chartDisc h e) (pushMap h hc hp β hβ) := fun x hx => by
  obtain ⟨X, rfl⟩ := exists_copyPuncture_eq h hc hx
  rw [pushMap_collar]
  refine ⟨onAxis_copyPuncture_collar h hc rfl, fun y hy hle => ?_⟩
  obtain ⟨Y, rfl⟩ := exists_copyPuncture_eq h hc hy
  rw [pushMap_collar]
  exact (re_copyPuncture_le h hc).2 (β.strictMono.monotone ((re_copyPuncture_le h hc).1 hle))

/-- The joint of the collar: the attached plane and the push. -/
def collarJoint : Joint (punctured (chartDisc h e)) :=
  ⟨(copyDiscs h hc 1 (attachedPlane c),
      pushMap h hc hp IncreasingMap.squeeze IncreasingMap.fixesNonpos_squeeze),
    isOpenEmbedding_pushMap h hc hp _ _, fun hk => isPositiveAt_pushMap_comp h hc hp _ _ hk,
    fun x z hxz => by
      obtain ⟨y, rfl⟩ := (copyPuncture h hc).surjective x
      rw [pushMap_copyPuncture, copyDiscs_apply] at hxz
      exact Surface.forget_map_push_ne c hp IncreasingMap.fixesNonpos_squeeze
        (b := IncreasingMap.id) (fun a b => (IncreasingMap.squeeze_lt_beyond a b).ne) y _
        ((copyPuncture h hc).injective hxz)⟩

theorem collarJoint_disc (z : PlaneDisc) : (collarJoint h hc hp).disc.1 (0, z) =
    copyPuncture h hc (embeddedPlane c
      ⟨IncreasingMap.beyond (spreadDisc z).re, (spreadDisc z).im⟩) :=
  congrArg (copyPuncture h hc) (embeddedPlane_planeProd c _ _ _)

/-- A plane attached along the collar in front of pushed planes, as discs, is the disc of the joint
in front of the pushed discs. -/
theorem copyDiscs_join {r : ℕ} (g : PlanesInto M' r) (g' : PlanesInto M' (r + 1))
    (h₀ : g'.1 0 = (attachedPlane c).1 0)
    (hs : ∀ i, g'.1 (Fin.succ i) =
      g.1 i ≫ Surface.push c hp IncreasingMap.squeeze IncreasingMap.fixesNonpos_squeeze) :
    copyDiscs h hc (r + 1) g' = (collarJoint h hc hp).joinEmbedding (copyDiscs h hc r g) :=
  DiscEmbeddings.ext <| Fin.cases
    (fun z => congrArg (fun f => copyPuncture h hc (embeddedPlane f (spreadDisc z))) h₀)
    fun i z => by
      rw [Joint.joinEmbedding_succ, copyDiscs_apply, copyDiscs_apply, hs, embeddedPlane_comp]
      exact (pushMap_copyPuncture h hc hp _ _ _).symm

/-- The interpolation from the squeeze to the identity. -/
abbrev squeezeStage (t : I) : IncreasingMap :=
  IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id

theorem fixesNonpos_squeezeStage (t : I) : (squeezeStage t).FixesNonpos :=
  IncreasingMap.fixesNonpos_squeeze.mix IncreasingMap.fixesNonpos_id t

/-- The push of the collar undone, as an isotopy. -/
def pushIsotopy : C(I × ({(chartDisc h e).centrePoint}ᶜ : Set M₀),
    ({(chartDisc h e).centrePoint}ᶜ : Set M₀)) where
  toFun q := pushMap h hc hp (squeezeStage q.1) (fixesNonpos_squeezeStage q.1) q.2
  continuous_toFun := by
    have h₁ : Continuous fun t : I => Surface.Hom.toContinuousMap
        (Surface.push c hp (squeezeStage t) (fixesNonpos_squeezeStage t)) :=
      continuous_subtype_val.comp (Surface.continuous_push c hp squeezeStage
        fixesNonpos_squeezeStage (IncreasingMap.continuous_mix _ _))
    have h₂ : Continuous fun q : I × M' => Surface.Hom.toContinuousMap
        (Surface.push c hp (squeezeStage q.1) (fixesNonpos_squeezeStage q.1)) q.2 :=
      continuous_eval.comp ((h₁.comp continuous_fst).prodMk continuous_snd)
    exact (copyPuncture h hc).continuous.comp (h₂.comp
      (f := fun q : I × ({(chartDisc h e).centrePoint}ᶜ : Set M₀) =>
        (q.1, (copyPuncture h hc).symm q.2))
      (continuous_fst.prodMk ((copyPuncture h hc).symm.continuous.comp continuous_snd)))

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
theorem pushIsotopy_one (x : ({(chartDisc h e).centrePoint}ᶜ : Set M₀)) :
    pushIsotopy h hc hp (1, x) = x := by
  change pushMap h hc hp (squeezeStage 1) _ x = x
  obtain ⟨y, rfl⟩ := (copyPuncture h hc).surjective x
  rw [pushMap_copyPuncture, Surface.push_congr c hp (IncreasingMap.mix_one _ _) _
    IncreasingMap.fixesNonpos_id, Surface.push_id]
  rfl

theorem re_pushIsotopy_le (t : I) {z : PlaneDisc} (hz : (z : ℂ).im = 0) :
    ((chartDisc h e).coord (pushIsotopy h hc hp (t, (collarJoint h hc hp).disc.1 (0, z)))).re ≤
      ((chartDisc h e).coord ((collarJoint h hc hp).disc.1 (0, z))).re := by
  have him : (spreadDisc z).im = 0 := (spreadDisc_axis hz hz).1
  rw [collarJoint_disc, him]
  change ((chartDisc h e).coord
    (pushMap h hc hp (squeezeStage t) (fixesNonpos_squeezeStage t) _)).re ≤ _
  rw [pushMap_collar]
  refine (re_copyPuncture_le h hc).2 ?_
  have hb := IncreasingMap.two_lt_beyond (spreadDisc z).re
  have hs := IncreasingMap.squeeze_lt (IncreasingMap.beyond (spreadDisc z).re)
  simp only [squeezeStage, IncreasingMap.mix_apply, IncreasingMap.id_apply]
  nlinarith [t.2.1, t.2.2]

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
/-- Nothing is pushed to the segments between the puncture and the attached disc. -/
theorem pushMap_squeeze_ne (x : ({(chartDisc h e).centrePoint}ᶜ : Set M₀)) (z : PlaneDisc)
    {μ : ℝ} (hμ : μ ∈ Ioc (0 : ℝ) 1) :
    (pushMap h hc hp IncreasingMap.squeeze IncreasingMap.fixesNonpos_squeeze x : M₀) ≠
      (chartDisc h e).coord.symm ((μ : ℂ) * attachedCoord (spreadDisc z)) := fun hx => by
  obtain ⟨X, hX, hX'⟩ := exists_collarCoord_eq_mul
    (⟨Real.exp (spreadDisc z).re + 2, (spreadDisc z).im⟩ : ℂ) hμ
  rw [attachedCoord, ← hX', ← coe_copyPuncture_collar h hc] at hx
  obtain ⟨y, rfl⟩ := (copyPuncture h hc).surjective x
  have hlt : 0 < X - 2 := by
    have := Real.exp_pos (spreadDisc z).re
    simp only at hX
    linarith
  replace hx : Surface.Hom.toContinuousMap (Surface.push c hp IncreasingMap.squeeze
      IncreasingMap.fixesNonpos_squeeze) y = embeddedPlane c ⟨X, (spreadDisc z).im⟩ :=
    (copyPuncture h hc).injective ((pushMap_copyPuncture h hc hp _ _ y).symm.trans
      (Subtype.ext hx))
  refine Surface.forget_map_push_ne c hp IncreasingMap.fixesNonpos_squeeze
    (b := IncreasingMap.id) (fun a b => (IncreasingMap.squeeze_lt_beyond a b).ne) y
    (ModelDisk.ofPlane (planePoint ⟨Real.log (X - 2), (spreadDisc z).im⟩)) (hx.trans ?_)
  refine Eq.trans ?_ (embeddedPlane_planeProd c IncreasingMap.beyond IncreasingMap.id
    ⟨Real.log (X - 2), (spreadDisc z).im⟩).symm
  refine congrArg (embeddedPlane c) (Complex.ext ?_ rfl)
  change X = Real.exp (Real.log (X - 2)) + 2
  rw [Real.exp_log hlt]
  ring

/-- The joint of the collar is joined to the marked interval through tidy joints. -/
theorem exists_tidyPath_collarJoint :
    ∃ Γ : Path (collarJoint h hc hp) (Joint.ofMarked (chartDisc h e).punctureInterval),
      ∀ t, IsTidy (chartDisc h e) (Γ t) := by
  refine exists_tidyPath (chartDisc h e) (collarJoint h hc hp) (fun z => ?_)
    (pushIsotopy h hc hp) (fun x => ?_) (pushIsotopy_one h hc hp)
    (fun t => isOpenEmbedding_pushMap h hc hp _ (fixesNonpos_squeezeStage t))
    (fun t {_ _} hk => isPositiveAt_pushMap_comp h hc hp _ (fixesNonpos_squeezeStage t) hk)
    (fun t => isAxisMap_pushMap h hc hp _ (fixesNonpos_squeezeStage t))
    (fun t z hz => re_pushIsotopy_le h hc hp t hz) fun x z μ hμ => pushMap_squeeze_ne h hc hp x z hμ
  · rw [collarJoint_disc, coe_copyPuncture_collar]
    rfl
  · change pushMap h hc hp (squeezeStage 0) _ x = pushMap h hc hp _ _ x
    simp only [squeezeStage, IncreasingMap.mix_zero]

end Puncture

end FactorizationHomology.Bridge

end

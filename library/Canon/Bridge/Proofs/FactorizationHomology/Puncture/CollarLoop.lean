/-
The isotopies of the collar of a puncture, as paths of axial pairs and their loop.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.Collar
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.Comparison
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.TameSystem
import Canon.FactorizationHomology.PunctureLoop

/-!
# The isotopies at the collar of a puncture

In the copy of a punctured surface the isotopy of two discs attached one after the other along the
collar runs through axial pairs.  So does the shrinking of the two attached planes to two boxes, a
separated pair, and the loop of the nearer plane round the puncture is homotopic to this shrinking,
the turn of the boxes and the shrinking undone.

## Main definitions

* `FactorizationHomology.Bridge.Puncture.assocPath`: the isotopy of the two attachments.
* `FactorizationHomology.Bridge.Puncture.nearPath`: the shrinking of the two planes to the boxes.
* `FactorizationHomology.Bridge.Puncture.nearPlane`: the two planes of the loop.

## Main results

* `FactorizationHomology.Bridge.Puncture.isAxial_assocPath`, `isAxial_nearPath`,
  `isSeparated_nearPath_one`.
* `FactorizationHomology.Bridge.Puncture.homotopic_twoNearLoop`.
* `FactorizationHomology.Bridge.Puncture.exists_joinCoconeIso_collar`: a comparison at the joint of
  the collar gives one at the marked interval of the puncture, with its loop.
-/

open Set Metric Topology CategoryTheory
open Canon (SurfaceOrientation DiscEmbeddings DiscConfiguration PlaneDisc planeDiscCentre)
open FactorizationHomology.IncreasingMap (mix bounded beyond)
open FactorizationHomology.Mfld2Op (farMap nearMap nearComponent)
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

theorem embeddedPlane_planeRot {N : Surface.{u} false} (f : Surface.plane.{u} false ⟶ N) (θ : ℝ)
    (w : ℂ) : embeddedPlane (Surface.planeRot θ ≫ f) w =
      embeddedPlane f (Complex.exp ((θ : ℝ) * Complex.I) * w) := by
  rw [embeddedPlane, Surface.Hom.toContinuousMap_comp]
  refine congrArg (Surface.Hom.toContinuousMap f)
    ((ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane ?_))
  change PlaneMap.rot θ (ModelDisk.toPlane (ModelDisk.ofPlane.{u} (planePoint w))) = _
  refine PiLp.ext fun i => ?_
  fin_cases i <;>
    simp [PlaneMap.rot, planePoint_zero, planePoint_one, ModelDisk.toPlane_ofPlane,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_eq_add_neg, add_comm]

theorem spreadDisc_eq_mul {w : ℂ} (hw : ‖w‖ = 1) {z z' : PlaneDisc}
    (h : (z' : ℂ) = w * (z : ℂ)) : spreadDisc z' = w * spreadDisc z := by
  refine isPlaneEmbedding_squeeze_one.injective ?_
  rw [squeeze_one_mul hw, squeeze_spreadDisc, squeeze_spreadDisc, h]

theorem embeddedDiscs_precomp {N : Surface.{u} false} [BoundarylessManifold N.corners N] {r s : ℕ}
    (g : PlanesInto N r) (C : DiscConfiguration s r) :
    C.precomp (embeddedDiscs N r g) = embeddedDiscs N s (g.precomp (spreadConfig C)) :=
  DiscEmbeddings.ext fun i z => by
    show _ = embeddedPlane ((g.precomp (spreadConfig C)).1 i) (spreadDisc z)
    rw [embeddedPlane_precomp, complexMap_spreadConfig, spreadMap_spreadDisc]
    rfl

namespace Puncture

universe w v uA vE uE

variable {M M' : Surface.{u} false} [BoundarylessManifold M.corners M]
  [BoundarylessManifold M'.corners M'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (h : M ≃ₜ M₀)
  {e : Surface.plane.{u} false ⟶ M} {j : M' ⟶ M} {c : Surface.plane.{u} false ⟶ M'}
  (hc : Surface.IsPlaneBesidePuncture e j c)

theorem copyDiscs_precomp {r s : ℕ} (g : PlanesInto M' r) (C : DiscConfiguration s r) :
    C.precomp (copyDiscs h hc r g) = copyDiscs h hc s (g.precomp (spreadConfig C)) :=
  DiscEmbeddings.ext fun i z => congrArg (fun a => copyPuncture h hc (a.1 (i, z)))
    (embeddedDiscs_precomp g C)

theorem coe_copyDiscs {r : ℕ} (g : PlanesInto M' r) (i : Fin r) (z : PlaneDisc) :
    ((copyDiscs h hc r g).1 (i, z) : M₀) = h (embeddedPlane (g.1 i ≫ j) (spreadDisc z)) := by
  rw [embeddedPlane_comp]
  rfl

/-- Two planes which run along the middle line of the collar in the same direction, the second
not behind the first at its centre, give an axial pair. -/
theorem isAxial_copyDiscs (g : PlanesInto M' 2) (y : Fin 2 → ℝ → ℝ)
    (hg : ∀ i (x : ℝ), embeddedPlane (g.1 i) x = embeddedPlane c (y i x : ℂ))
    (hy : ∀ i, Monotone (y i)) (h₀₁ : y 0 0 ≤ y 1 0) :
    IsAxial (chartDisc h e) (copyDiscs h hc 2 g) := by
  have hv : ∀ i (z : PlaneDisc), (z : ℂ).im = 0 → (copyDiscs h hc 2 g).1 (i, z) =
      copyPuncture h hc (embeddedPlane c ⟨y i (spreadDisc z).re, 0⟩) := fun i z hz => by
    rw [copyDiscs_apply, show spreadDisc z = ((spreadDisc z).re : ℂ) from
      Complex.ext rfl (spreadDisc_axis hz hz).1, hg]
    rfl
  have hc₀ : ∀ i, (copyDiscs h hc 2 g).centres i =
      copyPuncture h hc (embeddedPlane c ⟨y i 0, 0⟩) := fun i => by
    rw [DiscEmbeddings.centres, hv i _ (by simp [planeDiscCentre]), spreadDisc_centre]
    rfl
  refine ⟨fun i z hz hz' => ?_, ?_⟩
  · rw [hc₀, hv i z hz]
    refine ⟨onAxis_copyPuncture_collar h hc rfl, (re_copyPuncture_le h hc).2 (hy i ?_)⟩
    have h0 := (spreadDisc_axis (z := planeDiscCentre) (w := z) (by simp [planeDiscCentre]) hz).2
      (by simpa [planeDiscCentre] using hz')
    simpa [spreadDisc_centre] using h0
  · rw [hc₀, hc₀]
    exact (re_copyPuncture_le h hc).2 h₀₁

variable (hp : Surface.IsProperAtEnd c)

theorem pair_collarJoint : (DiscConfiguration.pair 0).precomp (collarJoint h hc hp).disc =
    copyDiscs h hc 2 ((attachedPlane c).precomp (spreadConfig (DiscConfiguration.pair 0))) :=
  copyDiscs_precomp h hc _ _

theorem join_collarJoint : (DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
    ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc) =
      copyDiscs h hc 2 (assocPlanesAt c 1) := by
  refine DiscEmbeddings.ext (Fin.forall_fin_two.2 ⟨fun z => ?_, fun z => ?_⟩)
  · rw [relabel_swapFirst_apply]
    change pushMap h hc hp _ _ ((collarJoint h hc hp).disc.1 (0, z)) = copyPuncture h hc
      (embeddedPlane (Surface.planeProd _ IncreasingMap.id ≫ c) (spreadDisc z))
    rw [collarJoint_disc, pushMap_collar, embeddedPlane_planeProd, IncreasingMap.mix_one]
    rfl
  · rw [relabel_swapFirst_apply]
    change (collarJoint h hc hp).disc.1 (0, z) = copyPuncture h hc
      (embeddedPlane (Surface.planeProd _ IncreasingMap.id ≫ c) (spreadDisc z))
    rw [collarJoint_disc, embeddedPlane_planeProd, IncreasingMap.mix_one]
    rfl

/-- From the two halves of the attached disc to its image and itself, through the planes of the
associativity isotopy. -/
def assocPath : Path ((DiscConfiguration.pair 0).precomp (collarJoint h hc hp).disc)
    ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
      ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc)) :=
  (((attachPairPath c).trans (attachAssocPlanes c)).map (copyDiscs h hc 2).continuous).cast
    (pair_collarJoint h hc hp) (join_collarJoint h hc hp)

/-- The isotopy of the two attachments runs through axial pairs. -/
theorem isAxial_assocPath (t : I) : IsAxial (chartDisc h e) (assocPath h hc hp t) := by
  refine Canon.forall_path_trans (Q := fun g => IsAxial (chartDisc h e) (copyDiscs h hc 2 g))
    (attachPairPath c) (attachAssocPlanes c) (fun s => ?_) (fun s => ?_) t
  · refine isAxial_copyDiscs h hc _ (fun i x => beyond (complexMap (pairFamily s) i (x : ℂ)).re)
      (fun i x => ?_)
      (fun i a b hab => beyond.strictMono.monotone
        (((isAxial_pairFamily s).strictMono i).monotone hab))
      (beyond.strictMono.monotone ((isAxial_pairFamily s).lt_of_lt 0 1 (by decide)
        (Subsingleton.elim _ _) 0 0).le)
    rw [show (attachPairPath c s).1 i = ((attachedPlane c).precomp (pairFamily s)).1 i from rfl,
      embeddedPlane_precomp]
    refine (embeddedPlane_planeProd c beyond IncreasingMap.id _).trans ?_
    exact congrArg (embeddedPlane c) (Complex.ext rfl ((isAxial_pairFamily s).im_eq_zero i x))
  · refine isAxial_copyDiscs h hc _ ![fun x => mix s (IncreasingMap.negExp.comp beyond)
        (beyond.comp IncreasingMap.squeeze) x,
        fun x => mix s (IncreasingMap.exp.comp beyond) beyond x]
      (fun i x => ?_) (fun i => ?_) (Mfld2Op.attachAssoc_lt s 0 0).2.le
    · fin_cases i <;> exact (embeddedPlane_planeProd c _ _ _).trans
        (congrArg (embeddedPlane c) (Complex.ext (by simp) (by simp)))
    · fin_cases i <;> exact (IncreasingMap.strictMono _).monotone

/-! ### The boxes -/

/-- The two maps of a stage of the shrinking to boxes. -/
def nearMaps (s : I) : Fin 2 → IncreasingMap :=
  ![farMap, mix s beyond nearMap]

theorem nearMaps_lt (s : I) (x y : ℝ) : nearMaps s 0 x < nearMaps s 1 y := by
  have h1 := IncreasingMap.lt_mix (t := s) (a := beyond) (b := nearMap)
    (IncreasingMap.two_lt_beyond y) ((by norm_num : (2 : ℝ) < 10).trans (Mfld2Op.lt_nearMap y))
  have h2 := Mfld2Op.farMap_lt x
  simp only [nearMaps, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

omit [BoundarylessManifold M'.corners M'] in
theorem pairwise_nearStage (c : Surface.plane.{u} false ⟶ M') (s : I) :
    Pairwise (Function.onFun Disjoint fun i => range (Surface.Hom.toContinuousMap
      (Surface.planeProd (nearMaps s i) (mix s IncreasingMap.id bounded) ≫ c))) := by
  have hd : Disjoint (range (Surface.Hom.toContinuousMap
      (Surface.planeProd (nearMaps s 0) (mix s IncreasingMap.id bounded) ≫ c)))
      (range (Surface.Hom.toContinuousMap
        (Surface.planeProd (nearMaps s 1) (mix s IncreasingMap.id bounded) ≫ c))) :=
    disjoint_range_iff.2
      (Surface.forget_map_planeProd_comp_ne c fun x y => (nearMaps_lt s x y).ne)
  intro i i' hii'
  fin_cases i <;> fin_cases i'
  exacts [absurd rfl hii', hd, hd.symm, absurd rfl hii']

/-- The two planes at a stage of the shrinking to boxes. -/
def nearStage (c : Surface.plane.{u} false ⟶ M') (s : I) : PlanesInto M' 2 :=
  ⟨fun i => Surface.planeProd (nearMaps s i) (mix s IncreasingMap.id bounded) ≫ c,
    pairwise_nearStage c s⟩

omit [BoundarylessManifold M'.corners M'] in
theorem continuous_nearStage (c : Surface.plane.{u} false ⟶ M') : Continuous (nearStage c) := by
  refine (continuous_pi fun i => (Surface.continuous_comp false _ _ _).comp
    ((Surface.continuous_planeProd _ _ ?_ (IncreasingMap.continuous_mix _ _)).prodMk
      continuous_const)).subtype_mk _
  fin_cases i
  · exact farMap.contDiff.continuous.comp continuous_snd
  · exact IncreasingMap.continuous_mix _ _

omit [BoundarylessManifold M'.corners M'] in
theorem nearStage_zero (c : Surface.plane.{u} false ⟶ M') :
    nearStage c 0 = assocPlanesAt c 1 := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;>
    simp [nearStage, nearMaps, assocPlanesAt, assocComponent, IncreasingMap.mix_zero,
      IncreasingMap.mix_one]

/-- The shrinking of the two attached planes to boxes, as discs. -/
def nearPath : Path ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
    ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc))
      (copyDiscs h hc 2 (nearStage c 1)) where
  toFun s := copyDiscs h hc 2 (nearStage c s)
  continuous_toFun := (copyDiscs h hc 2).continuous.comp (continuous_nearStage c)
  source' := by rw [nearStage_zero, join_collarJoint]
  target' := rfl

/-- The shrinking runs through axial pairs. -/
theorem isAxial_nearPath (s : I) : IsAxial (chartDisc h e) (nearPath h hc hp s) := by
  refine isAxial_copyDiscs h hc _ (fun i x => nearMaps s i x) (fun i x => ?_)
    (fun i => (nearMaps s i).strictMono.monotone) (nearMaps_lt s 0 0).le
  refine (embeddedPlane_planeProd c _ _ _).trans (congrArg (embeddedPlane c) (Complex.ext rfl ?_))
  simp [IncreasingMap.mix_apply, IncreasingMap.bounded_zero]

theorem norm_squeeze_lt {v w : ℂ} (hvw : ‖v‖ < ‖w‖) : ‖squeeze 1 v‖ < ‖squeeze 1 w‖ := by
  have key : ∀ u : ℂ, ‖squeeze 1 u‖ = ‖u‖ / √(1 + 1 * ‖u‖ ^ 2) := fun u => by
    rw [squeeze, one_smul, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_mul,
      div_eq_inv_mul]
  rw [key, key]
  exact strictMono_div_sqrt one_pos zero_le_one hvw

theorem sqDist_punctureMap_eq (w : ℂ) : Surface.sqDist ((Surface.forget false).map
    Surface.punctureMap.{u} (ModelDisk.ofPlane (planePoint w))) = ‖collarSector w‖ ^ 2 := by
  refine (Surface.sqDist_punctureMap _).trans ?_
  rw [ModelDisk.toPlane_ofPlane, norm_sq_eq, planePoint_zero, planePoint_one]
  simp only [collarSector]
  ring

/-- The boxes are separated. -/
theorem isSeparated_nearPath_one :
    IsSeparated (chartDisc h e) (copyDiscs h hc 2 (nearStage c 1)) := by
  intro z z'
  have key : ∀ i v, ∃ w : ℂ, w.re = nearMaps 1 i (spreadDisc v).re ∧
      w.im = bounded (spreadDisc v).im ∧
      (copyDiscs h hc 2 (nearStage c 1)).1 (i, v) = copyPuncture h hc (embeddedPlane c w) :=
    fun i v => ⟨⟨_, _⟩, rfl, rfl, congrArg (copyPuncture h hc)
      ((embeddedPlane_planeProd c _ _ _).trans (by rw [IncreasingMap.mix_one]))⟩
  obtain ⟨w₀, h₀, h₀', e₀⟩ := key 0 z
  obtain ⟨w₁, h₁, -, e₁⟩ := key 1 z'
  rw [e₀, e₁]
  obtain ⟨hs₀, hc₀⟩ := coord_copyPuncture_collar h hc w₀
  obtain ⟨hs₁, hc₁⟩ := coord_copyPuncture_collar h hc w₁
  refine ⟨hs₀, hs₁, ?_⟩
  rw [hc₀, hc₁]
  refine norm_squeeze_lt ((pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_)
  rw [← sqDist_punctureMap_eq.{u}, ← sqDist_punctureMap_eq.{u}]
  refine Surface.sqDist_lt ?_ ?_ ?_ <;> rw [ModelDisk.toPlane_ofPlane]
  · rw [planePoint_zero, h₀]
    exact Mfld2Op.farMap_lt _
  · rw [planePoint_one, h₀']
    exact IncreasingMap.abs_bounded_lt _
  · rw [planePoint_zero, h₁]
    simp only [nearMaps, Matrix.cons_val_one, Matrix.cons_val_zero, IncreasingMap.mix_one]
    exact Mfld2Op.lt_nearMap _

/-- The two planes of the loop near the puncture, as planes in the surface. -/
def nearPlane (e : Surface.plane.{u} false ⟶ M) (b a : IncreasingMap) (θ : ℝ) :
    Fin 2 → (Surface.plane.{u} false ⟶ M) :=
  ![nearComponent e farMap b a θ 0, nearComponent e farMap b a θ 1]

/-- The boxes carried round are the nearer plane carried round without turning. -/
theorem coe_turn_nearStage (θ : ℝ) (i : Fin 2) (z : PlaneDisc) :
    ((turn (chartDisc h e) _ (isSeparated_nearPath_one h hc) (Circle.exp θ)).1 (i, z) : M₀) =
      h (embeddedPlane (nearPlane e bounded nearMap θ i) (spreadDisc z)) := by
  have hco : ∀ i (v : PlaneDisc),
      (chartDisc h e).coord ((copyDiscs h hc 2 (nearStage c 1)).1 (i, v)) =
        collarCoord ⟨nearMaps 1 i (spreadDisc v).re, bounded (spreadDisc v).im⟩ := fun i v => by
    rw [show (copyDiscs h hc 2 (nearStage c 1)).1 (i, v) =
      copyPuncture h hc (embeddedPlane c ⟨nearMaps 1 i (spreadDisc v).re,
        bounded (spreadDisc v).im⟩) from congrArg (copyPuncture h hc)
      ((embeddedPlane_planeProd c _ _ _).trans (by rw [IncreasingMap.mix_one])),
      (coord_copyPuncture_collar h hc _).2]
  rw [turn_apply]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [turnMap_zero, hco, collarCoord, coord_symm_chartDisc]
    refine congrArg h ?_
    change _ = embeddedPlane (Surface.planeProd farMap bounded ≫ Surface.punctureMap ≫ e) _
    rw [embeddedPlane_planeProd, embeddedPlane_punctureMap]
    rfl
  · rw [turnMap_one, hco, collarCoord, ← squeeze_one_mul (Circle.norm_coe _), coord_symm_chartDisc]
    refine congrArg h ?_
    change _ = embeddedPlane (Surface.planeRot (-θ) ≫ Surface.planeProd nearMap bounded ≫
      Surface.punctureMap ≫ Surface.planeRot θ ≫ e) _
    rw [embeddedPlane_planeRot, embeddedPlane_planeProd, embeddedPlane_punctureMap,
      embeddedPlane_planeRot, Circle.coe_exp]
    have hr : spreadDisc (turnDisc (Circle.exp θ)⁻¹ z) =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * spreadDisc z := by
      rw [spreadDisc_eq_mul (Circle.norm_coe (Circle.exp θ)⁻¹) rfl, ← Circle.exp_neg,
        Circle.coe_exp]
    rw [hr]
    simp [nearMaps, IncreasingMap.mix_one]

omit [BoundarylessManifold M.corners M] [BoundarylessManifold M'.corners M'] in
include hc in
/-- While the angle of the loop is a multiple of a full turn its planes are a stage of the
shrinking to boxes, moved to the surface. -/
theorem nearStage_comp (s : I) {θ : ℝ} (hcos : Real.cos θ = 1) (hsin : Real.sin θ = 0)
    (i : Fin 2) :
    (nearStage c s).1 i ≫ j =
      nearPlane e (mix s IncreasingMap.id bounded) (mix s beyond nearMap) θ i := by
  rw [nearStage, Category.assoc, hc.2]
  fin_cases i
  · rfl
  · simp only [nearPlane, nearComponent, nearMaps, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [Surface.planeRot_eq_id hcos hsin, Surface.planeRot_eq_id (by rwa [Real.cos_neg])
      (by rw [Real.sin_neg, hsin, neg_zero]), Category.id_comp, Category.id_comp]

/-- The reparametrisation from three equal stages. -/
def stageTime (t : I) : I :=
  projIcc 0 1 zero_le_one (min (3 * (t : ℝ) / 2) (3 * (t : ℝ) / 4 + 1 / 4))

/-- The loop of the nearer plane round the puncture is the shrinking to boxes, their turn and the
shrinking undone, up to homotopy. -/
theorem homotopic_twoNearLoop (g : I → PlanesInto M' 2)
    (hg : ∀ t i, (g t).1 i ≫ j = nearPlane e (mix (LoopTime.shrink t) IncreasingMap.id bounded)
      (mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) i)
    (p : Path ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
        ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc))
      ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
        ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc)))
    (hpg : ∀ t, p t = copyDiscs h hc 2 (g t)) :
    p.Homotopic ((nearPath h hc hp).trans ((turnLoop (chartDisc h e) _
      (isSeparated_nearPath_one h hc)).trans (nearPath h hc hp).symm)) := by
  set q := (nearPath h hc hp).trans ((turnLoop (chartDisc h e) _
    (isSeparated_nearPath_one h hc)).trans (nearPath h hc hp).symm)
  have hf : Continuous stageTime := continuous_projIcc.comp (by fun_prop)
  have hf₀ : stageTime 0 = 0 := projIcc_of_le_left _ (by norm_num)
  have hf₁ : stageTime 1 = 1 := projIcc_of_right_le _ (by norm_num)
  suffices hpq : p = q.reparam stageTime hf hf₀ hf₁ by
    rw [hpq]
    exact ⟨(Path.Homotopy.reparam q stageTime hf hf₀ hf₁).symm⟩
  refine Path.ext (funext fun t => DiscEmbeddings.ext fun i z => Subtype.ext ?_)
  rw [hpg, coe_copyDiscs, hg, Path.reparam]
  change _ = ((q (stageTime t)).1 (i, z) : M₀)
  have hst : (stageTime t : ℝ) = min (3 * (t : ℝ) / 2) (3 * (t : ℝ) / 4 + 1 / 4) :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨le_min (by linarith [t.2.1])
      (by linarith [t.2.1]), (min_le_right _ _).trans (by linarith [t.2.2])⟩)
  -- while the angle is a multiple of a full turn both are a stage of the shrinking
  have hstage : ∀ (s : I), LoopTime.shrink t = s →
      (Real.cos (LoopTime.angle t) = 1 ∧ Real.sin (LoopTime.angle t) = 0) →
      ((nearPath h hc hp s).1 (i, z) : M₀) = h (embeddedPlane (nearPlane e
        (mix (LoopTime.shrink t) IncreasingMap.id bounded)
        (mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) i) (spreadDisc z)) := by
    rintro s rfl ⟨hcos, hsin⟩
    change ((copyDiscs h hc 2 (nearStage c _)).1 (i, z) : M₀) = _
    rw [coe_copyDiscs, nearStage_comp hc _ hcos hsin]
  rcases le_or_gt (t : ℝ) (1 / 3) with h₁ | h₁
  · have hf' : (stageTime t : ℝ) = 3 * t / 2 := by rw [hst, min_eq_left (by linarith)]
    rw [Path.trans_apply, dif_pos (hf'.le.trans (by linarith))]
    refine (hstage _ (Subtype.ext ?_) (by simp [LoopTime.angle_of_le h₁])).symm
    rw [LoopTime.shrink, projIcc_of_mem zero_le_one ⟨le_min (by linarith [t.2.1]) (by linarith),
      (min_le_left _ _).trans (by linarith)⟩]
    change min _ _ = 2 * (stageTime t : ℝ)
    rw [hf', min_eq_left (by linarith)]
    ring
  have hf' : (stageTime t : ℝ) = 3 * t / 4 + 1 / 4 := by rw [hst, min_eq_right (by linarith)]
  rw [Path.trans_apply, dif_neg (by rw [hf']; linarith), Path.trans_apply]
  rcases le_or_gt (t : ℝ) (2 / 3) with h₂ | h₂
  · rw [dif_pos (by
      change 2 * (stageTime t : ℝ) - 1 ≤ 1 / 2
      rw [hf']
      linarith)]
    refine Eq.trans ?_ (coe_turn_nearStage h hc _ i z).symm
    rw [LoopTime.shrink_of_mem h₁.le h₂, IncreasingMap.mix_one, IncreasingMap.mix_one,
      LoopTime.angle_of_mem h₁.le h₂]
    congr 3
    change 2 * Real.pi * (3 * (t : ℝ) - 1) = 2 * Real.pi * (2 * (2 * (stageTime t : ℝ) - 1))
    rw [hf']
    ring
  · rw [dif_neg (by
      change ¬2 * (stageTime t : ℝ) - 1 ≤ 1 / 2
      rw [hf']
      linarith), Path.symm_apply]
    refine (hstage _ (Subtype.ext ?_) (by simp [LoopTime.angle_of_ge h₂.le])).symm
    rw [LoopTime.shrink, projIcc_of_mem zero_le_one ⟨le_min (by linarith [t.2.1])
      (by linarith [t.2.2]), (min_le_right _ _).trans (by linarith)⟩]
    change min _ _ = 1 - (2 * (2 * (stageTime t : ℝ) - 1) - 1)
    rw [hf', min_eq_right (by linarith)]
    ring

omit [BoundarylessManifold M'.corners M'] [T2Space M₀] in
theorem locallyCompactSpace_copy (hc : Surface.IsPlaneBesidePuncture e j c) :
    LocallyCompactSpace ({(chartDisc h e).centrePoint}ᶜ : Set M₀) :=
  (copyPuncture h hc).symm.isClosedEmbedding.locallyCompactSpace

/-- A comparison at the joint of the collar gives one at the marked interval of the puncture, in
which the loop of the marked disc is the loop of the nearer attached plane. -/
theorem exists_joinCoconeIso_collar [LocallyCompactSpace ({(chartDisc h e).centrePoint}ᶜ : Set M₀)]
    {k : Type w} [CommRing k] {A : Type uA} [Category.{v} A] [MonoidalCategory A]
    [BraidedCategory A] [Canon.BalancedBraided A] [Preadditive A] [Linear k A]
    {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
    {τ : Canon.DiscCocone k A E (punctured (chartDisc h e))} {F : A ⥤ E ⥤ E}
    (T : JoiningIso (collarJoint h hc hp).toDiscJoining τ F) :
    ∃ T' : Canon.MarkedInterval.JoinCoconeIso (chartDisc h e).punctureInterval τ F,
      T'.unitIso = T.unitIso ∧
      (∀ a b, T'.tensorIso a b = T.tensorIso (assocPath h hc hp) a b) ∧
      ∀ (g : I → PlanesInto M' 2),
        (∀ t i, (g t).1 i ≫ j = nearPlane e (mix (LoopTime.shrink t) IncreasingMap.id bounded)
          (mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) i) →
        ∀ p : Path ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
            ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc))
          ((DiscConfiguration.relabel (Canon.swapFirst 0)).precomp
            ((collarJoint h hc hp).joinEmbedding (collarJoint h hc hp).disc)),
          (∀ t, p t = copyDiscs h hc 2 (g t)) → ∀ a b,
          (F.obj b).map (T'.markedValue a).hom ≫
              (T'.loopIso (chartDisc h e).punctureInterval.disc b (Fin.cons a Fin.elim0)).hom ≫
                (F.obj b).map (T'.markedValue a).inv =
            (T.doubleValue a b).hom ≫ (τ.value.transport p _).hom ≫ (T.doubleValue a b).inv := by
  obtain ⟨Γ, hΓ⟩ := exists_tidyPath_collarJoint h hc hp
  obtain ⟨T', hu, ht, hl⟩ := exists_joinCoconeIso (chartDisc h e) Γ hΓ T (assocPath h hc hp)
    (isAxial_assocPath h hc hp)
  refine ⟨T', hu, ht, fun g hg p hpg a b => ?_⟩
  refine (hl (isSeparated_nearPath_one h hc) (nearPath h hc hp)
    (isAxial_nearPath h hc hp) a b).trans
      (congrArg (fun f => (T.doubleValue a b).hom ≫ f ≫ (T.doubleValue a b).inv) ?_)
  exact (Canon.DiscValue.transport_homotopic _ (homotopic_twoNearLoop h hc hp g hg p hpg) _).symm

end Puncture

end FactorizationHomology.Bridge

end

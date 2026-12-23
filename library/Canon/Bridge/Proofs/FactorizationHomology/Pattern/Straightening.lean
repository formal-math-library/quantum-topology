/-
Tame families of embedded planes straightened to round discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Deformation
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.RoundDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternPath

/-!
# Straightening embedded planes on the surface of a gluing pattern

A compact tame family of embedded planes on the surface of a gluing pattern is shrunk about the
centres until each plane lies in one sheet of the drawing, and there deformed into round discs.
Round discs stay round on the way. Hence embedded planes are joined tamely to round ones, and a
tame path between round ones is homotopic to the image of a path of round discs.

## Main results

* `FactorizationHomology.Bridge.exists_straightening`: the two stages over a compact family.
* `FactorizationHomology.Bridge.exists_tame_joined_roundPlanes`
* `FactorizationHomology.Bridge.exists_homotopic_roundPlanes`
-/

open Set Metric Topology CategoryTheory
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open Disk2Op

variable {n : ℕ} (P : Surface.GluingPattern n) {r : ℕ}

/-- The point of the glued pieces under a point of an embedded plane. -/
def discPoint (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) (i : Fin r) (v : ℂ) :
    (ofPattern P).Surface :=
  (planesDiscs P r g).1 (i, squeezePoint v)

theorem spreadDisc_squeezePoint (v : ℂ) : spreadDisc (squeezePoint v) = v :=
  isPlaneEmbedding_squeeze_one.injective (squeeze_spreadDisc _)

theorem surfaceHomeomorph_discPoint
    (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) (i : Fin r) (v : ℂ) :
    surfaceHomeomorph.{u} P (discPoint P g i v) =
      Surface.Hom.toContinuousMap (g.1 i) (ModelDisk.ofPlane (planePoint v)) := by
  rw [discPoint, planesDiscs_apply, spreadDisc_squeezePoint]

theorem drawing_eq_develop_discPoint
    (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) (i : Fin r) (v : ℂ) :
    drawing P (g.1 i) v = planeDevelop P (discPoint P g i v) := by
  rw [drawing_apply, ← surfaceHomeomorph_discPoint, Homeomorph.symm_apply_apply]

theorem discPoint_injective (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r)
    {i j : Fin r} {v w : ℂ} (h : discPoint P g i v = discPoint P g j w) : i = j ∧ v = w :=
  have e := (planesDiscs P r g).2.1.injective h
  ⟨congrArg Prod.fst e, injective_squeezePoint (congrArg Prod.snd e)⟩

theorem continuous_discPoint {T : Type*} [TopologicalSpace T]
    {g : T → PlanesInto (GluingPattern.markedInterval.surface.{u} P) r} (hg : Continuous g)
    (i : Fin r) : Continuous fun q : T × ℂ => discPoint P (g q.1) i q.2 := by
  have : LocallyCompactSpace Canon.PlaneDisc := isOpen_ball.locallyCompactSpace
  exact continuous_eval.comp ((continuous_subtype_val.comp
    ((planesDiscs P r).continuous.comp (hg.comp continuous_fst))).prodMk
      (continuous_const.prodMk (continuous_squeezePoint.comp continuous_snd)))

theorem contDiff_drawing
    (f : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P) :
    ContDiff ℝ ∞ (drawing P f) :=
  planePoint.symm.contDiff.comp ((contDiff_reading P f).comp planePoint.contDiff)

theorem det_fderiv_drawing_pos
    (f : Surface.plane.{u} false ⟶ GluingPattern.markedInterval.surface.{u} P) (v : ℂ) :
    0 < LinearMap.det (fderiv ℝ (drawing P f) v : ℂ →ₗ[ℝ] ℂ) := by
  have h := det_fderiv_conj (g := drawing P f) (planeCoords v)
    ((contDiff_drawing P f).differentiable (by simp))
  have e : planeCoords ∘ drawing P f ∘ planeCoords.symm = reading P f :=
    funext fun p => (planeCoords.apply_symm_apply _).trans
      (congrArg (reading P f) (planeCoords.apply_symm_apply p))
  rw [e, planeCoords.symm_apply_apply] at h
  exact h ▸ det_fderiv_reading_pos P _ _

/-- Each drawn plane is a round disc. -/
def IsRoundPlanes (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) : Prop :=
  ∀ i, ∃ c a : ℂ, drawing P (g.1 i) = fun v => c + a * squeeze 1 v

theorem isRoundPlanes_roundPlanes
    (y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r) :
    IsRoundPlanes P (roundPlanes.{u} P y) :=
  fun i => ⟨_, _, funext (drawing_roundPlanes P y i)⟩

theorem exists_roundPlanes_eq {g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r}
    (h : IsRoundPlanes P g) : ∃ x a, (planesDiscs P r g).IsRoundAt (planeDevelop P) x a := by
  choose c a ha using h
  refine ⟨(planesDiscs P r g).centres, a, fun i => ⟨rfl, fun z => ?_⟩⟩
  have e : ∀ z : Canon.PlaneDisc, planeDevelop P ((planesDiscs P r g).1 (i, z)) = c i + a i * z :=
    fun z => by
      conv_lhs => rw [← squeezePoint_spreadDisc z]
      exact (drawing_eq_develop_discPoint P g i _).symm.trans
        ((congrFun (ha i) _).trans (by rw [squeeze_spreadDisc]))
  have h0 := e Canon.planeDiscCentre
  simp only [Canon.planeDiscCentre, mul_zero, add_zero] at h0
  rw [e z, ← h0]
  rfl

/-- The round discs of round planes. -/
def IsRoundPlanes.discs {g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r}
    (h : IsRoundPlanes P g) : RoundDiscs (ofPattern P).orientation (planeDevelop P) r :=
  ⟨planesDiscs P r g, exists_roundPlanes_eq P h⟩

theorem roundPlanes_discs {g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r}
    (h : IsRoundPlanes P g) : roundPlanes.{u} P h.discs = g :=
  injective_planesDiscs P (planesDiscs_roundPlanes P _)

section shrink

/-- The shrinking of each plane by the factor `w`. -/
def shrinkPlanes (r : ℕ) (w : {w : ℝ // w ≠ 0}) : PlanesEmbedding r r where
  index := id
  map _ := planeCoords ∘ shrinkMap w ∘ planeCoords.symm
  smooth _ := planeCoords.contDiff.comp
    ((isPlaneEmbedding_shrinkMap w.2).contDiff.comp planeCoords.symm.contDiff)
  injective _ := planeCoords.injective.comp
    ((isPlaneEmbedding_shrinkMap w.2).injective.comp planeCoords.symm.injective)
  positive _ p := by
    rw [det_fderiv_conj p (isPlaneEmbedding_shrinkMap w.2).differentiable]
    exact (isPlaneEmbedding_shrinkMap w.2).det_pos _
  apart _ _ h hi := absurd hi h.ne

theorem discPoint_shrinkPlanes (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r)
    (w : {w : ℝ // w ≠ 0}) (i : Fin r) (v : ℂ) :
    discPoint P (g.precomp (shrinkPlanes r w)) i v = discPoint P g i (shrinkMap w v) := by
  apply (surfaceHomeomorph.{u} P).injective
  rw [surfaceHomeomorph_discPoint, surfaceHomeomorph_discPoint, PlanesInto.precomp_apply]
  exact congrArg (fun x => Surface.Hom.toContinuousMap (g.1 i)
      (ModelDisk.ofPlane (planeCoords (shrinkMap (w : ℝ) x))))
    (planeCoords.symm_apply_apply v)

theorem drawing_shrinkPlanes (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r)
    (w : {w : ℝ // w ≠ 0}) (i : Fin r) :
    drawing P ((g.precomp (shrinkPlanes r w)).1 i) = drawing P (g.1 i) ∘ shrinkMap w :=
  funext fun v => by
    rw [Function.comp_apply, drawing_eq_develop_discPoint, drawing_eq_develop_discPoint,
      discPoint_shrinkPlanes]

end shrink

/-- Sheets seen along a map of parameters. -/
def Sheets.comap {S T T' ι : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace T'] {D : S → ℂ} {c : T → ι → S} (W : Canon.Sheets D c) (φ : C(T', T)) :
    Canon.Sheets D (c ∘ φ) where
  radius := W.radius
  radius_pos := W.radius_pos
  sheet i q := W.sheet i (φ q.1, q.2)
  continuousOn_sheet i := (W.continuousOn_sheet i).comp
    ((φ.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
    fun _ hq => ⟨mem_univ _, hq.2⟩
  sheet_zero i t := W.sheet_zero i (φ t)
  develop_sheet i t := W.develop_sheet i (φ t)
  injOn t := W.injOn (φ t)

/-- A tame family shrunk by a continuous factor is tame. -/
theorem IsTamePlanes.shrink {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T']
    {g : T → PlanesInto (GluingPattern.markedInterval.surface.{u} P) r} (hg : IsTamePlanes P g)
    (ψ : C(T', T)) (φ : C(T', {w : ℝ // w ≠ 0})) :
    IsTamePlanes P fun x => (g (ψ x)).precomp (shrinkPlanes r (φ x)) := by
  have hp : Continuous fun q : T' × ℂ => (ψ q.1, shrinkMap (φ q.1) q.2) :=
    (ψ.continuous.comp continuous_fst).prodMk (continuous_uncurry_shrinkMap.comp
      (f := fun q : T' × ℂ => ((φ q.1 : ℝ), q.2)) (by fun_prop))
  refine ⟨continuous_planes P _ (fun i q => discPoint P (g (ψ q.1)) i (shrinkMap (φ q.1) q.2))
    (fun i => (continuous_discPoint P hg.continuous i).comp hp) (fun x i v => ?_), fun i => ?_⟩
  · rw [← discPoint_shrinkPlanes, surfaceHomeomorph_discPoint]
  · have e : ∀ q : T' × ℂ,
        fderiv ℝ (drawing P (((g (ψ q.1)).precomp (shrinkPlanes r (φ q.1))).1 i)) q.2 =
          (fderiv ℝ (drawing P ((g (ψ q.1)).1 i)) (shrinkMap (φ q.1) q.2)).comp
            (fderiv ℝ (shrinkMap (φ q.1)) q.2) := fun q => by
      rw [drawing_shrinkPlanes]
      exact fderiv_comp q.2 ((contDiff_drawing P _).differentiable (by simp) _)
        ((isPlaneEmbedding_shrinkMap (φ q.1).2).differentiable _)
    simp only [e]
    exact ((hg.continuous_fderiv i).comp hp).clm_comp (continuous_fderiv_shrinkMap.comp
      (f := fun q : T' × ℂ => ((φ q.1 : ℝ), q.2)) (by fun_prop))

/-- Round planes shrunk are round. -/
theorem IsRoundPlanes.shrink {g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r}
    (h : IsRoundPlanes P g) {w : {w : ℝ // w ≠ 0}} (hw : |(w : ℝ)| ≤ 1) :
    IsRoundPlanes P (g.precomp (shrinkPlanes r w)) := fun i => by
  obtain ⟨c, a, ha⟩ := h i
  refine ⟨c, a * ((w : ℝ) : ℂ), ?_⟩
  rw [drawing_shrinkPlanes, ha]
  funext v
  simp only [Function.comp_apply, squeeze_one_shrinkMap hw, Complex.real_smul]
  ring

/-- Near the centre an embedded plane is its drawing lifted to the sheet. -/
theorem discPoint_eq_sheet {T : Type*} [TopologicalSpace T]
    {g : T → PlanesInto (GluingPattern.markedInterval.surface.{u} P) r}
    {c : T → Fin r → (ofPattern P).Surface} (hc : ∀ t i, c t i = discPoint P (g t) i 0)
    (W : Canon.Sheets (planeDevelop P) c) {δ : ℝ} (hδ : 0 ≤ δ) (t : T) (i : Fin r)
    (hnear : ∀ z ∈ closedBall (0 : ℂ) δ,
      ‖drawing P ((g t).1 i) z - drawing P ((g t).1 i) 0‖ < W.radius)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) δ) :
    discPoint P (g t) i z =
      W.sheet i (t, drawing P ((g t).1 i) z - drawing P ((g t).1 i) 0) := by
  have hcont : Continuous (discPoint P (g t) i) :=
    (continuous_discPoint P (T := Unit) (g := fun _ => g t) continuous_const i).comp
      (f := fun v => ((), v)) (by fun_prop)
  refine Canon.eqOn_of_develop_eq (isDevelopingMap_planeDevelop P).isLocalHomeomorph
    (convex_closedBall (0 : ℂ) δ).isPreconnected hcont.continuousOn
    ((W.continuousOn_sheet i).comp (continuous_const.prodMk
      ((contDiff_drawing P _).continuous.sub continuous_const)).continuousOn fun z hz =>
        ⟨mem_univ _, mem_ball_zero_iff.2 (hnear z hz)⟩) (fun z hz => ?_)
    (mem_closedBall_self hδ) ?_ hz
  · simp only [Function.comp_apply, Pi.sub_apply]
    rw [W.develop_sheet i t _ (mem_ball_zero_iff.2 (hnear z hz)), hc,
      ← drawing_eq_develop_discPoint, ← drawing_eq_develop_discPoint]
    ring
  · simp only [Function.comp_apply, Pi.sub_apply]
    rw [sub_self, W.sheet_zero, hc]

/-- Over a compact tame family: shrinking, then deformation into round discs. Planes that are
round at the beginning are round throughout. -/
theorem exists_straightening {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {g : T → PlanesInto (GluingPattern.markedInterval.surface.{u} P) r}
    (hg : IsTamePlanes P g) :
    ∃ A B : T × I → PlanesInto (GluingPattern.markedInterval.surface.{u} P) r,
      IsTamePlanes P A ∧ IsTamePlanes P B ∧ (∀ t, A (t, 0) = g t) ∧
      (∀ t, A (t, 1) = B (t, 0)) ∧ (∀ t, IsRoundPlanes P (B (t, 1))) ∧
      ∀ t, IsRoundPlanes P (g t) →
        ∀ s, IsRoundPlanes P (A (t, s)) ∧ IsRoundPlanes P (B (t, s)) := by
  let f : T × Fin r → ℂ → ℂ := fun q => drawing P ((g q.1).1 q.2)
  have hf : ∀ q, ContDiff ℝ ∞ (f q) := fun q => contDiff_drawing P _
  have hdet : ∀ q z, 0 < LinearMap.det (fderiv ℝ (f q) z : ℂ →ₗ[ℝ] ℂ) :=
    fun q z => det_fderiv_drawing_pos P _ z
  have hc : Continuous fun q : (T × Fin r) × ℂ => fderiv ℝ (f q.1) q.2 :=
    ((continuous_prod_of_discrete_left
      (f := fun q : Fin r × (T × ℂ) => fderiv ℝ (f (q.2.1, q.1)) q.2.2)).2 hg.continuous_fderiv)
      |>.comp (f := fun q : (T × Fin r) × ℂ => (q.1.2, (q.1.1, q.2))) (by fun_prop)
  let c : T → Fin r → (ofPattern P).Surface := fun t i => discPoint P (g t) i 0
  obtain ⟨W⟩ := Canon.exists_sheets (c := c) (isDevelopingMap_planeDevelop P).isLocalHomeomorph
    (fun i => (continuous_discPoint P hg.continuous i).comp
      (continuous_id.prodMk continuous_const)) fun t i j h => (discPoint_injective P (g t) h).1
  obtain ⟨u, hu, hsmall, hnear⟩ := exists_deform_scale hf hdet hc W.radius_pos
  have hlift := fun t i z (hz : z ∈ closedBall (0 : ℂ) (2 * u)) =>
    discPoint_eq_sheet P (fun _ _ => rfl) W (by linarith [hu.1]) t i (hnear (t, i)) hz
  have hinj : ∀ t i, InjOn (f (t, i)) (closedBall 0 (2 * u)) := fun t i z hz w hw e => by
    refine (discPoint_injective P (g t) (i := i) (j := i) ?_).2
    rw [hlift t i z hz, hlift t i w hw]
    exact congrArg (fun x => W.sheet i (t, x - _)) e
  -- the shrinking
  let φ : C(T × I, {w : ℝ // w ≠ 0}) := ⟨fun x => ⟨1 - (x.2 : ℝ) + x.2 * u, ne_of_gt <| by
    rcases x.2.2.2.eq_or_lt with h | h
    · simp [h, hu.1]
    · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg x.2.2.1 hu.1.le)⟩, by fun_prop⟩
  let π : C(T × I, T) := ⟨Prod.fst, continuous_fst⟩
  have hp : ∀ i : Fin r, Continuous fun q : (T × I) × ℂ => (((q.1.1, i), q.1.2), q.2) :=
    fun i => by fun_prop
  -- the deformation in the sheets
  let B := liftPlanes.{u} P (Sheets.comap W π) (fun x i => deformMap (f (x.1, i)) u x.2)
    (fun x i => isPlaneEmbedding_deformMap (hf _) (hdet _) hu le_rfl (hinj x.1 i) x.2)
    fun x i v => mem_ball_zero_iff.2 (hsmall (x.1, i) x.2 v)
  have hdraw : ∀ x i, drawing P ((B x).1 i) = fun v =>
      planeDevelop P (c x.1 i) + deformMap (f (x.1, i)) u x.2 v := fun x i =>
    drawing_liftPlanes P (Sheets.comap W π) _ _ _ x i
  refine ⟨fun x => (g (π x)).precomp (shrinkPlanes r (φ x)), B, hg.shrink P π φ,
    isTamePlanes_liftPlanes P (Sheets.comap W π) (fun x i => deformMap (f (x.1, i)) u x.2) _ _
      (fun i => ((continuous_deformMap hdet hc u).comp (hp i) :))
      (fun i => ((continuous_fderiv_deformMap hf hdet hc u).comp (hp i) :)),
    fun t => ?_, fun t => ?_, fun t i => ?_,
    fun t ht s => ⟨ht.shrink P ?_, fun i => ?_⟩⟩
  · refine injective_planesDiscs P (Subtype.ext (ContinuousMap.ext fun ⟨i, z⟩ => ?_))
    rw [← squeezePoint_spreadDisc z]
    exact (discPoint_shrinkPlanes P _ _ i _).trans
      (congrArg (discPoint P (g t) i) (by simp [φ]))
  · refine injective_planesDiscs P (Subtype.ext (ContinuousMap.ext fun ⟨i, z⟩ => ?_))
    rw [← squeezePoint_spreadDisc z]
    have h1 : ((φ (t, 1) : {w : ℝ // w ≠ 0}) : ℝ) = u := by simp [φ]
    refine (discPoint_shrinkPlanes P _ _ i _).trans ?_
    rw [h1]
    refine (hlift t i _ (mem_closedBall_zero_iff.2 ?_)).trans ?_
    · exact (norm_shrinkMap_le (by rw [abs_of_pos hu.1]; exact hu.2) _).trans_eq
        (by rw [abs_of_pos hu.1])
    · apply (surfaceHomeomorph.{u} P).injective
      refine Eq.trans ?_ (surfaceHomeomorph_discPoint P (B (t, 0)) i _).symm
      refine Eq.trans ?_ (liftPlanes_apply P (Sheets.comap W π) _ _ _ (t, 0) i _).symm
      show surfaceHomeomorph.{u} P _ =
        surfaceHomeomorph.{u} P (W.sheet i (t, deformMap (f (t, i)) u 0 _))
      rw [deformMap_zero (hf (t, i))]
  · exact ⟨_, _, (hdraw (t, 1) i).trans (funext fun v => by
      rw [deformMap_one (hdet (t, i))])⟩
  · show |1 - (s : ℝ) + s * u| ≤ 1
    exact abs_le.2 ⟨by nlinarith [s.2.1, s.2.2, hu.1], by nlinarith [s.2.1, hu.2]⟩
  · obtain ⟨c₀, a, ha⟩ := ht i
    refine ⟨planeDevelop P (c t i), (u : ℂ) * a, (hdraw (t, s) i).trans (funext fun v => ?_)⟩
    show planeDevelop P (c t i) + deformMap (drawing P ((g t).1 i)) u s v = _
    rw [ha, deformMap_round c₀ a ⟨hu.1.le, hu.2.trans (by norm_num)⟩]

/-- A path of two tame paths is tame. -/
theorem IsTamePlanes.trans {a b c : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r}
    {p : Path a b} {q : Path b c} (hp : IsTamePlanes P p) (hq : IsTamePlanes P q) :
    IsTamePlanes P (p.trans q) := by
  refine ⟨(p.trans q).continuous, fun i => ?_⟩
  have e : ∀ x : I × ℂ, fderiv ℝ (drawing P ((p.trans q x.1).1 i)) x.2 =
      if (x.1 : ℝ) ≤ 1 / 2 then fderiv ℝ (drawing P ((p.extend (2 * (x.1 : ℝ))).1 i)) x.2
      else fderiv ℝ (drawing P ((q.extend (2 * (x.1 : ℝ) - 1)).1 i)) x.2 := fun x => by
    rw [show p.trans q x.1 = if (x.1 : ℝ) ≤ 1 / 2 then p.extend (2 * (x.1 : ℝ))
      else q.extend (2 * (x.1 : ℝ) - 1) from rfl]
    split_ifs <;> rfl
  simp only [e]
  refine continuous_if_le (continuous_subtype_val.comp continuous_fst) continuous_const
    (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) fun x hx => ?_
  · exact (hp.continuous_fderiv i).comp (f := fun x : I × ℂ =>
      (projIcc 0 1 zero_le_one (2 * (x.1 : ℝ)), x.2))
      ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd)
  · exact (hq.continuous_fderiv i).comp (f := fun x : I × ℂ =>
      (projIcc 0 1 zero_le_one (2 * (x.1 : ℝ) - 1), x.2))
      ((continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd)
  · rw [hx]
    simp

/-- Embedded planes are joined tamely to round ones. -/
theorem exists_tame_joined_roundPlanes
    (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) :
    ∃ (y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r)
      (p : Path g (roundPlanes.{u} P y)), IsTamePlanes P p := by
  have hg : IsTamePlanes P fun _ : Unit => g := ⟨continuous_const, fun i =>
    ((contDiff_drawing P (g.1 i)).continuous_fderiv (by simp)).comp continuous_snd⟩
  obtain ⟨A, B, hA, hB, hA0, hAB, hB1, -⟩ := exists_straightening P hg
  let pA : Path g (A ((), 1)) :=
    ⟨⟨fun s => A ((), s), hA.continuous.comp (by fun_prop)⟩, hA0 (), rfl⟩
  let pB : Path (A ((), 1)) (roundPlanes.{u} P (hB1 ()).discs) :=
    ⟨⟨fun s => B ((), s), hB.continuous.comp (by fun_prop)⟩, (hAB ()).symm,
      (roundPlanes_discs P (hB1 ())).symm⟩
  exact ⟨_, pA.trans pB, IsTamePlanes.trans P
    ⟨pA.continuous, fun i => (hA.continuous_fderiv i).comp
      (f := fun q : I × ℂ => (((), q.1), q.2)) (by fun_prop)⟩
    ⟨pB.continuous, fun i => (hB.continuous_fderiv i).comp
      (f := fun q : I × ℂ => (((), q.1), q.2)) (by fun_prop)⟩⟩

/-- A tame path between round planes is homotopic to the image of a path of round discs. -/
theorem exists_homotopic_roundPlanes
    {y₀ y₁ : RoundDiscs (ofPattern P).orientation (planeDevelop P) r}
    (p : Path (roundPlanes.{u} P y₀) (roundPlanes.{u} P y₁)) (hp : IsTamePlanes P p) :
    ∃ R : Path y₀ y₁, p.Homotopic (R.map (continuous_roundPlanes.{u} P)) := by
  obtain ⟨A, B, hA, hB, hA0, hAB, hB1, hround⟩ := exists_straightening P hp
  have h0 := hround 0 (p.source.symm ▸ isRoundPlanes_roundPlanes P y₀)
  have h1 := hround 1 (p.target.symm ▸ isRoundPlanes_roundPlanes P y₁)
  -- the two stages as one square
  let H : C(I × I, PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) :=
    ⟨fun x => if (x.2 : ℝ) ≤ 1 / 2 then A (x.1, projIcc 0 1 zero_le_one (2 * (x.2 : ℝ)))
      else B (x.1, projIcc 0 1 zero_le_one (2 * (x.2 : ℝ) - 1)),
      continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
        (hA.continuous.comp (continuous_fst.prodMk
          (continuous_projIcc.comp (by fun_prop)))).continuousOn
        (hB.continuous.comp (continuous_fst.prodMk
          (continuous_projIcc.comp (by fun_prop)))).continuousOn
        fun x hx => by simp [hx, hAB]⟩
  have hH : ∀ (t : I) s, IsRoundPlanes P (p t) →
      (∀ s, IsRoundPlanes P (A (t, s)) ∧ IsRoundPlanes P (B (t, s))) → IsRoundPlanes P (H (t, s)) :=
    fun t s _ h => by
      simp only [H, ContinuousMap.coe_mk]
      split_ifs
      exacts [(h _).1, (h _).2]
  have hH0 : ∀ t, H (t, 0) = p t := fun t => by simp [H, hA0]
  have hH1 : ∀ t, H (t, 1) = B (t, 1) := fun t => by norm_num [H]
  -- the sides and the far end, lifted to round discs
  have hk0 : ∀ s, IsRoundPlanes P (H (0, s)) := fun s =>
    hH 0 s (p.source.symm ▸ isRoundPlanes_roundPlanes P y₀) h0
  have hk1 : ∀ s, IsRoundPlanes P (H (1, s)) := fun s =>
    hH 1 s (p.target.symm ▸ isRoundPlanes_roundPlanes P y₁) h1
  have hcont : ∀ {X : Type} [TopologicalSpace X]
      {F : X → PlanesInto (GluingPattern.markedInterval.surface.{u} P) r} (hF : Continuous F)
      (hr : ∀ x, IsRoundPlanes P (F x)), Continuous fun x => (hr x).discs :=
    fun hF hr => ((planesDiscs P r).continuous.comp hF).subtype_mk _
  have hy : ∀ {y : RoundDiscs (ofPattern P).orientation (planeDevelop P) r}
      {g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r} (hr : IsRoundPlanes P g),
      g = roundPlanes.{u} P y → hr.discs = y := fun hr e =>
    Subtype.ext ((congrArg (planesDiscs P r) e).trans (planesDiscs_roundPlanes P _))
  let k₀ : Path y₀ (hk0 1).discs :=
    ⟨⟨fun s => (hk0 s).discs, hcont (H.continuous.comp (by fun_prop)) hk0⟩,
      hy (hk0 0) ((hH0 0).trans p.source), rfl⟩
  let k₁ : Path y₁ (hk1 1).discs :=
    ⟨⟨fun s => (hk1 s).discs, hcont (H.continuous.comp (by fun_prop)) hk1⟩,
      hy (hk1 0) ((hH0 1).trans p.target), rfl⟩
  have hend : ∀ t, IsRoundPlanes P (H (t, 1)) := fun t => (hH1 t).symm ▸ hB1 t
  let q : Path (hk0 1).discs (hk1 1).discs :=
    ⟨⟨fun t => (hend t).discs, hcont (H.continuous.comp (by fun_prop)) hend⟩, rfl, rfl⟩
  refine ⟨k₀.trans (q.trans k₁.symm), ?_⟩
  have e := Canon.trans_homotopic_trans_of_square H p (q.map (continuous_roundPlanes.{u} P))
    (k₀.map (continuous_roundPlanes.{u} P)) (k₁.map (continuous_roundPlanes.{u} P))
    (fun t => (hH0 t).symm) (fun t => roundPlanes_discs P (hend t))
    (fun s => roundPlanes_discs P (hk0 s)) fun s => roundPlanes_discs P (hk1 s)
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  set K := k₁.map (continuous_roundPlanes.{u} P)
  exact calc p.Homotopic (p.trans (Path.refl _)) :=
        (Path.Homotopic.symm ⟨Path.Homotopy.transRefl p⟩)
    _ |>.Homotopic (p.trans (K.trans K.symm)) :=
        (Path.Homotopic.refl p).hcomp ⟨Path.Homotopy.reflTransSymm K⟩
    _ |>.Homotopic ((p.trans K).trans K.symm) :=
        Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩
    _ |>.Homotopic _ := (e.hcomp (Path.Homotopic.refl _)).trans ⟨Path.Homotopy.transAssoc _ _ _⟩

end FactorizationHomology.Bridge

end

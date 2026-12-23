/-
Directions of the turn around the origin of the plane and of a disc turned outside another.
-/
import Canon.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.PunctureTurn

/-!
# Directions around a puncture of the plane

* `Mfld2Op.punctureTurn_centre`: the centre of the turned disc runs counterclockwise on a
  circle about the puncture, starting left of it.
* `Mfld2Op.pushedTurn_centre`: pushed away by a second disc that is attached afterwards, it stays
  on the same rays, and where that disc sits it is farther out than that disc.
* `Mfld2Op.braidIsotopy_difference`: the half-turn of two planes turns their difference by `π`.
-/

universe u

open CategoryTheory
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

namespace Surface

open IncreasingMap

/-- The distance from the puncture of the centre of an attached disc. -/
def attachRadius : ℝ :=
  Real.exp (-beyond 0)

theorem attachRadius_pos : 0 < attachRadius :=
  Real.exp_pos _

/-- The centre of the part of the collar where discs are attached. -/
theorem toPlane_punctureMap_attach :
    ModelDisk.toPlane ((Surface.forget false).map punctureMap.{u}
      ((Surface.forget false).map (planeProd beyond IncreasingMap.id) (ModelDisk.ofPlane 0))) =
        !₂[-attachRadius, 0] := by
  refine (toPlane_punctureMap _).trans ?_
  erw [toPlane_forget_map_planeProd, ModelDisk.toPlane_ofPlane]
  simp [PlaneMap.prod, attachRadius]

/-- Turned by the angle `θ`, that centre is at the angle `θ + π`. -/
theorem toPlane_punctureMap_attach_turned (θ : ℝ) :
    ModelDisk.toPlane ((Surface.forget false).map
      (planeRot.{u} (-θ) ≫ planeProd beyond IncreasingMap.id ≫ punctureMap ≫ planeRot θ)
        (ModelDisk.ofPlane 0)) = attachRadius • -!₂[Real.cos θ, Real.sin θ] := by
  change PlaneMap.rot θ (ModelDisk.toPlane ((Surface.forget false).map punctureMap.{u}
    ((Surface.forget false).map (planeProd beyond IncreasingMap.id)
      ((Surface.forget false).map (planeRot (-θ)) (ModelDisk.ofPlane 0))))) = _
  erw [forget_map_planeRot_zero, toPlane_punctureMap_attach]
  ext i
  fin_cases i <;> simp [PlaneMap.rot] <;> ring

/-- Sliding along the collar to a smaller first coordinate moves a point outward on its ray. -/
theorem toPlane_punctureMap_slide (β : IncreasingMap) (p : Surface.plane.{u} false) :
    ModelDisk.toPlane ((Surface.forget false).map punctureMap
      ((Surface.forget false).map (planeProd β IncreasingMap.id) p)) =
        Real.exp (ModelDisk.toPlane p 0 - β (ModelDisk.toPlane p 0)) •
          ModelDisk.toPlane ((Surface.forget false).map punctureMap p) := by
  have key : ∀ x y : ℝ, Real.exp (-(β x + y)) = Real.exp (x - β x) * Real.exp (-(x + y)) :=
    fun x y => by rw [← Real.exp_add]; ring_nf
  erw [toPlane_punctureMap, toPlane_punctureMap, toPlane_forget_map_planeProd]
  ext i
  fin_cases i <;>
  · simp [PlaneMap.prod, -neg_add_rev]
    rw [key]
    try ring

end Surface

namespace Mfld2Op

open IncreasingMap Surface

variable {S' : Surface.{u} false} {j : S' ⟶ Surface.plane.{u} false}
  {c : Surface.plane.{u} false ⟶ S'}

/-- The turned disc, in the plane. -/
theorem punctureTurn_component (hc : IsProperAtEnd c)
    {γ : Path (attachHom c hc) (attachHom c hc)} (hγ : IsPunctureTurn (𝟙 _) j c hc γ)
    (t : unitInterval) :
    ∃ f : Surface.plane.{u} false ⟶ S',
      (∀ β hβ, (γ t ≫ singleHom (push c hc β hβ) ≫ singleHom j).1 (1 : Fin 2) =
        Sum.inr ⟨0, (f ≫ push c hc β hβ) ≫ j⟩) ∧
      (γ t ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0, f ≫ j⟩ ∧
      f ≫ j = planeRot (-(2 * Real.pi * t)) ≫ planeProd beyond IncreasingMap.id ≫
        punctureMap ≫ planeRot (2 * Real.pi * t) := by
  obtain ⟨c', hc', h', e'⟩ := hγ t
  refine ⟨planeRot (-(2 * Real.pi * t)) ≫ planeProd beyond IncreasingMap.id ≫ c',
    fun β hβ => ?_, ?_, ?_⟩
  · rw [e']
    exact congrArg (fun z : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
      (Sum.inr ⟨0, z⟩ : PUnit.{u + 1} ⊕ (Σ _ : Fin 1, _))) (Category.assoc _ _ _).symm
  · rw [e']
    rfl
  · rw [Category.assoc, Category.assoc, h'.2, Category.comp_id]

/-- The centre of the turned disc runs counterclockwise round the puncture, from its left. -/
theorem punctureTurn_centre (hc : IsProperAtEnd c)
    {γ : Path (attachHom c hc) (attachHom c hc)} (hγ : IsPunctureTurn (𝟙 _) j c hc γ)
    (t : unitInterval) :
    ∃ f : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (γ t ≫ singleHom j).1 (1 : Fin 2) = Sum.inr ⟨0, f⟩ ∧
        ModelDisk.toPlane ((Surface.forget false).map f (ModelDisk.ofPlane 0)) =
          attachRadius • -!₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by
  obtain ⟨f, -, e, hf⟩ := punctureTurn_component hc hγ t
  exact ⟨_, e, (congrArg (fun m : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
    ModelDisk.toPlane ((Surface.forget false).map m (ModelDisk.ofPlane 0))) hf).trans
      (toPlane_punctureMap_attach_turned _)⟩

/-- Pushed away by a disc attached afterwards, the centre of the turned disc stays on its ray,
and at the angle where that disc sits it is farther from the puncture. -/
theorem pushedTurn_centre (h : IsPlaneBesidePuncture (𝟙 _) j c) (hc : IsProperAtEnd c)
    {γ : Path (attachHom c hc) (attachHom c hc)} (hγ : IsPunctureTurn (𝟙 _) j c hc γ)
    (t : unitInterval) :
    ∃ (f : Surface.plane.{u} false ⟶ Surface.plane.{u} false) (R : ℝ),
      (γ t ≫ singleHom (push c hc squeeze fixesNonpos_squeeze) ≫ singleHom j).1 (1 : Fin 2) =
          Sum.inr ⟨0, f⟩ ∧ 0 < R ∧
        (Real.cos (2 * Real.pi * t) = 1 → attachRadius < R) ∧
        ModelDisk.toPlane ((Surface.forget false).map f (ModelDisk.ofPlane 0)) =
          R • -!₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by
  obtain ⟨f, e, -, hf⟩ := punctureTurn_component hc hγ t
  set θ := 2 * Real.pi * (t : ℝ)
  set z := (Surface.forget false).map f (ModelDisk.ofPlane 0)
  have hz : ModelDisk.toPlane ((Surface.forget false).map j z) =
      attachRadius • -!₂[Real.cos θ, Real.sin θ] := by
    exact ((congrArg ModelDisk.toPlane (forget_map_comp_apply f j (ModelDisk.ofPlane 0)).symm).trans
      (congrArg (fun m : Surface.plane.{u} false ⟶ Surface.plane.{u} false =>
        ModelDisk.toPlane ((Surface.forget false).map m (ModelDisk.ofPlane 0))) hf)).trans
        (toPlane_punctureMap_attach_turned θ)
  have hval : ∀ p, (Surface.forget false).map j ((Surface.forget false).map c p) =
      (Surface.forget false).map punctureMap p := fun p =>
    (forget_map_comp_apply c j p).symm.trans (congrArg
      (fun m : Surface.plane.{u} false ⟶ Surface.plane.{u} false => (Surface.forget false).map m p)
      (h.2.trans (Category.comp_id _)))
  have key : (Surface.forget false).map ((f ≫ push c hc squeeze fixesNonpos_squeeze) ≫ j)
      (ModelDisk.ofPlane 0) = (Surface.forget false).map j
        ((Surface.forget false).map (push c hc squeeze fixesNonpos_squeeze) z) := by
    exact (forget_map_comp_apply _ j _).trans
      (congrArg ((Surface.forget false).map j) (forget_map_comp_apply f _ _))
  by_cases hr : z ∈ Set.range ((Surface.forget false).map c)
  · obtain ⟨p, hp⟩ := hr
    have hV : ModelDisk.toPlane ((Surface.forget false).map punctureMap p) =
        attachRadius • -!₂[Real.cos θ, Real.sin θ] :=
      ((congrArg ModelDisk.toPlane (hval p)).symm.trans
        (congrArg (fun q => ModelDisk.toPlane ((Surface.forget false).map j q)) hp)).trans hz
    refine ⟨_, Real.exp (ModelDisk.toPlane p 0 - squeeze (ModelDisk.toPlane p 0)) * attachRadius,
      e _ _, mul_pos (Real.exp_pos _) attachRadius_pos, fun hcos => ?_, ?_⟩
    · have hs : Real.sin θ = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      have hp' : p = (Surface.forget false).map (planeProd beyond IncreasingMap.id)
          (ModelDisk.ofPlane 0) := injective_forget_false_map punctureMap <| by
        refine (ModelDisk.ofPlane_toPlane _).symm.trans ((congrArg ModelDisk.ofPlane ?_).trans
          (ModelDisk.ofPlane_toPlane _))
        refine hV.trans (Eq.trans ?_ toPlane_punctureMap_attach.symm)
        rw [hcos, hs]
        ext i
        fin_cases i <;> simp
      refine lt_mul_of_one_lt_left attachRadius_pos (Real.one_lt_exp_iff.2 ?_)
      subst hp'
      erw [toPlane_forget_map_planeProd, ModelDisk.toPlane_ofPlane]
      simp only [PlaneMap.prod, PiLp.zero_apply]
      change 0 < beyond 0 - squeeze (beyond 0)
      linarith [squeeze_lt (beyond 0), two_lt_beyond 0]
    · have hpush : (Surface.forget false).map (push c hc squeeze fixesNonpos_squeeze) z =
          (Surface.forget false).map c
            ((Surface.forget false).map (planeProd squeeze IncreasingMap.id) p) :=
        (congrArg ((Surface.forget false).map (push c hc squeeze fixesNonpos_squeeze)) hp.symm).trans
          (DFunLike.congr_fun (congrArg Subtype.val (comp_push c hc squeeze fixesNonpos_squeeze)) p)
      refine (congrArg ModelDisk.toPlane ((key.trans (congrArg ((Surface.forget false).map j)
        hpush)).trans (hval _))).trans ?_
      refine (toPlane_punctureMap_slide squeeze p).trans ?_
      rw [mul_smul]
      exact congrArg (_ • ·) hV
  · refine ⟨_, attachRadius, e _ _, attachRadius_pos, fun hcos => absurd ?_ hr, ?_⟩
    · have hs : Real.sin θ = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
      refine ⟨(Surface.forget false).map (planeProd beyond IncreasingMap.id) (ModelDisk.ofPlane 0),
        injective_forget_false_map j ?_⟩
      refine (ModelDisk.ofPlane_toPlane _).symm.trans ((congrArg ModelDisk.ofPlane ?_).trans
        (ModelDisk.ofPlane_toPlane _))
      refine ((congrArg ModelDisk.toPlane (hval _)).trans toPlane_punctureMap_attach).trans
        (Eq.trans ?_ hz.symm)
      rw [hcos, hs]
      ext i
      fin_cases i <;> simp
    · refine (congrArg ModelDisk.toPlane key).trans ?_
      exact (congrArg (fun q => ModelDisk.toPlane ((Surface.forget false).map j q))
        (extendFun_of_notMem_range c _ hr)).trans hz

/-- The difference of the centres in the half-turn of two planes. -/
theorem braidIsotopy_difference (t : unitInterval) :
    (Disk2Op.braidIsotopy t).map 1 0 - (Disk2Op.braidIsotopy t).map 0 0 =
      (2 : ℝ) • !₂[Real.cos (Real.pi * t), Real.sin (Real.pi * t)] := by
  ext i
  fin_cases i <;>
    simp [Disk2Op.braidIsotopy, Disk2Op.PlanesEmbedding.comp, Disk2Op.turn, Disk2Op.mulMap,
      Disk2Op.strips, PlaneMap.rot, PlaneMap.prod] <;> ring

/-- The segment from a vector on the ray at the angle `θ + π`, moved by the radius of the
attached disc, to that ray does not meet the origin. -/
theorem zero_notMem_segment_turned {θ R : ℝ} (hR : 0 < R)
    (h1 : Real.cos θ = 1 → attachRadius < R) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∉
      segment ℝ (R • -!₂[Real.cos θ, Real.sin θ] - attachRadius • -!₂[(1 : ℝ), 0])
        ((2 : ℝ) • -!₂[Real.cos θ, Real.sin θ]) := by
  rintro ⟨a, b, ha, hb, hab, he⟩
  have e₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
  have e₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) he
  simp at e₀ e₁
  have hpos : 0 < a * R + b * 2 := by
    rcases ha.eq_or_lt with rfl | ha'
    · linarith [show b = 1 by linarith]
    · nlinarith [mul_pos ha' hR]
  have hs : Real.sin θ = 0 := by
    have h : Real.sin θ * (a * R + b * 2) = 0 := by linarith
    exact (mul_eq_zero.1 h).resolve_right hpos.ne'
  have hq : Real.cos θ ^ 2 = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hr := attachRadius_pos
  rcases sq_eq_one_iff.1 hq with hc | hc
  · rw [hc] at e₀
    have := h1 hc
    rcases ha.eq_or_lt with rfl | ha'
    · linarith [show b = 1 by linarith]
    · nlinarith [mul_pos ha' (sub_pos.2 this)]
  · rw [hc] at e₀
    nlinarith

end Mfld2Op

end FactorizationHomology

end

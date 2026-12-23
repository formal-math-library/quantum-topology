import Canon.CobordismGeneral.Values.Proofs.LowerUnits.MirroredMember
import Canon.CobordismProgram.Host.Proofs.LowerUnits.RegularMembers

/-!
# The mirrored regular member and the lower units, in a host

The regular configuration with its first time reflected is a mirrored member with degenerate boxes.
Its corner and that of the regular member move to one symmetric corner, so in a target with adjoints
every theory of regular bordisms makes the old data of the regular member a unit. This is shown here
in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Opposite Set Canon Canon.Bordism HigherCat CobordismLow

open CobordismGeneral.Generation

open CobordismLow.Sites (pairGrid pairProfile)

open CobordismLow.DimensionTwo.DualPart (cellIndex pairFace oldPart)

open scoped Simplicial

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ} {σ : ℝ} (B₀ : FramingSpace (c + 2) (j + 3))
  (tag₀ : C(Coord (j + 3), Fin (j + 3) → Coord (j + 3)))
  [IsLevelModel (ContinuousMap.const PUnit.{1} B₀) (tag₀.comp ⟨Prod.fst, continuous_fst⟩)] (hc : c ≤
      j + 1) (hσ : |σ| = 1)
  (Q : ℕ)

/-- **The mirrored regular member.** -/
def regularMirror :
    (Local.part mirrorRegion).toDiagram ⟶ planeReading j ⋙ (criticalSub Q).toDiagram :=
  planeMember B₀ tag₀ hc hσ Q (Local.part mirrorRegion).ι (D := reflectGrid (pairGrid PUnit))
    (f := fun x ↦ cubic (-x.1, x.2)) isSmoothAlongFibres_reflectCubic
    fun x ho ↦ isTransverse_mirrorRegion x.1 x.2 ho

/-- **The mirrored member has degenerate boxes.** -/
theorem isMirroredMember_regularMirror :
    IsMirroredMember (regularMirror B₀ tag₀ hc hσ Q) (degenerateBoxes _) where
  right := exists_degenerateBox_planeMember (s := mirrorRegion) _ _ _ _ _ _
    (fun x ho ↦ isTransverse_mirrorRegion x.1 x.2 ho) _ _
    (pairFace_mem_mirror (by decide) (by decide)) fun _ t ht hd ↦ by
      obtain ⟨hX, -⟩ : t 0 ∈ Ioo (-(-3 / 8 : ℝ)) (-(-4)) := ht 0
      obtain ⟨-, hT⟩ : t 1 ∈ Ioo (-3 : ℝ) (1 / 8) := ht 1
      rcases reflectCubic_critical hd with ⟨e, -⟩ | ⟨-, e⟩
      · linarith
      · exact le_abs.2 (Or.inr (by rw [e]; linarith))
  left := exists_degenerateBox_planeMember (s := mirrorRegion) _ _ _ _ _ _
    (fun x ho ↦ isTransverse_mirrorRegion x.1 x.2 ho) _ _
    (pairFace_mem_mirror (by decide) (by decide)) fun _ t ht hd ↦ by
      obtain ⟨-, hX⟩ : t 0 ∈ Ioo (-(4 : ℝ)) (-(-1 / 32)) := ht 0
      obtain ⟨hT, -⟩ : t 1 ∈ Ioo (1 / 16 : ℝ) 3 := ht 1
      rcases reflectCubic_critical hd with ⟨-, e⟩ | ⟨e, -⟩
      · exact le_abs.2 (Or.inl (by rw [e]; linarith))
      · linarith
  long := by
    have hρ : ∀ (v : unitInterval) {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
        (x : ((Local.part longFaces).toDiagram.obj d).obj l),
        IsTransverse (faceGrid (k := Local.pairIndex) (reflectGrid (pairGrid PUnit))
          (x.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)) fun y ↦ bendingCubic (-y.1, v) :=
      fun v d l x ↦ (isTransverse_reflect_longFaces x.1 x.2).atParam v
        (Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩) fun _ ↦ rfl
    have hs : ∀ v : unitInterval,
        IsSmoothAlongFibres (fun y : ℝ × PUnit.{1} ↦ bendingCubic (-y.1, v)) univ := fun v ↦
      IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ pairProfile z.2 (-z.1))
        (by unfold pairProfile; fun_prop) (φ := fun _ ↦ (v : ℝ)) continuous_const _
    obtain ⟨z, hz⟩ := exists_degenerateBox_planeMember B₀ tag₀ hc hσ Q
      (s := longFaces) (D := reflectGrid (pairGrid PUnit))
      (f := fun y ↦ bendingCubic (-y.1, 1)) (hs 1) (fun x _ ↦ hρ 1 x) _ _ longBox_mem_longFaces
      fun _ t _ hd ↦ (bendingCubic_one_not_critical (X := -t 0) (neg_eq_zero.1
        ((deriv_comp_neg (f := fun Y ↦ bendingCubic (Y, 1)) (x := t 0)).symm.trans hd))).elim
    refine ⟨z, Eq.trans ?_ hz⟩
    refine (congrArg SSet.π₀.mk ?_).trans (π₀_mk_planeMember_app B₀ tag₀ hc hσ Q
      (Local.part longFaces).ι (D := reflectGrid (pairGrid PUnit))
      (f := fun y ↦ bendingCubic (-y.1, 0)) (hs 0) (fun x _ ↦ hρ 0 x)
      (Dt := reflectGrid (pairGrid unitInterval)) (ft := fun y ↦ bendingCubic (-y.1, y.2))
      (IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ pairProfile z.2 (-z.1))
        (by unfold pairProfile; fun_prop) (φ := fun v : unitInterval ↦ (v : ℝ))
        continuous_subtype_val _)
      (fun x _ ↦ isTransverse_reflect_longFaces x.1 x.2) _ _
      (Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩) (fun _ ↦ rfl)
      (Fin.forall_fin_two.2 ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩) (fun _ ↦ rfl)
      ⟨_, longBox_mem_longFaces⟩)
    exact Subtype.ext rfl
  bottom := hasIdleEdge_planeMember (s := mirrorRegion) _ _ _ _ _ _
    (fun x ho ↦ isTransverse_mirrorRegion x.1 x.2 ho) _ _ _ fun _ t ht ↦ by
    obtain ⟨-, hX⟩ : t 0 ∈ Ioo (-(4 : ℝ)) (-(-5 / 8)) := ht 0
    obtain ⟨-, hT⟩ : t 1 ∈ Ioo (-3 : ℝ) (-2) := ht 1
    have := neg_one_le_pairProfile (X := -t 0) (by linarith)
    exact le_abs.2 (Or.inr (by simp only [cubic]; linarith))
  top := hasIdleEdge_planeMember (s := mirrorRegion) _ _ _ _ _ _
    (fun x ho ↦ isTransverse_mirrorRegion x.1 x.2 ho) _ _ _ fun _ t ht ↦ by
    obtain ⟨hX, -⟩ : t 0 ∈ Ioo (-(-1 / 64 : ℝ)) (-(-4)) := ht 0
    obtain ⟨hT, -⟩ : t 1 ∈ Ioo (2 : ℝ) 3 := ht 1
    have := pairProfile_le_one (X := -t 0) (by linarith)
    exact le_abs.2 (Or.inl (by simp only [cubic]; linarith))

/-- The symmetric corner is a path away from the corner of the regular member. -/
theorem π₀_mk_symmetricCorner {f : ℝ × PUnit → ℝ}
    (hf : IsSmoothAlongFibres f univ) (he : ∀ Y, f (Y, ⟨⟩) = centredProfile (Y, 1))
    (hρ : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
      (x : ((Local.part Local.pairCorner).toDiagram.obj d).obj l),
      (colour (k := Local.pairIndex) (x.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)).isSome →
        IsTransverse (faceGrid (k := Local.pairIndex) symmetricGrid
          (x.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)) f) :
    SSet.π₀.mk (mapSpace.ofHom (planeMember B₀ tag₀ hc hσ Q (Local.part Local.pairCorner).ι
      hf hρ)) =
      SSet.π₀.mk (mapSpace.ofHom (Local.Sub.homOfLE (Local.part_mono
        (Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le))) ≫
          regularBirth B₀ tag₀ hc hσ Q)) := by
  have h₀ : ∀ r y, (pairGrid PUnit).lo r y ⟨⟩ = centredGrid.lo r y 0 ∧
      (pairGrid PUnit).hi r y ⟨⟩ = centredGrid.hi r y 0 := fun r y ↦ by
    simp [centredGrid, MovingGrid.comap, MovingGrid.mix]
  have h₁ : ∀ r y, symmetricGrid.lo r y ⟨⟩ = centredGrid.lo r y 1 ∧
      symmetricGrid.hi r y ⟨⟩ = centredGrid.hi r y 1 := fun r y ↦ by
    simp [centredGrid, MovingGrid.comap, MovingGrid.mix]
  have e₀ : ∀ Y, pairProfile 0 Y = centredProfile (Y, 0) := fun Y ↦ by simp [centredProfile]
  refine (π₀_mk_ofHom_planeMember B₀ tag₀ hc hσ Q (Local.part Local.pairCorner).ι
    (D := pairGrid PUnit) (f := cubic) (isSmoothAlongFibres_pairProfile continuous_const)
    (fun x ho ↦ (isTransverse_corner x.1 x.2 ho).atParam 0 (fun r y ↦ h₀ r _) e₀)
    (Dt := centredGrid) (ft := centredProfile) isSmoothAlongFibres_centredProfile
    (fun x ho ↦ isTransverse_corner x.1 x.2 ho) hf hρ h₀ e₀ h₁ he).symm.trans ?_
  exact congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v))
    (NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext rfl))

/-- **The two corners lie in one component.** -/
theorem π₀_mk_corner_regularMirror :
    SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ regularMirror B₀ tag₀ hc hσ Q)) =
      SSet.π₀.mk (mapSpace.ofHom (Local.Sub.homOfLE (Local.part_mono
        (Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le))) ≫
          regularBirth B₀ tag₀ hc hσ Q)) := by
  have hg : ∀ (v : unitInterval),
      IsSmoothAlongFibres (fun x : ℝ × PUnit.{1} ↦ centredProfile (x.1, v)) univ :=
    fun v ↦ IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : ℝ × ℝ ↦ (1 - z.2) * pairProfile 0 (z.1 + z.2) +
        z.2 * ((z.1 + z.2 - 1) ^ 2 - 6 / 5))
      (by unfold pairProfile; fun_prop) (φ := fun _ ↦ (v : ℝ)) continuous_const _
  have h₀ : ∀ r y, (pairGrid PUnit).lo r y ⟨⟩ = centredGrid.lo r y 0 ∧
      (pairGrid PUnit).hi r y ⟨⟩ = centredGrid.hi r y 0 := fun r y ↦ by
    simp [centredGrid, MovingGrid.comap, MovingGrid.mix]
  have h₁ : ∀ r y, symmetricGrid.lo r y ⟨⟩ = centredGrid.lo r y 1 ∧
      symmetricGrid.hi r y ⟨⟩ = centredGrid.hi r y 1 := fun r y ↦ by
    simp [centredGrid, MovingGrid.comap, MovingGrid.mix]
  have hr : ∀ {D : MovingGrid PUnit fun r ↦ (Local.pairIndex r).len} {v : unitInterval},
      (∀ r y, D.lo r y ⟨⟩ = centredGrid.lo r y v ∧ D.hi r y ⟨⟩ = centredGrid.hi r y v) →
      ∀ r y, (shiftedReflection D).lo r y ⟨⟩ = (shiftedReflection centredGrid).lo r y v ∧
        (shiftedReflection D).hi r y ⟨⟩ = (shiftedReflection centredGrid).hi r y v :=
    fun {D v} h ↦ Fin.forall_fin_two.2
      ⟨fun y ↦ ⟨congrArg (- ·) (h 0 _).2, congrArg (- ·) (h 0 _).1⟩, fun y ↦ h 1 _⟩
  have hρ : ∀ (v : unitInterval) {D₀ : MovingGrid PUnit fun r ↦ (Local.pairIndex r).len}
      {f₀ : ℝ × PUnit.{1} → ℝ},
      (∀ r y, D₀.lo r y ⟨⟩ = centredGrid.lo r y v ∧ D₀.hi r y ⟨⟩ = centredGrid.hi r y v) →
      (∀ Y, f₀ (Y, ⟨⟩) = centredProfile (Y, v)) →
      ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
        (x : ((Local.part Local.pairCorner).toDiagram.obj d).obj l),
        (colour (k := Local.pairIndex) (x.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)).isSome →
          IsTransverse (faceGrid (k := Local.pairIndex) D₀
            (x.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)) f₀ :=
    fun v D₀ f₀ hD he d l x ho ↦
      (isTransverse_corner x.1 x.2 ho).atParam v (fun r y ↦ hD r _) he
  have hρ' : ∀ (v : unitInterval) {D₀ : MovingGrid PUnit fun r ↦ (Local.pairIndex r).len}
      {f₀ : ℝ × PUnit.{1} → ℝ},
      (∀ r y, D₀.lo r y ⟨⟩ = (shiftedReflection centredGrid).lo r y v ∧
        D₀.hi r y ⟨⟩ = (shiftedReflection centredGrid).hi r y v) →
      (∀ Y, f₀ (Y, ⟨⟩) = centredProfile (-Y, v)) →
      ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
        (x : ((Local.part Local.pairCorner).toDiagram.obj d).obj l),
        (colour (k := Local.pairIndex) (x.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)).isSome →
          IsTransverse (faceGrid (k := Local.pairIndex) D₀
            (x.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)) f₀ :=
    fun v D₀ f₀ hD he d l x ho ↦
      (isTransverse_shiftedReflection x.1 x.2 ho).atParam v (fun r y ↦ hD r _) he
  have hsym : ∀ r y, symmetricGrid.lo r y ⟨⟩ = (shiftedReflection centredGrid).lo r y 1 ∧
      symmetricGrid.hi r y ⟨⟩ = (shiftedReflection centredGrid).hi r y 1 := fun r y ↦
    ⟨(shiftedReflection_symmetricGrid r y).1.symm.trans (hr h₁ r y).1,
      (shiftedReflection_symmetricGrid r y).2.symm.trans (hr h₁ r y).2⟩
  have e₀ : ∀ Y, pairProfile 0 Y = centredProfile (Y, 0) := fun Y ↦ by simp [centredProfile]
  have e₁ : ∀ Y, centredProfile (Y, 1) = centredProfile (-Y, 1) := fun Y ↦ by
    simp [centredProfile]
  have kM := π₀_mk_ofHom_planeMember B₀ tag₀ hc hσ Q (Local.part Local.pairCorner).ι
    (D := shiftedReflection (pairGrid PUnit)) (f := fun x ↦ cubic (-x.1, x.2))
    isSmoothAlongFibres_reflectCubic (hρ' 0 (hr h₀) fun Y ↦ e₀ (-Y))
    (Dt := shiftedReflection centredGrid) (ft := fun x ↦ centredProfile (-x.1, x.2))
    (IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : ℝ × ℝ ↦ (1 - z.2) * pairProfile 0 (-z.1 + z.2) +
        z.2 * ((-z.1 + z.2 - 1) ^ 2 - 6 / 5))
      (by unfold pairProfile; fun_prop) (φ := fun v : unitInterval ↦ (v : ℝ))
      continuous_subtype_val _)
    (fun x ho ↦ isTransverse_shiftedReflection x.1 x.2 ho) (D' := symmetricGrid)
    (f' := fun x ↦ centredProfile (x.1, 1)) (hg 1) (hρ' 1 hsym e₁) (hr h₀) (fun Y ↦ e₀ (-Y))
    hsym e₁
  refine Eq.trans ?_ (kM.trans (π₀_mk_symmetricCorner B₀ tag₀ hc hσ Q (hg 1) (fun _ ↦ rfl)
    (hρ 1 h₁ fun _ ↦ rfl)))
  exact congrArg (fun v ↦ SSet.π₀.mk (mapSpace.ofHom v))
    (NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      Subtype.ext rfl))

/-- **The lower units.**  In a complete target with adjoints every theory of bordisms with critical
data in a given class makes the old data of the regular member a unit configuration in the first
two of the last three directions. -/
theorem π₀_mk_mem_unitConfigurations_regularBirth
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
    (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
    (φ : (criticalSub Q).toDiagram ⟶ Local.model C) :
    SSet.π₀.mk (oldPart ((mapSpace.precomp
        (regularBirth B₀ tag₀ hc hσ Q ≫ eqToHom (planeReading_comp_eq _))
        (truncatedTwo j (Local.model C))).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (Slices.appendLast 2)
          (Functor.whiskerLeft (lastThree j) φ))))) ∈
      unitConfigurations (isSymmetricMonoidalComplete_truncatedTwo_model hC) :=
  π₀_mk_mem_unitConfigurations_of_degenerateBoxes hC hA
    ((isBirthMember_regularBirth B₀ tag₀ hc hσ Q).comp_eqToHom (planeReading_comp_eq _))
    ((isMirroredMember_regularMirror B₀ tag₀ hc hσ Q).comp_eqToHom (planeReading_comp_eq _))
    (by
      rw [← Category.assoc, ← Category.assoc]
      exact mapSpace.π₀_mk_ofHom_comp_right (π₀_mk_corner_regularMirror B₀ tag₀ hc hσ Q) _)
    φ

end CobordismProgram.Host

end

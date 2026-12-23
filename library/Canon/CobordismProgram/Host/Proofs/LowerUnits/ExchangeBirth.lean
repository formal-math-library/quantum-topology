import Canon.CobordismGeneral.Values.Proofs.LowerUnits.ExchangeBirth
import Canon.CobordismProgram.Host.Proofs.LowerUnits.PlanarConfigurations
import Canon.CobordismProgram.Host.Proofs.LowerUnits.MirroredMember

/-!
# The rows of births of the exchange are the lower units, in a host

At the end `±1` of the exchange the row below the middle, on the side of its birth, gives a map of
the corner of a pair into bordisms without critical points, the last time on one side of zero. It
lies in the component of the corner of the regular member with that sign, so in a target with
adjoints every theory makes it a unit corner in the first two of the last three directions. This is
shown here in the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Opposite Set Canon Canon.Bordism HigherCat CobordismLow

open CobordismGeneral.Generation

open CobordismLow.Sites (pairGrid pairProfile)

open CobordismLow.DimensionTwo.DualPart (oldPart oldCorner IsUnitConfiguration.corner)

open scoped Simplicial

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram.Host

variable [Host]

variable {j c : ℕ}

variable {ε : ℝ} {θ : Local.pairIndex ⟶ Local.pairIndex}

variable (B₀ : FramingSpace (c + 2) (j + 3))
  (tag₀ : C(Coord (j + 3), Fin (j + 3) → Coord (j + 3)))
  [IsLevelModel (ContinuousMap.const PUnit.{1} B₀) (tag₀.comp ⟨Prod.fst, continuous_fst⟩)] (hc : c ≤
      j + 1)
  (Q : ℕ) (h : IsBirthEnd ε θ)

/-- **The corner of the row of a birth of the exchange.** -/
def birthCorner :
    (Local.part Local.pairCorner).toDiagram ⟶ planeReading j ⋙ (criticalSub Q).toDiagram :=
  planarMember hc (Local.part Local.pairCorner).ι Q
    (isSmoothAlongFibres_exchangeProfile (ContinuousMap.const PUnit ε))
    (tag₀.comp ⟨Prod.fst, continuous_fst⟩)
    fun x ho ↦ isRegularModel_birthStart h h.abs_eq.le hc (ContinuousMap.const _ B₀) x.1 x.2 ho

/-- **The corner of the row of a birth is, up to components, that of the regular member.** -/
theorem π₀_mk_ofHom_birthCorner :
    SSet.π₀.mk (mapSpace.ofHom (birthCorner B₀ tag₀ hc Q h)) =
      SSet.π₀.mk (mapSpace.ofHom (Local.Sub.homOfLE (Local.part_mono
        (Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le))) ≫
          regularBirth B₀ tag₀ hc h.abs_eq Q)) := by
  have hε : |ε| ≤ 1 := h.abs_eq.le
  have hσ : |ε| = 1 := h.abs_eq
  have hε2 : ε * ε = 1 := by rcases h.sign with rfl | rfl <;> norm_num
  have h0 : (fadingTime (0 : unitInterval) : ℝ) = 0 := max_eq_right (by simp)
  have h1 : (fadingTime (1 : unitInterval) : ℝ) = 1 := max_eq_left (by norm_num) |>.trans
    (by norm_num)
  have hs : ∀ v : unitInterval,
      IsSmoothAlongFibres (fun x : ℝ × PUnit.{1} ↦ slidingProfile ε (x.1, v)) univ := fun v ↦
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : ℝ × ℝ ↦ z.1 ^ 2 - (1 - z.2) * ε * z.1 - 6 / 5 * z.2) (by fun_prop)
      (φ := fun _ ↦ (v : ℝ)) continuous_const _
  let F := (birthPlane hε).reindex fun r ↦ (θ r).toOrderHom
  have hF : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
      (x : ((Local.part Local.pairCorner).toDiagram.obj d).obj l),
      (colour (k := Local.pairIndex) (x.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)).isSome →
        IsTransverse (faceGrid (k := Local.pairIndex) F
          (x.1 : Local.Index.mk 1 Local.pairIndex ⟶ d)) fun y ↦ slidingProfile ε (y.1, 0) :=
    fun x ho ↦ (isTransverse_sliding h hε x.1 x.2 ho).atParam 0
      (fun r y ↦ by simp [F, slidingGrid, MovingGrid.comap, MovingGrid.mix, MovingGrid.reindex])
      fun _ ↦ rfl
  -- the factor and the shear go away
  refine (π₀_mk_ofHom_planarMember hc (Local.part Local.pairCorner).ι Q _ _
    (fun x ho ↦ isRegularModel_birthStart h hε hc (ContinuousMap.const _ B₀) x.1 x.2 ho)
    (E₁ := cellGrid F j) (q₁ := planeHeight ε fun y ↦ slidingProfile ε (y.1, 0))
    (B₁ := ContinuousMap.const PUnit B₀) (Et := fadingGrid j hε θ)
    (qt := birthProfile ε fadingFactor fadingShear) (Bt := ContinuousMap.const _ B₀)
    (isSmoothAlongFibres_birthProfile ε fadingFactor fadingShear)
    (tag₀.comp ⟨Prod.fst, continuous_fst⟩)
    (fun x ho ↦ isRegularModel_fading h hε hc _ x.1 x.2 ho)
    (isSmoothAlongFibres_planeHeight (hs 0)) (tag₀.comp ⟨Prod.fst, continuous_fst⟩)
    (fun x ↦ isRegularModel_cellGrid hc _ hσ (hs 0) hF (ContinuousMap.const _ B₀) x)
    (fun r y ↦ ?_) (fun z ↦ ?_) rfl (fun _ ↦ rfl) (fun r y ↦ ?_) (fun z ↦ ?_) rfl
    fun _ ↦ rfl).trans ?_
  · simp [fadingGrid, MovingGrid.comap, MovingGrid.mix, h0]
  · exact (birthProfile_exchange h.sign (σ := ContinuousMap.const unitInterval ε) (z, 0)
      (by simp [fadingFactor]) (by simp [fadingShear, h0]) rfl).symm
  · simp [F, fadingGrid, MovingGrid.comap, MovingGrid.mix, h1]
  · have hu : fadingFactor 1 = 1 := by norm_num [fadingFactor]
    have hsh : fadingShear 1 = 0 := by simp [fadingShear, h1]
    simp only [planeHeight, birthProfile, birthFactor, birthHeight, slidingProfile, hu, hsh,
      Set.Icc.coe_zero]
    linear_combination (ε * z 0 * z 0) * hε2
  rw [planarMember_cellGrid hc (Local.part Local.pairCorner).ι Q hσ (hs 0) hF B₀ tag₀]
  -- the parabola slides to the symmetric one
  refine (π₀_mk_ofHom_planeMember B₀ tag₀ hc hσ Q (Local.part Local.pairCorner).ι (hs 0) hF
    (Dt := slidingGrid hε θ) (ft := slidingProfile ε) (isSmoothAlongFibres_slidingProfile ε)
    (fun x ho ↦ isTransverse_sliding h hε x.1 x.2 ho) (D' := symmetricGrid) (hs 1)
    (fun x ho ↦ (isTransverse_sliding h hε x.1 x.2 ho).atParam 1 (fun r y ↦ by
      simp [slidingGrid, MovingGrid.comap, MovingGrid.mix, MovingGrid.reindex]
      exact ⟨rfl, rfl⟩) fun _ ↦ rfl)
    (fun r y ↦ by simp [F, slidingGrid, MovingGrid.comap, MovingGrid.mix]) (fun _ ↦ rfl)
    (fun r y ↦ by simp [slidingGrid, MovingGrid.comap, MovingGrid.mix]) fun _ ↦ rfl).trans ?_
  exact π₀_mk_symmetricCorner B₀ tag₀ hc hσ Q (hs 1)
    (fun Y ↦ by simp [slidingProfile, centredProfile]) _

/-- **The rows of births are units.**  In a complete target with adjoints every theory of bordisms
with critical data in a given class makes the corner of the row of a birth a unit corner in the
first two of the last three directions. -/
theorem π₀_mk_mem_unitCorners_birthCorner
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}
    (hC : IsSymmetricMonoidalComplete C) (hA : HasAdjoints (C.obj (1 : ℕ)))
    (φ : (criticalSub Q).toDiagram ⟶ Local.model C) :
    SSet.π₀.mk ((mapSpace.precomp
        (birthCorner B₀ tag₀ hc Q h ≫ eqToHom (planeReading_comp_eq _))
        (truncatedTwo j (Local.model C))).app (op ⦋0⦌)
        (mapSpace.ofHom (Functor.whiskerLeft (Slices.appendLast 2)
          (Functor.whiskerLeft (lastThree j) φ)))) ∈
      unitCorners (isSymmetricMonoidalComplete_truncatedTwo_model hC) := by
  obtain ⟨o, ho, hu⟩ := π₀_mk_mem_unitConfigurations_regularBirth B₀ tag₀ hc h.abs_eq Q hC hA φ
  refine ⟨oldCorner o, ?_, hu.corner⟩
  have hcorner := congrArg (SSet.mapπ₀ (oldCornerMap _)) ho
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hcorner
  refine hcorner.trans ?_
  simp only [oldPart, oldCornerMap, mapSpace.precomp_ofHom]
  rw [mapSpace.π₀_mk_ofHom_comp_right
    (mapSpace.π₀_mk_ofHom_comp_right (π₀_mk_ofHom_birthCorner B₀ tag₀ hc Q h) _) _]
  simp only [← Category.assoc, Local.Sub.homOfLE_comp]

end CobordismProgram.Host

end

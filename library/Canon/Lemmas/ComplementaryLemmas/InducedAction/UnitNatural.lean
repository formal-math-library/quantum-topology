import Canon.Lemmas.ComplementaryLemmas.InducedAction.Underlying
import Canon.Lemmas.FurtherTheory.RelativeTensor.LocalizedBar
import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitAction
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelColimits
import Canon.Lemmas.InfinityCat.TransportNaturality

/-!
# The unit law of a module and of its families

Let `B` act on the right module `M` over `A`, commuting with the action of `A`.  The functors of the
unit law, `(m, a) ↦ m a`, for `M` and for the families `(b₁, …, bᵢ, m, a₁, …, aⱼ)` agree on `M`.

## Main results

* `ComplementaryLemmas.InducedAction.exists_action_module`: the actions of `A` agree.
* `ComplementaryLemmas.InducedAction.areNaturallyEquivalent_unit`: the functors agree.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace ComplementaryLemmas.InducedAction

variable {A B M N : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {l : N ⟶ A} (c : ActionOnModule q p r)

/-- The action of `A` on `M` is that on the families without `bᵢ`. -/
theorem exists_action_module (hr : IsLeftTensored (reversedMonoidal p) r)
    {F' D' : (fibre (c.toRight ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
      tensoredUnderlying p c.toRight}
    {T' : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p c.toRight : SSet.{u}) ⟶
      (tensoredUnderlying p c.toRight : SSet.{u})}
    (hF' : IsAssociatedFunctor (c.toRight ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) F')
    (hD' : IsAssociatedFunctor (c.toRight ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) D')
    (hT' : AreNaturallyEquivalent D'
      (lift (fibreMap c.toRight rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F' ≫ T')) :
    ∃ (F D : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r)
      (T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
        (tensoredUnderlying p r : SSet.{u})),
      IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) F ∧
        IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) D ∧
        AreNaturallyEquivalent D (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T) ∧
        AreNaturallyEquivalent
          (T ≫ fibreMap (c.underlying ≫ (tensoredUnderlying q c.toLeft).ι) (underlying_comp c) _)
          (_ ◁ fibreMap (c.underlying ≫ (tensoredUnderlying q c.toLeft).ι)
            (underlying_comp c) _ ≫ T') := by
  have hM := FurtherTheory.RightTensored.isCoCartesianFibration hr
  have hX := FurtherTheory.RightTensored.isCoCartesianFibration c.isRightTensored
  have := hX.1
  have : Quasicategory (tensoredUnderlying p c.toRight : SSet.{u}) := quasicategory_fibre _ _
  let m := c.underlying ≫ (tensoredUnderlying q c.toLeft).ι
  obtain ⟨F, hF, hE⟩ := FurtherTheory.RightTensored.segal hr 1
  obtain ⟨D, hD⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
    (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
  obtain ⟨_, _, G, hG, hG'⟩ := hE
  have hT := hG.comp_right D
  rw [Category.id_comp, Category.assoc] at hT
  refine ⟨F, D, G ≫ D, hF, hD, hT, ?_⟩
  have e₁ := hF.areNaturallyEquivalent_comp_fibreMap hX m (underlying_comp c)
    (fun e he => isCoCartesianEdge_underlying c he) hF'
  have e₂ := hD.areNaturallyEquivalent_comp_fibreMap hX m (underlying_comp c)
    (fun e he => isCoCartesianEdge_underlying c he) hD'
  let u : (tensoredUnderlying p r : SSet.{u}) ⟶ tensoredUnderlying p c.toRight :=
    fibreMap m (underlying_comp c) _
  let m₁ : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶
      fibre (c.toRight ≫ p) (NDelta.pt fun _ => ⦋1⦌) := fibreMap m (underlying_comp c) _
  have hm : m₁ ≫ fibreMap c.toRight rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌) =
      fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌) := by
    rw [← cancel_mono (fibre p (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι]
    exact congrArg ((fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι ≫ ·)
      ((Category.assoc _ _ _).trans c.underlying_toRight)
  have e₃ := ((e₁.symm.lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌))).comp_right
    T').comp_left G
  have e₄ := (hT'.comp_left m₁).comp_left G
  have e₅ := e₂.comp_left G
  have e₆ := hG'.comp_right (_ ◁ u ≫ T')
  have k₁ : m₁ ≫ lift (fibreMap c.toRight rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F' ≫ T' =
      lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) (m₁ ≫ F') ≫ T' := by
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ T') ((comp_lift _ _ _).trans (congrArg (lift · _) hm)))
  have k₂ : lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ _ ◁ u ≫ T' =
      lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) (F ≫ u) ≫ T' := by
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T') (lift_whiskerLeft _ _ _))
  rw [k₁] at e₄
  rw [Category.assoc, k₂, Category.id_comp] at e₆
  have k₃ : (G ≫ D) ≫ u = G ≫ D ≫ u := Category.assoc _ _ _
  exact k₃.symm ▸ e₅.trans (e₄.trans (e₃.trans e₆))

/-- The module entry of a family without `bᵢ`. -/
theorem barUnderlying_fst :
    (c.barUnderlying l ≫ (tensoredUnderlying q _).ι) ≫ pullback.fst c.toRight l =
      pullback.fst r l ≫ c.underlying ≫ (tensoredUnderlying q c.toLeft).ι := by
  rw [ActionOnModule.barUnderlying, Subcomplex.lift_ι]
  exact pullback.lift_fst _ _ _

/-- The second entry of a family without `bᵢ`. -/
theorem barUnderlying_snd :
    (c.barUnderlying l ≫ (tensoredUnderlying q _).ι) ≫ pullback.snd c.toRight l =
      pullback.snd r l := by
  rw [ActionOnModule.barUnderlying, Subcomplex.lift_ι]
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The families without `bᵢ` lie over the same scalars. -/
theorem barUnderlying_barToBase :
    (c.barUnderlying l ≫ (tensoredUnderlying q _).ι) ≫ barToBase p c.toRight l =
      barToBase p r l := by
  have h := congrArg (· ≫ c.toRight ≫ p) (barUnderlying_fst (l := l) c)
  have h' := congrArg (pullback.fst r l ≫ ·) (underlying_comp c)
  simp only [Category.assoc] at h h'
  rw [barToBase, Category.assoc, h, h', barToBase]

/-- **The functors of the unit law agree on pairs**, if there they are given by the actions. -/
theorem areNaturallyEquivalent_pairs [Quasicategory (tensoredUnderlying p c.toRight : SSet.{u})]
    {P : pullback r l ⟶ (tensoredUnderlying p r : SSet.{u})}
    {P' : pullback c.toRight l ⟶ (tensoredUnderlying p c.toRight : SSet.{u})}
    {S : (tensoredUnderlying p l : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u})}
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
      (tensoredUnderlying p r : SSet.{u})}
    {T' : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p c.toRight : SSet.{u}) ⟶
      (tensoredUnderlying p c.toRight : SSet.{u})}
    (hP : AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P)
      (barEnds p r l ≫ lift (snd _ _ ≫ S) (fst _ _) ≫ T))
    (hP' : AreNaturallyEquivalent
      ((fibre (barToBase p c.toRight l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P')
      (barEnds p c.toRight l ≫ lift (snd _ _ ≫ S) (fst _ _) ≫ T'))
    (hT : AreNaturallyEquivalent
      (T ≫ fibreMap (c.underlying ≫ (tensoredUnderlying q c.toLeft).ι) (underlying_comp c) _)
      (_ ◁ fibreMap (c.underlying ≫ (tensoredUnderlying q c.toLeft).ι) (underlying_comp c) _ ≫
        T')) :
    AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫
        (c.barUnderlying l ≫ (tensoredUnderlying q _).ι) ≫ P')
      ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P ≫
        fibreMap (c.underlying ≫ (tensoredUnderlying q c.toLeft).ι) (underlying_comp c) _) := by
  let u : (tensoredUnderlying p r : SSet.{u}) ⟶ tensoredUnderlying p c.toRight :=
    fibreMap (c.underlying ≫ (tensoredUnderlying q c.toLeft).ι) (underlying_comp c) _
  let j : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
      fibre (barToBase p c.toRight l) (NDelta.pt fun _ => ⦋0⦌) :=
    fibreMap _ (barUnderlying_barToBase c) _
  have hjι : j ≫ (fibre (barToBase p c.toRight l) (NDelta.pt fun _ => ⦋0⦌)).ι =
      (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫
        c.barUnderlying l ≫ (tensoredUnderlying q _).ι := Subcomplex.lift_ι _ _
  have huι : u ≫ (tensoredUnderlying p c.toRight).ι = (tensoredUnderlying p r).ι ≫
      c.underlying ≫ (tensoredUnderlying q c.toLeft).ι := Subcomplex.lift_ι _ _
  have hj : j ≫ barEnds p c.toRight l = barEnds p r l ≫ u ▷ _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [← cancel_mono (tensoredUnderlying p c.toRight).ι]
      have h₁ := congrArg (j ≫ ·) (FurtherTheory.UnitBar.barEnds_fst_ι p c.toRight l)
      have h₂ := congrArg (· ≫ c.underlying ≫ (tensoredUnderlying q c.toLeft).ι)
        (FurtherTheory.UnitBar.barEnds_fst_ι p r l)
      have h₃ := congrArg (· ≫ pullback.fst c.toRight l) hjι
      have h₄ := congrArg ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ ·)
        (barUnderlying_fst (l := l) c)
      simp only [Category.assoc, whiskerRight_fst, huι] at h₁ h₂ h₃ h₄ ⊢
      rw [h₁, h₂, h₃, h₄]
    · rw [← cancel_mono (tensoredUnderlying p l).ι]
      have h₁ := congrArg (j ≫ ·) (FurtherTheory.UnitBar.barEnds_snd_ι p c.toRight l)
      have h₂ := FurtherTheory.UnitBar.barEnds_snd_ι p r l
      have h₃ := congrArg (· ≫ pullback.snd c.toRight l) hjι
      have h₄ := congrArg ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ ·)
        (barUnderlying_snd (l := l) c)
      simp only [Category.assoc, whiskerRight_snd] at h₁ h₂ h₃ h₄ ⊢
      rw [h₁, h₂, h₃, h₄]
  have e₁ := hP'.comp_left j
  have e₂ := hP.comp_right u
  have e₃ := hT.comp_left (barEnds p r l ≫ lift (snd _ _ ≫ S) (fst _ _))
  have e₄ : j ≫ barEnds p c.toRight l ≫ lift (snd _ _ ≫ S) (fst _ _) ≫ T' =
      (barEnds p r l ≫ lift (snd _ _ ≫ S) (fst _ _)) ≫ _ ◁ u ≫ T' := by
    have h : u ▷ _ ≫ lift (snd _ _ ≫ S) (fst _ _) = lift (snd _ _ ≫ S) (fst _ _) ≫ _ ◁ u := by
      rw [comp_lift, lift_whiskerLeft, whiskerRight_snd_assoc, whiskerRight_fst]
    rw [← Category.assoc j, hj, Category.assoc, Category.assoc, reassoc_of% h]
  have e₅ : j ≫ (fibre (barToBase p c.toRight l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P' =
      (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫
        (c.barUnderlying l ≫ (tensoredUnderlying q _).ι) ≫ P' := by
    rw [← Category.assoc j, hjι, Category.assoc]
  rw [e₄, e₅] at e₁
  refine e₁.trans (e₃.symm.trans ?_)
  simpa only [Category.assoc] using e₂.symm

/-- The map of the bar construction of `M` to the families preserves coCartesian edges. -/
theorem isCoCartesianEdge_barUnderlying (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsLeftTensored p l) {e : (pullback r l) _⦋1⦌}
    (he : IsCoCartesianEdge (barToBase p r l) e) :
    IsCoCartesianEdge (barToBase p c.toRight l)
      ((c.barUnderlying l ≫ (tensoredUnderlying q _).ι).app _ e) := by
  have hp := hl.isDeltaMonoidal.isCoCartesianFibration
  have := hl.isIsofibration.2.2.1
  obtain ⟨h₁, h₂⟩ := (FurtherTheory.StableRelativeTensor.isCoCartesianFibration_and_components hp
    (FurtherTheory.RightTensored.isCoCartesianFibration hr) hl.isCoCartesianFibration
    (FurtherTheory.RightTensored.isCoCartesianEdge_map hr) hl.isCoCartesianEdge_map
    hl.isIsofibration).2 e he
  refine isCoCartesianEdge_fibreProduct (IsPullback.of_hasPullback c.toRight l).flip rfl hp.1
    hl.isCoCartesianEdge_map ?_ ?_
  · exact (congrArg (fun φ => φ.app _ e) (barUnderlying_snd c)).symm ▸ h₂
  · exact (congrArg (fun φ => φ.app _ e) (barUnderlying_fst c)).symm ▸
      isCoCartesianEdge_underlying c h₁

/-- **The functors of the unit law agree**, if they agree on pairs. -/
theorem areNaturallyEquivalent_unit (hr : IsLeftTensored (reversedMonoidal p) r)
    (hl : IsLeftTensored p l) {P : pullback r l ⟶ (tensoredUnderlying p r : SSet.{u})}
    {σ : (tensoredUnderlying p r : SSet.{u}) ⟶
      fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)}
    {P' : pullback c.toRight l ⟶ (tensoredUnderlying p c.toRight : SSet.{u})}
    (hloc : IsLocalization P {e | IsCoCartesianEdge (barToBase p r l) e})
    (hσ : AreNaturallyEquivalent (σ ≫ (fibre _ _).ι ≫ P) (𝟙 _))
    (hP' : ∀ e, IsCoCartesianEdge (barToBase p c.toRight l) e →
      InfinityCat.IsInvertibleEdge (Edge.mk' (P'.app _ e)))
    (h : AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫
        (c.barUnderlying l ≫ (tensoredUnderlying q _).ι) ≫ P')
      ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P ≫
        fibreMap (c.underlying ≫ (tensoredUnderlying q c.toLeft).ι) (underlying_comp c) _)) :
    AreNaturallyEquivalent ((c.barUnderlying l ≫ (tensoredUnderlying q _).ι) ≫ P')
      (P ≫ fibreMap (c.underlying ≫ (tensoredUnderlying q c.toLeft).ι) (underlying_comp c) _) := by
  have := (FurtherTheory.RightTensored.isCoCartesianFibration c.isRightTensored).1
  have : Quasicategory (tensoredUnderlying p c.toRight : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨g, hg⟩ := FurtherTheory.exists_factor_of_isLocalization hloc
    (G := (c.barUnderlying l ≫ (tensoredUnderlying q _).ι) ≫ P') fun e he =>
      hP' _ (isCoCartesianEdge_barUnderlying c hr hl he)
  have e₁ := hσ.comp_right g
  have e₂ := hg.comp_left (σ ≫ (fibre _ _).ι)
  have e₃ := h.comp_left σ
  have e₄ := hσ.comp_right (Z := (tensoredUnderlying p c.toRight : SSet.{u}))
    (fibreMap (c.underlying ≫ (tensoredUnderlying q c.toLeft).ι) (underlying_comp c) _)
  simp only [Category.assoc, Category.id_comp] at e₁ e₂ e₃ e₄ hg ⊢
  exact hg.symm.trans ((e₁.symm.trans (e₂.trans (e₃.trans e₄))).comp_left P)

end ComplementaryLemmas.InducedAction

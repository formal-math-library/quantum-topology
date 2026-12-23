import Canon.CobordismGeneral.DimensionZero.Proofs.Point
import Canon.CobordismProgram.Wall.Proofs.Strands.Classes

/-!
# The crossing strand generates the strands of all classes

The points with labels and classes are, up to local maps, those of one class: the class of a
strand which starts below the wall and ends above it.  So one label over one interval maps locally
to the regraded points, and with them to the regraded bordisms of dimension zero.

## Main definitions

* `CobordismProgram.Strands.crossingHom`: the strand crossing between the two levels.

## Main results

* `CobordismProgram.Strands.isLocal_crossingHom`, `isLocal_crossingPointHom`.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory HigherCat
open CartesianMonoidalCategory (toUnit)
open CobordismLow
open CobordismLow.DimensionOne.Lists (slabMap slabMap_le lt_slabMap_iff)
open CobordismLow.Local (Diagram Index IsTarget IsLocal corep corepMap)

noncomputable section

namespace CobordismProgram.Strands

/-- One label over one interval. -/
abbrev crossingIndex : Index 1 :=
  Local.Index.mk 1 ![SimplexCategory.mk 1]

/-- A single point of dimension zero. -/
abbrev pointIndex : Index 0 :=
  CobordismGeneral.DimensionZero.tupleIndex 1

/-- The class of a strand which is below the wall at the first level and above it at the last. -/
abbrev crossingClass : Fin (levels crossingIndex + 2) :=
  ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩

/-- The label of class one. -/
def crossingLabel : pointIndex ⟶ classIndex.obj crossingIndex :=
  (SegalGamma.ofFun fun _ ↦ (finProdFinEquiv ((0 : Fin 1), crossingClass)).succ,
    ⟨fun i ↦ i.elim0⟩)

/-- The strand crossing between the two levels. -/
def crossingHom : corep crossingIndex ⟶ classIndex ⋙ corep pointIndex where
  app U := discrete.map (↾fun f ↦ crossingLabel ≫ classIndex.map f)
  naturality U V g := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ ?_
    intro f
    exact (congrArg (crossingLabel ≫ ·) (classIndex.map_comp _ g)).trans
      (Category.assoc _ _ _).symm

/-- The value of the crossing strand at a map of indices. -/
theorem crossingLabel_comp {U : Index 1} (f : crossingIndex ⟶ U) :
    Semiadditive.valuesEquiv _ _ (crossingLabel ≫ classIndex.map f).1 0 =
      Fin.cases 0 (fun a ↦ (finProdFinEquiv (a, classSlab f crossingClass)).succ)
        (f.1.hom.toFun (Fin.succ (0 : Fin 1))) := by
  change classFun f (finProdFinEquiv ((0 : Fin 1), crossingClass)) = _
  simp only [classFun, Equiv.symm_apply_apply]
  rfl

/-- Maps of levels into one interval are equal when they give the same class. -/
theorem eq_of_slabMap_one {k : ℕ} {θ θ' : Fin (k + 1) →o Fin 2}
    (h : slabMap θ 1 = slabMap θ' 1) : θ = θ' :=
  OrderHom.ext _ _ (funext fun j ↦ Fin.ext (by
    have e := (lt_slabMap_iff θ 1 j).symm
    rw [h, lt_slabMap_iff θ' 1 j] at e
    have := (θ j).isLt
    have := (θ' j).isLt
    omega))

/-- Maps of indices out of one label are equal when label and levels agree. -/
theorem hom_ext_levels {k k' : ℕ} {U : Index 1}
    {f g : Local.Index.mk k ![SimplexCategory.mk k'] ⟶ U}
    (h₁ : f.1 = g.1)
    (h₂ : (f.2.unop 0).toOrderHom = (g.2.unop 0).toOrderHom) : f = g :=
  Prod.ext h₁ (Quiver.Hom.unop_inj (funext fun i ↦ by
    obtain rfl := Subsingleton.elim i 0
    exact SimplexCategory.Hom.ext _ _ h₂))

/-- The levels of one interval as a map of indices. -/
def levelsHom {U : Index 1} (c : Fin (levels U + 2)) :
    (op ![SimplexCategory.mk 1] : (Fin 1 → SimplexCategory)ᵒᵖ) ⟶ U.2 :=
  Quiver.Hom.op fun i ↦ eqToHom (congrArg U.2.unop (Subsingleton.elim i 0)) ≫
    SimplexCategory.Hom.mk
      ⟨fun j : Fin (levels U + 1) ↦ (if j.val < c.val then (0 : Fin 2) else 1), fun j j' hj ↦ by
        simp only
        split_ifs with h h'
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (lt_of_le_of_lt (Fin.val_fin_le.2 hj) ‹_›) h
        · exact le_rfl⟩ ≫
    eqToHom (by fin_cases i; rfl)

/-- The levels of a class give that class. -/
theorem slabMap_levelsHom {U : Index 1} (c : Fin (levels U + 2)) :
    slabMap ((levelsHom c).unop 0).toOrderHom 1 = c := by
  let θ : Fin (levels U + 1) →o Fin 2 := ((levelsHom c).unop 0).toOrderHom
  have hθ : ∀ j, (θ j : ℕ) < 1 ↔ j.val < c.val := fun j ↦ by
    change ((if j.val < c.val then (0 : Fin 2) else 1) : Fin 2).val < 1 ↔ _
    split_ifs with h <;> simp [h]
  have key := fun j ↦ (lt_slabMap_iff θ 1 j).trans (hθ j)
  have hle := slabMap_le θ 1
  have := c.isLt
  change slabMap θ 1 = _
  rcases lt_trichotomy (slabMap θ 1) c.val with h | h | h
  · exact absurd ((key ⟨slabMap θ 1, by omega⟩).2 h) (lt_irrefl _)
  · exact h
  · exact absurd ((key ⟨c.val, by omega⟩).1 h) (lt_irrefl _)

/-- No label over one interval. -/
abbrev emptyCrossingIndex : Index 1 :=
  Local.Index.mk 0 ![SimplexCategory.mk 1]

/-- No label over no interval. -/
abbrev emptyPointIndex : Index 1 :=
  Local.Index.mk 0 ![SimplexCategory.mk 0]

/-- The interval collapses when there is no label. -/
def collapseHom : corep emptyCrossingIndex ⟶ corep emptyPointIndex :=
  corepMap ((𝟙 _, Quiver.Hom.op fun i ↦
    eqToHom (by fin_cases i; rfl) ≫ SimplexCategory.Hom.mk ⟨fun _ : Fin 2 ↦ (0 : Fin 1),
      monotone_const⟩ ≫ eqToHom (by fin_cases i; rfl)) : emptyPointIndex ⟶ emptyCrossingIndex)

/-- Forgetting the label of the crossing. -/
abbrev forgetLabel : crossingIndex ⟶ emptyCrossingIndex :=
  (Semiadditive.zeroMap _ _, 𝟙 _)

/-- The crossings without label among the labels with classes. -/
def emptyClassHom : corep emptyPointIndex ⟶ classIndex ⋙ corep pointIndex where
  app _ := discrete.map (↾fun _ ↦ zeroHom _ _)
  naturality _ _ g := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    (hom_ext_zero (Semiadditive.zeroMap_comp (classIndex.map g).1)).symm

instance (U : Index 1) : Subsingleton (emptyPointIndex ⟶ U) :=
  ⟨fun _ _ ↦ hom_ext_levels (Subsingleton.elim (α := Semiadditive.origin ⟶ U.1) _ _)
    (OrderHom.ext _ _ (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))⟩

/-- A crossing with label zero comes from the crossings without labels. -/
theorem exists_forgetLabel_comp {U : Index 1} (y : crossingIndex ⟶ U)
    (hy : y.1.hom.toFun (Fin.succ (0 : Fin 1)) = 0) :
    ∃ x : emptyCrossingIndex ⟶ U, forgetLabel ≫ x = y :=
  ⟨(Semiadditive.zeroMap _ U.1, y.2), Prod.ext ((Semiadditive.valuesEquiv _ _).injective
    (funext fun δ ↦ by
      obtain rfl : δ = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hy.symm)) (Category.id_comp y.2)⟩

/-- The crossing of the label zero is the zero label. -/
theorem crossingLabel_forgetLabel_comp {U : Index 1} (x : emptyCrossingIndex ⟶ U) :
    crossingLabel ≫ classIndex.map (forgetLabel ≫ x) = zeroHom _ _ := by
  refine hom_ext_zero ((Semiadditive.valuesEquiv _ _).injective (funext fun δ ↦ ?_))
  obtain rfl : δ = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine (crossingLabel_comp _).trans ?_
  have h : (forgetLabel ≫ x).1.hom.toFun (Fin.succ (0 : Fin 1)) = 0 := x.1.hom.map_point
  simp only [h]
  rfl

/-- A crossing which gives the zero label has label zero. -/
theorem eq_zero_of_crossingLabel_comp {U : Index 1} {y : crossingIndex ⟶ U}
    (e : crossingLabel ≫ classIndex.map y = zeroHom _ _) :
    y.1.hom.toFun (Fin.succ (0 : Fin 1)) = 0 := by
  have h := crossingLabel_comp y
  rw [e] at h
  revert h
  generalize y.1.hom.toFun (Fin.succ (0 : Fin 1)) = a
  cases a using Fin.cases with
  | zero => exact fun _ ↦ rfl
  | succ a => exact fun h ↦ absurd h.symm (Fin.succ_ne_zero _)

/-- Crossings with labels which give the same label with class are equal. -/
theorem eq_of_crossingLabel_comp {U : Index 1} {y y' : crossingIndex ⟶ U}
    (hy : y.1.hom.toFun (Fin.succ (0 : Fin 1)) ≠ 0)
    (e : crossingLabel ≫ classIndex.map y = crossingLabel ≫ classIndex.map y') : y = y' := by
  obtain ⟨a, ha⟩ := Fin.exists_succ_eq.2 hy
  have hy' : y'.1.hom.toFun (Fin.succ (0 : Fin 1)) ≠ 0 := fun h' ↦ by
    obtain ⟨x, hx⟩ := exists_forgetLabel_comp y' h'
    rw [← hx, crossingLabel_forgetLabel_comp] at e
    exact hy (eq_zero_of_crossingLabel_comp e)
  obtain ⟨a', ha'⟩ := Fin.exists_succ_eq.2 hy'
  have h : ((finProdFinEquiv (a, classSlab y crossingClass)).succ : Fin (classCount U + 1)) =
      (finProdFinEquiv (a', classSlab y' crossingClass)).succ := by
    have h₁ := crossingLabel_comp y
    have h₂ := crossingLabel_comp y'
    rw [← ha] at h₁
    rw [← ha'] at h₂
    exact ((h₁.trans (Fin.cases_succ a)).symm.trans ((congrArg
      (fun u ↦ Semiadditive.valuesEquiv _ _ u.1 0) e).trans (h₂.trans (Fin.cases_succ a'))) :)
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj (finProdFinEquiv.injective (Fin.succ_injective _ h))
  refine hom_ext_levels ((Semiadditive.valuesEquiv _ _).injective (funext fun δ ↦ ?_))
    (eq_of_slabMap_one (congrArg Fin.val e₂))
  obtain rfl : δ = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact ha.symm.trans ((congrArg Fin.succ e₁).trans ha')

/-- Every label with a class is zero or the image of a crossing. -/
theorem exists_crossingLabel_comp {U : Index 1} (z : pointIndex ⟶ classIndex.obj U) :
    z = zeroHom _ _ ∨ ∃ y : crossingIndex ⟶ U, crossingLabel ≫ classIndex.map y = z := by
  rcases Fin.eq_zero_or_eq_succ (Semiadditive.valuesEquiv _ _ z.1 0) with hv | ⟨β, hv⟩
  · refine Or.inl (hom_ext_zero ((Semiadditive.valuesEquiv _ _).injective (funext fun δ ↦ ?_)))
    obtain rfl : δ = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hv
  · obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective β
    refine Or.inr ⟨(SegalGamma.ofFun fun _ ↦ a.succ, levelsHom c),
      hom_ext_zero ((Semiadditive.valuesEquiv _ _).injective (funext fun δ ↦ ?_))⟩
    obtain rfl : δ = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine (crossingLabel_comp _).trans (Eq.trans ?_ hv.symm)
    exact congrArg (fun c' ↦ (finProdFinEquiv (a, c')).succ) (Fin.ext (slabMap_levelsHom c))

/-- The labels with classes are the crossings with those without label collapsed. -/
theorem isPushout_crossingHom :
    IsPushout collapseHom (corepMap forgetLabel) emptyClassHom crossingHom := by
  have w : collapseHom ≫ emptyClassHom = corepMap forgetLabel ≫ crossingHom :=
    NatTrans.ext (funext fun U ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦
      (crossingLabel_forgetLabel_comp x).symm)
  refine Local.Sub.isPushout_of_app w fun U l ↦ ?_
  have : Mono ((emptyClassHom.app U).app l) := (mono_iff_injective _).2 fun x x' _ ↦
    Subsingleton.elim (α := emptyPointIndex ⟶ U) x x'
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨congrArg (fun q ↦ (q.app U).app l) w,
      fun x x' e ↦ ?_, fun v y e ↦ ?_⟩
    · have e₂ : forgetLabel ≫ (x : emptyCrossingIndex ⟶ U) = forgetLabel ≫ x' := e.2
      exact Prod.ext (Subsingleton.elim (α := Semiadditive.origin ⟶ U.1) _ _)
        ((Category.id_comp _).symm.trans ((congrArg Prod.snd e₂).trans (Category.id_comp _)))
    · obtain ⟨x, hx⟩ := exists_forgetLabel_comp y (eq_zero_of_crossingLabel_comp e.symm)
      exact ⟨x, Subsingleton.elim (α := emptyPointIndex ⟶ U) _ _, hx⟩
  · refine Set.eq_univ_of_forall fun z ↦ ?_
    rcases exists_crossingLabel_comp z with h | h
    · exact Or.inl ⟨(Semiadditive.zeroMap _ _, Quiver.Hom.op fun i ↦
        SimplexCategory.const _ _ 0 ≫ eqToHom (by fin_cases i; rfl)), h.symm⟩
    · exact Or.inr h
  · intro y y' hy _ e
    exact eq_of_crossingLabel_comp (fun h ↦ hy (exists_forgetLabel_comp y h)) e

/-- Without labels the interval collapses locally. -/
theorem isLocal_collapseHom : IsLocal collapseHom := by
  let e : (Local.Sub.empty (corep emptyCrossingIndex)).toDiagram ⟶
      (Local.Sub.empty (corep emptyPointIndex)).toDiagram :=
    Local.Sub.lift ((Local.Sub.empty (corep emptyCrossingIndex)).ι ≫ collapseHom) _ fun z ↦
      z.2.elim
  have : IsIso e := Local.Sub.isIso_of_isEmpty e (fun _ _ ↦ ⟨fun x ↦ x.2⟩)
    (fun _ _ ↦ ⟨fun x ↦ x.2⟩)
  have h : IsLocal (e ≫ (Local.Sub.empty (corep emptyPointIndex)).ι) :=
    (Local.isLocal_of_isIso e).comp (Local.isLocal_empty_corep ![SimplexCategory.mk 0])
  rw [Local.Sub.lift_ι] at h
  exact IsLocal.of_comp_left (Local.isLocal_empty_corep ![SimplexCategory.mk 1]) h

instance : Mono (corepMap forgetLabel) :=
  @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun U ↦
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun _ ↦ (mono_iff_injective _).2 fun x x' e ↦ by
      have e₂ : forgetLabel ≫ (x : emptyCrossingIndex ⟶ U) = forgetLabel ≫ x' := e
      exact Prod.ext (Subsingleton.elim (α := Semiadditive.origin ⟶ U.1) _ _)
        ((Category.id_comp _).symm.trans ((congrArg Prod.snd e₂).trans (Category.id_comp _)))

/-- **The crossing strand maps locally to the labels with classes**: those without a label
collapse, and their levels are contractible in every target. -/
theorem isLocal_crossingHom : IsLocal crossingHom :=
  IsLocal.pushout_map (IsPushout.of_id_fst (f := corepMap forgetLabel)) isPushout_crossingHom
    (p := 𝟙 _) (q := collapseHom) (r := 𝟙 _) rfl rfl
    isPushout_crossingHom.w.symm (Category.id_comp _).symm
    (Local.isLocal_of_isIso _) isLocal_collapseHom (Local.isLocal_of_isIso _)

/-- The crossing strand, over the regraded bordisms of dimension zero. -/
def crossingPointHom :
    corep crossingIndex ⟶ classIndex ⋙ CobordismGeneral.DimensionZero.bordDiagram :=
  crossingHom ≫ Functor.whiskerLeft classIndex CobordismGeneral.DimensionZero.pointHom

/-- **The crossing strand generates the regraded bordisms of dimension zero.** -/
theorem isLocal_crossingPointHom : IsLocal crossingPointHom :=
  isLocal_crossingHom.comp
    (isLocal_whiskerLeft_classIndex CobordismGeneral.DimensionZero.isLocal_pointHom)

end CobordismProgram.Strands

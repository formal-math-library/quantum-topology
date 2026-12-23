/-
The isotopies of associativity, of the unit and of the loop at a marked point and at a puncture.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GluePaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GlueLayers
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedAttachments

/-!
# The isotopies of the two places where a disc attaches

A disc attaches to the marked plane at its end and to the punctured surface along the collar of the
puncture. Two discs attached in turn are joined straight to their product attached, attaching no
disc to the identity, and an attached disc is carried once round anticlockwise.

* `FactorizationHomology.Bridge.planesBraidPath`: two discs exchanged.
* `dotAssocPath`, `dotUnitPath`, `dotLoopPath`: at the marked point.
* `insAssocPath`, `insUnitPath`, `insLoopPath`: at the puncture.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap Mfld2Op

/-! ### Two discs -/

/-- An embedded plane turned with its source turned back. -/
def planeTurned (f : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false) (θ : ℝ) :
    Surface.plane.{w + 1} false ⟶ Surface.plane false :=
  planeRot (-θ) ≫ f ≫ planeRot θ

theorem disjoint_planeTurned {f g : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false}
    (h : Disjoint (range (MarkedPointSurface.forget.map (unmarkedFunctor.map f)))
      (range (MarkedPointSurface.forget.map (unmarkedFunctor.map g)))) (θ : ℝ) :
    Disjoint (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (planeTurned f θ))))
      (range (MarkedPointSurface.forget.map (unmarkedFunctor.map (planeTurned g θ)))) := by
  rw [Set.disjoint_left] at h ⊢
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  refine h ⟨(Surface.forget false).map (planeRot (-θ)) x, rfl⟩
    ⟨(Surface.forget false).map (planeRot (-θ)) y, ?_⟩
  replace hy : (Surface.forget false).map (planeTurned g θ) y =
      (Surface.forget false).map (planeTurned f θ) x := hy
  simp only [planeTurned] at hy
  exact injective_forget_false_map (planeRot θ) hy

theorem continuous_planeTurned (f : Surface.plane.{w + 1} false ⟶ Surface.plane.{w + 1} false) :
    Continuous (planeTurned f) :=
  (Surface.continuous_comp false _ _ _).comp
    ((continuous_planeRot.comp continuous_neg).prodMk
      ((Surface.continuous_comp false _ _ _).comp
        (continuous_const.prodMk continuous_planeRot)))

theorem planeTurned_negExp :
    planeTurned.{w} (planeProd negExp IncreasingMap.id) π =
      planeProd IncreasingMap.exp IncreasingMap.id := by
  refine planeComplexMap_injective (funext fun z => ?_)
  simp only [planeTurned, planeComplexMap_comp, planeComplexMap_planeRot,
    planeComplexMap_planeProd, Function.comp_apply]
  push_cast
  simp only [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  refine Complex.ext ?_ ?_ <;> simp

theorem planeTurned_exp :
    planeTurned.{w} (planeProd IncreasingMap.exp IncreasingMap.id) π =
      planeProd negExp IncreasingMap.id := by
  refine planeComplexMap_injective (funext fun z => ?_)
  simp only [planeTurned, planeComplexMap_comp, planeComplexMap_planeRot,
    planeComplexMap_planeProd, Function.comp_apply]
  push_cast
  simp only [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  refine Complex.ext ?_ ?_ <;> simp

/-- Two discs multiplied, turned. -/
def planesTurned (θ : ℝ) : markedPair MarkedPointSurface.plane.{w + 1} MarkedPointSurface.plane ⟶
    markedOne MarkedPointSurface.plane :=
  pairTo (unmarkedFunctor.map (planeTurned (planeProd negExp IncreasingMap.id) θ))
    (unmarkedFunctor.map (planeTurned (planeProd IncreasingMap.exp IncreasingMap.id) θ))
    (disjoint_planeTurned disjoint_halves θ) fun _ hq => absurd hq (Finset.notMem_empty _)

theorem planesTurned_zero : planesTurned.{w} 0 = planesMulHom :=
  pairTo_congr (congrArg unmarkedFunctor.map (by simp [planeTurned, planeRot_zero]))
    (congrArg unmarkedFunctor.map (by simp [planeTurned, planeRot_zero])) _ _ _ _

theorem crossHom_comp_pairTo {A B D : MarkedPointSurface.{w + 1}} (f : B ⟶ D) (g : A ⟶ D)
    (hd hc hd' hc') :
    crossHom A B ≫ pairTo f g hd hc = pairTo g f hd' hc' :=
  markedHom_ext fun i => by
    fin_cases i
    · exact comp_pairTo_one (T := markedPair A B) (i := (0 : Fin 2)) f g hd hc (𝟙 A)
        (Category.id_comp g)
    · exact comp_pairTo_zero (T := markedPair A B) (i := (1 : Fin 2)) f g hd hc (𝟙 B)
        (Category.id_comp f)

theorem planesTurned_pi : planesTurned.{w} π =
    crossHom.{w} MarkedPointSurface.plane MarkedPointSurface.plane ≫ planesMulHom :=
  (pairTo_congr (congrArg unmarkedFunctor.map planeTurned_negExp)
    (congrArg unmarkedFunctor.map planeTurned_exp) _
    (fun _ hq => absurd hq (Finset.notMem_empty _)) disjoint_halves.symm
    fun _ hq => absurd hq (Finset.notMem_empty _)).trans (crossHom_comp_pairTo _ _ _ _ _ _).symm

/-- The exchange of two discs: the first passes below the second, anticlockwise. -/
def planesBraidPath : Path planesMulHom.{w + 1}
    (crossHom.{w} MarkedPointSurface.plane MarkedPointSurface.plane ≫ planesMulHom) where
  toFun t := planesTurned (π * t)
  continuous_toFun := continuous_pairTo _ _
    ((continuous_unmarkedFunctor_map _ _).comp
      ((continuous_planeTurned _).comp (by fun_prop)))
    ((continuous_unmarkedFunctor_map _ _).comp
      ((continuous_planeTurned _).comp (by fun_prop))) _ _
  source' := by simp [planesTurned_zero]
  target' := by simp [planesTurned_pi]

theorem assocOrder_lt (t : I) (x y : ℝ) :
    IncreasingMap.mix t (IncreasingMap.squeeze.comp IncreasingMap.squeeze) IncreasingMap.squeeze x <
        IncreasingMap.mix t (beyond.comp IncreasingMap.squeeze) (negExp.comp beyond) y ∧
      IncreasingMap.mix t (beyond.comp IncreasingMap.squeeze) (negExp.comp beyond) x <
        IncreasingMap.mix t beyond (IncreasingMap.exp.comp beyond) y := by
  obtain ⟨h₀, h₀'⟩ := attachAssoc_lt (unitInterval.symm t) x y
  simp only [IncreasingMap.mix_apply, unitInterval.coe_symm_eq] at h₀ h₀' ⊢
  constructor <;> linarith

/-! ### At the marked point -/

theorem inSeparated_stripEnd {β a : IncreasingMap} (ha : ∀ x, a x ≠ 0)
    (h : ∀ x y, β x ≠ a y) :
    InSeparated (planeProd.{w + 1} β IncreasingMap.id)
      (liftPunctured (planeProd a IncreasingMap.id) (planeProd_ne_zero ha)) := by
  intro z x e
  rw [puncturedCoord_comp, liftPunctured_incl, planeComplexMap_planeProd,
    planeComplexMap_planeProd] at e
  exact h _ _ (congrArg Complex.re e)

/-- A strip of the plane right of the origin, as a disc of the marked plane. -/
def stripIn (a : IncreasingMap) (ha : ∀ x, a x ≠ 0) :
    MarkedPointSurface.plane.{w + 1} ⟶ markedPlane :=
  discIn (liftPunctured (planeProd a IncreasingMap.id) (planeProd_ne_zero ha))

theorem stripIn_val (a : IncreasingMap) (ha : ∀ x, a x ≠ 0) :
    (stripIn.{w} a ha).1 = planeProd a IncreasingMap.id :=
  liftPunctured_incl _ _

theorem disjoint_stripIn {a a' : IncreasingMap} (ha : ∀ x, a x ≠ 0) (ha' : ∀ x, a' x ≠ 0)
    (h : ∀ x y, a x ≠ a' y) :
    Disjoint (range (MarkedPointSurface.forget.map (stripIn.{w} a ha)))
      (range (MarkedPointSurface.forget.map (stripIn a' ha'))) := by
  show Disjoint (range ((Surface.forget false).map (stripIn.{w} a ha).1))
    (range ((Surface.forget false).map (stripIn a' ha').1))
  rw [stripIn_val, stripIn_val]
  exact disjoint_range_planeProd_of_fst h

/-- The marked plane pushed from its end, as an embedding of itself. -/
def stripEnd (β : IncreasingMap) (hβ : β 0 = 0) : markedPlane.{w + 1} ⟶ markedPlane :=
  markedEnd (planeProd β IncreasingMap.id) (toContinuousMap_planeProd_zero hβ rfl)

theorem hits_stripEnd (β : IncreasingMap) (hβ : β 0 = 0) :
    ∀ q ∈ markedPlane.{w + 1}.marks,
      q ∈ range (MarkedPointSurface.forget.map (stripEnd β hβ)) :=
  fun _ hq => ⟨ModelDisk.ofPlane 0,
    (toContinuousMap_planeProd_zero hβ rfl).trans (Finset.mem_singleton.1 hq).symm⟩

theorem stripEnd_comp (β β' : IncreasingMap) (hβ : β 0 = 0) (hβ' : β' 0 = 0) :
    (stripEnd.{w} β hβ ≫ stripEnd β' hβ').1 = planeProd (β.comp β') IncreasingMap.id := by
  show planeProd β IncreasingMap.id ≫ planeProd β' IncreasingMap.id = _
  rw [planeProd_comp]
  rfl

/-- The marked plane and two strips beyond it, as one morphism. -/
def dotStrips (β a₁ a₂ : IncreasingMap) (hβ : β 0 = 0) (h₁ : ∀ x, a₁ x ≠ 0) (h₂ : ∀ x, a₂ x ≠ 0)
    (h : ∀ x y, β x < a₁ y) (h' : ∀ x y, a₁ x < a₂ y) :
    markedTriple markedPlane.{w + 1} MarkedPointSurface.plane MarkedPointSurface.plane ⟶
      markedOne markedPlane :=
  tripleTo (stripEnd β hβ) (stripIn a₁ h₁) (stripIn a₂ h₂)
    (disjoint_markedEnd_discIn _ (inSeparated_stripEnd h₁ fun x y => (h x y).ne))
    (disjoint_markedEnd_discIn _ (inSeparated_stripEnd h₂ fun x y => ((h x 0).trans (h' 0 y)).ne))
    (disjoint_stripIn h₁ h₂ fun x y => (h' x y).ne) fun q hq => Or.inl (hits_stripEnd β hβ q hq)

theorem dotStrips_congr {β β' a₁ a₁' a₂ a₂' : IncreasingMap} (e : β = β') (e₁ : a₁ = a₁')
    (e₂ : a₂ = a₂') (hβ h₁ h₂ h h' k₀ k₁ k₂ k k') :
    dotStrips.{w} β a₁ a₂ hβ h₁ h₂ h h' = dotStrips β' a₁' a₂' k₀ k₁ k₂ k k' := by
  subst e e₁ e₂
  rfl

theorem beyond_comp_squeeze_ne_zero (x : ℝ) : beyond.comp IncreasingMap.squeeze x ≠ 0 := by
  have h : IncreasingMap.squeeze 0 < IncreasingMap.squeeze (beyond x) :=
    IncreasingMap.squeeze.strictMono (zero_lt_two.trans (two_lt_beyond x))
  rw [squeeze_of_nonpos le_rfl] at h
  exact h.ne'

theorem negExp_comp_beyond_ne_zero (x : ℝ) : negExp.comp beyond x ≠ 0 :=
  (zero_lt_two.trans (two_lt_beyond (negExp x))).ne'

theorem exp_comp_beyond_ne_zero (x : ℝ) : IncreasingMap.exp.comp beyond x ≠ 0 :=
  (zero_lt_two.trans (two_lt_beyond (IncreasingMap.exp x))).ne'

theorem beyond_ne_zero (x : ℝ) : beyond x ≠ 0 :=
  (zero_lt_two.trans (two_lt_beyond x)).ne'

theorem mix_ne_zero {a b : IncreasingMap} (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 < b x) (t : I) (x : ℝ) :
    IncreasingMap.mix t a b x ≠ 0 := by
  have := lt_mix (t := t) (a := a) (b := b) (A := (0 : ℝ)) (B := (0 : ℝ)) (ha x) (hb x)
  simp only [mul_zero, add_zero] at this
  exact this.ne'

theorem mix_assoc_ne_zero (t : I) (x : ℝ) :
    IncreasingMap.mix t (beyond.comp IncreasingMap.squeeze) (negExp.comp beyond) x ≠ 0 ∧
      IncreasingMap.mix t beyond (IncreasingMap.exp.comp beyond) x ≠ 0 := by
  refine ⟨mix_ne_zero (a := beyond.comp IncreasingMap.squeeze) (b := negExp.comp beyond)
      (fun y => ?_) (fun y => zero_lt_two.trans (two_lt_beyond _)) t x,
    mix_ne_zero (a := beyond) (b := IncreasingMap.exp.comp beyond)
      (fun y => zero_lt_two.trans (two_lt_beyond y))
      (fun y => zero_lt_two.trans (two_lt_beyond _)) t x⟩
  have h : IncreasingMap.squeeze 0 < IncreasingMap.squeeze (beyond y) :=
    IncreasingMap.squeeze.strictMono (zero_lt_two.trans (two_lt_beyond y))
  rwa [squeeze_of_nonpos le_rfl] at h

theorem squeeze_comp_zero :
    (IncreasingMap.squeeze.comp IncreasingMap.squeeze) 0 = 0 := by
  simp [squeeze_of_nonpos]

theorem markedDotBeside_dotHom :
    markedDotBeside.{w + 1} ≫ dotHom = dotStrips (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
      (beyond.comp IncreasingMap.squeeze) beyond squeeze_comp_zero beyond_comp_squeeze_ne_zero
      beyond_ne_zero
      (fun x y => by simpa using (assocOrder_lt 0 x y).1)
      (fun x y => by simpa using (assocOrder_lt 0 x y).2) := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact tripleInr_congr (stripEnd_comp _ _ (squeeze_of_nonpos le_rfl) (squeeze_of_nonpos le_rfl))
  · refine tripleInr_congr ((congrArg (· ≫ _) attachSector_incl).trans ?_)
    exact (planeProd_comp beyond IncreasingMap.id IncreasingMap.squeeze IncreasingMap.id).trans
      (stripIn_val (beyond.comp IncreasingMap.squeeze) beyond_comp_squeeze_ne_zero).symm
  · refine tripleInr_congr ((Category.id_comp _).trans (attachSector_incl.trans ?_))
    exact (stripIn_val beyond beyond_ne_zero).symm

theorem markedMulBeside_dotHom :
    markedMulBeside.{w + 1} ≫ dotHom = dotStrips IncreasingMap.squeeze (negExp.comp beyond)
      (IncreasingMap.exp.comp beyond) (squeeze_of_nonpos le_rfl) negExp_comp_beyond_ne_zero
      exp_comp_beyond_ne_zero
      (fun x y => by simpa using (assocOrder_lt 1 x y).1)
      (fun x y => by simpa using (assocOrder_lt 1 x y).2) := by
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact tripleInr_congr (Category.id_comp _)
  · refine tripleInr_congr ((congrArg (_ ≫ ·) attachSector_incl).trans ?_)
    exact (planeProd_comp negExp IncreasingMap.id beyond IncreasingMap.id).trans
      (stripIn_val (negExp.comp beyond) negExp_comp_beyond_ne_zero).symm
  · refine tripleInr_congr ((congrArg (_ ≫ ·) attachSector_incl).trans ?_)
    exact (planeProd_comp IncreasingMap.exp IncreasingMap.id beyond IncreasingMap.id).trans
      (stripIn_val (IncreasingMap.exp.comp beyond) exp_comp_beyond_ne_zero).symm

/-- Two discs attached in turn at the marked point move straight to their product attached. -/
def dotAssocPath : Path (markedDotBeside.{w + 1} ≫ dotHom) (markedMulBeside ≫ dotHom) :=
  Path.cast
    { toFun := fun t => dotStrips
        (IncreasingMap.mix t (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
          IncreasingMap.squeeze)
        (IncreasingMap.mix t (beyond.comp IncreasingMap.squeeze) (negExp.comp beyond))
        (IncreasingMap.mix t beyond (IncreasingMap.exp.comp beyond))
        (by simp [squeeze_of_nonpos])
        (fun x => (mix_assoc_ne_zero t x).1) (fun x => (mix_assoc_ne_zero t x).2)
        (fun x y => (assocOrder_lt t x y).1) (fun x y => (assocOrder_lt t x y).2)
      continuous_toFun := by
        refine continuous_tripleTo _ _ _
          ((continuous_planeProd _ _ (continuous_mix _ _) continuous_snd).subtype_mk _)
          (((Surface.continuous_comp false _ _ _).comp ((continuous_liftPunctured _
            (continuous_planeProd _ _ (continuous_mix _ _) continuous_snd)
              (fun t => planeProd_ne_zero fun x => (mix_assoc_ne_zero t x).1)).prodMk
              continuous_const)).subtype_mk _)
          (((Surface.continuous_comp false _ _ _).comp ((continuous_liftPunctured _
            (continuous_planeProd _ _ (continuous_mix _ _) continuous_snd)
              (fun t => planeProd_ne_zero fun x => (mix_assoc_ne_zero t x).2)).prodMk
              continuous_const)).subtype_mk _) _ _ _ _
      source' := dotStrips_congr (mix_zero _ _) (mix_zero _ _) (mix_zero _ _) _ _ _ _ _ _ _ _ _ _
      target' := dotStrips_congr (mix_one _ _) (mix_one _ _) (mix_one _ _) _ _ _ _ _ _ _ _ _ _ }
    markedDotBeside_dotHom markedMulBeside_dotHom

/-- A marked surface pushed, as a morphism of one-member families. -/
abbrev endHom (β : IncreasingMap) (hβ : β 0 = 0) :
    markedOne markedPlane.{w + 1} ⟶ markedOne markedPlane :=
  coveredSingle.map (X := ⟨markedPlane⟩) (Y := ⟨markedPlane⟩)
    ⟨stripEnd β hβ, hits_stripEnd β hβ⟩

theorem singleInr_congr {A B : MarkedPointSurface.{w + 1}} {f g : A ⟶ B} (h : f.1 = g.1) :
    (Sum.inr ⟨(0 : Fin 1), f⟩ :
      Fam.Component (markedOne A).fam (markedOne B).fam (0 : Fin 1)) = Sum.inr ⟨(0 : Fin 1), g⟩ :=
  congrArg (fun f => (Sum.inr ⟨(0 : Fin 1), f⟩ :
    Fam.Component (markedOne A).fam (markedOne B).fam (0 : Fin 1))) (Subtype.ext h)

theorem endHom_congr {β β' : IncreasingMap} (e : β = β') (hβ hβ') :
    endHom.{w} β hβ = endHom β' hβ' := by
  subst e
  rfl

theorem markedEmptyBeside_dotHom :
    markedEmptyBeside.{w + 1} ≫ dotHom =
      endHom IncreasingMap.squeeze (squeeze_of_nonpos le_rfl) := by
  refine markedHom_ext fun i => ?_
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact singleInr_congr (Category.id_comp _)

theorem endHom_id : endHom.{w} IncreasingMap.id rfl = 𝟙 _ := by
  refine markedHom_ext fun i => ?_
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact singleInr_congr planeProd_id

/-- No disc attached at the marked point moves straight to the identity. -/
def dotUnitPath : Path (markedEmptyBeside.{w + 1} ≫ dotHom) (𝟙 _) :=
  Path.cast
    { toFun := fun t => endHom (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id)
        (mix_squeeze_id_zero t)
      continuous_toFun := (continuous_coveredSingle_map _ _).comp (continuous_induced_rng.2
        ((continuous_planeProd _ _ (continuous_mix _ _) continuous_snd).subtype_mk _))
      source' := endHom_congr (mix_zero _ _) _ _
      target' := endHom_congr (mix_one _ _) _ _ }
    markedEmptyBeside_dotHom endHom_id.symm

/-- The loop of the disc attached at the marked point: once round anticlockwise. -/
def dotLoopPath : Path dotHom.{w + 1} dotHom :=
  (dotPath.symm.trans ((turnLoop attachSector).map continuous_glueDiscIn)).trans dotPath

/-! ### At the puncture -/

variable {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The collar of the puncture in the punctured surface. -/
abbrev chartCollar : Surface.plane.{w + 1} false ⟶ S' :=
  punctureCollar ≫ punctureChart hr

theorem chartCollar_comp : chartCollar hr ≫ j = punctureMap ≫ e := by
  rw [Category.assoc, punctureChart_comp, ← Category.assoc, punctureCollar_incl]

theorem isProperAtEnd_chartCollar : IsProperAtEnd (chartCollar hr) :=
  isProperAtEnd_of_comp_eq hr (chartCollar_comp hr)

/-- The punctured surface pushed from its collar. -/
def stripPush (β : IncreasingMap) (hβ : β.FixesNonpos) : unmarked S' ⟶ unmarked S' :=
  unmarkedFunctor.map (Surface.push (chartCollar hr) (isProperAtEnd_chartCollar hr) β hβ)

/-- A strip of the collar, as a disc of the punctured surface. -/
def stripOut (a : IncreasingMap) : MarkedPointSurface.plane ⟶ unmarked S' :=
  unmarkedFunctor.map (planeProd a IncreasingMap.id ≫ chartCollar hr)

theorem disjoint_stripPush_stripOut {β a : IncreasingMap} (hβ : β.FixesNonpos)
    (h : ∀ x y, β x ≠ a y) :
    Disjoint (range (MarkedPointSurface.forget.map (stripPush hr β hβ)))
      (range (MarkedPointSurface.forget.map (stripOut hr a))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact forget_map_push_ne (chartCollar hr) (isProperAtEnd_chartCollar hr) hβ
    (b := IncreasingMap.id) h x y hy.symm

theorem disjoint_stripOut {a a' : IncreasingMap} (h : ∀ x y, a x ≠ a' y) :
    Disjoint (range (MarkedPointSurface.forget.map (stripOut hr a)))
      (range (MarkedPointSurface.forget.map (stripOut hr a'))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact forget_map_planeProd_comp_ne (chartCollar hr) (b := IncreasingMap.id)
    (b' := IncreasingMap.id) h x y hy.symm

theorem insHom_components :
    radialPush hr (collarDepth.{w + 1} IncreasingMap.squeeze fixesNonpos_squeeze) =
        Surface.push (chartCollar hr) (isProperAtEnd_chartCollar hr) IncreasingMap.squeeze
          fixesNonpos_squeeze ∧
      westAttach ≫ punctureChart hr = planeProd beyond IncreasingMap.id ≫ chartCollar hr :=
  insHom_eq hr (chartCollar_comp hr) (isProperAtEnd_chartCollar hr)

/-- The punctured surface and two strips of its collar, as one morphism. -/
def insStrips (β a₁ a₂ : IncreasingMap) (hβ : β.FixesNonpos) (h : ∀ x y, β x < a₁ y)
    (h' : ∀ x y, a₁ x < a₂ y) :
    markedTriple (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane ⟶
      markedOne (unmarked S') :=
  tripleTo (stripPush hr β hβ) (stripOut hr a₁) (stripOut hr a₂)
    (disjoint_stripPush_stripOut hr hβ fun x y => (h x y).ne)
    (disjoint_stripPush_stripOut hr hβ fun x y => ((h x 0).trans (h' 0 y)).ne)
    (disjoint_stripOut hr fun x y => (h' x y).ne) fun _ hq => absurd hq (Finset.notMem_empty _)

theorem insStrips_congr {β β' a₁ a₁' a₂ a₂' : IncreasingMap} (e : β = β') (e₁ : a₁ = a₁')
    (e₂ : a₂ = a₂') (hβ h h' k₀ k k') :
    insStrips hr β a₁ a₂ hβ h h' = insStrips hr β' a₁' a₂' k₀ k k' := by
  subst e e₁ e₂
  rfl

theorem insBesideHom_insHom :
    insBesideHom hr ≫ insHom hr =
      insStrips hr (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (beyond.comp IncreasingMap.squeeze) beyond (fixesNonpos_squeeze.comp fixesNonpos_squeeze)
        (fun x y => by simpa using (assocOrder_lt 0 x y).1)
        (fun x y => by simpa using (assocOrder_lt 0 x y).2) := by
  obtain ⟨e₀, e₁⟩ := insHom_components hr
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · refine tripleInr_congr ((congrArg₂ (· ≫ ·) e₀ e₀).trans ?_)
    exact Surface.push_comp _ _ _ _ _ _
  · refine tripleInr_congr ((congrArg₂ (· ≫ ·) e₁ e₀).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    rw [Surface.comp_push, ← Category.assoc, planeProd_comp]
    rfl
  · exact tripleInr_congr ((Category.id_comp _).trans e₁)

theorem besideMulHom_insHom :
    besideMulHom (unmarked S') ≫ insHom hr =
      insStrips hr IncreasingMap.squeeze (negExp.comp beyond) (IncreasingMap.exp.comp beyond)
        fixesNonpos_squeeze
        (fun x y => by simpa using (assocOrder_lt 1 x y).1)
        (fun x y => by simpa using (assocOrder_lt 1 x y).2) := by
  obtain ⟨e₀, e₁⟩ := insHom_components hr
  refine FamClass.wide_ext (Subtype.ext (funext fun i => ?_))
  fin_cases i
  · exact tripleInr_congr ((Category.id_comp _).trans e₀)
  · refine tripleInr_congr ((congrArg (_ ≫ ·) e₁).trans ?_)
    rw [← Category.assoc]
    exact congrArg (· ≫ chartCollar hr) (planeProd_comp _ _ _ _)
  · refine tripleInr_congr ((congrArg (_ ≫ ·) e₁).trans ?_)
    rw [← Category.assoc]
    exact congrArg (· ≫ chartCollar hr) (planeProd_comp _ _ _ _)

/-- Two discs attached in turn at the puncture move straight to their product attached. -/
def insAssocPath :
    Path (insBesideHom hr ≫ insHom hr) (besideMulHom (unmarked S') ≫ insHom hr) :=
  Path.cast
    { toFun := fun t => insStrips hr
        (IncreasingMap.mix t (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
          IncreasingMap.squeeze)
        (IncreasingMap.mix t (beyond.comp IncreasingMap.squeeze) (negExp.comp beyond))
        (IncreasingMap.mix t beyond (IncreasingMap.exp.comp beyond))
        ((fixesNonpos_squeeze.comp fixesNonpos_squeeze).mix fixesNonpos_squeeze t)
        (fun x y => (assocOrder_lt t x y).1) (fun x y => (assocOrder_lt t x y).2)
      continuous_toFun := continuous_tripleTo _ _ _
        ((continuous_unmarkedFunctor_map _ _).comp (continuous_push _ _ _ _ (continuous_mix _ _)))
        ((continuous_unmarkedFunctor_map _ _).comp (continuous_planeProd_mix_comp _ _ _))
        ((continuous_unmarkedFunctor_map _ _).comp (continuous_planeProd_mix_comp _ _ _)) _ _ _ _
      source' := insStrips_congr hr (mix_zero _ _) (mix_zero _ _) (mix_zero _ _) _ _ _ _ _ _
      target' := insStrips_congr hr (mix_one _ _) (mix_one _ _) (mix_one _ _) _ _ _ _ _ _ }
    (insBesideHom_insHom hr) (besideMulHom_insHom hr)

/-- The punctured surface pushed, as a morphism of one-member families. -/
abbrev pushOne (β : IncreasingMap) (hβ : β.FixesNonpos) :
    markedOne (unmarked S') ⟶ markedOne (unmarked S') :=
  coveredSingle.map (X := ⟨unmarked S'⟩) (Y := ⟨unmarked S'⟩)
    ⟨stripPush hr β hβ, hits_unmarked _⟩

theorem pushOne_congr {β β' : IncreasingMap} (e : β = β') (hβ hβ') :
    pushOne hr β hβ = pushOne hr β' hβ' := by
  subst e
  rfl

theorem addEmpty_insHom :
    addEmpty (unmarked S') (Surface.plane false) ≫ insHom hr =
      pushOne hr IncreasingMap.squeeze fixesNonpos_squeeze := by
  refine markedHom_ext fun i => ?_
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact singleInr_congr ((Category.id_comp _).trans (insHom_components hr).1)

theorem pushOne_id : pushOne hr IncreasingMap.id fixesNonpos_id = 𝟙 _ := by
  refine markedHom_ext fun i => ?_
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact singleInr_congr (Surface.push_id (chartCollar hr) (isProperAtEnd_chartCollar hr))

/-- No disc attached at the puncture moves straight to the identity. -/
def insUnitPath : Path (addEmpty (unmarked S') (Surface.plane false) ≫ insHom hr) (𝟙 _) :=
  Path.cast
    { toFun := fun t => pushOne hr (IncreasingMap.mix t IncreasingMap.squeeze IncreasingMap.id)
        (fixesNonpos_squeeze.mix fixesNonpos_id t)
      continuous_toFun := (continuous_coveredSingle_map _ _).comp (continuous_induced_rng.2
        ((continuous_unmarkedFunctor_map _ _).comp
          (continuous_push _ _ _ _ (continuous_mix _ _))))
      source' := pushOne_congr hr (mix_zero _ _) _ _
      target' := pushOne_congr hr (mix_one _ _) _ _ }
    (addEmpty_insHom hr) (pushOne_id hr).symm

/-- The loop of the disc attached at the puncture: once round anticlockwise. -/
def insLoopPath : Path (insHom hr) (insHom hr) :=
  ((insPath hr).symm.trans ((turnLoop westAttach).map (continuous_glueDiscOut hr))).trans
    (insPath hr)

end FactorizationHomology.Bridge

end

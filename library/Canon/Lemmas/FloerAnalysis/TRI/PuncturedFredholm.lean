/-
Cauchy-Riemann operators of the punctured strip are Fredholm.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmCompression
import Canon.Lemmas.FloerAnalysis.LP.StripComplete
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedWindow
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The Fredholm property on the punctured strip

The space of the punctured strip is a retract of the product of the spaces of its charts, and the
retraction commutes with the operators up to terms of order zero supported in bands, which are
compact.  So the operator is Fredholm when those of the charts are.

## Main results

* `FloerAnalysis.Punctured.chartExtend`, `FloerAnalysis.Punctured.chartRestrict`: the retraction.
* `FloerAnalysis.Punctured.isFredholm_puncturedOperator`: the Fredholm property.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped ENNReal NNReal Real ContDiff
open ContinuousLinearMap (IsFredholm)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FloerAnalysis.Punctured

open CR

/-- A map into a finite product of spaces is compact when its components are. -/
theorem isCompactOperator_pi {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    {ι : Type*} [Fintype ι] {Y : ι → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℝ (Y i)]
    [∀ i, TopologicalSpace (Y i)] [∀ i, IsTopologicalAddGroup (Y i)]
    [∀ i, ContinuousConstSMul ℝ (Y i)] {f : X →L[ℝ] ∀ i, Y i}
    (h : ∀ i, IsCompactOperator (ContinuousLinearMap.proj i ∘L f)) : IsCompactOperator f := by
  classical
  let T : X →L[ℝ] ∀ i, Y i :=
    ∑ i, ContinuousLinearMap.single ℝ Y i ∘L ContinuousLinearMap.proj i ∘L f
  have hT : T ∈ compactOperator (RingHom.id ℝ) X (∀ i, Y i) :=
    Submodule.sum_mem _ fun i _ => ((h i).clm_comp (ContinuousLinearMap.single ℝ Y i) : _)
  refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_)) (hT : IsCompactOperator T)
  simp [T, sum_apply, Finset.univ_sum_single]

/-- A map into a product of two spaces is compact when its components are. -/
theorem isCompactOperator_prod {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    {f : X →L[ℝ] Y × Z} (h₁ : IsCompactOperator (ContinuousLinearMap.fst ℝ Y Z ∘L f))
    (h₂ : IsCompactOperator (ContinuousLinearMap.snd ℝ Y Z ∘L f)) : IsCompactOperator f := by
  refine Eq.mpr (congrArg IsCompactOperator (funext fun x => ?_))
    ((h₁.clm_comp (ContinuousLinearMap.inl ℝ Y Z)).add
      (h₂.clm_comp (ContinuousLinearMap.inr ℝ Y Z)))
  simp

/-- A continuous linear map equal to a compact map is compact. -/
theorem isCompactOperator_of_eq {X Z : Type*} [AddCommMonoid X] [Module ℝ X] [TopologicalSpace X]
    [AddCommMonoid Z] [Module ℝ Z] [TopologicalSpace Z] {F : X →L[ℝ] Z} {f : X → Z}
    (hf : IsCompactOperator f) (h : ∀ x, F x = f x) : IsCompactOperator F :=
  Eq.mpr (congrArg IsCompactOperator (funext h)) hf

/-- A map that is a finite sum of compact maps is compact. -/
theorem isCompactOperator_of_eq_add_sum {X Z : Type*} [AddCommMonoid X] [Module ℝ X]
    [TopologicalSpace X] [AddCommMonoid Z] [Module ℝ Z] [TopologicalSpace Z] [ContinuousAdd Z]
    {ι : Type*} [Fintype ι] {F : X →L[ℝ] Z}
    {f : X → Z} {g : ι → X → Z} (hf : IsCompactOperator f) (hg : ∀ i, IsCompactOperator (g i))
    (h : ∀ x, F x = f x + ∑ i, g i x) : IsCompactOperator F := by
  classical
  refine Eq.mpr (congrArg IsCompactOperator (funext h)) (hf.add ?_)
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isCompactOperator_zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i).add ih

variable {d : ℕ} {C : Finset ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The sections of all charts, glued to one of the punctured strip. -/
def chartExtend (hC : IsSpaced C) :
    chartSpace (realSubspace d) p × (C → chartSpace (realSubspace d) p) →L[ℝ]
      puncturedSpace (realSubspace d) hC p :=
  (((mainExtend C).comp (chartSpace (realSubspace d) p).subtypeL).codRestrict _ fun η =>
    mainExtend_mem hC η.2).coprod
    (∑ c : C, (((cornerExtend hC c).comp (chartSpace (realSubspace d) p).subtypeL).codRestrict _
      fun η => cornerExtend_mem hC c η.2).comp (ContinuousLinearMap.proj c))

/-- The restrictions of a section of the punctured strip to all charts. -/
def chartRestrict (hC : IsSpaced C) :
    puncturedSpace (realSubspace d) hC p →L[ℝ]
      chartSpace (realSubspace d) p × (C → chartSpace (realSubspace d) p) :=
  (((mainRestrict hC).comp (puncturedSpace (realSubspace d) hC p).subtypeL).codRestrict _ fun ξ =>
    (mem_puncturedSpace.1 ξ.2).1).prod
    (ContinuousLinearMap.pi fun c =>
      ((cornerRestrict hC c).comp (puncturedSpace (realSubspace d) hC p).subtypeL).codRestrict _
        fun ξ => (mem_puncturedSpace.1 ξ.2).2 c)

/-- The targets of all charts, glued. -/
def formExtend (hC : IsSpaced C) :
    Lp (Fin d → ℂ) p (volume.restrict strip) × (C → Lp (Fin d → ℂ) p (volume.restrict strip))
      →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  (mainFormExtend C).coprod
    (∑ c : C, (cornerFormExtend hC c).comp (ContinuousLinearMap.proj c))

/-- The restrictions of the target to all charts. -/
def formRestrict (hC : IsSpaced C) :
    Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict strip) × (C → Lp (Fin d → ℂ) p (volume.restrict strip)) :=
  (mainFormRestrict hC).prod (ContinuousLinearMap.pi fun c => cornerFormRestrict hC c)

/-- The operator of a chart, between the spaces of the charts. -/
def stripOperator (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    chartSpace (realSubspace d) p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  crOperator A

/-- The operators of all charts. -/
def chartOperator (S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (Sc : C → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    chartSpace (realSubspace d) p × (C → chartSpace (realSubspace d) p) →L[ℝ]
      Lp (Fin d → ℂ) p (volume.restrict strip) ×
        (C → Lp (Fin d → ℂ) p (volume.restrict strip)) :=
  (stripOperator S₀).prodMap (ContinuousLinearMap.piMap fun c => stripOperator (Sc c))

/-- Gluing the restrictions gives back the section. -/
theorem chartExtend_chartRestrict (hC : IsSpaced C) :
    chartExtend (d := d) (p := p) hC ∘L chartRestrict hC = 1 :=
  ContinuousLinearMap.ext fun ξ => Subtype.ext (by
    simpa [chartExtend, chartRestrict, sum_apply] using! extend_restrict hC
      (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)))

/-- Gluing the restrictions of the target gives back the class. -/
theorem formExtend_comp_formRestrict (hC : IsSpaced C) :
    formExtend (d := d) (p := p) hC ∘L formRestrict hC = 1 :=
  ContinuousLinearMap.ext fun f => by
    simpa [formExtend, formRestrict, sum_apply] using! formExtend_formRestrict hC f

/-- The operator of a chart on the maps and on `∂/∂s + i ∂/∂t`. -/
theorem stripOperator_eq {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hb : ∃ B, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A x‖ ≤ B)
    (η : chartSpace (realSubspace d) p) :
    stripOperator A η = dbarLp (volume.restrict strip)
        (η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) +
      stripTerm A (valueLp (volume.restrict strip)
        (η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))) := by
  set ζ := (η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))
  refine Lp.ext ?_
  filter_upwards [isCauchyRiemannOperator_crOperator hA hb η,
    Lp.coeFn_add (dbarLp (volume.restrict strip) ζ)
      (stripTerm A (valueLp (volume.restrict strip) ζ)),
    (crJet (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).coeFn_compLpL ζ,
    coeffMap_ae_eq hA hb (valueLp (volume.restrict strip) ζ), (jetValue d).coeFn_compLpL ζ]
    with x e₁ e₂ e₃ e₄ e₅
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  refine Eq.trans ?_ (congrArg₂ (· + ·) e₃.symm (e₄.trans (congrArg (A x) e₅)).symm)
  simp [jetValue, crJet_apply, ζ]
  rfl

/-- The strip component of the restrictions. -/
theorem chartRestrict_fst (hC : IsSpaced C) (ξ : puncturedSpace (realSubspace d) hC p) :
    ((chartRestrict hC ξ).1 : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      (volume.restrict strip)) = mainRestrict hC ξ.1 := rfl

/-- The component of the restrictions at a puncture. -/
theorem chartRestrict_snd (hC : IsSpaced C) (ξ : puncturedSpace (realSubspace d) hC p) (c : C) :
    ((chartRestrict hC ξ).2 c : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      (volume.restrict strip)) = cornerRestrict hC c ξ.1 := rfl

variable {S S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {Sc : C → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- What extension from the strip adds to the operator. -/
def mainExtendDefect (C : Finset ℝ) :
    Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  defectPart (exists_isSubstitution_mainExtend (Fin d → ℂ) C).choose_spec.choose_spec

/-- What extension from a puncture adds to the operator. -/
def cornerExtendDefect (hC : IsSpaced C) (c : C) :
    Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  defectPart (exists_isSubstitution_cornerExtend (Fin d → ℂ) hC c).choose_spec.choose_spec

/-- What restriction to the strip adds to the operator. -/
def mainRestrictDefect (hC : IsSpaced C) :
    Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  defectPart (exists_isSubstitution_mainRestrict (Fin d → ℂ) hC).choose_spec

/-- What restriction to a puncture adds to the operator. -/
def cornerRestrictDefect (hC : IsSpaced C) (c : C) :
    Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  defectPart (exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC c).choose_spec

/-- Extension from the strip on the parts of a jet. -/
theorem mainExtend_split (C : Finset ℝ)
    (ζ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) :
    dbarLp (puncturedMeasure C) (mainExtend C ζ) =
        mainFormExtend C (dbarLp (volume.restrict strip) ζ) +
          mainExtendDefect C (valueLp (volume.restrict strip) ζ) ∧
      valueLp (puncturedMeasure C) (mainExtend C ζ) =
        mainValueExtend C (valueLp (volume.restrict strip) ζ) :=
  ⟨dbarLp_substitution _ (fun _ _ => ⟨_, _, _, rfl⟩) ζ,
    valueLp_substitution _ (fun _ _ => ⟨_, _, _, rfl⟩) ζ⟩

/-- Extension from a puncture on the parts of a jet. -/
theorem cornerExtend_split (hC : IsSpaced C) (c : C)
    (ζ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) :
    dbarLp (puncturedMeasure C) (cornerExtend hC c ζ) =
        cornerFormExtend hC c (dbarLp (volume.restrict strip) ζ) +
          cornerExtendDefect hC c (valueLp (volume.restrict strip) ζ) ∧
      valueLp (puncturedMeasure C) (cornerExtend hC c ζ) =
        cornerValueExtend hC c (valueLp (volume.restrict strip) ζ) :=
  ⟨dbarLp_substitution _ (fun _ _ => ⟨_, _, _, rfl⟩) ζ,
    valueLp_substitution _ (fun _ _ => ⟨_, _, _, rfl⟩) ζ⟩

/-- Restriction to the strip on the parts of a jet. -/
theorem mainRestrict_split (hC : IsSpaced C)
    (ζ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) :
    dbarLp (volume.restrict strip) (mainRestrict hC ζ) =
        mainFormRestrict hC (dbarLp (puncturedMeasure C) ζ) +
          mainRestrictDefect hC (valueLp (puncturedMeasure C) ζ) ∧
      valueLp (volume.restrict strip) (mainRestrict hC ζ) =
        mainValueRestrict hC (valueLp (puncturedMeasure C) ζ) :=
  ⟨dbarLp_substitution _ (fun _ _ => ⟨_, _, _, rfl⟩) ζ,
    valueLp_substitution _ (fun _ _ => ⟨_, _, _, rfl⟩) ζ⟩

/-- Restriction to a puncture on the parts of a jet. -/
theorem cornerRestrict_split (hC : IsSpaced C) (c : C)
    (ζ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) :
    dbarLp (volume.restrict strip) (cornerRestrict hC c ζ) =
        cornerFormRestrict hC c (dbarLp (puncturedMeasure C) ζ) +
          cornerRestrictDefect hC c (valueLp (puncturedMeasure C) ζ) ∧
      valueLp (volume.restrict strip) (cornerRestrict hC c ζ) =
        cornerValueRestrict hC c (valueLp (puncturedMeasure C) ζ) :=
  ⟨dbarLp_substitution _ (fun _ _ => ⟨_, _, _, rfl⟩) ζ,
    valueLp_substitution _ (fun _ _ => ⟨_, _, _, rfl⟩) ζ⟩

/-- **The operator after gluing.** -/
theorem puncturedOperator_chartExtend (hC : IsSpaced C) (hS : IsChartCoeff C S S₀ Sc)
    (η : chartSpace (realSubspace d) p × (C → chartSpace (realSubspace d) p)) :
    puncturedOperator hS.term hC (chartExtend hC η) =
      formExtend hC (chartOperator S₀ Sc η) +
        (mainExtendDefect C (valueLp (volume.restrict strip)
            (η.1 : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))) +
          ∑ c : C, cornerExtendDefect hC c (valueLp (volume.restrict strip)
            (η.2 c : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)))) := by
  have h₀ : ∀ ζ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip),
      dbarLp (puncturedMeasure C) (mainExtend C ζ) +
        zeroPart hS.term (valueLp (puncturedMeasure C) (mainExtend C ζ)) =
      mainFormExtend C (dbarLp (volume.restrict strip) ζ +
        stripTerm S₀ (valueLp (volume.restrict strip) ζ)) +
      mainExtendDefect C (valueLp (volume.restrict strip) ζ) := fun ζ => by
    rw [map_add, (mainExtend_split C ζ).1, (mainExtend_split C ζ).2, zeroPart_mainExtend hS]
    exact add_right_comm _ _ _
  have hc : ∀ (c : C) (ζ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)),
      dbarLp (puncturedMeasure C) (cornerExtend hC c ζ) +
        zeroPart hS.term (valueLp (puncturedMeasure C) (cornerExtend hC c ζ)) =
      cornerFormExtend hC c (dbarLp (volume.restrict strip) ζ +
        stripTerm (Sc c) (valueLp (volume.restrict strip) ζ)) +
      cornerExtendDefect hC c (valueLp (volume.restrict strip) ζ) := fun c ζ => by
    rw [map_add, (cornerExtend_split hC c ζ).1, (cornerExtend_split hC c ζ).2,
      zeroPart_cornerExtend hC hS c]
    exact add_right_comm _ _ _
  have hcoe : (chartExtend hC η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      (puncturedMeasure C)) = mainExtend C η.1 + ∑ c : C, cornerExtend hC c (η.2 c) := by
    simp [chartExtend, sum_apply]
    rfl
  have hform : formExtend hC (chartOperator S₀ Sc η) =
      mainFormExtend C (stripOperator S₀ η.1) +
        ∑ c : C, cornerFormExtend hC c (stripOperator (Sc c) (η.2 c)) := by
    simp [formExtend, chartOperator, sum_apply]
  let Φ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure C) :=
    dbarLp (puncturedMeasure C) + zeroPart hS.term ∘L valueLp (puncturedMeasure C)
  have hsum : Φ (mainExtend C η.1 + ∑ c : C, cornerExtend hC c (η.2 c)) =
      Φ (mainExtend C η.1) + ∑ c : C, Φ (cornerExtend hC c (η.2 c)) :=
    (map_add Φ _ _).trans (congrArg (Φ (mainExtend C η.1) + ·) (map_sum Φ _ _))
  refine (congrArg Φ hcoe).trans (hsum.trans ?_)
  refine (congrArg₂ (· + ·) (h₀ _) (Finset.sum_congr rfl fun c _ => hc c (η.2 c))).trans ?_
  refine ((congrArg (_ + ·) Finset.sum_add_distrib).trans (add_add_add_comm _ _ _ _)).trans
    (congrArg (· + _) ?_)
  exact (congrArg₂ (· + ·)
    (congrArg (mainFormExtend C)
      (stripOperator_eq hS.continuousOn_main hS.bounded_main η.1).symm)
    (Finset.sum_congr rfl fun c _ => congrArg (cornerFormExtend hC c)
      (stripOperator_eq (hS.continuousOn_corner c) (hS.bounded_corner c) (η.2 c)).symm)).trans
    hform.symm

/-- **The operators of the charts after restriction.** -/
theorem chartOperator_chartRestrict (hC : IsSpaced C) (hS : IsChartCoeff C S S₀ Sc)
    (ξ : puncturedSpace (realSubspace d) hC p) :
    chartOperator S₀ Sc (chartRestrict hC ξ) =
      formRestrict hC (puncturedOperator hS.term hC ξ) +
        (mainRestrictDefect hC (valueLp (puncturedMeasure C)
            (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))),
          fun c => cornerRestrictDefect hC c (valueLp (puncturedMeasure C)
            (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)))) := by
  set ζ := (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
  refine Prod.ext ?_ (funext fun c => ?_)
  · show stripOperator S₀ _ = mainFormRestrict hC (dbarLp _ ζ + zeroPart hS.term (valueLp _ ζ)) +
      mainRestrictDefect hC (valueLp _ ζ)
    rw [stripOperator_eq hS.continuousOn_main hS.bounded_main]
    show dbarLp _ (mainRestrict hC ζ) + stripTerm S₀ (valueLp _ (mainRestrict hC ζ)) = _
    rw [map_add, (mainRestrict_split hC ζ).1, (mainRestrict_split hC ζ).2]
    exact (congrArg (_ + ·) (mainRestrict_zeroPart hC hS (valueLp _ ζ))).trans
      (add_right_comm _ _ _)
  · show stripOperator (Sc c) _ =
      cornerFormRestrict hC c (dbarLp _ ζ + zeroPart hS.term (valueLp _ ζ)) +
      cornerRestrictDefect hC c (valueLp _ ζ)
    rw [stripOperator_eq (hS.continuousOn_corner c) (hS.bounded_corner c)]
    show dbarLp _ (cornerRestrict hC c ζ) +
      stripTerm (Sc c) (valueLp _ (cornerRestrict hC c ζ)) = _
    rw [map_add, (cornerRestrict_split hC c ζ).1, (cornerRestrict_split hC c ζ).2]
    exact (congrArg (_ + ·) (cornerRestrict_zeroPart hC hS c (valueLp _ ζ))).trans
      (add_right_comm _ _ _)

/-- A field that vanishes with the differential of its cutoff. -/
theorem ne_zero_of_defectField_ne_zero {h : ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {c : ℂ}
    (hne : crJet 0 ∘L jetPull h L c ∘L valueJet d ≠ 0) : L ≠ 0 :=
  fun h0 => hne (defectField_eq_zero h h0 c)

variable (hp : 2 < p) (hp' : p ≠ ⊤)
include hp hp'

/-- The terms that gluing adds are compact. -/
theorem isCompactOperator_extend_defect (hC : IsSpaced C) (hS : IsChartCoeff C S S₀ Sc) :
    IsCompactOperator (puncturedOperator (p := p) hS.term hC ∘L chartExtend (p := p) hC -
      formExtend (p := p) hC ∘L chartOperator (p := p) S₀ Sc) := by
  obtain ⟨R, hR1, hR⟩ := exists_heightBound C
  have h₀ := isCompactOperator_comp_value hp hp' (mainExtendDefect (d := d) (p := p) C) (R := R)
    fun f =>
    substitution_bandTerm _ (Eventually.of_forall fun x _ hne => by
      refine (mem_window_of_main hC hR (a := 1 / 128) (b := 1 / 64) (by norm_num) (by norm_num)
        (by norm_num) fun h0 => ne_zero_of_defectField_ne_zero hne ?_).1
      exact (congrArg (scale C x • ·) h0).trans (smul_zero _)) f
  have hc := fun c : C => isCompactOperator_comp_value hp hp'
    (cornerExtendDefect (d := d) (p := p) hC c) (R := R) fun f =>
    substitution_bandTerm _ (Eventually.of_forall fun x hA hne => by
      refine le_trans ?_ hR1
      have h := cornerSize_mem_of_punctureCut (a := 17 / 256) (b := 9 / 128) (c := (c : ℝ))
        (x := x) (by norm_num) fun h0 => ne_zero_of_defectField_ne_zero hne
          (by rw [show outer = profile (17 / 256) (9 / 128) from rfl, h0, smul_zero])
      exact abs_le_one_of_exp (by rw [exp_holoMap_cornerMap hA.1]; linarith [h.1])
        (by rw [exp_holoMap_cornerMap hA.1]; linarith [h.2])) f
  have k₀ := h₀.comp_clm (ContinuousLinearMap.fst ℝ (chartSpace (realSubspace d) p)
    (C → chartSpace (realSubspace d) p))
  have kc := fun c => (hc c).comp_clm (ContinuousLinearMap.proj c ∘L
    ContinuousLinearMap.snd ℝ (chartSpace (realSubspace d) p) (C → chartSpace (realSubspace d) p))
  have key := fun F h => isCompactOperator_of_eq_add_sum (F := F) k₀ kc h
  refine key _ ?_
  intro η
  exact sub_eq_iff_eq_add'.2 (puncturedOperator_chartExtend hC hS η)

/-- A map of the punctured strip that only sees the window is compact on sections. -/
theorem isCompactOperator_restrict_value (hC : IsSpaced C) {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (G : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Z) {R : ℝ}
    (h₀ : ∀ f, G (mainValueExtend C (bandMap R f)) = G (mainValueExtend C f))
    (hc : ∀ (c : C) f, G (cornerValueExtend hC c (bandMap R f)) = G (cornerValueExtend hC c f)) :
    IsCompactOperator (G ∘L valueLp (puncturedMeasure C) ∘L
      (puncturedSpace (realSubspace d) hC p).subtypeL) := by
  set W := chartSpace (realSubspace d) p
  have k₀ := (isCompactOperator_comp_value hp hp' (G ∘L mainValueExtend C) (R := R) h₀).comp_clm
    (ContinuousLinearMap.fst ℝ W (C → W) ∘L chartRestrict (d := d) (p := p) hC)
  have kc := fun c : C =>
    (isCompactOperator_comp_value hp hp' (G ∘L cornerValueExtend hC c) (R := R) (hc c)).comp_clm
      ((ContinuousLinearMap.proj c ∘L ContinuousLinearMap.snd ℝ W (C → W)) ∘L
        chartRestrict (d := d) (p := p) hC)
  refine isCompactOperator_of_eq_add_sum k₀ kc fun ξ => ?_
  set ζ := (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
  have he := congrArg (fun f => G (valueLp (puncturedMeasure C) f)) (extend_restrict hC ζ)
  simp only [map_add, map_sum, (mainExtend_split C _).2,
    fun c x => (cornerExtend_split (d := d) (p := p) hC c x).2] at he
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, Submodule.subtypeL_apply,
    W, chartRestrict_fst, chartRestrict_snd]
  exact he.symm

/-- The term that restriction to a puncture adds is compact on sections. -/
theorem isCompactOperator_cornerRestrictDefect (hC : IsSpaced C) (e : C) :
    IsCompactOperator (cornerRestrictDefect (d := d) (p := p) hC e ∘L
      valueLp (puncturedMeasure C) ∘L (puncturedSpace (realSubspace d) hC p).subtypeL) := by
  obtain ⟨R, hR1, hR⟩ := exists_heightBound C
  have hwe : ∀ y : ℝ × ℝ, y ∈ endRegion →
      crJet 0 ∘L cornerRestrictField C e y ∘L valueJet d ≠ 0 →
      holoMap (cornerInv e) y ∈ window C R := fun y hy hne =>
    mem_window_of_corner hC hR e.2 (a := 1 / 32) (b := 1 / 16) (by norm_num) (by norm_num)
      (by norm_num) hy.1 (ne_zero_of_defectField_ne_zero hne)
  refine isCompactOperator_restrict_value hp hp' hC (cornerRestrictDefect hC e) (R := R)
    (fun f => ?_) fun c f => ?_
  · exact substitution_comp_bandTerm
      ((exists_isSubstitution_mainExtend (Fin d → ℂ) C).choose_spec.choose_spec.comp_clm
        (jetValue d) (valueJet d))
      ((exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC e).choose_spec.comp_clm
        (crJet 0) (valueJet d))
      (Eventually.of_forall fun y hy _ hne => (hwe y hy hne).1) f
  · exact substitution_comp_bandTerm
      ((exists_isSubstitution_cornerExtend (Fin d → ℂ) hC c).choose_spec.choose_spec.comp_clm
        (jetValue d) (valueJet d))
      ((exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC e).choose_spec.comp_clm
        (crJet 0) (valueJet d))
      (Eventually.of_forall fun y hy hA hne =>
        (abs_le_one_of_window c.2 (hwe y hy hne) hA).trans hR1) f

/-- The terms that restriction adds are compact. -/
theorem isCompactOperator_restrict_defect (hC : IsSpaced C) (hS : IsChartCoeff C S S₀ Sc) :
    IsCompactOperator (chartOperator (p := p) S₀ Sc ∘L chartRestrict (p := p) hC -
      formRestrict (p := p) hC ∘L puncturedOperator (p := p) hS.term hC) := by
  obtain ⟨R, hR1, hR⟩ := exists_heightBound C
  have hwin : ∀ y : ℝ × ℝ,
      crJet 0 ∘L mainRestrictField C y ∘L valueJet d ≠ 0 → y ∈ window C R := fun y hne =>
    mem_window_of_main hC hR (a := 1 / 32) (b := 1 / 16) (by norm_num) (by norm_num)
      (by norm_num) (ne_zero_of_defectField_ne_zero hne)
  have k₀ := isCompactOperator_restrict_value hp hp' hC
    (mainRestrictDefect (d := d) (p := p) hC) (R := R)
    (fun f => substitution_comp_bandTerm _ _ (Eventually.of_forall fun y _ _ hne =>
      (hwin y hne).1) f)
    fun c f => substitution_comp_bandTerm _ _ (Eventually.of_forall fun y _ hA hne =>
      (abs_le_one_of_window c.2 (hwin y hne) hA).trans hR1) f
  have kc := fun e : C => isCompactOperator_cornerRestrictDefect (d := d) hp hp' hC e
  refine isCompactOperator_prod ?_ (isCompactOperator_pi fun c => ?_)
  · refine isCompactOperator_of_eq k₀ ?_
    intro ξ
    exact sub_eq_iff_eq_add'.2 (congrArg Prod.fst (chartOperator_chartRestrict hC hS ξ))
  · refine isCompactOperator_of_eq (kc c) ?_
    intro ξ
    exact sub_eq_iff_eq_add'.2
      (congrArg (fun v => v.2 c) (chartOperator_chartRestrict hC hS ξ))

omit hp hp' in
/-- The operators of all charts together are Fredholm. -/
theorem isFredholm_chartOperator [CompleteSpace (chartSpace (realSubspace d) p)]
    (h₀ : IsFredholm (stripOperator (p := p) S₀))
    (hc : ∀ c, IsFredholm (stripOperator (p := p) (Sc c))) :
    IsFredholm (chartOperator (p := p) S₀ Sc) :=
  by
  have h' := (isFredholm_piMap (fun c : C => stripOperator (d := d) (p := p) (Sc c)) hc).1
  have h := isFredholm_prodMap (X := chartSpace (realSubspace d) p)
    (Y := Lp (Fin d → ℂ) p (volume.restrict strip)) (X' := C → chartSpace (realSubspace d) p)
    (Y' := C → Lp (Fin d → ℂ) p (volume.restrict strip)) (u := stripOperator (p := p) S₀)
    (u' := ContinuousLinearMap.piMap fun c : C => stripOperator (d := d) (p := p) (Sc c)) h₀
  exact (h h').1


omit hp hp' in
/-- Retraction from a product of spaces, for any operators. -/
theorem isFredholm_of_chart_retraction {W L X₁ Y₁ ι : Type*} [Fintype ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    {u : W × (ι → W) →L[ℝ] L × (ι → L)} {A : W × (ι → W) →L[ℝ] X₁} {B : X₁ →L[ℝ] W × (ι → W)}
    {A' : L × (ι → L) →L[ℝ] Y₁} {B' : Y₁ →L[ℝ] L × (ι → L)} {D : X₁ →L[ℝ] Y₁}
    (hu : IsFredholm u) (h₁ : A ∘L B = 1) (h₂ : A' ∘L B' = 1)
    (h₃ : IsCompactOperator (D ∘L A - A' ∘L u)) (h₄ : IsCompactOperator (u ∘L B - B' ∘L D)) :
    IsFredholm D :=
  isFredholm_of_retraction hu h₁ h₂ h₃ h₄

/-- **The operator of the punctured strip is Fredholm when those of its charts are.** -/
theorem isFredholm_puncturedOperator (hC : IsSpaced C) (hS : IsChartCoeff C S S₀ Sc)
    (h₀ : IsFredholm (stripOperator (p := p) S₀))
    (hc : ∀ c, IsFredholm (stripOperator (p := p) (Sc c))) :
    IsFredholm (puncturedOperator (p := p) hS.term hC) := by
  have : CompleteSpace (chartSpace (realSubspace d) p) :=
    completeSpace_stripBoundarySpace hp hp' _ _
  have : CompleteSpace (puncturedSpace (realSubspace d) hC p) :=
    (isClosed_puncturedSpace hC (isClosed_stripBoundarySpace hp hp'
      (fun _ => (realSubspace d).closed_of_finiteDimensional)
      fun _ => (realSubspace d).closed_of_finiteDimensional)).completeSpace_coe
  have hu : IsFredholm (chartOperator (p := p) S₀ Sc) :=
    isFredholm_chartOperator h₀ hc
  have h₁ := chartExtend_chartRestrict (d := d) (p := p) hC
  have h₂ := formExtend_comp_formRestrict (d := d) (p := p) hC
  have h₃ := isCompactOperator_extend_defect hp hp' hC hS
  have h₄ := isCompactOperator_restrict_defect hp hp' hC hS
  exact isFredholm_of_chart_retraction hu h₁ h₂ h₃ h₄

end FloerAnalysis.Punctured

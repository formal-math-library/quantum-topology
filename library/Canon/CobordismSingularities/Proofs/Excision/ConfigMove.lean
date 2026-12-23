import Canon.CobordismSingularities.Proofs.Excision.BandForget
import Canon.CobordismSingularities.Proofs.Excision.Config
import Canon.CobordismSingularities.Proofs.Generic.Thinning

/-!
# Moves of the times of configurations

A move of the times of a configuration moves the frame recorded in the values by its derivative
at the folded point, so the field is given by a formula.  It commutes with pullbacks and is the
identity for the zero move.  When near the heights the move depends only on the time, the
parameter and a feature which ignores stand-ins and signs of radials and near each wall sees only
the stratum, a moved configuration is a configuration.

## Main definitions

* `CobordismSingularities.Excision.moveValues`: a moved family with values given by a formula.
* `CobordismSingularities.Excision.movedValue F p v`, `moveConfig σ h`: moved configurations.
* `CobordismSingularities.Excision.moveWeighted σ h`: the same with weights carried along.
* `CobordismSingularities.Excision.IsConfigFeature n k Φ`: the features.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.DimensionOne (pullFamily pullField pullPoint)
open CobordismLow.Generic (Move)
open scoped Topology ContDiff

noncomputable section

namespace CobordismSingularities.Excision

variable {n k l m N : ℕ} {K : Fin n → ℕ} {a b : SimplexCategory}

section Values

variable {D : FieldType n} (hadm : ∀ (W : Submodule ℝ (Ambient n)) v, D.IsAdmissible W v)

/-- A moved family whose values are given by a formula in the old points and values. -/
def moveValues (σ : StructuredFamily (fieldStructure D) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1)
    (T : C(Point n a.len × D.Value, D.Value)) : StructuredFamily (fieldStructure D) m K a :=
  ⟨h.moveFamily, ({
    value := fun p ↦ T ((h.oldPoint p).1, TangentField.value σ.2 (h.oldPoint p))
    continuous_value := by
      have hc : Continuous h.oldPoint :=
        (F.homeo.symm.continuous.comp continuous_subtype_val).subtype_mk _
      exact T.continuous.comp ((continuous_subtype_val.comp hc).prodMk
        ((σ.2 : TangentField D σ.1.total).continuous_value.comp hc))
    isAdmissible := fun _ ↦ hadm _ _ } : TangentField D h.moveFamily.total)⟩

/-- A family moved by formula pulls back to the pullback moved by the pulled back formula. -/
theorem pullField_moveValues (σ : StructuredFamily (fieldStructure D) m K b)
    {F : Move n N (TopologicalSimplex b.len)} (h : F.Fits σ.1)
    (T : C(Point n b.len × D.Value, D.Value))
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (T' : C(Point n a.len × D.Value, D.Value))
    (hT : ∀ p v, T' (p, v) = T ((p.1, u p.2), v)) :
    pullField u (moveValues hadm σ h T) = moveValues hadm (pullField u σ) (h.pull u) T' := by
  have key : ∀ p : Point n a.len,
      F.homeo.symm (p.1, u p.2) = (((F.pull u).homeo.symm p).1, u p.2) := fun p ↦ by
    apply F.homeo.injective
    rw [Homeomorph.apply_symm_apply]
    refine Prod.ext ?_ rfl
    exact (congrArg Prod.fst ((F.pull u).homeo.apply_symm_apply p)).symm
  have hfam : pullFamily u h.moveFamily = (h.pull u).moveFamily := by
    refine BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)
    have hl : Prod.map id u p ∈ F.homeo '' σ.1.part β ↔
        F.homeo.symm (p.1, u p.2) ∈ σ.1.part β := by
      rw [Homeomorph.image_eq_preimage_symm]; rfl
    have hr : p ∈ (F.pull u).homeo '' (Prod.map id u ⁻¹' σ.1.part β) ↔
        (((F.pull u).homeo.symm p).1, u p.2) ∈ σ.1.part β := by
      rw [Homeomorph.image_eq_preimage_symm]; rfl
    exact hl.trans (by rw [key]; exact hr.symm)
  refine StructuredFamily.eq_of_value_eq hfam fun p hp hp' ↦ ?_
  have e : pullPoint u σ.1 ((h.pull u).oldPoint ⟨p, hp'⟩) =
      h.oldPoint (pullPoint u h.moveFamily ⟨p, hp⟩) :=
    Subtype.ext (key p).symm
  change T ((h.oldPoint (pullPoint u h.moveFamily ⟨p, hp⟩)).1,
      TangentField.value σ.2 (h.oldPoint (pullPoint u h.moveFamily ⟨p, hp⟩))) =
    T' (((h.pull u).oldPoint ⟨p, hp'⟩).1,
      TangentField.value σ.2 (pullPoint u σ.1 ((h.pull u).oldPoint ⟨p, hp'⟩)))
  rw [hT, ← e]
  rfl

/-- A move without change, with a formula which keeps the values, does nothing. -/
theorem moveValues_eq_self (σ : StructuredFamily (fieldStructure D) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1)
    (T : C(Point n a.len × D.Value, D.Value)) (hF : ∀ q, F.change q = 0)
    (hT : ∀ p v, T (p, v) = v) : moveValues hadm σ h T = σ := by
  have happ : ∀ p, F.apply p = p := fun p ↦ Prod.ext (by simp [Move.apply, hF]) rfl
  have hfam : h.moveFamily = σ.1 := BordismFamily.ext rfl (funext fun β ↦ by
    show F.apply '' σ.1.part β = σ.1.part β
    rw [funext happ, image_id'])
  refine StructuredFamily.eq_of_value_eq hfam fun p hp hp' ↦ ?_
  have hold : h.oldPoint ⟨p, hp⟩ = ⟨p, hp'⟩ :=
    Subtype.ext (F.homeo.symm_apply_eq.2 (happ p).symm)
  change T ((h.oldPoint ⟨p, hp⟩).1, TangentField.value σ.2 (h.oldPoint ⟨p, hp⟩)) = _
  rw [hT, hold]

end Values

variable {X : SingularityShape n k}

/-- A point of a configuration folded at its first `c` radials, with the stand-in kept. -/
def foldConfig (n c : ℕ) (y : ℕ → ℝ) : ℕ → ℝ :=
  fun q ↦ if q < n + 2 then y q else fold c (coordPart n y) (q - (n + 2))

/-- A vector of a double at a point, moved by the derivative of a move of the times. -/
def movedVector (F : Move n N (TopologicalSimplex l)) (q : Point n l) (e : Ambient n) :
    Ambient n :=
  (e.1, e.2 + (fibreDeriv F.change (projLinear n N q.1, q.2)
    (projLinear n N (liftVector e))).2)

/-- The value of a configuration after a move of the times: the label, and the frame at the
folded point moved by the derivative there. -/
def movedValue (F : Move n N (TopologicalSimplex l)) (p : Point n l) (v : ConfigValue X) :
    ConfigValue X :=
  (v.1, fun d ↦ movedVector F ((foldConfig n (k - codim v) p.1.1, p.1.2), p.2) (v.2 d))

/-- The moved value depends continuously on the point and the value. -/
theorem continuous_movedValue (F : Move n N (TopologicalSimplex l)) :
    Continuous fun z : Point n l × ConfigValue X ↦ movedValue F z.1 z.2 := by
  have hfold : Continuous fun z : ℕ × (ℕ → ℝ) ↦ foldConfig n z.1 z.2 :=
    continuous_prod_of_discrete_left.2 fun c ↦ continuous_pi fun q ↦ by
      dsimp only [foldConfig, fold, coordPart]
      split_ifs <;> fun_prop
  have hj : Continuous fun z : Point n l × ConfigValue X ↦ k - codim z.2 :=
    (continuous_of_discreteTopology (f := fun x : WithDiscreteTopology (Σ j, X.Label j) ↦
      k - (x.ofTopology.1 : ℕ))).comp (continuous_fst.comp continuous_snd)
  have hlift : Continuous (liftVector (n := n)) :=
    (continuous_pi fun q ↦ by
      by_cases hq : q < n + 2
      · simp only [if_pos hq]; exact continuous_const
      · simp only [if_neg hq]; fun_prop).prodMk continuous_snd
  have hD : Continuous (fibreDeriv F.change) :=
    continuousOn_univ.1 ((F.isSmoothAlongFibres.fibreDeriv isOpen_univ).continuousOn)
  refine (continuous_fst.comp continuous_snd).prodMk (continuous_pi fun d ↦ ?_)
  have he : Continuous fun z : Point n l × ConfigValue X ↦ z.2.2 d := by fun_prop
  have hq : Continuous fun z : Point n l × ConfigValue X ↦
      ((projLinear n N (foldConfig n (k - codim z.2) z.1.1.1, z.1.1.2), z.1.2) :
        ((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :=
    ((projLinear n N).continuous.comp
      ((hfold.comp (hj.prodMk (by fun_prop))).prodMk (by fun_prop))).prodMk (by fun_prop)
  exact he.fst.prodMk (he.snd.add (((hD.comp hq).clm_apply
    ((projLinear n N).continuous.comp (hlift.comp he))).snd))

/-- The formula for the values of a moved configuration. -/
def configFormula (X : SingularityShape n k) (F : Move n N (TopologicalSimplex l)) :
    C(Point n l × ConfigValue X, ConfigValue X) :=
  ⟨fun z ↦ movedValue F z.1 z.2, continuous_movedValue F⟩

/-- A configuration moved by a move of the times. -/
def moveConfig (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) :
    StructuredFamily (fieldStructure (configType X)) m K a :=
  moveValues (fun _ _ ↦ trivial) σ h (configFormula X F)

/-- The values of a moved configuration. -/
theorem value_moveConfig (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) (p : h.moveFamily.total) :
    value (moveConfig σ h) p = movedValue F (h.oldPoint p).1 (value σ (h.oldPoint p)) :=
  rfl

/-- Without change nothing moves. -/
theorem movedValue_eq_self {F : Move n N (TopologicalSimplex l)} (hF : ∀ q, F.change q = 0)
    (p : Point n l) (v : ConfigValue X) : movedValue F p v = v := by
  have hz : ∀ q, fibreDeriv F.change q = 0 := fun q ↦ by
    rw [fibreDeriv, show (fun e ↦ F.change (e, q.2)) = fun _ ↦ 0 from funext fun e ↦ hF _]
    exact fderiv_const_apply 0
  refine Prod.ext rfl (funext fun d ↦ ?_)
  simp [movedValue, movedVector, hz]

variable {W : Type} [TopologicalSpace W]

/-- The formula for the values of a moved configuration with weights: the weights stay. -/
def weightedFormula (X : SingularityShape n k) (W : Type) [TopologicalSpace W]
    (F : Move n N (TopologicalSimplex l)) :
    C(Point n l × (weightedType (configType X) W).Value, (weightedType (configType X) W).Value) :=
  ⟨fun z ↦ (movedValue F z.1 z.2.1, z.2.2),
    ((continuous_movedValue F).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)⟩

/-- A configuration with weights moved by a move of the times. -/
def moveWeighted (σ : StructuredFamily (fieldStructure (weightedType (configType X) W)) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) :
    StructuredFamily (fieldStructure (weightedType (configType X) W)) m K a :=
  moveValues (fun _ _ ↦ ⟨trivial, trivial⟩) σ h (weightedFormula X W F)

/-- The values of a moved configuration with weights. -/
theorem value_moveWeighted
    (σ : StructuredFamily (fieldStructure (weightedType (configType X) W)) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) (p : h.moveFamily.total) :
    value (moveWeighted σ h) p =
      (movedValue F (h.oldPoint p).1 (value σ (h.oldPoint p)).1, (value σ (h.oldPoint p)).2) :=
  rfl

/-- Moved configurations with weights commute with pullbacks. -/
theorem pullField_moveWeighted
    (σ : StructuredFamily (fieldStructure (weightedType (configType X) W)) m K b)
    {F : Move n N (TopologicalSimplex b.len)} (h : F.Fits σ.1)
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len)) :
    pullField u (moveWeighted σ h) = moveWeighted (pullField u σ) (h.pull u) :=
  pullField_moveValues _ σ h _ u _ fun _ _ ↦ rfl

/-- A configuration with weights is unmoved by a move without change. -/
theorem moveWeighted_eq_self
    (σ : StructuredFamily (fieldStructure (weightedType (configType X) W)) m K a)
    {F : Move n N (TopologicalSimplex a.len)} (h : F.Fits σ.1) (hF : ∀ q, F.change q = 0) :
    moveWeighted σ h = σ :=
  moveValues_eq_self _ σ h _ hF fun p v ↦ Prod.ext (movedValue_eq_self hF p v.1) rfl

/-- A feature of positions which ignores stand-ins and signs of radials, and near the wall of
each codimension sees only the coordinates of the stratum. -/
structure IsConfigFeature (n k : ℕ) {E : Type} (Φ : (Fin N → ℝ) → E) : Prop where
  eq_of_fold : ∀ y y' : ℕ → ℝ, fold k (coordPart n y) = fold k (coordPart n y') →
    Φ (fun q ↦ y q) = Φ (fun q ↦ y' q)
  eq_of_collar : ∀ i : Fin k, ∃ c : ℝ, 0 < c ∧ ∀ y y' : ℕ → ℝ,
    (∀ p ∈ stratumCoords k ((i : ℕ) + 1), coordPart n y p = coordPart n y' p) →
      |coordPart n y (radialCoord k i)| < c → |coordPart n y' (radialCoord k i)| < c →
        Φ (fun q ↦ y q) = Φ (fun q ↦ y' q)

end CobordismSingularities.Excision

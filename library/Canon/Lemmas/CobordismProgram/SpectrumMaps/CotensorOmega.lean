import Canon.Lemmas.CobordismProgram.SpectrumMaps.Cotensor
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Invariance

/-!
# Cotensors of Ω-spectra

Loops commute with functions out of a simplicial set, and postcomposition with a weak
equivalence of Kan complexes is a weak equivalence of function complexes.  So the functions from
a simplicial set to a Kan Ω-spectrum form one.

## Main statements

* `CobordismProgram.Cotensor.isWeakEquivalence_funPost`: postcomposition on function complexes.
* `CobordismProgram.Cotensor.isWeakEquivalence_adjointStructureMap`: cotensors are Ω.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismProgram.Cotensor

open SSet (loopLift loopEval loopLevel_hom_ext whiskerRight_loopLift_loopEval)

variable (L : SSet.{0}) {X X' : SSet.{0}}

/-- Postcomposition of functions. -/
noncomputable def funPost (f : X ⟶ X') : funSpace L X ⟶ funSpace L X' :=
  funMap L (evalMap L X ≫ f)

/-- The value of a postcomposed function. -/
theorem value_funPost (f : X ⟶ X') {k : SimplexCategoryᵒᵖ} (y : (funSpace L X).obj k)
    (l : L.obj k) : value L ((funPost L f).app k y) l = f.app k (value L y l) :=
  value_funMap L (evalMap L X ≫ f) y l

/-- Postcompositions compose. -/
theorem funPost_comp {X'' : SSet.{0}} (f : X ⟶ X') (g : X' ⟶ X'') :
    funPost L f ≫ funPost L g = funPost L (f ≫ g) :=
  hom_ext_value L fun k y l => (value_funPost L g _ l).trans
    ((congrArg (g.app k) (value_funPost L f y l)).trans (value_funPost L (f ≫ g) y l).symm)

/-- Postcomposition with the identity is the identity. -/
theorem funPost_id : funPost L (𝟙 X) = 𝟙 (funSpace L X) :=
  hom_ext_value L fun _ y l => value_funPost L (𝟙 X) y l

/-- Homotopic maps have homotopic postcompositions. -/
theorem mk_funPost_eq [SSet.KanComplex X'] {f g : X ⟶ X'}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) :
    HomotopyClass.mk (funPost L f) = HomotopyClass.mk (funPost L g) := by
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq h
  let T : funSpace L X ⊗ Δ[1] ⟶ funSpace L X' :=
    funMap L (lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ evalMap L X) (fst _ _ ≫ snd _ _) ≫ H.h)
  have hT : ∀ (k : SimplexCategoryᵒᵖ) (y : (funSpace L X).obj k) (e : (Δ[1] : SSet.{0}).obj k)
      (l : L.obj k), value L (T.app k (y, e)) l = H.h.app k (value L y l, e) :=
    fun k y e l => value_funMap L _ (A := funSpace L X ⊗ Δ[1]) (y, e) l
  exact HomotopyClass.mk_eq_of_homotopy
    { h := T
      h₀ := hom_ext_value L fun k y l => (hT k y (SSet.ι₀.app k y).2 l).trans
        ((congrArg (fun φ => φ.app k (value L y l)) H.h₀).trans (value_funPost L f y l).symm)
      h₁ := hom_ext_value L fun k y l => (hT k y (SSet.ι₁.app k y).2 l).trans
        ((congrArg (fun φ => φ.app k (value L y l)) H.h₁).trans (value_funPost L g y l).symm)
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- Postcomposition with a weak equivalence of Kan complexes is one. -/
theorem isWeakEquivalence_funPost [SSet.KanComplex X] [SSet.KanComplex X'] {f : X ⟶ X'}
    (hf : IsWeakEquivalence f) : IsWeakEquivalence (funPost L f) := by
  obtain ⟨g, h₁, h₂⟩ := hf.exists_homotopyInverse
  exact isWeakEquivalence_of_homotopyInverse _ (funPost L g)
    (((congrArg HomotopyClass.mk (funPost_comp L f g)).trans (mk_funPost_eq L h₁)).trans
      (congrArg HomotopyClass.mk (funPost_id L)))
    (((congrArg HomotopyClass.mk (funPost_comp L g f)).trans (mk_funPost_eq L h₂)).trans
      (congrArg HomotopyClass.mk (funPost_id L)))

variable (ℓ : 𝟙_ SSet.{0} ⟶ X)

/-- The constant function at the base point. -/
noncomputable abbrev funBase : 𝟙_ SSet.{0} ⟶ funSpace L X :=
  funMap L (toUnit _ ≫ ℓ)

/-- The exchange of the parameter of loops and of functions. -/
noncomputable def exchange (A B C : SSet.{0}) : (A ⊗ B) ⊗ C ⟶ (A ⊗ C) ⊗ B :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- A loop of functions, as a function of two parameters. -/
theorem loopFunctions_boundary :
    (SSet.SymmetricSpectrum.loopLevel (funSpace L X) (funBase L ℓ) ⊗ L) ◁ (∂Δ[1]).ι ≫
      exchange _ L Δ[1] ≫ (loopEval ▷ L) ≫ evalMap L X = toUnit _ ≫ ℓ := by
  ext k ⟨⟨a, l⟩, e, he⟩
  have h := congrArg (fun φ => φ.app k (a, (⟨e, he⟩ :
    ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex) : SSet.{0}).obj k)))
      (SSet.whiskerLeft_boundary_loopEval (L := funSpace L X) (ℓ := funBase L ℓ))
  change value L ((loopEval (ℓ := funBase L ℓ)).app k (a, e)) l = _
  exact (congrArg (fun y => value L y l) h).trans
    (value_funMap L (toUnit _ ≫ ℓ) (A := 𝟙_ SSet.{0}) PUnit.unit l)

/-- A loop of functions as a function with values loops. -/
noncomputable def loopFunctions : SSet.SymmetricSpectrum.loopLevel (funSpace L X) (funBase L ℓ) ⟶
    funSpace L (SSet.SymmetricSpectrum.loopLevel X ℓ) :=
  funMap L (loopLift _ (loopFunctions_boundary L ℓ))

/-- Functions into loops, read as loops of functions, end at the base. -/
theorem functionsLoop_boundary :
    (funSpace L (SSet.SymmetricSpectrum.loopLevel X ℓ)) ◁ (∂Δ[1]).ι ≫
      funMap L (exchange _ Δ[1] L ≫ (evalMap L (SSet.SymmetricSpectrum.loopLevel X ℓ) ▷ Δ[1]) ≫
        loopEval) = toUnit _ ≫ funBase L ℓ := by
  refine hom_ext_value L fun k a l => ?_
  obtain ⟨y, e, he⟩ := a
  refine (value_funMap L _ (A := funSpace L (SSet.SymmetricSpectrum.loopLevel X ℓ) ⊗ Δ[1])
    (y, e) l).trans ?_
  refine (congrArg (fun φ => φ.app k (value L y l, (⟨e, he⟩ :
    ((∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex) : SSet.{0}).obj k)))
      (SSet.whiskerLeft_boundary_loopEval (L := X) (ℓ := ℓ))).trans ?_
  exact (value_funMap L (toUnit _ ≫ ℓ) (A := 𝟙_ SSet.{0}) PUnit.unit l).symm

/-- A function with values loops, as a loop of functions. -/
noncomputable def functionsLoop : funSpace L (SSet.SymmetricSpectrum.loopLevel X ℓ) ⟶
    SSet.SymmetricSpectrum.loopLevel (funSpace L X) (funBase L ℓ) :=
  loopLift _ (functionsLoop_boundary L ℓ)

/-- The value of a loop of functions at a time and a parameter. -/
theorem loopFunctions_apply {k : SimplexCategoryᵒᵖ}
    (a : (SSet.SymmetricSpectrum.loopLevel (funSpace L X) (funBase L ℓ)).obj k) (l : L.obj k)
    (e : (Δ[1] : SSet.{0}).obj k) :
    (loopEval (ℓ := ℓ)).app k (value L ((loopFunctions L ℓ).app k a) l, e) =
      value L ((loopEval (ℓ := funBase L ℓ)).app k (a, e)) l := by
  rw [loopFunctions, value_funMap]
  exact congrArg (fun φ => φ.app k (((a, l), e) : ((_ ⊗ L) ⊗ Δ[1] : SSet.{0}).obj k))
    (whiskerRight_loopLift_loopEval _ (loopFunctions_boundary L ℓ))

/-- The value of a function with values loops, as a loop of functions. -/
theorem functionsLoop_apply {k : SimplexCategoryᵒᵖ}
    (y : (funSpace L (SSet.SymmetricSpectrum.loopLevel X ℓ)).obj k) (l : L.obj k)
    (e : (Δ[1] : SSet.{0}).obj k) :
    value L ((loopEval (ℓ := funBase L ℓ)).app k ((functionsLoop L ℓ).app k y, e)) l =
      (loopEval (ℓ := ℓ)).app k (value L y l, e) := by
  refine (congrArg (fun z => value L z l) (congrArg (fun φ => φ.app k
    ((y, e) : (_ ⊗ Δ[1] : SSet.{0}).obj k))
      (whiskerRight_loopLift_loopEval _ (functionsLoop_boundary L ℓ)))).trans ?_
  exact value_funMap L _ (A := funSpace L (SSet.SymmetricSpectrum.loopLevel X ℓ) ⊗ Δ[1]) (y, e) l

/-- Loops commute with functions. -/
theorem isIso_loopFunctions : IsIso (loopFunctions L ℓ) := by
  refine ⟨functionsLoop L ℓ, ?_, ?_⟩
  · refine loopLevel_hom_ext (hom_ext_value L fun k p l => ?_)
    exact (functionsLoop_apply L ℓ ((loopFunctions L ℓ).app k p.1) l p.2).trans
      (loopFunctions_apply L ℓ p.1 l p.2)
  · refine hom_ext_evalMap L (loopLevel_hom_ext ?_)
    ext k ⟨⟨y, l⟩, e⟩
    exact (loopFunctions_apply L ℓ ((functionsLoop L ℓ).app k y) l e).trans
      (functionsLoop_apply L ℓ y l e)

variable {L}

/-- **The functions to a Kan Ω-spectrum form an Ω-spectrum.** -/
theorem isWeakEquivalence_adjointStructureMap {K : SSet.Spectrum.{0}}
    (hK : ∀ n, SSet.KanComplex (K.X n))
    (hΩ : ∀ n, IsWeakEquivalence (K.adjointStructureMap n)) (n : ℕ) :
    IsWeakEquivalence ((obj L K).adjointStructureMap n) := by
  have := hK n
  have := hK (n + 1)
  have := LoopLevel.kanComplex (K.base (n + 1))
  have := isIso_loopFunctions L (K.base (n + 1))
  have h : (obj L K).adjointStructureMap n ≫ loopFunctions L (K.base (n + 1)) =
      funPost L (K.adjointStructureMap n) := by
    refine hom_ext_evalMap L (loopLevel_hom_ext ?_)
    ext k ⟨⟨y, l⟩, e⟩
    refine (loopFunctions_apply L (K.base (n + 1)) _ l e).trans ?_
    refine (congrArg (fun z => value L z l) (congrArg (fun φ => φ.app k
      ((y, e) : (_ ⊗ Δ[1] : SSet.{0}).obj k))
        (SimplicialStabilisation.adjointStructureMap_eval (obj L K) n))).trans ?_
    refine (value_σ L K n y e l).trans ?_
    refine Eq.trans ?_ (congrArg (fun x => (loopEval (ℓ := K.base (n + 1))).app k (x, e))
      (value_funPost L (K.adjointStructureMap n) y l)).symm
    exact (congrArg (fun φ => φ.app k ((value L y l, e) : (_ ⊗ Δ[1] : SSet.{0}).obj k))
      (SimplicialStabilisation.adjointStructureMap_eval K n)).symm
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_of_isIso (loopFunctions L (K.base (n + 1)))) ?_
  rw [h]
  exact isWeakEquivalence_funPost L (hΩ n)

end CobordismProgram.Cotensor

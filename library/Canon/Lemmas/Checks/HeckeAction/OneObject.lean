import Canon.Lemmas.Checks.HeckeAction.Labels
import Canon.Lemmas.Checks.HeckeAction.Section
import Canon.Lemmas.Checks.HeckeAction.UnitColours

/-!
# One object

Colours act on one object, whatever they are.

## Main results

* `LanglandsStatement.ConstantAction.segal_oneObject`
* `LanglandsStatement.ConstantAction.isUnitalAt_oneObject`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace LanglandsStatement.ConstantAction

open HeckeActionOperad

/-- Factors in which all objects are equivalent may be added to an isomorphism. -/
theorem isEquivalence_lift_of_isIso {X Y Z T : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    [Quasicategory Z] [Quasicategory T] (a : X ⟶ Y) [IsIso a] (b : X ⟶ Z) (c : X ⟶ T)
    (hZ : ∀ {W : SSet.{u}} (f g : W ⟶ Z), AreNaturallyEquivalent f g)
    (hT : ∀ {W : SSet.{u}} (f g : W ⟶ T), AreNaturallyEquivalent f g) :
    IsEquivalence (lift a (lift b c)) := by
  have := quasicategory_tensorObj Z T
  refine ⟨inferInstance, quasicategory_tensorObj Y (Z ⊗ T), fst Y (Z ⊗ T) ≫ inv a, ?_, ?_⟩
  · rw [lift_fst_assoc, IsIso.hom_inv_id]
    exact areNaturallyEquivalent_refl _
  · have h := (areNaturallyEquivalent_refl (fst Y (Z ⊗ T))).prod_lift
      ((hZ ((fst Y (Z ⊗ T) ≫ inv a) ≫ b) (snd Y (Z ⊗ T) ≫ fst Z T)).prod_lift
        (hT ((fst Y (Z ⊗ T) ≫ inv a) ≫ c) (snd Y (Z ⊗ T) ≫ snd Z T)))
    have e₁ : (fst Y (Z ⊗ T) ≫ inv a) ≫ lift a (lift b c) = lift (fst Y (Z ⊗ T))
        (lift ((fst Y (Z ⊗ T) ≫ inv a) ≫ b) ((fst Y (Z ⊗ T) ≫ inv a) ≫ c)) := by simp
    have e₂ : lift (fst Y (Z ⊗ T)) (lift (snd Y (Z ⊗ T) ≫ fst Z T) (snd Y (Z ⊗ T) ≫ snd Z T)) =
        𝟙 _ := by simp
    exact e₁ ▸ e₂ ▸ h

variable {R : SSet.{u + 1}} {qR : R ⟶ nerve FactorisationOperad.{u + 1}}

/-- The colours with one object of the module. -/
abbrev oneObject (qR : R ⟶ nerve FactorisationOperad.{u + 1}) :
    pullback qR (nerveMap algebraPart) ⟶ nerve HeckeActionOperad.{u + 1} :=
  pullback.snd qR (nerveMap algebraPart)

/-- The colours of a tuple with one object determine it. -/
theorem isIso_fibreMapOver_oneObject (v : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    IsIso (fibreMapOver (nerveMap algebraPart) (pullback.fst qR (nerveMap algebraPart))
      pullback.condition v) := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback qR (nerveMap algebraPart.{u + 1})) (s := v) rfl
  have : fibreMapOver (nerveMap algebraPart) (pullback.fst qR (nerveMap algebraPart))
      pullback.condition v = e.hom :=
    (cancel_mono (fibre qR _).ι).1 ((fibreMapOver_ι _ _ _ _).trans he.symm)
  exact this ▸ inferInstance

/-- The objects are the fibre product of the bases. -/
theorem isIsofibration_oneObject (hR : IsCoCartesianFibration qR) :
    InfinityCat.IsIsofibration (pullback.lift (pullback.fst qR (nerveMap algebraPart))
      (oneObject qR) pullback.condition : _ ⟶ pullback qR (nerveMap algebraPart)) := by
  have hp : IsCoCartesianFibration (oneObject qR) :=
    hR.of_isPullback (IsPullback.of_hasPullback _ _)
  have := hp.1
  have : Quasicategory (pullback qR (nerveMap algebraPart.{u + 1})) :=
    quasicategory_of_innerFibration (oneObject qR)
  rw [pullback.lift_fst_snd]
  exact ⟨inferInstance, inferInstance, inferInstance, fun _ _ f hf => ⟨_, f, hf, rfl⟩⟩

/-- In the fibre over an empty tuple of monoidal colours there is one object. -/
theorem areNaturallyEquivalent_fibre_empty
    {F : ∀ i : Fin 0, (fibre qR (nerveEquiv.symm (moduleObject.{u + 1} 0).points) : SSet.{u + 1}) ⟶
      fibre qR (nerveEquiv.symm i.elim0)} (hE : IsEquivalence (Pi.lift F))
    {W : SSet.{u + 1}} (f g : W ⟶ fibre qR (nerveEquiv.symm (moduleObject.{u + 1} 0).points)) :
    AreNaturallyEquivalent f g := by
  obtain ⟨_, -, r, h, -⟩ := hE
  have key : ∀ f : W ⟶ fibre qR (nerveEquiv.symm (moduleObject.{u + 1} 0).points),
      AreNaturallyEquivalent f ((f ≫ Pi.lift F) ≫ r) := fun f => by
    have := h.comp_left f
    rwa [Category.comp_id, ← Category.assoc] at this
  have e : f ≫ Pi.lift F = g ≫ Pi.lift F := Pi.hom_ext _ _ fun i => i.elim0
  exact (key f).trans (e ▸ (key g).symm)

/-- Over the module alone there is one object. -/
theorem areNaturallyEquivalent_oneObject
    (h₀ : ∀ {W : SSet.{u + 1}} (f g : W ⟶ fibre qR
      (nerveEquiv.symm (moduleObject.{u + 1} 0).points)), AreNaturallyEquivalent f g)
    {n : ℕ} {W : SSet.{u + 1}}
    (f g : W ⟶ fibre (oneObject qR) (nerveEquiv.symm (moduleObject n))) :
    AreNaturallyEquivalent f g := by
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback qR (nerveMap algebraPart.{u + 1}))
    (s := nerveEquiv.symm (moduleObject n)) (v := nerveEquiv.symm (moduleObject 0).points)
    (ComposableArrows.ext₀ rfl)
  simpa using (h₀ (f ≫ e.hom) (g ≫ e.hom)).comp_right e.inv

/-- The Segal condition for one object follows from that of the colours. -/
theorem segal_oneObject (hR : IsCoCartesianFibration qR)
    (h₀ : ∀ {W : SSet.{u + 1}} (f g : W ⟶ fibre qR
      (nerveEquiv.symm (moduleObject.{u + 1} 0).points)), AreNaturallyEquivalent f g)
    {X : HeckeActionOperad.{u + 1}} {n : ℕ} (f : X ⟶ moduleObject n) :
    ∃ F : (fibre (oneObject qR) (nerveEquiv.symm X) : SSet.{u + 1}) ⟶
        fibre (oneObject qR) (nerveEquiv.symm (moduleObject n)),
      IsAssociatedFunctor (oneObject qR) (nerve.edgeMk f) F ∧ IsEquivalence
        (lift (fibreMapOver (nerveMap algebraPart) (pullback.fst qR (nerveMap algebraPart))
            pullback.condition _)
          (lift (fibreMapOver (nerveMap scalarPart) (oneObject qR ≫ nerveMap scalarPart)
            (Category.comp_id _) (π' := 𝟙 NFin.{u + 1}) _) F)) := by
  have hp : IsCoCartesianFibration (oneObject qR) :=
    hR.of_isPullback (IsPullback.of_hasPullback _ _)
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk f)
  have := hR.1
  have := hp.1
  have := quasicategory_fibre (oneObject qR) (nerveEquiv.symm X)
  have := quasicategory_fibre (oneObject qR) (nerveEquiv.symm (moduleObject n))
  have := quasicategory_fibre qR ((nerveMap algebraPart).app _ (nerveEquiv.symm X))
  have := (isCoCartesianFibration_id NFin.{u + 1}).1
  have := quasicategory_fibre (𝟙 NFin.{u + 1}) ((nerveMap scalarPart).app _ (nerveEquiv.symm X))
  have := isIso_fibreMapOver_oneObject (qR := qR) (nerveEquiv.symm X)
  exact ⟨F, hF, isEquivalence_lift_of_isIso _ _ _ (fun f g =>
    hom_fibre_ext_of_mono (𝟙 NFin.{u + 1}) f g ▸ areNaturallyEquivalent_refl _)
      (areNaturallyEquivalent_oneObject h₀)⟩

/-- On one object all colours act in the same way, so all may be called units. -/
theorem isUnitalAt_oneObject (hR : IsCoCartesianFibration qR)
    (h₀ : ∀ {W : SSet.{u + 1}} (f g : W ⟶ fibre qR
      (nerveEquiv.symm (moduleObject.{u + 1} 0).points)), AreNaturallyEquivalent f g)
    (U : ℕ → R _⦋0⦌ → Prop) : IsUnitalAt (oneObject qR) (pullback.fst _ _) U := by
  intro n v _
  have hp : IsCoCartesianFibration (oneObject qR) :=
    hR.of_isPullback (IsPullback.of_hasPullback _ _)
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (nerve.edgeMk (heckeMap n))
  obtain ⟨F', hF'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp
    (nerve.edgeMk (projectionMap n))
  let D := fibre ((fibre (oneObject qR) (nerveEquiv.symm (heckeObject.{u + 1} n))).ι ≫
    pullback.fst _ _) v
  exact ⟨D.ι ≫ F, D.ι ≫ F', isTransportAlong_of_isAssociatedFunctor hp D.ι hF,
    isTransportAlong_of_isAssociatedFunctor hp D.ι hF', areNaturallyEquivalent_oneObject h₀ _ _⟩

end LanglandsStatement.ConstantAction

end

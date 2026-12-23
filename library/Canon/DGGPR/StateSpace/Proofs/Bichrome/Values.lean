import Canon.DGGPR.Proofs.ClosedInvariant.PartProduct
import Canon.DGGPR.Proofs.Spanning.Setting
import Canon.Lemmas.DGGPR.BlueClosedValue

/-!
# The values of closed cobordisms

A closed admissible decorated cobordism has exactly one value, that of an extension of the
renormalised invariant.

## Main results

* `DGGPR.isClosedValue_iff`: the value of a closed cobordism.
* `DGGPR.value_comp`: the value of a composite.
-/

open scoped Manifold
open CategoryTheory MonoidalCategory BordismB DGGPR.Spanning DGGPR.Universal Set

noncomputable section

universe v

namespace DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- The value of closed cobordisms is multiplicative. -/
theorem value_comp {L : CobordismLaws C} (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (f g : 𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) :
    value hZ.congr (f ≫ g) = value hZ.congr f * value hZ.congr g := by
  induction f using Quotient.inductionOn with | _ M => ?_
  induction g using Quotient.inductionOn with | _ N => ?_
  exact hZ.mul _ _ _ M.2 N.2 (Cob.isGluing_glue M N)

/-- **A closed cobordism has one value**, that of an extension of the invariant. -/
theorem isClosedValue_iff (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (hX : X.IsAdmissible) {z : k} :
    IsBlueClosedValue k θ hF Λ t D (D / dm) X z ↔ z = Z X := by
  have hempty : ∀ Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, IsEmpty Y.toBordismB.carrier → Z Y = (D / dm) ^ Y.weight :=
    fun Y h => by
      have h0 : ClosedInvariant.components Y = ∅ := eq_empty_of_forall_notMem fun U hU =>
        isEmptyElim hU.2.nonempty.choose
      rw [hZ.parts, h0, finprod_mem_empty, mul_one]
  have hparts : ∀ {P Q Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty}, P.IsGluing Q Y → Y.IsAdmissible → P.IsAdmissible ∧ Q.IsAdmissible :=
    fun h hY => by
      obtain ⟨j₁, j₂, h₁, h₂, -⟩ := h.exists_isPart
      exact ⟨h₁.isAdmissible hY, h₂.isAdmissible hY⟩
  constructor
  · intro h
    induction h with
    | empty Y h => exact (hempty Y h).symm
    | connected Y h T hT V z hz =>
      obtain ⟨T', hT', -, hval⟩ := hZ.closed Y hX h
      obtain rfl : T' = T := RibbonGraphB.InManifold.ext_figure (hT'.trans hT.symm)
      exact (hval V z hz).symm
    | union M N Y y z _ _ h hM hN =>
      obtain ⟨hMa, hNa⟩ := hparts h hX
      rw [hM hMa, hN hNa, hZ.mul M N Y hMa hNa h]
  · rintro rfl
    induction X using DecoratedCobordism.induction_on_components with
    | empty Y h =>
      rw [hempty Y h]
      exact .empty Y h
    | connected Y h =>
      obtain ⟨T, hT, hex, hval⟩ := hZ.closed Y hX h
      obtain ⟨e, he, -, hP⟩ := Y.isAdmissible_iff.1 hX h.toNonempty.some
        (disjoint_right.2 fun _ ⟨p, _⟩ => isEmptyElim p)
      obtain ⟨z, hz⟩ := hex e ((congrArg Prod.fst hT).ge he) hP
      rw [hval _ z hz]
      exact .connected Y h T hT _ z hz
    | glue P Q Y h hP hQ =>
      obtain ⟨hPa, hQa⟩ := hparts h hX
      rw [hZ.mul P Q Y hPa hQa h]
      exact .union P Q Y _ _ (hP hPa) (hQ hQa) h

end DGGPR

end

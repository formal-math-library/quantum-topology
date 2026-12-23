import Canon.CobordismGeneral.Values.Proofs.Reverse.Target
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.CapTransfer
import Canon.CobordismProgram.Noncompact.Proofs.HalfDualizable.Pairings

/-!
# Caps in a target read backwards

Reading the last direction backwards leaves the truncation unchanged and exchanges the sides of
adjunctions.  So an object is half dualizable exactly when it has a dual and, in the target read
backwards, a cap.

## Main definitions and results

* `CobordismProgram.Noncompact.truncRevIso`: the truncation of the target read backwards.
* `CobordismProgram.Noncompact.hasCap_revTarget_iff`
* `CobordismProgram.Noncompact.isHalfDualizable_iff_hasCap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismGeneral.Values (revTarget revDirections revMap revMap_self revMap_of_ne
  isSymmetricMonoidalComplete_revTarget)
open CobordismLow.DimensionOne (IsUniversalArrow)

noncomputable section

namespace CobordismProgram.Noncompact

/-- Reversing the last direction fixes the maps of indices with last entry zero. -/
theorem revDirections_map_appendZero {a b : Fin 1 → SimplexCategory} (f : a ⟶ b) :
    (revDirections (1 : Fin 2)).map ((appendZeroFunctor 1 1).map f) =
      (appendZeroFunctor 1 1).map f := by
  refine funext fun i ↦ ?_
  match i with
  | ⟨0, _⟩ => exact revMap_of_ne _ _ (show (0 : Fin 2) ≠ 1 by decide)
  | ⟨1, _⟩ => exact Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The truncation of the target read backwards in the last direction is the truncation. -/
def truncRevIso :
    (revTarget (1 : Fin 2)).obj C ⋙ truncation 1 1 ≅ C ⋙ truncation 1 1 :=
  NatIso.ofComponents
    (fun m ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {K K'} f ↦ by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact congrArg (fun t ↦ (C.obj m).map t.op) (revDirections_map_appendZero f.unop))
    fun g ↦ by
      ext : 2
      exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {C} (hC : IsSymmetricMonoidalComplete C)

/-- **Caps in the target read backwards.**  When reading backwards exchanges the sides of
adjunctions, an object has a cap there exactly when, in the target, a universal arrow over it has
a bending one as right adjoint. -/
theorem hasCap_revTarget_iff
    (hrev : ∀ {a b : hoCat (((revTarget (1 : Fin 2)).obj C ⋙ truncation 1 1).obj (1 : ℕ))}
      (f : a ⟶ b) (g : b ⟶ a),
      AdjHom (hasCompleteCells hC (1 : ℕ))
          ((hoCat.map ((truncRevIso C).hom.app (1 : ℕ))).map g)
          ((hoCat.map ((truncRevIso C).hom.app (1 : ℕ))).map f) ↔
        AdjHom (hasCompleteCells (isSymmetricMonoidalComplete_revTarget 1 hC) (1 : ℕ)) f g)
    (x : hoCat (((revTarget (1 : Fin 2)).obj C ⋙ truncation 1 1).obj (1 : ℕ))) :
    HasCap (isSymmetricMonoidalComplete_revTarget 1 hC) x ↔
      ∃ (T : hoCat ((C ⋙ truncation 1 1).obj (2 : ℕ)))
        (U : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)))
        (c : U ⟶ (foldFunctor (C ⋙ truncation 1 1)).obj T)
        (e : (foldFunctor (C ⋙ truncation 1 1)).obj T ⟶ U),
        Nonempty ((partFunctor (C ⋙ truncation 1 1) 0).obj T ≅
            (hoCat.map ((truncRevIso C).hom.app (1 : ℕ))).obj x) ∧
          (∃ u : hoCat ((C ⋙ truncation 1 1).obj (0 : ℕ)), Nonempty
            (U ≅ (hoCat.map ((C ⋙ truncation 1 1).map (SegalGamma.ofFun (m' := 1) ![]))).obj u)) ∧
          IsUniversalArrow (C ⋙ truncation 1 1) e ∧ IsBendingArrow (C ⋙ truncation 1 1) c ∧
          AdjHom (hasCompleteCells hC (1 : ℕ)) e c := by
  have hK : ∀ m, (hoCat.map ((truncRevIso C).hom.app m)).IsEquivalence := fun m ↦
    HoCatSanity.hoCat.map_isEquivalence_of_isDwyerKanEquivalence
      (hasCompleteCells (isSymmetricMonoidalComplete_revTarget 1 hC) m).segalTrunc
      (hasCompleteCells hC m).segalTrunc _
      (isDwyerKanEquivalence_of_forall_isWeakEquivalence ((truncRevIso C).hom.app m)
        (fun _ ↦ (hC.2 m).2.1 _) (fun _ ↦ (hC.2 m).2.1 _)
        fun _ ↦ isWeakEquivalence_of_isIso _)
  have := hK (0 : ℕ)
  have := hK (1 : ℕ)
  have := hK (2 : ℕ)
  exact (exists_cap_map_iff (truncRevIso C).hom
    (fun f g ↦ AdjHom (hasCompleteCells (isSymmetricMonoidalComplete_revTarget 1 hC) (1 : ℕ)) f g)
    (fun f g ↦ AdjHom (hasCompleteCells hC (1 : ℕ)) g f)
    hrev (fun i j _ _ h ↦ AdjHom.of_iso (hC := hC) h j.symm i.symm rfl rfl) x).symm

/-- **Half dualizability is a cap in the target read backwards**, for an object with a dual, when
adjunctions with fixed ends are those of the homotopy bicategory and reading backwards exchanges
their sides. -/
theorem isHalfDualizable_iff_hasCap
    (hadj : ∀ {a b : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))} (f : a ⟶ b) (g : b ⟶ a),
      IsRightAdjointHom (C.obj (1 : ℕ)) f g ↔ AdjHom (hasCompleteCells hC (1 : ℕ)) f g)
    (hrev : ∀ {a b : hoCat (((revTarget (1 : Fin 2)).obj C ⋙ truncation 1 1).obj (1 : ℕ))}
      (f : a ⟶ b) (g : b ⟶ a),
      AdjHom (hasCompleteCells hC (1 : ℕ))
          ((hoCat.map ((truncRevIso C).hom.app (1 : ℕ))).map g)
          ((hoCat.map ((truncRevIso C).hom.app (1 : ℕ))).map f) ↔
        AdjHom (hasCompleteCells (isSymmetricMonoidalComplete_revTarget 1 hC) (1 : ℕ)) f g)
    (x : (C.obj (1 : ℕ)).Obj) :
    IsHalfDualizable hC x ↔
      CobordismLow.IsDualizable (isSymmetricMonoidal_truncationOne hC.1)
          (toTruncObj (C.obj (1 : ℕ)) x) ∧
        HasCap (isSymmetricMonoidalComplete_revTarget 1 hC)
          (hoCat.mk (toTruncObj (C.obj (1 : ℕ)) x)) := by
  let A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1) := C ⋙ truncation 1 1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  obtain ⟨I⟩ := hoSymmMonoidal_nonempty_comparisons (isSymmetricMonoidal_truncationOne hC.1)
  have hu : (SegalGamma.ofFun (m' := 1) ![] : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) =
      SegalGamma.unitHom (1 : ℕ) := SegalGamma.hom_ext (by decide)
  have hunit : ∀ (U : hoCat (A.obj (1 : ℕ))) (u : hoCat (A.obj (0 : ℕ))),
      ((hoCat.map (A.map (SegalGamma.ofFun (m := 0) (m' := 1) ![]))).obj u ≅ U) →
        Nonempty (U ≅ 𝟙_ _) := fun U u i ↦
    ⟨i.symm ≪≫ eqToIso (by rw [hu]) ≪≫ (I.unitIso.app u).symm⟩
  rw [isHalfDualizable_iff_exactPairing hC, hasCap_revTarget_iff hC hrev]
  simp only [hadj]
  rw [exists_exactPairing_adjHom_iff hC I]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨T, U, e, c, hj, ⟨υ⟩, h⟩
    let u : hoCat (A.obj (0 : ℕ)) := (hoCat.map (A.map (gammaToZero 2))).obj T
    exact ⟨T, U, c, e, hj,
      ⟨u, ⟨υ ≪≫ I.unitIso.app u ≪≫ eqToIso (by rw [hu])⟩⟩, h⟩
  · rintro ⟨T, U, c, e, hj, ⟨u, ⟨i⟩⟩, h⟩
    exact ⟨T, U, e, c, hj, hunit U u i.symm, h⟩

end CobordismProgram.Noncompact

/-
Invertibility of the zigzags of the chosen units and counits.
-/
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.ChosenPairs
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CompositeRestrict
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.CoreLabels
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Snakes

/-!
# The zigzags on labels are invertible

The zigzags of the chosen units and counits commute with the labels of bimodule categories of
functors when these are exchanged with their reversals. When they also fix a point and a copoint
on each side, the core of the argument makes them invertible, so every object has a dual.

* `BraidedDualizability.TensBridge.LabelData.isIso_snakes`: the zigzags are invertible.
* `BraidedDualizability.TensBridge.LabelData.exists_exactPairing_of_exchange`: exact pairings.
* `BraidedDualizability.TensBridge.LabelData.exists_exactPairings_of_exchange`: on both sides.
-/

universe w v u

open CategoryTheory MonoidalCategory PrTensor

namespace BraidedDualizability.TensBridge

variable {k : Type u} [Field k] {H : Type w} [Category.{v} H] [MonoidalCategory H]

namespace LabelData

variable (L : LabelData k H)

/-- The label of the bimodule category of a functor. -/
noncomputable abbrev functorHom {A B : TensCat k} (F : A.carrier ⥤ B.carrier) [F.Monoidal]
    (hF : IsCocontinuousLinear k F) : L.obj A ⟶ L.obj B :=
  L.hom (restrictLeft F hF (BimodCatB.regular B))

/-- The label of the bimodule category of a functor, read backwards. -/
noncomputable abbrev cofunctorHom {A B : TensCat k} (F : A.carrier ⥤ B.carrier) [F.Monoidal]
    (hF : IsCocontinuousLinear k F) : L.obj B ⟶ L.obj A :=
  L.hom (restrictRight F hF (BimodCatB.regular B))

/-- The zigzags of the chosen units and counits are invertible when these exchange every bimodule
category of a functor with its reversal and the zigzags fix a point and a copoint on each side. -/
theorem isIso_snakes
    (hexchange : ∀ (D C : TensCat k) (F : D.carrier ⥤ C.carrier) (_ : F.Monoidal)
      (hF : IsCocontinuousLinear k F),
      L.functorHom F hF ▷ L.obj C.mulOpposite ≫ L.ev C =
          L.obj D ◁ L.cofunctorHom (reverseFunctor F) hF ≫ L.ev D ∧
        L.coev D ≫ L.obj D.mulOpposite ◁ L.functorHom F hF =
          L.coev C ≫ L.cofunctorHom (reverseFunctor F) hF ▷ L.obj C)
    (hfix : ∀ C : TensCat k, ∃ (A : TensCat k) (F : A.carrier ⥤ C.carrier) (_ : F.Monoidal)
      (hF : IsCocontinuousLinear k F) (A' : TensCat k) (F' : A'.carrier ⥤ C.mulOpposite.carrier)
      (_ : F'.Monoidal) (hF' : IsCocontinuousLinear k F'),
      L.functorHom F hF ≫ rightSnake (L.coev C) (L.ev C) = L.functorHom F hF ∧
        rightSnake (L.coev C) (L.ev C) ≫ L.cofunctorHom F hF = L.cofunctorHom F hF ∧
        L.functorHom F' hF' ≫ leftSnake (L.coev C) (L.ev C) = L.functorHom F' hF' ∧
        leftSnake (L.coev C) (L.ev C) ≫ L.cofunctorHom F' hF' = L.cofunctorHom F' hF')
    (C : TensCat k) :
    IsIso (rightSnake (L.coev C) (L.ev C)) ∧ IsIso (leftSnake (L.coev C) (L.ev C)) := by
  choose θ hθ using fun C => L.hom_surjective (leftSnake (L.coev C) (L.ev C))
  have hr : ∀ C, IsIso (rightSnake (L.coev C) (L.ev C)) :=
    L.isIso_of_natural _
      (fun A B F _ hF => rightSnake_natural (hexchange A B F ‹_› hF).1 (hexchange A B F ‹_› hF).2)
      (fun D => by
        obtain ⟨A, F, hm, hF, -, -, -, -, h, -, -, -⟩ := hfix D
        exact ⟨A, F, hm, hF, h⟩)
      (fun D => by
        obtain ⟨A, F, hm, hF, -, -, -, -, -, h, -, -⟩ := hfix D
        exact ⟨A, F, hm, hF, h⟩)
  have hl : ∀ C, IsIso (leftSnake (L.coev C) (L.ev C)) := by
    intro C
    rw [← hθ C]
    have hiso : IsIso (L.hom (reverse (θ C))) := by
      refine L.isIso_of_natural (fun D => L.hom (reverse (θ D))) (fun A B F hm hF => ?_)
        (fun D => ?_) (fun D => ?_) C
      · obtain ⟨he, hg⟩ := hexchange A B F hm hF
        have h := (leftSnake_natural he hg)
        rw [← hθ, ← hθ] at h
        exact (L.hom_reverse_comp h).symm
      · obtain ⟨-, -, -, -, A, F, hm, hF, -, -, -, h⟩ := hfix D
        refine ⟨A.mulOpposite, reverseFunctor F, reverseMonoidal F, hF, ?_⟩
        rw [← hθ] at h
        obtain ⟨c⟩ := nonempty_composite_restrictRight_regular F hF (θ D)
        obtain ⟨c'⟩ := nonempty_composite_reverse c
        exact (L.hom_composite c').symm.trans
          (L.hom_reverse_congr ((L.hom_composite c).trans h))
      · obtain ⟨-, -, -, -, A, F, hm, hF, -, -, h, -⟩ := hfix D
        refine ⟨A.mulOpposite, reverseFunctor F, reverseMonoidal F, hF, ?_⟩
        rw [← hθ] at h
        obtain ⟨c⟩ := nonempty_composite_restrictLeft_regular (F := F) (hF := hF) (θ D)
        obtain ⟨c'⟩ := nonempty_composite_reverse c
        exact (L.hom_composite c').symm.trans
          (L.hom_reverse_congr ((L.hom_composite c).trans h))
    obtain ⟨W, hW⟩ := L.hom_surjective (inv (L.hom (reverse (θ C))))
    have r : ∀ D : TensCat k,
        L.hom (BimodCatB.regular D) ≫ L.hom (BimodCatB.regular D) = 𝟙 (L.obj D) := fun D => by
      rw [L.hom_regular, Category.id_comp]
    have h₁ : L.hom (reverse (θ C)) ≫ L.hom W =
        L.hom (BimodCatB.regular C) ≫ L.hom (BimodCatB.regular C) :=
      ((congrArg (L.hom (reverse (θ C)) ≫ ·) hW).trans (IsIso.hom_inv_id _)).trans (r C).symm
    have h₂ : L.hom W ≫ L.hom (reverse (θ C)) =
        L.hom (BimodCatB.regular C) ≫ L.hom (BimodCatB.regular C) :=
      ((congrArg (· ≫ L.hom (reverse (θ C))) hW).trans (IsIso.inv_hom_id _)).trans (r C).symm
    exact ⟨L.hom (reverse W), (L.hom_reverse_comp h₂).trans (r C.mulOpposite),
      (L.hom_reverse_comp h₁).trans (r C.mulOpposite)⟩
  exact ⟨hr C, hl C⟩

/-- Every object has duals on both sides when the chosen units and counits exchange every bimodule
category of a functor with its reversal and the zigzags fix a point and a copoint on each side. -/
theorem exists_exactPairings_of_exchange
    (hexchange : ∀ (D C : TensCat k) (F : D.carrier ⥤ C.carrier) (_ : F.Monoidal)
      (hF : IsCocontinuousLinear k F),
      L.functorHom F hF ▷ L.obj C.mulOpposite ≫ L.ev C =
          L.obj D ◁ L.cofunctorHom (reverseFunctor F) hF ≫ L.ev D ∧
        L.coev D ≫ L.obj D.mulOpposite ◁ L.functorHom F hF =
          L.coev C ≫ L.cofunctorHom (reverseFunctor F) hF ▷ L.obj C)
    (hfix : ∀ C : TensCat k, ∃ (A : TensCat k) (F : A.carrier ⥤ C.carrier) (_ : F.Monoidal)
      (hF : IsCocontinuousLinear k F) (A' : TensCat k) (F' : A'.carrier ⥤ C.mulOpposite.carrier)
      (_ : F'.Monoidal) (hF' : IsCocontinuousLinear k F'),
      L.functorHom F hF ≫ rightSnake (L.coev C) (L.ev C) = L.functorHom F hF ∧
        rightSnake (L.coev C) (L.ev C) ≫ L.cofunctorHom F hF = L.cofunctorHom F hF ∧
        L.functorHom F' hF' ≫ leftSnake (L.coev C) (L.ev C) = L.functorHom F' hF' ∧
        leftSnake (L.coev C) (L.ev C) ≫ L.cofunctorHom F' hF' = L.cofunctorHom F' hF')
    (x : H) :
    (∃ y, Nonempty (ExactPairing x y)) ∧ ∃ y, Nonempty (ExactPairing y x) := by
  have h := L.isIso_snakes hexchange hfix
  obtain ⟨C, ⟨e⟩⟩ := L.obj_essSurj x
  obtain ⟨p⟩ := nonempty_exactPairing_of_isIso_zigzags (L.coev C.mulOpposite) (L.ev C.mulOpposite)
    (h _).1 (h _).2
  obtain ⟨q⟩ := nonempty_exactPairing_of_isIso_zigzags (L.coev C) (L.ev C) (h _).1 (h _).2
  exact ⟨⟨L.obj C.mulOpposite, ⟨@exactPairingCongrLeft _ _ _ _ _ _ p e.symm⟩⟩,
    ⟨L.obj C.mulOpposite, ⟨@exactPairingCongrRight _ _ _ _ _ _ q e.symm⟩⟩⟩

/-- Every object has a dual when the chosen units and counits exchange every bimodule category
of a functor with its reversal and the zigzags fix a point and a copoint on each side. -/
theorem exists_exactPairing_of_exchange
    (hexchange : ∀ (D C : TensCat k) (F : D.carrier ⥤ C.carrier) (_ : F.Monoidal)
      (hF : IsCocontinuousLinear k F),
      L.functorHom F hF ▷ L.obj C.mulOpposite ≫ L.ev C =
          L.obj D ◁ L.cofunctorHom (reverseFunctor F) hF ≫ L.ev D ∧
        L.coev D ≫ L.obj D.mulOpposite ◁ L.functorHom F hF =
          L.coev C ≫ L.cofunctorHom (reverseFunctor F) hF ▷ L.obj C)
    (hfix : ∀ C : TensCat k, ∃ (A : TensCat k) (F : A.carrier ⥤ C.carrier) (_ : F.Monoidal)
      (hF : IsCocontinuousLinear k F) (A' : TensCat k) (F' : A'.carrier ⥤ C.mulOpposite.carrier)
      (_ : F'.Monoidal) (hF' : IsCocontinuousLinear k F'),
      L.functorHom F hF ≫ rightSnake (L.coev C) (L.ev C) = L.functorHom F hF ∧
        rightSnake (L.coev C) (L.ev C) ≫ L.cofunctorHom F hF = L.cofunctorHom F hF ∧
        L.functorHom F' hF' ≫ leftSnake (L.coev C) (L.ev C) = L.functorHom F' hF' ∧
        leftSnake (L.coev C) (L.ev C) ≫ L.cofunctorHom F' hF' = L.cofunctorHom F' hF')
    (x : H) : ∃ y, Nonempty (ExactPairing x y) :=
  (L.exists_exactPairings_of_exchange hexchange hfix x).1

end LabelData

end BraidedDualizability.TensBridge

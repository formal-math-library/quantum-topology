import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# Commutation with integer shifts from commutation with the shift by one

A natural isomorphism between the composites of a functor with the shifts by `1` extends in a
unique way to a compatibility with all shifts by integers.

## Main results

* `CategoryTheory.Functor.CommShift.ofOne`: the compatibility with the shifts.
* `CategoryTheory.Functor.CommShift.ofOne_commShiftIso_one`: at `1` it is the given isomorphism.
-/

namespace CategoryTheory.Functor.CommShift

open Category

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] {F : C ⥤ D}
  (e : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ))

/-- Composing with the given isomorphism is injective. -/
theorem isoAdd'_right_injective {n m : ℤ} (h : n + 1 = m) :
    Function.Injective (isoAdd' h · e) := fun x y hxy => by
  ext X
  apply (shiftFunctor D (1 : ℤ)).map_injective
  have := congrArg (fun z => z.hom.app X) hxy
  simpa [isoAdd'_hom_app, cancel_epi, cancel_mono] using this

/-- Composing with the given isomorphism is surjective. -/
theorem isoAdd'_right_surjective {n m : ℤ} (h : n + 1 = m) :
    Function.Surjective (isoAdd' h · e) := fun y => by
  let f (X : C) : F.obj (X⟦n⟧) ≅ (F.obj X)⟦n⟧ := (shiftFunctor D (1 : ℤ)).preimageIso
    ((e.app _).symm ≪≫ (F.mapIso ((shiftFunctorAdd' C n 1 m h).app X)).symm ≪≫ y.app X ≪≫
      (shiftFunctorAdd' D n 1 m h).app (F.obj X))
  refine ⟨NatIso.ofComponents f fun {X Y} g => (shiftFunctor D (1 : ℤ)).map_injective ?_, ?_⟩
  · have h₁ := e.inv.naturality (g⟦n⟧' )
    have h₂ := (shiftFunctorAdd' C n 1 m h).inv.naturality g
    have h₃ := y.hom.naturality g
    have h₄ := (shiftFunctorAdd' D n 1 m h).hom.naturality (F.map g)
    dsimp at h₁ h₂ h₃ h₄
    simp only [f, Functor.map_comp, preimageIso_hom, map_preimage, Iso.trans_hom, Iso.symm_hom,
      Iso.app_hom, Iso.app_inv, mapIso_inv, assoc]
    dsimp
    rw [reassoc_of% h₁, ← F.map_comp_assoc, h₂, F.map_comp_assoc, reassoc_of% h₃, h₄]
  · ext X
    simp [f, isoAdd'_hom_app, ← F.map_comp_assoc]

/-- The commutation isomorphisms at all integers. -/
noncomputable def ofOneIso : ∀ n : ℤ, shiftFunctor C n ⋙ F ≅ F ⋙ shiftFunctor D n
  | .ofNat k => Nat.rec (motive := fun k : ℕ => shiftFunctor C (k : ℤ) ⋙ F ≅
      F ⋙ shiftFunctor D (k : ℤ)) (isoZero F ℤ)
      (fun k x => isoAdd' (show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega) x e) k
  | .negSucc k => Nat.rec (motive := fun k : ℕ => shiftFunctor C (Int.negSucc k) ⋙ F ≅
      F ⋙ shiftFunctor D (Int.negSucc k))
      (Classical.choose (isoAdd'_right_surjective e (show Int.negSucc 0 + 1 = 0 by omega)
        (isoZero F ℤ)))
      (fun k x => Classical.choose (isoAdd'_right_surjective e
        (show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega) x)) k

/-- The commutation isomorphisms grow by composition with the given one. -/
theorem isoAdd'_ofOneIso : ∀ (n m : ℤ) (h : n + 1 = m), isoAdd' h (ofOneIso e n) e = ofOneIso e m
  | .ofNat _, _, rfl => rfl
  | .negSucc 0, _, rfl => Classical.choose_spec (isoAdd'_right_surjective e
      (show Int.negSucc 0 + 1 = 0 by omega) (isoZero F ℤ))
  | .negSucc (k + 1), _, rfl => Classical.choose_spec (isoAdd'_right_surjective e
      (show Int.negSucc (k + 1) + 1 = Int.negSucc k by omega) (ofOneIso e (Int.negSucc k)))

/-- The commutation isomorphisms are additive. -/
theorem ofOneIso_add (b : ℤ) : ∀ (a c : ℤ) (h : a + b = c),
    ofOneIso e c = isoAdd' h (ofOneIso e a) (ofOneIso e b) := by
  induction b using Int.induction_on with
  | zero =>
    intro a c h
    obtain rfl : a = c := by omega
    exact (isoAdd'_isoZero _).symm
  | succ b ih =>
    intro a c h
    rw [← isoAdd'_ofOneIso e (a + b) c (by omega), ih a _ rfl,
      ← isoAdd'_ofOneIso e (b : ℤ) _ rfl]
    exact isoAdd'_assoc _ _ _ rfl rfl (by omega)
  | pred b ih =>
    intro a c h
    refine isoAdd'_right_injective e (rfl : c + 1 = c + 1) ?_
    change isoAdd' rfl (ofOneIso e c) e = isoAdd' rfl (isoAdd' h _ _) e
    rw [isoAdd'_ofOneIso e c _ rfl, ih a (c + 1) (by omega),
      ← isoAdd'_ofOneIso e (-(b : ℤ) - 1) (-(b : ℤ)) (by omega)]
    exact (isoAdd'_assoc _ _ _ h (show (-(b : ℤ) - 1) + 1 = -b by omega) (by omega)).symm

/-- A functor commuting with the shift by `1` commutes with all shifts by integers. -/
@[instance_reducible]
noncomputable def ofOne : F.CommShift ℤ where
  commShiftIso := ofOneIso e
  commShiftIso_zero := rfl
  commShiftIso_add a b := ofOneIso_add e b a _ rfl

/-- The extension is the given isomorphism at `1`. -/
theorem ofOne_commShiftIso_one :
    letI := ofOne e
    F.commShiftIso (1 : ℤ) = e :=
  let _ := ofOne e
  show isoAdd' (zero_add 1) (isoZero F ℤ) e = e from isoZero_isoAdd'_ e

end CategoryTheory.Functor.CommShift

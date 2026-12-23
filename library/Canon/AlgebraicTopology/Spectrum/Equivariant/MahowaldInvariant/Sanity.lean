import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Euler
import Canon.Lemmas.ComplementaryLemmas.EquivariantStems.Functors

namespace ComplementaryLemmas.EquivariantStems

open CategoryTheory MonoidalCategory

/-- Regrading does not change the smash product. -/
theorem smashProduct_pullbackShift {D A B : Type*} [Category* D] [AddMonoid A] [AddMonoid B]
    [HasShift D B] [MonoidalCategory D] (φ : A →+ B) (X Y : D) :
    (SmashProduct.monoidalCategory (D := PullbackShift D φ)).tensorObj X Y = X ⊗ Y := rfl

namespace Sphere

/-- The geometric fixed points as a functor that preserves the sphere. -/
noncomputable def geometricFixedPoints : SphereFunctor (R := ℤ × ℤ)
    (D := PullbackShift (Sphere false) (AddMonoidHom.fst ℤ ℤ)) (𝟙_ (Sphere true))
      (𝟙_ (Sphere false)) where
  functor := toPullback fixedFunctor (AddMonoidHom.fst ℤ ℤ)
  additive := inferInstanceAs fixedFunctor.Additive
  monoidal := inferInstanceAs fixedFunctor.Monoidal
  unitIso := isoOfEq rfl

/-- The forgetful functor as a functor that preserves the sphere. -/
noncomputable def underlying : SphereFunctor (R := ℤ × ℤ)
    (D := PullbackShift (Sphere false) (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ))
      (𝟙_ (Sphere true)) (𝟙_ (Sphere false)) where
  functor := toPullback forgetFunctor (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ)
  additive := inferInstanceAs forgetFunctor.Additive
  monoidal := inferInstanceAs forgetFunctor.Monoidal
  unitIso := isoOfEq rfl

lemma pullbackShiftIso_app (φ : ℤ × ℤ →+ ℤ) (a : ℤ × ℤ) (b : ℤ) (h : b = φ a) (X : Sphere false) :
    (pullbackShiftIso (Sphere false) φ a b h).hom.app X = Stem.one false (by
      change X.dim + AddMonoidHom.inl ℤ ℤ (φ a) - (X.dim + AddMonoidHom.inl ℤ ℤ b) = 0
      rw [h, sub_self]) := by
  subst h; rfl

lemma ofPullback_eq (φ : ℤ × ℤ →+ ℤ) {X : Sphere false} {τ : ℤ × ℤ}
    (x : ShiftedGradedEnd (C := PullbackShift (Sphere false) φ) X τ) :
    ShiftedGradedEnd.ofPullback φ x = Stem.cast
      (d := X.dim - (X.dim + AddMonoidHom.inl ℤ ℤ (φ (-τ))))
      (e := X.dim - (X.dim + AddMonoidHom.inl ℤ ℤ (-(φ τ)))) (by rw [map_neg]) x := by
  rw [ShiftedGradedEnd.ofPullback, pullbackShiftIso_app]
  exact Stem.one_comp _ _ _

/-- The Euler class of the sign representation. -/
noncomputable def eulerClass : EquivariantStem (Sphere true) ((0, -1) : ℤ × ℤ) :=
  Stem.mk (d := 0 - (0 + -(0, -1))) (place true 0) isStable_euler

/-- On geometric fixed points the Euler class is the identity of the sphere. -/
theorem geometricFixedPoints_eulerClass : ShiftedGradedEnd.ofPullback _
    (geometricFixedPoints.onStems eulerClass) =
      ShiftedHom.mk₀ _ neg_zero (𝟙 (𝟙_ (Sphere false))) := by
  rw [ofPullback_eq]
  change _ = 𝟙 _ ≫
    (shiftFunctorZero' (Sphere false) (-0 : ℤ) neg_zero).inv.app (𝟙_ (Sphere false))
  rw [shiftZero'_inv]
  refine Stem.mk_congr (F := 1 * (1 * fixed (place true 0)) * 1) (G := 1 * 1) ?_
  rw [fixed_euler]; rfl

/-- The underlying map of the Euler class is null. -/
theorem underlying_eulerClass :
    ShiftedGradedEnd.ofPullback _ (underlying.onStems eulerClass) = 0 := by
  rw [ofPullback_eq]
  have H : Htp false (-1, 0) (1 * (((move ^ (1 : ℤ) : (BasedMap Coordinates Coordinates)ˣ) :
      BasedMap Coordinates Coordinates) * signs (0 * ((0, 1) - (0 + 1, 0) : ℤ × ℤ).1,
        0 * ((0, 1) - (0 + 1, 0) : ℤ × ℤ).2) * place true 0) * 1) 0 := by
    rw [one_mul, mul_one]
    exact (((isStable_move_zpow 1).mul (add_zero _) (isStable_signs _)).refl.mul (by simp)
      htp_euler).trans isStable_zero.refl
  exact (Stem.mk_eq_iff (hF := H.left) (hG := H.right)).2 H

end Sphere

end ComplementaryLemmas.EquivariantStems

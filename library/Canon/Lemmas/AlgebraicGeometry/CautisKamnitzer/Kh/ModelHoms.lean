/-
Objects made by caps have no maps to their shifts down.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.BubblePoint
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ShiftTwistHomology

/-!
# Objects made by caps have no maps to their shifts down

An object without maps to its twists shifted down keeps this property under shifts, twists and the
transform of a cap: the right adjoint of a cap takes the value of the cap at it to an extension of
it by a twist of it two degrees up.  So it holds of all objects made from the point by caps, and
these have no maps between the two ends of a bubble.

## Main definitions and results

* `CautisKamnitzer.HasNoNegativeHom`
* `CautisKamnitzer.HasNoNegativeHom.eq_zero`
* `CautisKamnitzer.HasNoNegativeHom.capTransform`
-/

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram
open DerivedCategory (homologyFunctor singleFunctor)

noncomputable section

namespace CautisKamnitzer

section General

variable {P : Type} [Preorder P] {D : GradedRingDiagram P} {X Y : DerivedCategory D.Modules}

/-- No maps to the twists of the object shifted down. -/
def HasNoNegativeHom (X : DerivedCategory D.Modules) : Prop :=
  ∀ k m : ℤ, k < 0 → ∀ u : X ⟶ (D.shiftTwist k m).obj X, u = 0

/-- A shift and a twist undone. -/
def shiftTwistCancelIso (s t : ℤ) (X : DerivedCategory D.Modules) :
    (D.shiftTwist (-s) (-t)).obj ((D.shiftTwist s t).obj X) ≅ X :=
  ((D.shiftTwistAddIso (add_neg_cancel s) (add_neg_cancel t)).app X) ≪≫
    D.shiftTwistZeroIso.app X

theorem HasNoNegativeHom.of_iso (h : HasNoNegativeHom X) (e : X ≅ Y) : HasNoNegativeHom Y := by
  intro k m hk u
  have h0 := h k m hk (e.hom ≫ u ≫ (D.shiftTwist k m).map e.inv)
  rw [← cancel_epi e.hom, ← cancel_mono ((D.shiftTwist k m).map e.inv)]
  simpa using h0

/-- No maps between two shifts and twists, the second lower. -/
theorem HasNoNegativeHom.eq_zero (h : HasNoNegativeHom X) {s t s' t' : ℤ} (hs : s' < s)
    (u : (D.shiftTwist s t).obj X ⟶ (D.shiftTwist s' t').obj X) : u = 0 := by
  let T := D.shiftTwist (-s) (-t)
  let a := shiftTwistCancelIso s t X
  let b : T.obj ((D.shiftTwist s' t').obj X) ≅ (D.shiftTwist (s' + -s) (t' + -t)).obj X :=
    (D.shiftTwistAddIso rfl rfl).app X
  have h0 := h _ _ (show s' + -s < 0 by omega) (a.inv ≫ T.map u ≫ b.hom)
  refine T.map_injective ?_
  rw [T.map_zero, ← cancel_epi a.inv, ← cancel_mono b.hom]
  simpa using h0

/-- Shifts and twists keep the property. -/
theorem HasNoNegativeHom.shiftTwist (h : HasNoNegativeHom X) (s t : ℤ) :
    HasNoNegativeHom ((D.shiftTwist s t).obj X) := fun k m hk u => by
  let b := (D.shiftTwistAddIso (show s + k = _ from rfl) (show t + m = _ from rfl)).app X
  rw [← cancel_mono b.hom, zero_comp]
  exact h.eq_zero (by omega) (u ≫ b.hom)

/-- A sheaf in degree zero has the property. -/
theorem hasNoNegativeHom_single (M : D.Modules) :
    HasNoNegativeHom ((singleFunctor D.Modules 0).obj M) := fun k m hk u => by
  have hle : ((singleFunctor D.Modules 0).obj M).IsLE 0 := inferInstance
  have hge : ((D.shiftTwist k m).obj ((singleFunctor D.Modules 0).obj M)).IsGE (-k) :=
    (DerivedCategory.isGE_iff _ _).2 fun j hj => isZero_homology_shiftTwist rfl
      (DerivedCategory.isZero_of_isGE _ 0 (k + j) (by omega))
  exact DerivedCategory.TStructure.t.zero u 0 (-k) (by omega)

end General

variable {w : Fin 2 → ℤ} {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (i : Fin (n + 1))

attribute [local instance] wordOrder

/-- **The transform of a cap keeps the property.** -/
theorem HasNoNegativeHom.capTransform {X : DerivedCategory (chartDiagram hn' 2 w).Modules}
    (h : HasNoNegativeHom X) (hX : isBoundedCoherent _ X) :
    HasNoNegativeHom ((CautisKamnitzer.capTransform w hn' hn i).obj X) := by
  intro k m hk u
  obtain ⟨η, hη⟩ := exists_map_injective_capTransform w hn' hn i hX
  obtain ⟨η₀, g, δ, hT⟩ := exists_distTriang_rightAdjointTransform w hn' hn i hX
  let R := rightAdjointTransform w hn hn' i
  let Y := (CautisKamnitzer.capTransform w hn' hn i).obj X
  let T := (chartDiagram hn' 2 w).shiftTwist (-k) (-m)
  -- no maps from a shift up of `X` into the transform of the composite at `X`
  have hY : ∀ v : T.obj X ⟶ R.obj Y, v = 0 := by
    intro v
    obtain ⟨v', hv'⟩ := Triangle.coyoneda_exact₂ _ hT v
      (h.eq_zero (show (-2 : ℤ) < -k by omega) _)
    let e₁ := ((chartDiagram hn' 2 w).shiftTwistZeroIso.app X).symm
    have h0 : v' = 0 := (cancel_mono e₁.hom).1
      ((h.eq_zero (show (0 : ℤ) < -k by omega) _).trans zero_comp.symm)
    rw [hv', h0]
    exact zero_comp
  refine hη _ (isBoundedCoherent_derivedTwist
    (isBoundedCoherent_shift (isBoundedCoherent_capTransform w hn' hn i hX) k) m) u ?_
  let r : R.obj (((chartDiagram hn 2 w).shiftTwist k m).obj Y) ≅
      ((chartDiagram hn' 2 w).shiftTwist k m).obj (R.obj Y) :=
    ((fourierMukaiObjectTwistIso m _ _).app (rightAdjointKernel w hn hn' i)).app _ ≪≫
      ((chartDiagram hn' 2 w).derivedTwist m).mapIso
        (((fourierMukaiObjectShiftIso k _ _).app (rightAdjointKernel w hn hn' i)).app _)
  rw [← cancel_mono r.hom, zero_comp]
  refine T.map_injective ?_
  rw [T.map_zero, ← cancel_mono (shiftTwistCancelIso k m (R.obj Y)).hom, zero_comp]
  exact hY _

end CautisKamnitzer

end

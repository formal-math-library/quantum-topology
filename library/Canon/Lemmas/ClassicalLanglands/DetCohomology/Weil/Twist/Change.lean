import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.GlobalRatio

/-!
# Changes of scalars with the resolutions

The ratio of a map of line bundles changes with the six resolutions by products of their transition
scalars. Quotients of two scalars that change so, for maps with the same target, change so too,
and agree where the sources agree.

## Main definitions

* `DetCohomology.Weil.TwistedResolutions`: resolutions of the three complexes of a line bundle.
* `DetCohomology.Weil.Resolutions.IsChange`.

## Main statements

* `DetCohomology.Weil.isChange_div`, `DetCohomology.Weil.cross_eq`.
-/

universe u

namespace DetCohomology.Weil

variable {R : Type u} [CommRing R] {P : Type u} [CommRing P] [Algebra R P] {r : ℕ}
  {Q : Charts R P} {E : Bundle Q r}

/-- Resolutions of the three complexes of a line bundle. -/
structure TwistedResolutions (M : Twisted E) where
  /-- The resolution of `E ⊗ M`. -/
  X : Res M.dX
  /-- The resolution of `M`. -/
  Y : Res M.dY
  /-- The resolution of `det E ⊗ M`. -/
  Z : Res M.dZ

/-- The sources of `A` with targets `B`. -/
@[reducible] def Resolutions.withTarget {L₁ L₂ M : Twisted E} (A : MapResolutions L₁ L₂)
    (B : TwistedResolutions M) : MapResolutions L₁ M :=
  ⟨A.aE, B.X, A.aL, B.Y, A.aK, B.Z⟩

/-- The targets of `A` as sources with targets `B`. -/
@[reducible] def Resolutions.targetTo {L₁ L₂ M : Twisted E} (A : MapResolutions L₁ L₂)
    (B : TwistedResolutions M) : MapResolutions L₂ M :=
  ⟨A.bE, B.X, A.bL, B.Y, A.bK, B.Z⟩

/-- The targets of resolutions. -/
@[reducible] def Resolutions.target {L₁ L₂ : Twisted E} (A : MapResolutions L₁ L₂) :
    TwistedResolutions L₂ :=
  ⟨A.bE, A.bL, A.bK⟩

/-- The sources of resolutions. -/
@[reducible] def Resolutions.source {L₁ L₂ : Twisted E} (A : MapResolutions L₁ L₂) :
    TwistedResolutions L₁ :=
  ⟨A.aE, A.aL, A.aK⟩

/-- Two scalars at resolutions differ as the ratios of a map at them do. -/
def Resolutions.IsChange {L₁ L₂ : Twisted E} (A A' : MapResolutions L₁ L₂) (w w' : R) : Prop :=
  w * ((transition A.aL A'.aL * transition A'.bL A.bL) ^ r *
      (transition A.aK A'.aK * transition A'.bK A.bK)) =
    w' * ((transition A.aE A'.aE * transition A'.bE A.bE) *
      (transition A.aL A'.aL * transition A'.bL A.bL))

/-- Quotients of scalars that change with resolutions agree where the sources and targets do. -/
theorem cross_eq {L₁ L₂ M : Twisted E} {A A' : MapResolutions L₁ M} {D D' : MapResolutions L₂ M}
    {c c' w w' : R} (hc : A.IsChange A' c c') (hw : D.IsChange D' w w')
    (hAE : transition A.aE A'.aE = 1) (hAL : transition A.aL A'.aL = 1)
    (hAK : transition A.aK A'.aK = 1) (hDE : transition D.aE D'.aE = 1)
    (hDL : transition D.aL D'.aL = 1) (hDK : transition D.aK D'.aK = 1) (hE : A.bE = D.bE)
    (hE' : A'.bE = D'.bE) (hL : A.bL = D.bL) (hL' : A'.bL = D'.bL) (hK : A.bK = D.bK)
    (hK' : A'.bK = D'.bK) : c * w' = c' * w := by
  rw [Resolutions.IsChange, hAE, hAL, hAK, hE, hE', hL, hL', hK, hK', one_mul, one_mul,
    one_mul] at hc
  rw [Resolutions.IsChange, hDE, hDL, hDK, one_mul, one_mul, one_mul] at hw
  have hX : IsUnit ((transition D'.bL D.bL) ^ r * transition D'.bK D.bK) :=
    ((isUnit_transition _ _).pow r).mul (isUnit_transition _ _)
  refine hX.mul_right_cancel ?_
  linear_combination w' * hc - c' * hw

/-- Quotients of scalars that change with resolutions change as such scalars do. -/
theorem isChange_div {L₁ L₂ M : Twisted E} {A A' : MapResolutions L₁ L₂} {B : TwistedResolutions M}
    {θ θ' c c' w w' : R} (hc : (A.withTarget B).IsChange (A'.withTarget B) c c')
    (hw : (A.targetTo B).IsChange (A'.targetTo B) w w') (hwu : IsUnit w) (e : θ * w = c)
    (e' : θ' * w' = c') : A.IsChange A' θ θ' := by
  simp only [Resolutions.IsChange, transition_self, mul_one] at hc hw
  have h₁ : ∀ {M₀ M₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [Module R M₀] [Module R M₁]
      {d : M₀ →ₗ[R] M₁} (x y : Res d), transition x y * transition y x = 1 := fun x y ↦ by
    rw [transition_mul, transition_self]
  have hE := h₁ A.bE A'.bE
  have hL := h₁ A.bL A'.bL
  have hLr : transition A.bL A'.bL ^ r * transition A'.bL A.bL ^ r = 1 := by
    rw [← mul_pow, hL, one_pow]
  have hK := h₁ A.bK A'.bK
  have ew : w' * (transition A'.bL A.bL ^ r * transition A'.bK A.bK) =
      w * (transition A'.bE A.bE * transition A'.bL A.bL) := by
    linear_combination
      -(transition A'.bE A.bE * transition A'.bL A.bL *
          (transition A'.bL A.bL ^ r * transition A'.bK A.bK)) * hw -
        w' * (transition A'.bL A.bL ^ r * transition A'.bK A.bK) *
          (transition A.bE A'.bE * transition A'.bE A.bE) * hL -
        w' * (transition A'.bL A.bL ^ r * transition A'.bK A.bK) * hE +
        w * (transition A'.bE A.bE * transition A'.bL A.bL) *
          (transition A.bK A'.bK * transition A'.bK A.bK) * hLr +
        w * (transition A'.bE A.bE * transition A'.bL A.bL) * hK
  rw [Resolutions.IsChange]
  refine hwu.mul_right_cancel ?_
  subst e e'
  simp only [mul_pow] at hc ⊢
  linear_combination (transition A'.bL A.bL ^ r * transition A'.bK A.bK) * hc +
    θ' * (transition A.aE A'.aE * transition A.aL A'.aL) * ew

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {Q' : Charts S P'} {h : Q.Hom S Q'} {E' : Bundle Q' r}
  {g : Bundle.Hom h E E'}

/-- Changes of resolutions after a change of base are the images of changes over the base. -/
theorem isChange_of_baseChange {L₁ L₂ : Twisted E} {L₁' L₂' : Twisted E'}
    {A A' : MapResolutions L₁ L₂} (m₁ : Twisted.Hom g L₁ L₁') (m₂ : Twisted.Hom g L₂ L₂')
    {θ θ' : R}
    (h : (A.baseChange m₁ m₂).IsChange (A'.baseChange m₁ m₂) (algebraMap R S θ)
      (algebraMap R S θ')) :
    algebraMap R S (θ * ((transition A.aL A'.aL * transition A'.bL A.bL) ^ r *
        (transition A.aK A'.aK * transition A'.bK A.bK))) =
      algebraMap R S (θ' * ((transition A.aE A'.aE * transition A'.bE A.bE) *
        (transition A.aL A'.aL * transition A'.bL A.bL))) := by
  simp only [Resolutions.IsChange, Map.IsRatio.transition_resX, Map.IsRatio.transition_resY,
    Map.IsRatio.transition_resZ] at h
  simpa only [map_mul, map_pow] using h

end DetCohomology.Weil

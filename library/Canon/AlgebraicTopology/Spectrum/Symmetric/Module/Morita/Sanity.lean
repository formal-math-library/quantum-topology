import Canon.AlgebraicTopology.Spectrum.Symmetric.Module.Morita
import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum

open CategoryTheory Opposite OnePoint Topology SymmetricRingSpectrum

namespace SymmetricSpectrum.MoritaSanity

/-- The point spectrum `∗`, every level a point. -/
def point : SymmetricSpectrum.{0} where
  X _ := PUnit
  cg _ := inferInstance
  wh _ _ _ := isClosed_discrete _
  base _ := PUnit.unit
  act _ := 1
  act_base _ _ := rfl
  σ _ _ _ := PUnit.unit
  kcont_σ _ := continuous_const.continuousGeneratedBy
  σ_base _ _ := rfl
  σ_infty _ _ := rfl
  equivariant _ _ _ _ _ _ := rfl

/-- The zero ring spectrum, every level a point. -/
def zeroRing : SymmetricRingSpectrum.{0} where
  R _ := PUnit
  cg _ := inferInstance
  wh _ _ _ := isClosed_discrete _
  base _ := PUnit.unit
  act _ := 1
  act_base _ _ := rfl
  μ _ _ _ _ _ _ := PUnit.unit
  kcont_μ _ _ _ _ := continuous_const.continuousGeneratedBy
  μ_base_left _ _ _ _ _ := rfl
  μ_base_right _ _ _ _ _ := rfl
  μ_equivariant _ _ _ _ _ _ _ _ := rfl
  ι₀ := ContinuousMap.const _ PUnit.unit
  ι₁ := ContinuousMap.const _ PUnit.unit
  ι₀_infty := rfl
  ι₁_infty := rfl
  μ_assoc _ _ _ _ _ _ := rfl
  μ_unit_left _ _ := rfl
  μ_unit_right _ _ := rfl
  μ_central _ _ _ := rfl

/-- The unique ring map into the zero ring spectrum. -/
def toZeroRing (R : SymmetricRingSpectrum.{0}) : R ⟶ zeroRing :=
  (⟨fun _ => ContinuousMap.const _ PUnit.unit, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩ : R.Hom zeroRing)

/-- Ring maps into the zero ring spectrum are unique. -/
theorem hom_zeroRing_subsingleton (R : SymmetricRingSpectrum.{0}) :
    Subsingleton (R ⟶ zeroRing) :=
  ⟨fun _ _ => SymmetricRingSpectrum.Hom.ext
    (funext fun _ => ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)⟩

/-- A ring `R` acting on its own underlying spectrum from the left, by `µ`. -/
def selfAction (R : SymmetricRingSpectrum.{0}) : LeftAction R (forgetToSpectrum.obj R) where
  a := R.μ
  kcont_a := R.kcont_μ
  a_base_left := R.μ_base_left
  a_base_right := R.μ_base_right
  a_equivariant := R.μ_equivariant
  a_assoc := R.μ_assoc
  a_unit := R.μ_unit_left
  a_σ := R.μ_central

/-- The unique left action of a ring on the point spectrum. -/
def pointAction (R : SymmetricRingSpectrum.{0}) : LeftAction R point where
  a _ _ _ _ _ _ := PUnit.unit
  kcont_a _ _ _ _ := continuous_const.continuousGeneratedBy
  a_base_left _ _ _ _ _ := rfl
  a_base_right _ _ _ _ _ := rfl
  a_equivariant _ _ _ _ _ _ _ _ := rfl
  a_assoc _ _ _ _ _ _ := rfl
  a_unit _ _ := rfl
  a_σ _ _ _ := rfl

/-- Left actions on the point spectrum are unique. -/
theorem leftAction_point_subsingleton (R : SymmetricRingSpectrum.{0}) :
    Subsingleton (LeftAction R point) :=
  ⟨fun A B => LeftAction.ext (by
    funext n m k h x z
    exact Subsingleton.elim (α := PUnit) _ _)⟩

/-- The zero ring spectrum represents the left actions on the point spectrum. -/
def pointRepresentableBy : (leftActions point).RepresentableBy zeroRing where
  homEquiv {R} :=
    { toFun := fun _ => pointAction R
      invFun := fun _ => toZeroRing R
      left_inv := fun _ => (hom_zeroRing_subsingleton R).elim _ _
      right_inv := fun _ => (leftAction_point_subsingleton R).elim _ _ }
  homEquiv_comp {R _} _ _ := (leftAction_point_subsingleton R).elim _ _

instance : (leftActions point).IsRepresentable :=
  pointRepresentableBy.isRepresentable

/-- Every ring spectrum `R` is a left module over itself, by `µ`: the left-action laws are the
ring laws, the restriction law along `ι₁` being the centrality of `ι₁`. -/
theorem nonempty_leftAction_self (R : SymmetricRingSpectrum.{0}) :
    Nonempty (LeftAction R (forgetToSpectrum.obj R)) :=
  ⟨⟨R.μ, R.kcont_μ, R.μ_base_left, R.μ_base_right, R.μ_equivariant, R.μ_assoc, R.μ_unit_left,
    R.μ_central⟩⟩

/-- The sphere ring spectrum `𝕊` acts on its own underlying spectrum from the left. -/
theorem nonempty_leftAction_sphere_self :
    Nonempty (LeftAction SymmetricRingSpectrum.sphereSpectrum
      (forgetToSpectrum.obj SymmetricRingSpectrum.sphereSpectrum)) :=
  nonempty_leftAction_self _

/-- The constant map to the basepoint is not a left action of `𝕊` on its underlying spectrum:
the unit `ι₀` must act as the identity on `S⁰`, whose non-base point is not the basepoint. -/
theorem not_const_leftAction_sphere :
    ¬ ∃ A : LeftAction SymmetricRingSpectrum.sphereSpectrum
        (forgetToSpectrum.obj SymmetricRingSpectrum.sphereSpectrum),
      ∀ n m k h x z, A.a n m k h x z = (forgetToSpectrum.obj _).base k := by
  rintro ⟨A, hA⟩
  have h1 := A.a_unit 0 (SymmetricRingSpectrum.sphereSpectrum.ι₀ ((0 : Fin 0 → ℝ) : sphere 0))
  exact OnePoint.infty_ne_coe _ ((hA _ _ _ _ _ _).symm.trans h1)

/-- Restricting `𝕊`'s action on itself along the identity: `ι₁(t) · 1 = ι₁(t)` in level `1`. -/
theorem comap_id_selfAction_unit (t : sphere 1) :
    ((selfAction SymmetricRingSpectrum.sphereSpectrum).comap (𝟙 _)).a 1 0 1 rfl
        (SymmetricRingSpectrum.sphereSpectrum.ι₁ t)
        (SymmetricRingSpectrum.sphereSpectrum.ι₀ ((0 : Fin 0 → ℝ) : sphere 0)) =
      SymmetricRingSpectrum.sphereSpectrum.ι₁ t :=
  SymmetricRingSpectrum.sphereSpectrum.μ_unit_right 1 _

/-- `𝕊` acts on the point spectrum in exactly one way. -/
theorem leftActions_point_sphere :
    Subsingleton ((leftActions point).obj (op SymmetricRingSpectrum.sphereSpectrum)) ∧
      Nonempty ((leftActions point).obj (op SymmetricRingSpectrum.sphereSpectrum)) :=
  ⟨leftAction_point_subsingleton _, ⟨pointAction _⟩⟩

/-- The universal property of `End(X)`: ring maps `R → End(X)` are the left `R`-actions on `X`. -/
theorem nonempty_hom_endomorphismRingSpectrum_equiv (X : SymmetricSpectrum.{0})
    [(leftActions X).IsRepresentable] (R : SymmetricRingSpectrum.{0}) :
    Nonempty ((R ⟶ X.endomorphismRingSpectrum) ≃ LeftAction R X) :=
  ⟨(leftActions X).representableBy.homEquiv⟩

/-- `End(∗) = Hom(∗, ∗)` has every level a point. -/
theorem endomorphismRingSpectrum_point_level (n : ℕ) :
    Subsingleton (point.endomorphismRingSpectrum.R n) := by
  let e : zeroRing ≅ point.endomorphismRingSpectrum :=
    pointRepresentableBy.uniqueUpToIso (leftActions point).representableBy
  refine ⟨fun x y => ?_⟩
  have hx : e.hom.f n (e.inv.f n x) = x := congrArg (fun φ => (Hom.f φ n) x) e.inv_hom_id
  have hy : e.hom.f n (e.inv.f n y) = y := congrArg (fun φ => (Hom.f φ n) y) e.inv_hom_id
  rw [← hx, ← hy]
  exact congrArg (e.hom.f n) (Subsingleton.elim (α := PUnit) _ _)

end SymmetricSpectrum.MoritaSanity

import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Tate
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.LinearCompletion
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.SpecOver

/-!
# The affine pieces of the Tate curve over Eilenberg–MacLane spectra

For a commutative ring `A` the completions of the monoid algebras `A[σ∨]` of the cones `σ` of the
Tate fan give the affine pieces of the Tate curve over the ring spectrum `HA`.

## Main definitions

* `ComplementaryLemmas.LinearSphereRing.tateStacks`: these pieces.
-/

open CategoryTheory Opposite FurtherNotions AlgebraicGeometry AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas

open SpectralScheme CompletedMonoidAlgebra

theorem TateCone.dual_map_parameter {σ τ : TateConeᵒᵖ} (f : σ ⟶ τ) :
    TateCone.dual.map f σ.unop.parameter = τ.unop.parameter :=
  congrArg Multiplicative.ofAdd (Subtype.ext (LinearMap.ext fun _ => rfl))

/-- The monoids `σ∨` with the elements `q`. -/
def TateCone.dualWithElement : TateConeᵒᵖ ⥤ MonoidWithElement :=
  TateCone.dual.toUnder _ (fun σ => CommMonCat.ofHom (powersHom _ σ.unop.parameter)) fun f =>
    CommMonCat.hom_ext (MonoidHom.ext_mnat
      ((congrArg _ (pow_one _)).trans ((dual_map_parameter f).trans (pow_one _).symm)))

theorem TateCone.element_dualWithElement (σ : TateCone) :
    (TateCone.dualWithElement.obj (op σ)).element = σ.parameter :=
  pow_one _

namespace LinearSphereRing

variable (A : Type) [CommRing A]

/-- The ring spectra `H` of the completions of `A[M]` along `q`. -/
abbrev completed : MonoidWithElement ⥤ CommutativeRingSpectrum :=
  CompletedMonoidAlgebra.functor A ⋙ LinearSphereRing.functor

/-- The ring spectrum `H(A⟦q⟧)`. -/
abbrev seriesRing : CommutativeRingSpectrum :=
  (completed A).obj (Under.mk (𝟙 _))

/-- The ring spectra `H` of the completions of `A[M]` along `q`, as ring spectra under
`H(A⟦q⟧)`. -/
def completedUnder : MonoidWithElement ⥤ Under (seriesRing A) :=
  (completed A).toUnder _ (fun M => (completed A).map (Under.mkIdInitial.to M)) fun f =>
    ((completed A).map_comp _ f).symm.trans
      (congrArg (completed A).map (Under.mkIdInitial.hom_ext _ _))

/-- The elements of `M` as points of these ring spectra. -/
def completedPoint (M : MonoidWithElement) : M.right →* strictPoints.obj ((completed A).obj M) :=
  pointsHom (CompletedMonoidAlgebra.ofMonoid A M)

/-- The map from `HA` to these ring spectra. -/
def completedBase (M : MonoidWithElement) : linearSphereRing A ⟶ (completed A).obj M :=
  ringMap (CompletedMonoidAlgebra.ofBase A M)

theorem isCompletedMonoidAlgebra_completed (M : MonoidWithElement) :
    IsCompletedMonoidAlgebra (completedBase A M) (completedPoint A M) M.element :=
  isCompletedMonoidAlgebra _ _ (isAdicComplete_functor A M) exists_dvd_sub_sum fun _ _ h _ =>
    pow_dvd_of_dvd_sum h

theorem map_completedPoint {M N : MonoidWithElement} (f : M ⟶ N) (m : M.right) :
    (strictPoints.map ((completed A).map f)).hom (completedPoint A M m) =
      completedPoint A N (f.right.hom m) :=
  (map_pointsEquiv_symm _ _).trans (congrArg (pointsEquiv _).symm (map_ofMonoid A f m))

/-- The elements of `M` are natural points of these ring spectra. -/
def completedPoints : Under.forget _ ⟶ completed A ⋙ strictPoints where
  app M := ConcreteCategory.ofHom (completedPoint A M)
  naturality _ _ f := CommMonCat.hom_ext (MonoidHom.ext fun m => (map_completedPoint A f m).symm)

theorem completedBase_comp {M N : MonoidWithElement} (f : M ⟶ N) :
    completedBase A M ≫ (completed A).map f = completedBase A N :=
  (LinearSphereRing.functor.map_comp (CommRingCat.ofHom (ofBase A M)) _).symm.trans
    (congrArg LinearSphereRing.functor.map (CommRingCat.hom_ext (RingHom.ext (map_ofBase A f))))

theorem isCompletedMonoidAlgebra_series :
    IsCompletedMonoidAlgebra (completedBase A (Under.mk (𝟙 _)))
      (powersHom _ (completedPoint A (Under.mk (𝟙 _)) (Multiplicative.ofAdd (1 : ℕ))))
      (Multiplicative.ofAdd 1) := by
  have h (χ) (hχ : χ = completedPoint A (Under.mk (𝟙 _))) : IsCompletedMonoidAlgebra
      (completedBase A (Under.mk (𝟙 _))) χ (Multiplicative.ofAdd (1 : ℕ) : Multiplicative ℕ) :=
    hχ ▸ isCompletedMonoidAlgebra_completed A (Under.mk (𝟙 _))
  exact h _ ((powersHom _).apply_symm_apply (completedPoint A (Under.mk (𝟙 _))))

/-- The affine pieces of the Tate curve over the ring spectrum `HA`. -/
def tateStacks : TateStacksOver (linearSphereRing A) where
  ring := seriesRing A
  ofBase := completedBase A (Under.mk (𝟙 _))
  parameter := completedPoint A (Under.mk (𝟙 _)) (Multiplicative.ofAdd (1 : ℕ))
  isCompletedMonoidAlgebra := isCompletedMonoidAlgebra_series A
  chart := (TateCone.dualWithElement ⋙ completedUnder A).rightOp ⋙ specOver (seriesRing A)
  isAffineFor σ := ⟨⟨PUnit.unit, trivial⟩, isAffineOpen_top (Spec _)⟩
  character := Functor.whiskerLeft TateCone.dualWithElement (completedPoints A)
  character_parameter σ :=
    (congrArg (completedPoint A _) (TateCone.element_dualWithElement σ).symm).trans
      ((map_completedPoint A _ _).trans
        (congrArg (completedPoint A _) (mkIdInitial_to_right_element _))).symm
  isCompletedMonoidAlgebra_chart σ := by
    have h := isCompletedMonoidAlgebra_completed A (TateCone.dualWithElement.obj (op σ))
    rw [← completedBase_comp A (Under.mkIdInitial.to _), TateCone.element_dualWithElement] at h
    exact h

end LinearSphereRing

end ComplementaryLemmas

/-
Tests of the box product of orthogonal spectra.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Diagram
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.Coordinates
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.Discontinuous
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.SuspensionProduct

/-!
# Tests for the box product of orthogonal spectra

The maps `X(ℝⁿ) × Y(ℝᵐ) → (X □ Y)(ℝⁿ ⊕ ℝᵐ)` form a natural family, continuous on the products of
compactly generated spaces but not on all products of topological spaces, and they are the universal
one.  The levels of the box product are compactly generated and weak Hausdorff.  The box product of
the suspension spectra of two compactly generated weak Hausdorff spaces is the suspension spectrum
of their product.  In coordinates, the box product is the smash product of
`OrthogonalSpectrum.SmashProduct`.
-/

namespace CoordinateFreeOrthogonalSpectrum.BoxProductSanity

open ComplementaryLemmas.BoxProduct CategoryTheory Topology
open scoped OnePoint

variable {X Y Z : CoordinateFreeOrthogonalSpectrum.{0}}

/-- The points `[Id, x, y]` form a natural family of maps `X(ℝⁿ) × Y(ℝᵐ) → (X □ Y)(ℝⁿ ⊕ ℝᵐ)`,
continuous on the products of compactly generated spaces. -/
theorem boxPairing_natural (n m n' m' : ℕ) :
    (KContinuous.{0} fun p : X.X (real n) × Y.X (real m) => X.boxPairing Y p.1 p.2) ∧
    ∀ (τ : OrthogonalEmbeddingSpace (real n).carrier (real n').carrier)
      (τ' : OrthogonalEmbeddingSpace (real m).carrier (real m').carrier) (x : X.X (real n))
      (y : Y.X (real m)),
      X.boxPairing Y (X.act (real n) (real n') x τ) (Y.act (real m) (real m') y τ') =
        (X.boxProductSpectrum Y).act (realSum n m) (realSum n' m') (X.boxPairing Y x y)
          (τ.lpSum τ') :=
  ⟨(universalPairing X Y).kContinuous_toFun n m, (universalPairing X Y).toFun_act⟩

/-- The universal property of a box product: every family of maps `X(ℝⁿ) × Y(ℝᵐ) → Z(ℝⁿ ⊕ ℝᵐ)` with
these properties comes from a unique morphism `X □ Y ⟶ Z`, if the levels of `Z` are weak
Hausdorff. -/
theorem boxProductSpectrum_universal (hZ : ∀ U, WeakHausdorffSpace.{0} (Z.X U))
    (b : ∀ n m, X.X (real n) → Y.X (real m) → Z.X (realSum n m))
    (hb : ∀ n m, KContinuous.{0} fun p : X.X (real n) × Y.X (real m) => b n m p.1 p.2)
    (hO : ∀ n m n' m' τ τ' x y, b n' m' (X.act (real n) (real n') x τ)
      (Y.act (real m) (real m') y τ') =
        Z.act (realSum n m) (realSum n' m') (b n m x y) (τ.lpSum τ')) :
    ∃! f : X.boxProductSpectrum Y ⟶ Z, ∀ n m (x : X.X (real n)) (y : Y.X (real m)),
      f.f (realSum n m) (X.boxPairing Y x y) = b n m x y :=
  let c : Pairing X Y Z := ⟨b, hb, hO _ _ _ _⟩
  ⟨boxDesc c, fun _ _ => boxDesc_boxPairing c, fun _ hf =>
    boxProduct_hom_ext fun x y => (hf _ _ x y).trans (boxDesc_boxPairing c x y).symm⟩

/-- The levels of a box product are compactly generated and weak Hausdorff. -/
theorem boxProduct_convenient (U : OrthogonalEmbeddingCat.{0}) :
    UCompactlyGeneratedSpace.{0} (X.boxProduct Y U) ∧ WeakHausdorffSpace.{0} (X.boxProduct Y U) :=
  ⟨(X.boxProduct Y U).is_compactly_generated, weakHausdorffSpace_boxProductSpectrum X Y U.as⟩

/-- Let `A` and `B` be compactly generated spaces with the weak Hausdorff product `C` in compactly
generated spaces.  The box product of the suspension spectra of `A` and `B` is that of `C`; the
point `[Id, v ∧ a, w ∧ b]` is `(v, w) ∧ (a, b)`. -/
theorem boxProductSpectrum_suspension {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [IsGeneratedBy KTop.KTest.{0} A] [IsGeneratedBy KTop.KTest.{0} B]
    [IsGeneratedBy KTop.KTest.{0} C] [WeakHausdorffSpace.{0} C] (e : C ≃ A × B)
    (he : Continuous e) (he' : KContinuous.{0} e.symm) :
    ∃ i : (suspension A).boxProductSpectrum (suspension B) ≅ suspension C,
      ∀ n m (v : OnePoint (real n).carrier) (w : OnePoint (real m).carrier) a b,
        i.hom.f (realSum n m) ((suspension A).boxPairing (suspension B) (point v a) (point w b)) =
          point (OnePoint.sphereMul v w) (e.symm (a, b)) :=
  ⟨suspensionIso e he he', fun _ _ => toSuspension_boxPairing e he'⟩

/-- For the suspension spectra of two discrete spaces `A` and `B`, the space `(X □ Y)(U)` is
`S^U ∧ (A × B)₊`. -/
theorem boxProduct_suspension (A B : Type) [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] (U : LinearIsometryEquivCat.{0}) :
    Nonempty ((suspension A).boxProduct (suspension B) ⟨U⟩ ≃ₜ
      SmashProduct (∞ : OnePoint U.carrier) (.inr () : A × B ⊕ Unit)) :=
  let e := discreteIso A B
  ⟨⟨⟨e.hom.f U, e.inv.f U, fun x => congrFun (congrArg (Hom.f · U) e.hom_inv_id) x,
    fun x => congrFun (congrArg (Hom.f · U) e.inv_hom_id) x⟩, e.hom.continuous_f U,
      e.inv.continuous_f U⟩⟩

/-- In coordinates, the box product is a smash product of the coordinatized spectra. -/
theorem boxProductSpectrum_coordinates (X Y : CoordinateFreeOrthogonalSpectrum.{0}) :
    ∃ P : OrthogonalSpectrum.SmashProduct (toOrthogonalSpectrum.obj X) (toOrthogonalSpectrum.obj Y),
      P.spectrum = toOrthogonalSpectrum.obj (X.boxProductSpectrum Y) :=
  ⟨coordinateSmashProduct X Y, rfl⟩

/-- The maps `X(ℝⁿ) × Y(ℝᵐ) → (X □ Y)(ℝⁿ ⊕ ℝᵐ)` need not be continuous for the product topology:
they are not for the suspension spectra of the discrete spaces `ℕ` and `ℕ → ℕ`. -/
theorem not_continuous_boxPairing : ¬ ∀ (X Y : CoordinateFreeOrthogonalSpectrum.{0}) (n m : ℕ),
    Continuous fun p : X.X (real n) × Y.X (real m) => X.boxPairing Y p.1 p.2 := by
  intro h
  have : DiscreteTopology (TopCat.discrete.obj ℕ) := ⟨rfl⟩
  have : DiscreteTopology (TopCat.discrete.obj (ℕ → ℕ)) := ⟨rfl⟩
  let i := discreteIso (TopCat.discrete.obj ℕ) (TopCat.discrete.obj (ℕ → ℕ))
  refine not_continuous_levelPairing
    (μ := fun x y => i.hom.f (realSum 1 1) (boxPairing _ _ x y)) ?_ ?_
    ((i.hom.continuous_f (realSum 1 1)).comp (h _ _ 1 1))
  · exact (congrArg (i.hom.f (realSum 1 1)) (boxPairing_base_left _)).trans (i.hom.f_base _)
  · intro v w a b
    exact discreteIso_boxPairing (n := 1) (m := 1) (OnePoint.some v) (OnePoint.some w) a b

end CoordinateFreeOrthogonalSpectrum.BoxProductSanity

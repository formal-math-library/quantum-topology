import Canon.Lemmas.GeometricCanonicalBasis.GoodMorphismLocal
import Canon.Lemmas.GeometricCanonicalBasis.ProjectionFormula
import Canon.Lemmas.GeometricCanonicalBasis.TensorCohomology

/-!
# Tests for derived tensor products of complexes with `ℓ`-adic coefficients

The derived tensor product of two complexes is unique up to isomorphism, and for constructible
complexes on a noetherian scheme it exists. It is symmetric and commutes with shifts, direct sums
and inverse images. In degree `0` the derived tensor product of two sheaves is their ordinary tensor
product. The constant sheaf is a unit, so ranks of free sheaves are multiplied, and the derived
tensor product with the constant sheaf on a closed subscheme is the restriction to it.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis.DerivedTensorSanity

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry HomologicalComplex

attribute [local instance] HasDerivedCategory.standard AdicSheaf.monoidalCategory
  AdicSheaf.symmetricCategory AdicSheaf.monoidalPreadditive

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} {K L M K' M' : AdicComplex ℓ X}

/-- Two derived tensor products of the same complexes are isomorphic. -/
theorem isTensorProduct_unique (h : AdicComplex.IsTensorProduct K L M)
    (h' : AdicComplex.IsTensorProduct K L M') : Nonempty (M ≅ M') :=
  h.nonempty_iso h' (Iso.refl K) (Iso.refl L)

/-- On a noetherian scheme two constructible complexes have a derived tensor product. -/
theorem exists_isTensorProduct [IsNoetherian X] (hK : K.IsConstructible) (hL : L.IsConstructible) :
    ∃ M : AdicComplex ℓ X, AdicComplex.IsTensorProduct K L M := by
  obtain ⟨M, -, hM⟩ := hK.exists_isTensorProduct hL
  exact ⟨M, hM⟩

/-- The cohomology in degree `0` of the derived tensor product of two sheaves `F` and `G` is the
sheaf associated with the presheaf `U ↦ F(U) ⊗ G(U)`. -/
theorem homology_zero_of_isTensorProduct {F G : AdicSheaf ℓ X} (h : AdicComplex.IsTensorProduct
    ((DerivedCategory.Plus.singleFunctor _ 0).obj F)
    ((DerivedCategory.Plus.singleFunctor _ 0).obj G) M) :
    Nonempty ((DerivedCategory.Plus.homologyFunctor _ 0).obj M ≅
      (PresheafOfModules.sheafification (𝟙 (coefficientSheaf ℓ X).obj)).obj
        (MonoidalCategory.tensorObj (C := PresheafOfModules.{u + 1}
          (coefficientPresheaf ℓ X ⋙ forget₂ CommRingCat RingCat)) F.val G.val)) :=
  h.nonempty_homology_iso

/-- The constant sheaf is a unit: its derived tensor product with a complex that is bounded above is
this complex. -/
theorem isTensorProduct_constant_iff (n : ℤ) [K.obj.IsLE n] :
    AdicComplex.IsTensorProduct (AdicComplex.constant ℓ X) K M ↔ Nonempty (M ≅ K) :=
  have h := K.isTensorProduct_constant_left n
  ⟨fun h' => isTensorProduct_unique h' h, fun ⟨f⟩ => h.of_iso (.refl _) (.refl _) f.symm⟩

/-- The derived tensor product is symmetric. -/
theorem isTensorProduct_symm (h : AdicComplex.IsTensorProduct K L M) :
    AdicComplex.IsTensorProduct L K M :=
  h.symm

/-- When one factor is shifted, the derived tensor product is shifted. -/
theorem isTensorProduct_shift (h : AdicComplex.IsTensorProduct K L M) (n : ℤ) :
    AdicComplex.IsTensorProduct (K⟦n⟧) L (M⟦n⟧) :=
  h.shift n

/-- The derived tensor product commutes with direct sums. -/
theorem isTensorProduct_biprod (h : AdicComplex.IsTensorProduct K L M)
    (h' : AdicComplex.IsTensorProduct K' L M') :
    AdicComplex.IsTensorProduct (K ⊞ K') L (M ⊞ M') :=
  h.biprod h'

/-- The derived tensor product of constructible complexes commutes with inverse images. -/
theorem isTensorProduct_pullback (f : Y ⟶ X) (hK : K.IsConstructible) (hL : L.IsConstructible)
    (h : AdicComplex.IsTensorProduct K L M) :
    AdicComplex.IsTensorProduct ((AdicComplex.pullback ℓ f).obj K)
      ((AdicComplex.pullback ℓ f).obj L) ((AdicComplex.pullback ℓ f).obj M) := by
  obtain ⟨a, ha⟩ := hK.1
  obtain ⟨b, hb⟩ := hL.1
  have : K.obj.IsLE a := ⟨ha.1⟩
  have : L.obj.IsLE b := ⟨hb.1⟩
  exact h.pullback f a b

/-- The derived tensor product of a complex with the constant sheaf on a closed subscheme is the
restriction of the complex to this subscheme. -/
theorem isTensorProduct_of_isClosedImmersion {k : Type u} [Field k] [IsAlgClosed k]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] {Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (hK : K.IsConstructible) : AdicComplex.IsTensorProduct
      ((AdicComplex.pushforward ℓ i).obj (AdicComplex.constant ℓ Z)) K
      ((AdicComplex.pushforward ℓ i).obj ((AdicComplex.pullback ℓ i).obj K)) :=
  (IsGood.of_isClosedImmersion i).isTensorProduct_pushforward_pullback s hK

/-- The tensor product of the constant sheaf with itself is the constant sheaf. -/
theorem isTensorProduct_constant : AdicComplex.IsTensorProduct (AdicComplex.constant ℓ X)
    (AdicComplex.constant ℓ X) (AdicComplex.constant ℓ X) :=
  AdicComplex.isTensorProduct_constant

/-- The tensor product of constant sheaves of ranks two and two has rank four. -/
theorem isTensorProduct_biprod_constant : AdicComplex.IsTensorProduct
    (AdicComplex.constant ℓ X ⊞ AdicComplex.constant ℓ X)
    (AdicComplex.constant ℓ X ⊞ AdicComplex.constant ℓ X)
    ((AdicComplex.constant ℓ X ⊞ AdicComplex.constant ℓ X) ⊞
      (AdicComplex.constant ℓ X ⊞ AdicComplex.constant ℓ X)) := by
  have h := isTensorProduct_constant (ℓ := ℓ) (X := X)
  exact (h.biprod h).symm.biprod (h.biprod h).symm

/-- On a nonempty scheme zero is not the tensor product of the constant sheaf with itself. -/
theorem not_isTensorProduct_of_isZero [Nonempty X] (hM : IsZero M) :
    ¬ AdicComplex.IsTensorProduct (AdicComplex.constant ℓ X) (AdicComplex.constant ℓ X) M := by
  intro h
  obtain ⟨e⟩ := isTensorProduct_unique h isTensorProduct_constant
  exact not_isZero_constant_shift 0 ((shiftFunctor _ (0 : ℤ)).map_isZero (hM.of_iso e.symm))

end ComparisonTheorems.GeometricCanonicalBasis.DerivedTensorSanity

import Canon.DerivedGeometry.DG.PrescribedSupport

/-!
# Objects with prescribed singular support along a map of the coherent modules

For a map `j` of the coherent modules to an infinity-category `C`, the objects of `C` to which each
map from an image `j P` is killed by powers of the homogeneous functions that vanish on `N`.  For
a Yoneda embedding `j` these are the ind-coherent sheaves with singular support in `N`.

## Main definitions

* `DerivedGeometry.supportedAlong j N`
* `DerivedGeometry.supportedCoherentAlong j N`
-/

universe u

open CategoryTheory Simplicial SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The operator of the function zero is zero. -/
theorem supportOperator_zero (P : SemifreeModule R.1.obj) (q : ℤ) : supportOperator P q 0 = 0 := by
  simp [supportOperator]

variable {C : SSet.{u + 1}}

/-- The objects `F` of `C` such that each map to `F` from the image of a coherent module `P` has,
for each homogeneous function `f` that vanishes on `N`, the same composite with multiplication by
a power of `f` as with multiplication by zero. -/
def supportedAlong (j : coherentModules R ⟶ C)
    (N : Set (PrimeSpectrum (DG.SingularityRing R.1))) : Set (C _⦋0⦌) :=
  {F | ∀ (p : ℕ) (f : DG.SingularityRing R.1), f ∈ DG.degreePart R.1 p →
    f ∈ PrimeSpectrum.vanishingIdeal N →
    ∀ (P : SemifreeModule R.1.obj) (x : (coherentModules R) _⦋0⦌), x.1 = moduleObject R P →
      ∀ y : hoObj (j.app _ x) ⟶ hoObj F,
      ∃ (e : ℕ) (x' : (coherentModules R) _⦋0⦌) (φ φ₀ : SSet.Edge x' x),
        IsMultiplication P (p * e) (f ^ e) φ ∧ IsMultiplication P (p * e) 0 φ₀ ∧
          Truncated.HomotopyCategory.homMk (φ.map j).toTruncated ≫ y =
            Truncated.HomotopyCategory.homMk (φ₀.map j).toTruncated ≫ y}

/-- Equivalent objects satisfy the condition alike. -/
theorem mem_supportedAlong_of_iso {j : coherentModules R ⟶ C}
    {N : Set (PrimeSpectrum (DG.SingularityRing R.1))} {F F' : C _⦋0⦌} (i : hoObj F ≅ hoObj F')
    (hF : F ∈ supportedAlong j N) : F' ∈ supportedAlong j N := fun p f hf hN P x hx y => by
  obtain ⟨e, x', φ, φ₀, hφ, hφ₀, h⟩ := hF p f hf hN P x hx (y ≫ i.inv)
  exact ⟨e, x', φ, φ₀, hφ, hφ₀, (cancel_mono i.inv).1
    ((Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm))⟩

/-- The coherent modules whose image under `j` is such an object. -/
def supportedCoherentAlong (j : coherentModules R ⟶ C)
    (N : Set (PrimeSpectrum (DG.SingularityRing R.1))) : Set ((coherentModules R) _⦋0⦌) :=
  {x | j.app _ x ∈ supportedAlong j N}

end DerivedGeometry

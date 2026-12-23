import Canon.DefectTQFT.FRS.Correlator
import Canon.DefectTQFT.FRS.TwoPointSheets

/-!
# The two-point functions as pairings of field spaces

The correlator of the sphere with two bulk insertions is a multiple of the vector of two balls,
each with one straight arc, and that of the disc with two boundary insertions a multiple of the
vector of one such ball.  The multiples are pairings of the spaces of fields.

## Main definitions

* `DefectTQFT.FRS.IsCoefficientForm P S`: `P` gives the multiples in a family of pairs of vectors.
* `DefectTQFT.FRS.IsBulkPairing Z e e' P`: `P` is the two-point function on the sphere in `Z`.
* `DefectTQFT.FRS.IsBoundaryPairing Z e P`: `P` is the two-point function on the disc in `Z`.
-/

open CategoryTheory MonoidalCategory MonObj DGGPR

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A]
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  (map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T))
  (unit : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty)

/-- The bilinear form `P` is the **coefficient form** of the family `S a b` of pairs `(v, w)` of
vectors in the spaces `H i`: every `S a b` has a pair with `w ≠ 0`, and all its pairs satisfy
`v = P a b • w`. -/
def IsCoefficientForm {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {J : Type*} {H : J → Type*} [∀ i, AddCommGroup (H i)]
    [∀ i, Module k (H i)] (P : V →ₗ[k] W →ₗ[k] k) (S : V → W → Set (Σ i, H i × H i)) : Prop :=
  ∀ a b, (∃ i v w, (⟨i, (v, w)⟩ : Σ i, H i × H i) ∈ S a b ∧ w ≠ 0) ∧
    ∀ i v w, (⟨i, (v, w)⟩ : Σ i, H i × H i) ∈ S a b → v = P a b • w

/-- The pairs of a correlator of the double `D` and the vector of balls with straight arcs, the
coupons `coupon`, for the readings `coord` of `D` that satisfy `isCoord`. -/
def ballPairs {X : WorldSheet k A} {J : Type} (D : Double X)
    (isCoord : (D.surface.surface.carrier → J × (ℝ × ℝ × ℝ)) → Prop) (colour : J → Bool → C)
    (coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ) : Set (Σ S, obj S × obj S) :=
  {x | ∃ (v : obj D.surface) (coord : D.surface.surface.carrier → J × (ℝ × ℝ × ℝ))
      (B : DecoratedCobordism DecoratedSurface.empty D.surface),
    IsCorrelatorVector map unit D v ∧ isCoord coord ∧
      IsArcBalls coord colour coupon B ∧ x = ⟨D.surface, v, fillingVector map unit B⟩}

/-- The colours of the two arcs over a two-point sphere: on sphere `0`, the upper sheet, `i` from
the north and `i'` from the south pole, on sphere `1`, the lower sheet, `j` and `j'`. -/
def sphereColour {C : Type u} (i j i' j' : C) : Fin 2 → Bool → C :=
  ![fun b => bif b then i else i', fun b => bif b then j else j']

/-- The coupons on the two arcs over a two-point sphere: `e` on the upper, `e'` on the lower sheet,
each read from the north arc to the dual of the south one. -/
def sphereCoupon {i j i' j' : C} (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) :
    ∀ n, sphereColour i j i' j' n true ⟶ (sphereColour i j i' j' n false)ᘁ
  | 0 => e.hom
  | 1 => e'.hom

/-- The pairs of a correlator of a sphere with `φ` at the north and `φ'` at the south pole and
the vector of two balls with straight arcs, whose coupons are `e` and `e'`. -/
def spherePairs {i j i' j' : C} (e : i ≅ i'ᘁ) (e' : j ≅ j'ᘁ) (φ : bulkFields k A i j)
    (φ' : bulkFields k A i' j') : Set (Σ S : DecoratedSurface C, obj S × obj S) :=
  {x | ∃ (T : TwoPointSphere A i j i' j' φ φ') (D : Double T.sheet),
    x ∈ ballPairs map unit D (IsSphereDoubleCoord T D) (sphereColour i j i' j')
      (sphereCoupon e e')}

/-- The pairs of a correlator of a disc with `ψ` at the top and `ψ'` at the bottom and the vector
of a ball with a straight arc, whose coupon is `e`. -/
def discPairs {M N : Mod C A} {U U' : C} (e : U ≅ U'ᘁ) (ψ : boundaryFields k M N U)
    (ψ' : boundaryFields k N M U') : Set (Σ S : DecoratedSurface C, obj S × obj S) :=
  let colour : Fin 1 → Bool → C := fun _ b => bif b then U else U'
  let coupon : ∀ n, colour n true ⟶ (colour n false)ᘁ := fun _ => e.hom
  {x | ∃ (T : TwoPointDisc A M N U U' ψ ψ') (D : Double T.sheet),
    x ∈ ballPairs map unit D (IsDiscDoubleCoord T D) colour coupon}

/-- The bilinear form `P` is the **two-point function on the sphere** in the theory `Z` for bulk
fields of types `(i, j)` and `(i', j')`: the correlator of every sphere with `φ` at the north and
`φ'` at the south pole is `P φ φ'` times the vector of the two balls with straight arcs, whose
coupons are `e : i ≅ i'ᘁ` on the upper and `e' : j ≅ j'ᘁ` on the lower sheet; and for every `φ`
and `φ'` such a sphere, correlator and pair of balls exist, the vector of the balls not zero.

See more: ffrs-tft-construction-rcft p.18
See more: ffrs-tft-construction-rcft p.14
Convention: oriented sheets, the source's case `C = C_A` (`C_Ã` needs a Jandl algebra); `e`, `e'` are the source's `λ` as `i ≅ i'ᘁ`, fixed for simples up to a factor it chooses arbitrarily; any objects, the source's being simple; a relation, as existence and non-degeneracy are theorems. -/
def IsBulkPairing {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d) {i j i' j' : C} (e : i ≅ i'ᘁ)
    (e' : j ≅ j'ᘁ) (P : bulkFields k A i j →ₗ[k] bulkFields k A i' j' →ₗ[k] k) : Prop :=
  IsCoefficientForm (H := fun S => (Z.obj S : Type v)) P (spherePairs Z.map Z.unit e e')

/-- The bilinear form `P` is the **two-point function on the disc** in the theory `Z` for boundary
fields `M ⊗ U ⟶ N` and `N ⊗ U' ⟶ M`: the correlator of every disc with `ψ` at `(0, 1)` and `ψ'`
at `(0, -1)` is `P ψ ψ'` times the vector of the ball with a straight arc, whose coupon is
`e : U ≅ U'ᘁ`; and for every `ψ` and `ψ'` such a disc, correlator and ball exist, the vector of
the ball not zero.

See more: ffrs-tft-construction-rcft p.15
See more: ffrs-tft-construction-rcft p.14
Convention: oriented sheets, the source's case `C = C_A` (`C_Ã` needs a Jandl algebra); `e` is the source's `λ` as `U ≅ U'ᘁ`, fixed for simples up to a factor it chooses arbitrarily; any objects and modules, the source's objects being simple; a relation, as existence and non-degeneracy are theorems. -/
def IsBoundaryPairing {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d) {M N : Mod C A} {U U' : C}
    (e : U ≅ U'ᘁ) (P : boundaryFields k M N U →ₗ[k] boundaryFields k N M U' →ₗ[k] k) : Prop :=
  IsCoefficientForm (H := fun S => (Z.obj S : Type v)) P (discPairs Z.map Z.unit e)

end DefectTQFT.FRS

end

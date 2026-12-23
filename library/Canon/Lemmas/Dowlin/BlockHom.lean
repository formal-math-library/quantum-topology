/-
Morphisms of block algebras and the naturality of the maps built from them.
-/
import Canon.Lemmas.Dowlin.InterpolatedMap

/-!
# Morphisms of block algebras

A morphism of block algebras over a ring homomorphism `σ` is a pair of `σ`-semilinear maps, on the
states through the point and on the others, that carries every operator and constant of one to
those of the other.  The maps of the elimination are polynomials in the operators, so they commute
with every morphism.  A change of weights, a substitution, and the gauge between the two choices
at another block are morphisms of this kind.

## Main declarations

* `BlockAlgebra.Hom`, `BlockAlgebra.Hom.onPair`, `BlockAlgebra.Hom.onCone`.
* `BlockAlgebra.Hom.coneIncl`, `BlockAlgebra.Hom.coneProj`, `BlockAlgebra.Hom.coneShear`:
  naturality.
-/

namespace BlockAlgebra

variable {R R' : Type*} [CommRing R] [CommRing R'] {X Y X' Y' : Type*} [AddCommGroup X]
  [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup X'] [Module R' X'] [AddCommGroup Y']
  [Module R' Y']

/-- A morphism of block algebras over `σ`. -/
structure Hom (σ : R →+* R') (B : BlockAlgebra R X Y) (B' : BlockAlgebra R' X' Y') where
  /-- The map on the states through the point. -/
  onX : X →ₛₗ[σ] X'
  /-- The map on the other states. -/
  onY : Y →ₛₗ[σ] Y'
  rN : σ B.rN = B'.rN
  rS : σ B.rS = B'.rS
  cW : σ B.cW = B'.cW
  cE : σ B.cE = B'.cE
  dX : ∀ x, onX (B.dX x) = B'.dX (onX x)
  dY : ∀ y, onY (B.dY y) = B'.dY (onY y)
  psiP : ∀ x, onY (B.psiP x) = B'.psiP (onX x)
  psiQ : ∀ x, onY (B.psiQ x) = B'.psiQ (onX x)
  phiR : ∀ y, onX (B.phiR y) = B'.phiR (onY y)
  phiS : ∀ y, onX (B.phiS y) = B'.phiS (onY y)
  north : ∀ y, onY (B.north y) = B'.north (onY y)
  south : ∀ y, onY (B.south y) = B'.south (onY y)
  west : ∀ y, onY (B.west y) = B'.west (onY y)
  east : ∀ y, onY (B.east y) = B'.east (onY y)
  inner : ∀ y, onY (B.inner y) = B'.inner (onY y)

namespace Hom

variable {σ : R →+* R'} {B : BlockAlgebra R X Y} {B' : BlockAlgebra R' X' Y'} (f : Hom σ B B')

/-- The map on all states. -/
def onPair : (X × Y) →ₛₗ[σ] X' × Y' where
  toFun v := (f.onX v.1, f.onY v.2)
  map_add' u v := by simp
  map_smul' a v := by simp

/-- The value of `onPair`. -/
@[simp]
theorem onPair_apply (x : X) (y : Y) : f.onPair (x, y) = (f.onX x, f.onY y) := rfl

/-- The map on two copies of all states. -/
def onCone : ((X × Y) × (X × Y)) →ₛₗ[σ] (X' × Y') × (X' × Y') where
  toFun v := (f.onPair v.1, f.onPair v.2)
  map_add' u v := by simp
  map_smul' a v := by simp

/-- The value of `onCone`. -/
@[simp]
theorem onCone_apply (u v : X × Y) : f.onCone (u, v) = (f.onPair u, f.onPair v) := rfl

/-- The map on two copies of the states through the point. -/
def onSmoothing : (X × X) →ₛₗ[σ] X' × X' where
  toFun v := (f.onX v.1, f.onX v.2)
  map_add' u v := by simp
  map_smul' a v := by simp

/-- The value of `onSmoothing`. -/
@[simp]
theorem onSmoothing_apply (x₁ x₀ : X) : f.onSmoothing (x₁, x₀) = (f.onX x₁, f.onX x₀) := rfl

include f in
/-- The totals correspond. -/
theorem total : σ B.total = B'.total := by
  simp [BlockAlgebra.total, f.rN, f.rS, f.cW, f.cE]

include f in
/-- The defects correspond. -/
theorem defect : σ B.defect = B'.defect := by
  simp [BlockAlgebra.defect, f.rN, f.rS, f.cW, f.cE]

/-- The boundary is natural. -/
theorem boundary (p q r s : R) (v : X × Y) :
    f.onPair (B.boundary p q r s v) = B'.boundary (σ p) (σ q) (σ r) (σ s) (f.onPair v) := by
  obtain ⟨x, y⟩ := v
  simp [boundary_apply, f.dX, f.dY, f.psiP, f.psiQ, f.phiR, f.phiS, f.north, f.south, f.west,
    f.east, f.inner]

/-- `bend` is natural. -/
theorem bend (y : Y) : f.onY (B.bend y) = B'.bend (f.onY y) := by
  simp [bend_apply, f.north, f.south, f.west, f.east, f.inner, f.rN, f.rS]

/-- `bendInv` is natural. -/
theorem bendInv (N : ℕ) (y : Y) : f.onY (B.bendInv N y) = B'.bendInv N (f.onY y) := by
  have key : ∀ i, f.onY (((-B.bend : Module.End R Y) ^ i) y) =
      ((-B'.bend : Module.End R' Y') ^ i) (f.onY y) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, LinearMap.neg_apply,
        LinearMap.neg_apply, map_neg, f.bend, ih]
  simp [BlockAlgebra.bendInv, key]

/-- `bendIn` is natural. -/
theorem bendIn (x : X) : f.onY (B.bendIn x) = B'.bendIn (f.onX x) := by
  simp [BlockAlgebra.bendIn, f.psiP, f.psiQ, f.west, f.east]

/-- `bendOut` is natural. -/
theorem bendOut (y : Y) : f.onX (B.bendOut y) = B'.bendOut (f.onY y) := by
  simp [BlockAlgebra.bendOut, f.phiS, f.west, f.north]

/-- The inclusion of the reduced cone is natural. -/
theorem coneIncl (N : ℕ) (v : X × X) :
    f.onCone (B.coneIncl N v) = B'.coneIncl N (f.onSmoothing v) := by
  obtain ⟨x₁, x₀⟩ := v
  simp [BlockAlgebra.coneIncl, psiSum, f.bendInv, f.bendIn, f.psiP, f.psiQ]

/-- The projection to the reduced cone is natural. -/
theorem coneProj (N : ℕ) (v : (X × Y) × (X × Y)) :
    f.onSmoothing (B.coneProj N v) = B'.coneProj N (f.onCone v) := by
  obtain ⟨⟨x₁, y₁⟩, x₀, y₀⟩ := v
  simp [BlockAlgebra.coneProj, phiSum, f.bendInv, f.bendOut, f.phiR, f.phiS]

/-- The shear of the cone is natural. -/
theorem coneShear (t : R) (v : (X × Y) × (X × Y)) :
    f.onCone (B.coneShear t v) = B'.coneShear (σ t) (f.onCone v) := by
  obtain ⟨⟨x₁, y₁⟩, x₀, y₀⟩ := v
  simp [BlockAlgebra.coneShear, innerOff, f.inner]

end Hom

end BlockAlgebra

import Canon.AlgebraicTopology.ComplexOriented.Periodic
import Canon.AlgebraicTopology.EllipticCohomology.TMF

noncomputable section

universe u

namespace ERingSpectrum

open CategoryTheory Opposite TopPair

variable {A B : MultiplicativeCohomologyTheory.{u}}

/-- The ring map `π₀A → π₀B`, `A⁰(∗) → B⁰(∗)`, of a map `φ : A → B` of `E∞`-rings. -/
def pi0Map (φ : A ⟶ B) : A.coeff 0 →+* B.coeff 0 where
  toFun := φ.toHom.app 0 _
  map_one' := φ.map_one _
  map_mul' a b := φ.map_mul _ (add_zero 0) a b
  map_zero' := map_zero _
  map_add' := map_add _

/-- The map `φ` on coefficient groups commutes with pulling back along a map of spaces. -/
theorem app_natural (φ : A ⟶ B) (n : ℤ) {X Y : TopCat.{u}} (g : X ⟶ Y)
    (a : (incl.op ⋙ A.A n).obj (op Y)) :
    ((incl.op ⋙ B.A n).map g.op).hom (φ.toHom.app n Y a) =
      φ.toHom.app n X (((incl.op ⋙ A.A n).map g.op).hom a) := by
  have h := congrArg (fun ψ => ψ.hom a)
    ((CohomologyTheory.Hom.τ φ.toHom n).naturality (incl.map g).op)
  exact h.symm

/-- `B` as an `A`-module spectrum along a map `φ : A → B` of `E∞`-rings: the theory of `B` with the
action `a · x = φ(a) x`. -/
def restrict (φ : A ⟶ B) : A.ModuleTheory where
  __ := B.toCohomologyTheory
  smul X _ _ _ h := (B.mul X h).comp (φ.toHom.app _ X)
  one_smul X _ h x := by
    change B.mul X h (φ.toHom.app 0 X (A.one X)) x = x
    rw [φ.map_one]
    exact B.one_mul X h x
  mul_smul X _ _ _ _ _ _ h₁ h₂ h₃ h₄ a b x := by
    change B.mul X h₂ (φ.toHom.app _ X (A.mul X h₁ a b)) x =
      B.mul X h₄ (φ.toHom.app _ X a) (B.mul X h₃ (φ.toHom.app _ X b) x)
    rw [φ.map_mul]
    exact B.mul_assoc X h₁ h₂ h₃ h₄ _ _ x
  map_smul f _ _ _ h a x := by
    change ((incl.op ⋙ B.A _).map f.op).hom (B.mul _ h (φ.toHom.app _ _ a) x) =
      B.mul _ h (φ.toHom.app _ _ (((incl.op ⋙ A.A _).map f.op).hom a)) _
    rw [B.map_mul, app_natural]

/-- The map `πₙA → πₙB` (degree `-n`) of a map `φ : A → B` of `E∞`-rings, `π₀A`-linear when
`πₙB` is a `π₀A`-module through `π₀φ`. -/
def piMap (φ : A ⟶ B) (n : ℤ) : A.self.coeff n →ₗ[A.coeff 0] (restrict φ).coeff n where
  toFun := φ.toHom.app n _
  map_add' := map_add _
  map_smul' a x := φ.map_mul _ (zero_add n) a x

end ERingSpectrum

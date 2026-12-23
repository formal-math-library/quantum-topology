import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Basic
import Canon.CategoryTheory.Monoidal.Fusion.Ising

noncomputable section

namespace CategoryTheory.MonoidalCategory

/-- The labels of the three particle types of the Ising anyon model: the vacuum `1`, the fermion
`ε` and the vortex `σ`. -/
inductive IsingAnyonLabel where
  | one
  | eps
  | sigma
  deriving DecidableEq

namespace IsingAnyonLabel

instance : Fintype IsingAnyonLabel :=
  Fintype.ofList [one, eps, sigma] fun x => by cases x <;> decide

/-- The vacuum is the distinguished label. -/
instance : Zero IsingAnyonLabel := ⟨one⟩

/-- The fusion rules of the Ising anyon model: `ε × ε = 1`, `ε × σ = σ × ε = σ`,
`σ × σ = 1 + ε`, and `1` is neutral. The number `fusionMult a b c` says how often `c` occurs in
`a × b`. -/
def fusionMult : IsingAnyonLabel → IsingAnyonLabel → IsingAnyonLabel → ℕ
  | one, a, c => if a = c then 1 else 0
  | a, one, c => if a = c then 1 else 0
  | eps, eps, c => if c = one then 1 else 0
  | eps, sigma, c => if c = sigma then 1 else 0
  | sigma, eps, c => if c = sigma then 1 else 0
  | sigma, sigma, c => if c = sigma then 0 else 1

abbrev Channel : Type := {x : IsingAnyonLabel // x ≠ sigma}

end IsingAnyonLabel

def sixteenfoldCocycle (κ : ℤˣ) (x y z : Multiplicative (ZMod 2 × ZMod 2)) : Circle :=
  let p := Multiplicative.toAdd x; let q := Multiplicative.toAdd y; let r := Multiplicative.toAdd z
  if κ = -1 ∧ p.1 * q.1 * r.1 + p.2 * q.2 * r.2 = 1 then -1 else 1

abbrev SixteenfoldCategory (κ : ℤˣ) : Type :=
  TwistedGroupCategory (Multiplicative (ZMod 2 × ZMod 2)) (sixteenfoldCocycle κ)

end CategoryTheory.MonoidalCategory

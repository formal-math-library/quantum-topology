import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Canon.RingTheory.Coalgebra.Smooth
import Mathlib.CategoryTheory.Monoidal.CommComon_
/-!
# Flat coalgebras over an E∞-ring

The file defines the grouplike elements of a commutative coalgebra object of a braided monoidal
category, flat commutative coalgebras over an `E∞`-ring `A`, given by a module over `A` and a flat
commutative coalgebra over `π₀A` with which its group `π₀` is identified, and smooth coalgebras with
their dimension, which is read off that coalgebra over `π₀A`.
-/

universe u v w

open CategoryTheory MonoidalCategory TensorProduct
open scoped Topology Topology.Homotopy

namespace CategoryTheory.CommComon

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞]

/-- The grouplike elements `GLike(X) = Map_{cCAlg(𝒞)}(𝟙, X)` of a commutative coalgebra object
`X` of a braided monoidal category `𝒞`: the morphisms of commutative comonoids from the unit
object `𝟙` (with `Δ = λ⁻¹`, `ε = id`, the terminal commutative comonoid) to `X`. For a flat
commutative coalgebra `X` over a ring these are the elements `x` with `Δ x = x ⊗ x`, `ε x = 1`.
See more: Lurie, Elliptic cohomology II: orientations, Definition 1.5.1, p. 51.
Catalogue: ht-def-grouplike-element-3. -/
abbrev GroupLike (X : CommComon 𝒞) : Type v :=
  CommComon.trivial 𝒞 ⟶ X

end CategoryTheory.CommComon

namespace ComplementaryLemmas

/-- The sphere `γ'` represents the product in `πₙ₊₁M` of the class of `α` in `πₙ₊₁A` and the class
of `γ` in `π₀M = π₂(M₂)`: it is homotopic to `(t, s) ↦ α(t)·γ(s)`, for `t ∈ Iⁿ⁺¹` and `s ∈ I²`,
through maps that take the base point as value for `s ∈ ∂I²` and do not depend on `t` for
`t ∈ ∂Iⁿ⁺¹`. -/
def IsHomotopyProduct {P : Operad.EInfinityPair.{u}} {A : EInfinityRingSpace P}
    (M : A.RingSpaceHomotopyModule) {n : ℕ} (α : Ω^ (Fin (n + 1)) A.carrier A.zero)
    (γ : Ω^ (Fin 2) (M.seq.space 2) (M.seq.base 2))
    (γ' : Ω^ (Fin (n + 3)) (M.seq.space 2) (M.seq.base 2)) : Prop :=
  ContinuousMap.HomotopicWith (X := Fin (n + 1 + 2) → unitInterval)
    ⟨fun v => M.act 2 (α fun i => v (i.castAdd 2), γ fun i => v (i.natAdd (n + 1))), by fun_prop⟩
    γ'.1 fun h =>
      (∀ v, (fun i => v (i.natAdd (n + 1))) ∈ Cube.boundary (Fin 2) → h v = M.seq.base 2) ∧
      ∀ v w, (fun i => v (i.castAdd 2)) ∈ Cube.boundary (Fin (n + 1)) →
        (fun i => w (i.castAdd 2)) ∈ Cube.boundary (Fin (n + 1)) →
          (∀ i : Fin 2, v (i.natAdd (n + 1)) = w (i.natAdd (n + 1))) → h v = h w

end ComplementaryLemmas

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}}

/-- A *flat commutative coalgebra* `C` over an `E∞`-ring `A` (an object of `cCAlg^♭_A`), carried by
its underlying `A`-module, flat (`π₀C` flat over `π₀A`, the multiplication
`πₙA ⊗_{π₀A} π₀C → πₙC` an isomorphism for `n ≥ 1`, and `πₙC = 0` for `n < 0`, `A` being
connective), and the flat commutative `π₀A`-coalgebra `π₀C` identified with the homotopy group
`π₀C = π₂(C₂)`. The higher coherences of the comultiplication
`C → C ⊗_A C` are not recorded (`Mod_A` has no `⊗_A` in this library).
See more: Lurie, Elliptic cohomology II: orientations, Definition 1.2.1, p. 24.
Catalogue: ht-def-commutative-coalgebra-object-of-a-symmetric-monoidal-categor. -/
structure FlatCoalgebra (A : EInfinityRingSpace P) where
  /-- The commutative ring `π₀A`. -/
  pi0Ring : A.Pi0Ring
  /-- The underlying `A`-module `C`. -/
  toModule : A.RingSpaceHomotopyModule
  /-- The flat commutative `π₀A`-coalgebra `π₀C`. -/
  coalg : FlatCocommCoalgCat.{u, u} pi0Ring.ring
  /-- The identification of `coalg` with `π₀C = π₂(C₂)` (`toModule.homotopyGroup 0`). -/
  pi0Equiv : coalg.obj ≃ π_ 2 (toModule.seq.space 2) (toModule.seq.base 2)
  pi0Equiv_add (x y : coalg.obj) : pi0Equiv (x + y) = pi0Equiv x * pi0Equiv y
  pi0Equiv_smul (a : A.carrier) (γ γ' : Ω^ (Fin 2) (toModule.seq.space 2) (toModule.seq.base 2)) :
    (∀ t, γ' t = toModule.act 2 (a, γ t)) →
      pi0Equiv (pi0Ring.equiv.symm (.mk a) • pi0Equiv.symm ⟦γ⟧) = ⟦γ'⟧
  /-- The `π₀A`-modules `πₙ₊₁A`. -/
  higher (n : ℕ) : A.HomotopyModule pi0Ring n
  /-- The `π₀A`-modules `πₙ₊₁C`. -/
  homotopyModule (n : ℕ) : ModuleCat.{u} pi0Ring.ring
  /-- The identification of `homotopyModule n` with `πₙ₊₁C = πₙ₊₃(C₂)`. -/
  homotopyEquiv (n : ℕ) : homotopyModule n ≃ π_ (n + 3) (toModule.seq.space 2) (toModule.seq.base 2)
  homotopyEquiv_add (n : ℕ) (x y : homotopyModule n) :
    homotopyEquiv n (x + y) = homotopyEquiv n x * homotopyEquiv n y
  homotopyEquiv_smul (n : ℕ) (a : A.carrier)
    (γ γ' : Ω^ (Fin (n + 3)) (toModule.seq.space 2) (toModule.seq.base 2)) :
    (∀ t, γ' t = toModule.act 2 (a, γ t)) →
      homotopyEquiv n (pi0Ring.equiv.symm (.mk a) • (homotopyEquiv n).symm ⟦γ⟧) = ⟦γ'⟧
  /-- Flatness in positive degrees: `πₙ₊₁A ⊗_{π₀A} π₀C ≅ πₙ₊₁C` as `π₀A`-modules. -/
  tensorEquiv (n : ℕ) :
    (higher n).mod ⊗[pi0Ring.ring] coalg.obj ≃ₗ[pi0Ring.ring] homotopyModule n
  /-- The isomorphism is the multiplication `πₙ₊₁A × π₀C → πₙ₊₁C`. -/
  tensorEquiv_tmul (n : ℕ) (α : Ω^ (Fin (n + 1)) A.carrier A.zero)
    (γ : Ω^ (Fin 2) (toModule.seq.space 2) (toModule.seq.base 2))
    (γ' : Ω^ (Fin (n + 3)) (toModule.seq.space 2) (toModule.seq.base 2)) :
    ComplementaryLemmas.IsHomotopyProduct toModule α γ γ' →
      homotopyEquiv n (tensorEquiv n ((higher n).equiv.symm ⟦α⟧ ⊗ₜ pi0Equiv.symm ⟦γ⟧)) = ⟦γ'⟧
  /-- Flatness in negative degrees: `π₋ₙ₋₁C = πₙ₋₁A ⊗ π₀C = 0`. -/
  connective (n : ℕ) : Subsingleton (toModule.homotopyGroup (Int.negSucc n))

namespace FlatCoalgebra

variable {A : EInfinityRingSpace P} (C : A.FlatCoalgebra)

/-- A flat commutative coalgebra `C` over an `E∞`-ring `A` is *smooth* if the commutative
coalgebra `π₀C` is smooth over `π₀A` (isomorphic as a coalgebra to a divided power coalgebra
`Γ*_{π₀A}(M)`, `M` finitely generated projective); flatness of `C` is part of the carrier.
See more: Lurie, Elliptic cohomology II: orientations, Definition 1.2.4, p. 24.
Catalogue: ht-def-smooth-coalgebra-over-an-e-ring-and-its-dimension. -/
def IsSmooth : Prop :=
  Coalgebra.IsSmooth C.pi0Ring.ring C.coalg.obj

/-- A smooth coalgebra `C` over an `E∞`-ring `A` *has dimension `r`* if `π₀C` is smooth of
dimension `r` over `π₀A` (`π₀C ≅ Γ*_{π₀A}(M)`, `M` projective of rank `r` at every prime of
`π₀A`). Over an `E∞`-ring with `π₀A = 0` a smooth coalgebra has every dimension.
See more: Lurie, Elliptic cohomology II: orientations, Definition 1.2.4, p. 24.
Catalogue: ht-def-smooth-coalgebra-over-an-e-ring-and-its-dimension. -/
def IsSmoothOfDim (r : ℕ) : Prop :=
  Coalgebra.IsSmoothOfDim C.pi0Ring.ring C.coalg.obj r

end FlatCoalgebra

end EInfinityRingSpace

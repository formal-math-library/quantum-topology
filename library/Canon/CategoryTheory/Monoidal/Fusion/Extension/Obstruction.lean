/-
Cochains of a group with values in an abelian group that it acts on, written multiplicatively, and
the obstructions to extending a group.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Obstructions to group extensions

The inhomogeneous cochains of a group `G` with values in an abelian group `M` on which it acts
through `σ : G →* MulAut M`, written multiplicatively, and the obstructions that they measure.

* `groupCohomology.mulAutCoboundary σ n`: the coboundary of an `n`-cochain.
* `groupCohomology.MulCohomology σ n`: the group `Hⁿ(G, M)`.
* `groupCohomology.extensionObstruction`: the obstruction to extending `G` by a group `N`.
* `CategoryTheory.MonoidalCategory.GradedExtensionTransport`: the groups `Z_g` of a graded
  extension and the isomorphisms between them.

The obstruction `O3(c)` of a homomorphism `c` from `G` to the Brauer–Picard group of a tensor
category, or to its group of outer autoequivalences, is
`CategoryTheory.IsCategoricalGroup.obstructionClass c`, for the categorical groups
`TensorCat.BrauerPicardPresentation` and `FurtherTheory.OuterTwist.OutGroup`.
-/

universe w u'

namespace groupCohomology

variable {G M : Type*} [Group G] [CommGroup M]

/-- The coboundary `∂f` of an `n`-cochain `f` of `G` with values in `M`, the group `G` acting on
`M` through `σ`. -/
def mulAutCoboundary (σ : G →* MulAut M) (n : ℕ) (f : (Fin n → G) → M) (g : Fin (n + 1) → G) : M :=
  σ (g 0) (f fun i => g i.succ) *
    ∏ j : Fin (n + 1), f (Fin.contractNth j (· * ·) g) ^ ((-1 : ℤ) ^ ((j : ℕ) + 1))

/-- The multiplicative coboundary `∂ : Cⁿ(G, M) → Cⁿ⁺¹(G, M)` as a homomorphism.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 8.3.
Catalogue: rt-def-tensor-product-obstruction-class. -/
def mulAutCoboundaryHom (σ : G →* MulAut M) (n : ℕ) :
    ((Fin n → G) → M) →* ((Fin (n + 1) → G) → M) where
  toFun := mulAutCoboundary σ n
  map_one' := funext fun g => by
    simp only [mulAutCoboundary, Pi.one_apply, map_one, one_zpow, Finset.prod_const_one, mul_one]
  map_mul' f f' := by
    funext x
    simp only [mulAutCoboundary, Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]
    ac_rfl

/-- The coboundaries `Bⁿ(G, M) = ∂Cⁿ⁻¹(G, M)`, with `B⁰ = 1`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 8.3.
Catalogue: rt-def-tensor-product-obstruction-class. -/
def mulCoboundaries (σ : G →* MulAut M) : (n : ℕ) → Subgroup ((Fin n → G) → M)
  | 0 => ⊥
  | n + 1 => (mulAutCoboundaryHom σ n).range

/-- `Hⁿ(G, M)_σ = Zⁿ(G, M) / Bⁿ(G, M)`, `G` acting on the abelian group `M` through `σ`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 8.3.
Catalogue: rt-def-tensor-product-obstruction-class. -/
abbrev MulCohomology (σ : G →* MulAut M) (n : ℕ) : Type _ :=
  (mulAutCoboundaryHom σ n).ker ⧸ (mulCoboundaries σ n).subgroupOf (mulAutCoboundaryHom σ n).ker

/-- The `n`-cochains with coboundary `x`, the solutions `ρ` of `∂ρ = x`. -/
def mulSolutions (σ : G →* MulAut M) (n : ℕ) (x : (Fin (n + 1) → G) → M) :
    Set ((Fin n → G) → M) :=
  {ρ | mulAutCoboundary σ n ρ = x}

/-- The obstruction to extending `G` by a group `N`, for automorphisms `φ g` of `N` and elements
`n g h` with `φ g ∘ φ h` the conjugate of `φ (g h)` by `n g h`. -/
def extensionObstruction {N : Type*} [Group N] (φ : G → MulAut N) (n : G → G → N)
    (x : Fin 3 → G) : N :=
  n (x 0) (x 1) * n (x 0 * x 1) (x 2) * (n (x 0) (x 1 * x 2))⁻¹ * (φ (x 0) (n (x 1) (x 2)))⁻¹

/-- An obstruction `o` divided by the coboundary of a 2-cochain `ρ`. -/
def refinedObstruction (σ : G →* MulAut M) (o : (Fin 3 → G) → M) (ρ : (Fin 2 → G) → M) :
    (Fin 3 → G) → M :=
  o * (mulAutCoboundary σ 2 ρ)⁻¹

/-- The coboundary of a 3-cochain `ω` of `Γ`, on the values of a map `s : G → Γ`. -/
def secondObstruction {Γ : Type*} [Group Γ] (s : G → Γ) (ω : (Fin 3 → Γ) → M)
    (x : Fin 4 → G) : M :=
  mulAutCoboundary (1 : Γ →* MulAut M) 3 ω (s ∘ x)

/-- The 3-cochains `β` of `G` whose pullback to `Γ` turns `ω₀` into a cocycle. -/
def secondObstructionSolutions {Γ : Type*} [Group Γ] (π : Γ →* G) (ω₀ : (Fin 3 → Γ) → M) :
    Set ((Fin 3 → G) → M) :=
  {β | mulAutCoboundary (1 : Γ →* MulAut M) 3 (ω₀ * fun x => β (π ∘ x)) = 1}

end groupCohomology

namespace CategoryTheory.MonoidalCategory

variable (G : Type w) [Group G]

/-- Groups `Z g`, one for each `g : G`, with isomorphisms `i` from `Z g` to `Z (g f)` and `j` from
`Z g` to `Z (f g)` for all `f : G`: each family is compatible with products, and the two commute.
For a graded extension `Z g` is the group of automorphisms of the component of degree `g`, up to
isomorphism. -/
structure GradedExtensionTransport where
  /-- The group of the element `g`. -/
  Z : G → Type u'
  [group (g : G) : Group (Z g)]
  /-- The isomorphism from `Z g` to `Z (g f)`. -/
  i (f g h : G) : g * f = h → Z g ≃* Z h
  /-- The isomorphism from `Z g` to `Z (f g)`. -/
  j (f g h : G) : f * g = h → Z g ≃* Z h
  i_mul (f h g a b : G) (ha : g * f = a) (hb : a * h = b) (hc : g * (f * h) = b) :
    i (f * h) g b hc = (i f g a ha).trans (i h a b hb)
  j_mul (f h g a b : G) (ha : h * g = a) (hb : f * a = b) (hc : f * h * g = b) :
    j (f * h) g b hc = (j h g a ha).trans (j f a b hb)
  comm (f h g a b c : G) (ha : h * g = a) (hc : a * f = c) (hb : g * f = b) (hc' : h * b = c) :
    (j h g a ha).trans (i f a c hc) = (i f g b hb).trans (j h b c hc')

variable {G}

attribute [instance] GradedExtensionTransport.group

/-- The action of `g` on `Z 1`: the isomorphism `j` from `Z 1` to `Z g`, then `i` back to `Z 1`. -/
def GradedExtensionTransport.action (S : GradedExtensionTransport.{w, u'} G) (g : G) :
    MulAut (S.Z 1) :=
  (S.j g 1 g (mul_one g)).trans (S.i g⁻¹ g 1 (mul_inv_cancel g))

end CategoryTheory.MonoidalCategory

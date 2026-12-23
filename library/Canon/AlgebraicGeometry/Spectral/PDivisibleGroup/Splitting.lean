import Canon.AlgebraicGeometry.Spectral.PDivisibleGroup.SetOfPrimes

universe u

open CategoryTheory

/-- An abelian group `Λ` is a *colattice*: (i) `Λ` is torsion, every `x` has `n • x = 0` for
some `n > 0`; (ii) for every `n > 0`, multiplication by `n` on `Λ` is surjective with finite
kernel. Examples: `ℚ/ℤ`, `ℚ_p/ℤ_p`, the trivial group; a nontrivial finite group is not one.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 2.7.1.
Catalogue: ht-def-colattice. -/
structure AddCommGroup.IsColattice (Λ : Type*) [AddCommGroup Λ] : Prop where
  /-- Every element has finite additive order. -/
  isAddTorsion : IsAddTorsion Λ
  /-- Multiplication by `n > 0` is surjective. -/
  surjective_nsmul (n : ℕ) (hn : 0 < n) : Function.Surjective fun x : Λ => n • x
  /-- Multiplication by `n > 0` has finite kernel. -/
  finite_ker_nsmul (n : ℕ) (hn : 0 < n) : {x : Λ | n • x = 0}.Finite

namespace EInfinityRingSpace.PrimesDivisibleGroupCat

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}
  {S : Set Nat.Primes} {Λ : Type u} [AddCommGroup Λ]

/-- For a colattice `Λ`, a P-divisible group `G` over `R` and an algebra `B` over `R`, a
homomorphism `ρ : Λ → G(B)` is a *splitting of `G` over `B`*: the induced map `Λ̲ → G_B` of
P-divisible groups over `B` is an equivalence. Here: `Λ` is a colattice, and there is an
isomorphism `Λ̲_B ≅ G_B` of functors on algebras under `B` that takes the constant function
`l` on `Spec B` to `ρ l`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 2.7.7.
Catalogue: ht-def-splitting-of-a-p-divisible-group. -/
def IsSplitting (G : PrimesDivisibleGroupCat R₀ S) {B : CommAlgCat.{u} R₀.ring}
    (ρ : Λ →+ G.obj.obj B) : Prop :=
  AddCommGroup.IsColattice Λ ∧
    ∃ e : Under.forget B ⋙ constantSheaf R₀ Λ ≅ Under.forget B ⋙ G.obj,
      ∀ l : Λ, (e.hom.app (Under.mk (𝟙 B))).hom (LocallyConstant.const _ l) = ρ l

/-- A splitting `ρ : Λ → G(B)` *exhibits `B` as a splitting algebra* `Split_Λ(G)` of `G`: for
every algebra `C` over `R`, `g ↦ G(g) ∘ ρ` is a bijection from `Map(B, C)` onto the splittings
of `G` over `C`, i.e. every splitting over `C` is `G(g) ∘ ρ` for a unique `g : B → C`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 2.7.7.
Catalogue: ht-def-splitting-algebra-of-a-p-divisible-group. -/
structure IsSplittingAlgebra (G : PrimesDivisibleGroupCat R₀ S) {B : CommAlgCat.{u} R₀.ring}
    (ρ : Λ →+ G.obj.obj B) : Prop where
  /-- `ρ` is a splitting of `G` over `B`. -/
  isSplitting : IsSplitting G ρ
  /-- Every splitting of `G` over `C` is the image of `ρ` under a unique `g : B → C`. -/
  existsUnique (C : CommAlgCat.{u} R₀.ring) (ρ' : Λ →+ G.obj.obj C) :
    IsSplitting G ρ' → ∃! g : B ⟶ C, (G.obj.map g).hom.comp ρ = ρ'

/-- For a monomorphism `f : G₀ → G` with quotient `q : G → G/G₀` and a colattice `Λ`, a map
`ρ : Λ → G(B)` is a *splitting of `f` over `B`*: the composite `Λ → G(B) → (G/G₀)(B)` is a
splitting of `G/G₀` over `B`. Here `q` exhibits its target as `G/G₀`, which includes that `f` is
a monomorphism.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 2.7.12.
Catalogue: ht-def-splitting-of-a-monomorphism-of-p-divisible-groups. -/
def IsMonoSplitting {G₀ G Q : PrimesDivisibleGroupCat R₀ S} (f : G₀ ⟶ G) (q : G ⟶ Q)
    {B : CommAlgCat.{u} R₀.ring} (ρ : Λ →+ G.obj.obj B) : Prop :=
  IsQuotient f q ∧ IsSplitting Q ((q.hom.app B).hom.comp ρ)

/-- A splitting `ρ : Λ → G(B)` of the monomorphism `f` (with quotient `q`) *exhibits `B` as a
splitting algebra* `Split_Λ(f)`: for every algebra `C` over `R`, `g ↦ G(g) ∘ ρ` is a bijection
from `Map(B, C)` onto the splittings of `f` over `C`.
See more: Lurie, Elliptic Cohomology III: Tempered Cohomology, Definition 2.7.12.
Catalogue: ht-def-splitting-algebra-of-a-monomorphism-of-p-divisible-groups. -/
structure IsMonoSplittingAlgebra {G₀ G Q : PrimesDivisibleGroupCat R₀ S} (f : G₀ ⟶ G)
    (q : G ⟶ Q) {B : CommAlgCat.{u} R₀.ring} (ρ : Λ →+ G.obj.obj B) : Prop where
  /-- `ρ` is a splitting of `f` over `B`. -/
  isMonoSplitting : IsMonoSplitting f q ρ
  /-- Every splitting of `f` over `C` is the image of `ρ` under a unique `g : B → C`. -/
  existsUnique (C : CommAlgCat.{u} R₀.ring) (ρ' : Λ →+ G.obj.obj C) :
    IsMonoSplitting f q ρ' → ∃! g : B ⟶ C, (G.obj.map g).hom.comp ρ = ρ'

end EInfinityRingSpace.PrimesDivisibleGroupCat

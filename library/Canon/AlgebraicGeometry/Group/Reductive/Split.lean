import Canon.AlgebraicGeometry.Group.Linear.Torus
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

universe u

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k]

/-- The character group `X^*(G) = Hom(G, 𝔾_m)`: the families `χ_R : G(R) →* Rˣ` natural in the
`k`-algebra `R`, a commutative group under pointwise multiplication.
See more: clay-harmonic-analysis-trace-formula, §4, prose.
See more: frenkel-lectures-langlands-cft, §5.1, p. 56-57, prose.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
def characterGroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) :
    Subgroup (∀ R : CommAlgCat.{u} k, G.obj R →* Rˣ) where
  carrier := {χ | ∀ (R S : CommAlgCat.{u} k) (φ : R ⟶ S) (g : G.obj R),
    χ S ((G.map φ).hom g) = Units.map (φ.hom : R →* S) (χ R g)}
  one_mem' _ _ _ _ := (map_one _).symm
  mul_mem' {χ ψ} hχ hψ R S φ g := by
    simp only [Pi.mul_apply, MonoidHom.mul_apply, hχ R S φ g, hψ R S φ g, map_mul]
  inv_mem' {χ} hχ R S φ g := by
    simp only [Pi.inv_apply, MonoidHom.inv_apply, hχ R S φ g, map_inv]

/-- A group functor `T` whose groups of points `T(R)` are all commutative, as a functor to
commutative groups; its composite with `forget₂ CommGrpCat GrpCat` is `T` itself (by `rfl`), so
`Y(T)` and `⟨·,·⟩` apply to the tori of the library through `toCommGrp T hT`.
See more: clay-harmonic-analysis-trace-formula, §4, prose.
See more: frenkel-lectures-langlands-cft, §5.1, p. 56-57, prose.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
def toCommGrp (T : CommAlgCat.{u} k ⥤ GrpCat.{u}) (hT : ∀ R (a b : T.obj R), a * b = b * a) :
    CommAlgCat.{u} k ⥤ CommGrpCat.{u} where
  obj R := letI : CommGroup (T.obj R) := { mul_comm := hT R }; CommGrpCat.of (T.obj R)
  map {R S} φ :=
    letI : CommGroup (T.obj R) := { mul_comm := hT R }
    letI : CommGroup (T.obj S) := { mul_comm := hT S }
    CommGrpCat.ofHom (T.map φ).hom
  map_id R := CommGrpCat.hom_ext (congrArg GrpCat.Hom.hom (T.map_id R))
  map_comp φ ψ := CommGrpCat.hom_ext (congrArg GrpCat.Hom.hom (T.map_comp φ ψ))

/-- The cocharacter group `Y(T) = X_*(T) = Hom(𝔾_m, T)` of a commutative group functor `T`: the
families `η_R : Rˣ →* T(R)` natural in `R`, under pointwise multiplication. For a group functor
`T` with commutative points (a torus), take `cocharacterGroup (toCommGrp T hT)`.
See more: clay-harmonic-analysis-trace-formula, §4, prose.
See more: frenkel-lectures-langlands-cft, §5.1, p. 56-57, prose.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
def cocharacterGroup (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) :
    Subgroup (∀ R : CommAlgCat.{u} k, Rˣ →* T.obj R) where
  carrier := {η | ∀ (R S : CommAlgCat.{u} k) (φ : R ⟶ S) (x : Rˣ),
    η S (Units.map (φ.hom : R →* S) x) = (T.map φ).hom (η R x)}
  one_mem' _ _ _ _ := (map_one _).symm
  mul_mem' {η ζ} hη hζ R S φ x := by
    simp only [Pi.mul_apply, MonoidHom.mul_apply, hη R S φ x, hζ R S φ x, map_mul]
  inv_mem' {η} hη R S φ x := by
    simp only [Pi.inv_apply, MonoidHom.inv_apply, hη R S φ x, map_inv]

variable {K : Type u} [Field K]

/-- The pairing `⟨χ, η⟩ ∈ ℤ` of `X^*(T) × Y(T)`: the exponent `r` with `χ(η(x)) = x^r` for every
point `x ∈ 𝔾_m(R)`, over a field `K` (chosen by `Function.invFun`). For a torus `T` valued in
`GrpCat`, take the implicit argument to be `toCommGrp T hT`; then `χ : characterGroup T` is
accepted as it is.
See more: clay-harmonic-analysis-trace-formula, §4, prose.
See more: frenkel-lectures-langlands-cft, §5.1, p. 56-57, prose.
Catalogue: nt-def-character-lattice-and-cocharacter-lattice-of-a-torus. -/
def characterPairing {T : CommAlgCat.{u} K ⥤ CommGrpCat.{u}}
    (χ : characterGroup (T ⋙ forget₂ CommGrpCat GrpCat)) (η : cocharacterGroup T) : ℤ :=
  Function.invFun (fun (r : ℤ) (R : CommAlgCat.{u} K) => (zpowGroupHom r : Rˣ →* Rˣ))
    fun R => (χ.1 R).comp (η.1 R)

variable [PerfectField K] (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
  [(G ⋙ forget GrpCat).IsCorepresentable]

end AlgebraicGeometry.AffineGroupScheme

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul ℝ M] [T2Space M]

/-- `C` is a Weyl chamber of the real root pairing `P`: a connected component of the complement in
`V` of the hyperplanes `ker α^∨ = α^⊥` (`α` a root), i.e. of `{v | ∀ α, ⟨v, α^∨⟩ ≠ 0}`.
See more: clay-harmonic-analysis-trace-formula, §5, prose.
Catalogue: nt-def-weyl-chamber-2. -/
def IsWeylChamber (P : RootPairing ι ℝ M N) (C : Set M) : Prop :=
  ∃ v, (∀ i, P.coroot' i v ≠ 0) ∧ C = connectedComponentIn {x | ∀ i, P.coroot' i x ≠ 0} v

end RootPairing

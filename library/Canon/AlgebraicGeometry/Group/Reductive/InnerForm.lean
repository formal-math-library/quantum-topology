import Canon.AlgebraicGeometry.Group.Affine.Examples
import Canon.AlgebraicGeometry.Group.Reductive
import Canon.NumberTheory.Automorphic.TraceFormula.InnerForm
import Canon.NumberTheory.LocalField.Classification
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace


noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGroup

variable {F : Type u} [Field F] (Ω : Type u) [Field Ω] [Algebra F Ω]

/-- An inner form of `G` over `F`: a group `H` with an isomorphism `ψ : H → G` over a separable
closure `Ω` of `F` such that `ψ ∘ τ(ψ)⁻¹` is an inner automorphism of `G` for every `τ ∈ Gal(Ω/F)`.
Inner means: conjugation by a point of `G` over an algebraic closure of `Ω`. If `F` is perfect, as
in the source, this closure is `Ω`; otherwise a point of `G` over `Ω` is too much to ask. The two
automorphisms are compared on the `Ω`-points of `G`, which determine them when `G` is smooth.
See more: clay-harmonic-analysis-trace-formula, §25, p. 166. -/
structure InnerForm [IsSepClosed Ω] [Algebra.IsSeparable F Ω]
    (H G : CommAlgCat.{u} F ⥤ GrpCat.{u}) where
  /-- The isomorphism `ψ : H → G` over `Ω`. -/
  iso : AffineGroupScheme.restrictBase Ω H ≅ AffineGroupScheme.restrictBase Ω G
  /-- `ψ ∘ τ(ψ)⁻¹` is conjugation by a point `g` of `G` over an algebraic closure of `Ω`. -/
  isInner : ∀ τ : Ω ≃ₐ[F] Ω, ∃ g : G.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj
      (.of Ω (AlgebraicClosure Ω))), ∀ y,
    pointMap G (.of Ω (AlgebraicClosure Ω)) ((iso.hom.app (.of Ω Ω)).hom
      ((H.map (galoisEnd Ω τ)).hom ((iso.inv.app (.of Ω Ω)).hom
        ((G.map (galoisEnd Ω τ.symm)).hom y)))) =
      g * pointMap G (.of Ω (AlgebraicClosure Ω)) y * g⁻¹

structure StrongInnerForm [IsSepClosed Ω] [Algebra.IsSeparable F Ω]
    (H G : CommAlgCat.{u} F ⥤ GrpCat.{u}) where
  iso : AffineGroupScheme.restrictBase Ω H ≅ AffineGroupScheme.restrictBase Ω G
  cocycle : ContinuousCrossedHom (Ω ≃ₐ[F] Ω)
    (G.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω)))
  conj_eq : ∀ (τ : Ω ≃ₐ[F] Ω)
    (y : G.obj ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj (.of Ω Ω))),
    (iso.hom.app (.of Ω Ω)).hom ((H.map (galoisEnd Ω τ)).hom ((iso.inv.app (.of Ω Ω)).hom
      ((G.map (galoisEnd Ω τ.symm)).hom y))) = cocycle.toFun τ * y * (cocycle.toFun τ)⁻¹

variable {Ω} in
def StrongInnerForm.toInnerForm [IsSepClosed Ω] [Algebra.IsSeparable F Ω]
    {H G : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    (S : StrongInnerForm Ω H G) : InnerForm Ω H G where
  iso := S.iso
  isInner τ := ⟨pointMap G _ (S.cocycle.toFun τ), fun y => by
    rw [S.conj_eq, map_mul, map_mul, map_inv]⟩

end AlgebraicGroup

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K]

def splitRank (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] : ℕ :=
  sSup {n | ∃ T : ClosedSubgroup G, Nonempty (T.group ≅ splitTorus K n)}

open IsDedekindDomain NumberField in
def ramifiedPlaces {F : Type u} [Field F] [NumberField F] (G : CommAlgCat.{u} F ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable] : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | ¬ IsUnramified (restrictBase (v.adicCompletion F) G) (v.adicCompletionIntegers F)}

end AlgebraicGeometry.AffineGroupScheme

namespace AlgebraicGroup.InnerForm

variable {F : Type u} [Field F] {Ω : Type u} [Field Ω] [Algebra F Ω] [IsSepClosed Ω]
  [Algebra.IsSeparable F Ω] {H G : CommAlgCat.{u} F ⥤ GrpCat.{u}}

def mapSubgroup (φ : InnerForm Ω H G) (M : ∀ R : CommAlgCat.{u} F, Subgroup (H.obj R))
    (R : CommAlgCat.{u} Ω) : Subgroup ((AffineGroupScheme.restrictBase Ω G).obj R) :=
  (M ((CommAlgCat.restrictScalarsAlgebraMap F Ω).obj R)).map (φ.iso.hom.app R).hom

/-- The Kottwitz sign `e(H)` of an inner form `H` of `GL(n)` over a local field `F`: it is
`(-1)^(n - r)`, with `r` the dimension of a maximal split torus of `H`. So the units of the matrices
of size `m` over a division algebra have the sign `(-1)^(n - m)`. For an arbitrary real group the
sign comes from the dimensions of symmetric spaces instead; for `GL(n)` and `H` half the difference
of these dimensions is `n - r`.
See more: clay-harmonic-analysis-trace-formula, Theorem 25.1, p. 168. -/
def kottwitzSign [TopologicalSpace F] [IsLocalField F] [(H ⋙ forget GrpCat).IsCorepresentable]
    {n : ℕ} (_φ : InnerForm Ω H (AffineGroupScheme.generalLinear F n)) : ℤˣ :=
  (-1) ^ ((n : ℤ) - AffineGroupScheme.splitRank H)

end AlgebraicGroup.InnerForm

namespace Matrix

variable {F Ω n : Type*} [Field F] [Field Ω] [Algebra F Ω] [Fintype n] [DecidableEq n]

def semisimpleTransfer (a : (Ω ≃ₐ[F] Ω) → GL n Ω) (σ : (twistedForm a)ˣ) : Set (GL n F) :=
  {g | Module.End.IsSemisimple (toLin' (g : Matrix n n F)) ∧
    (g : Matrix n n F).charpoly.map (algebraMap F Ω) =
      ((σ : twistedForm a) : Matrix n n Ω).charpoly}

end Matrix

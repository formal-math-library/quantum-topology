import Canon.AlgebraicGeometry.Prestack.Scheme
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.ObjectProperty.Opposite
import Mathlib.RingTheory.GradedAlgebra.Basic

universe v u

open CategoryTheory Limits Opposite

noncomputable section

/-- A commutative differential graded algebra over `k`: a `k`-algebra `A = ⨁_{i ≥ 0} Aⁱ`
(cohomological grading, `1 ∈ A⁰`, `AⁱAʲ ⊆ Aⁱ⁺ʲ`) with a `k`-linear differential
`d : Aⁱ → Aⁱ⁺¹`, `d² = 0`, the Leibniz rule `d(ab) = (da)b + (-1)ⁱ a(db)` for `a ∈ Aⁱ`, and
graded commutativity, `ab = (-1)^{ij} ba` for `a ∈ Aⁱ`, `b ∈ Aʲ`.
See more: Deligne, La conjecture de Weil II, (5.1.2).
Catalogue: rt-not-commutative-differential-graded-algebra. -/
structure CommDGAlg (k : Type u) [CommRing k] where
  /-- The underlying algebra `A`. -/
  carrier : Type v
  /-- The ring structure of `A`. -/
  [ring : Ring carrier]
  /-- The `k`-algebra structure of `A`. -/
  [algebra : Algebra k carrier]
  /-- The cohomological grading: `deg i` is `Aⁱ`. -/
  deg : ℕ → Submodule k carrier
  /-- `A` is the internal direct sum of the `Aⁱ`, with `1 ∈ A⁰` and
  `AⁱAʲ ⊆ Aⁱ⁺ʲ`. -/
  [gradedAlgebra : GradedAlgebra deg]
  /-- The differential. -/
  d : carrier →ₗ[k] carrier
  /-- The differential raises the degree by one. -/
  d_mem : ∀ {i : ℕ} {a : carrier}, a ∈ deg i → d a ∈ deg (i + 1)
  /-- `d ∘ d = 0`. -/
  d_d : ∀ a, d (d a) = 0
  /-- The Koszul-signed Leibniz rule. -/
  d_mul : ∀ {i : ℕ} {a : carrier} (b : carrier), a ∈ deg i →
    d (a * b) = d a * b + (-1 : k) ^ i • (a * d b)
  /-- Commutativity with the Koszul sign. -/
  mul_comm_of_mem : ∀ {i j : ℕ} {a b : carrier}, a ∈ deg i → b ∈ deg j →
    a * b = (-1 : k) ^ (i * j) • (b * a)

attribute [instance] CommDGAlg.ring CommDGAlg.algebra CommDGAlg.gradedAlgebra

/-- The underlying cochain complex `A⁰ → A¹ → A² → ⋯` of a commutative dg algebra.
See more: Deligne, La conjecture de Weil II, (5.1.2).
Catalogue: rt-not-commutative-differential-graded-algebra. -/
def CommDGAlg.toCochainComplex {k : Type u} [CommRing k] (A : CommDGAlg.{v} k) :
    CochainComplex (ModuleCat.{v} k) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of k (A.deg i))
    (fun _ => ModuleCat.ofHom (A.d.restrict fun _ h => A.d_mem h))
    (fun _ => by
      ext x
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.comp_apply,
        LinearMap.zero_apply, LinearMap.restrict_apply, A.d_d]
      rfl)

namespace AlgebraicGeometry

/-- Evaluation `R(ℂ) → ℂ^R`, `φ ↦ (r ↦ φ r)`, on the complex points of a commutative
`ℂ`-algebra `R` (an object under `ℂ`).
See more: Gaitsgory, Contractibility of the space of rational maps, §0.4.4, unnumbered.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def complexPointsEval (R : Under (CommRingCat.of ℂ)) :
    (R ⟶ Under.mk (𝟙 (CommRingCat.of ℂ))) → R.right → ℂ :=
  fun φ r => φ.right.hom r

/-- The topology of pointwise convergence on the complex points `R(ℂ) = Hom_ℂ(R, ℂ)` of a
commutative `ℂ`-algebra `R`: induced from `ℂ^R` by evaluation.
See more: Gaitsgory, Contractibility of the space of rational maps, §0.4.4, unnumbered.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
instance complexPointsTopology (R : Under (CommRingCat.of ℂ)) :
    TopologicalSpace (R ⟶ Under.mk (𝟙 (CommRingCat.of ℂ))) :=
  .induced (complexPointsEval R) inferInstance

/-- The complex points `R(ℂ) = Hom_ℂ(R, ℂ)` of a commutative `ℂ`-algebra `R` (an object under
`ℂ`), with the topology of pointwise convergence (induced from `ℂ^R`), contravariant in `R`; for
`R` of finite type this is the analytic space underlying `(Spec R)(ℂ)`.
See more: Gaitsgory, Contractibility of the space of rational maps, §0.4.4, unnumbered.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def complexPoints : (Under (CommRingCat.of ℂ))ᵒᵖ ⥤ TopCat.{0} where
  obj R := TopCat.of (R.unop ⟶ Under.mk (𝟙 (CommRingCat.of ℂ)))
  map {R R'} f := TopCat.ofHom ⟨fun φ => f.unop ≫ φ, by
    have hc : Continuous fun (p : R.unop.right → ℂ) (a : R'.unop.right) =>
        p (f.unop.right.hom a) :=
      continuous_pi fun a => continuous_apply _
    exact continuous_induced_rng.2 (hc.comp continuous_induced_dom)⟩
  map_id _ := TopCat.hom_ext (ContinuousMap.ext fun φ => Category.id_comp φ)
  map_comp f g := TopCat.hom_ext (ContinuousMap.ext fun φ => Category.assoc g.unop f.unop φ)

namespace ConnectiveCommAlgebraModel

variable (M : ConnectiveCommAlgebraModel ℂ)

/-- The functor `(S → Y, [m]) ↦ Sing_m(S(ℂ))` on pairs of an affine scheme `S = Spec A` of
finite type (`M.IsFiniteType (Spec A)`) over the prestack `Y` and a simplex `[m]`: the singular
simplices of the analytic spaces over `Y`.
See more: Gaitsgory, Contractibility of the space of rational maps, §0.4.4, unnumbered.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def singularSimplices (Y : M.Alg ⥤ Type) :
    (((ObjectProperty.unop M.IsFiniteType).ι ⋙ Y).Elements)ᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type :=
  Functor.uncurry.obj ((CategoryOfElements.π _).op ⋙
    (ObjectProperty.unop M.IsFiniteType).ι.op ⋙ M.H0.op ⋙ complexPoints ⋙ TopCat.toSSet :
      _ ⥤ SimplexCategoryᵒᵖ ⥤ Type)

/-- The analytic homotopy type `Y ↦ Y(ℂ)^top` of prestacks over `ℂ`: the left Kan extension of
`S ↦ Sing(S(ℂ))` along affine schemes of finite type, i.e. the homotopy colimit of
`Sing(S(ℂ))` over `S → Y`, realised as the nerve of the category of elements of
`singularSimplices Y`; a map of prestacks acts on the structure maps `S → Y`.
See more: Gaitsgory, Contractibility of the space of rational maps, §0.4.4, unnumbered.
Catalogue: rt-con-analytic-homotopy-type-functor-prestacks. -/
def analyticHomotopyType : (M.Alg ⥤ Type) ⥤ SSet.{1} where
  obj Y := nerve (M.singularSimplices Y).Elements
  map α := nerveMap
    { obj := fun x =>
        ⟨(op ((CategoryOfElements.map (Functor.whiskerLeft _ α)).obj x.1.1.unop), x.1.2), x.2⟩
      map := fun f =>
        ⟨((CategoryOfElements.map (Functor.whiskerLeft _ α)).op.map f.1.1, f.1.2), f.2⟩ }
  map_id _ := rfl
  map_comp _ _ := rfl

end ConnectiveCommAlgebraModel

end AlgebraicGeometry

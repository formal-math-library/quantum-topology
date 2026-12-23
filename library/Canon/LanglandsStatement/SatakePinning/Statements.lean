import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.ClassicalLanglands.Pinning.Principal
import Canon.ClassicalLanglands.Representation.HighestWeight
import Canon.Comodule.Forgetful
import Canon.LanglandsStatement.Satake.AdjointRepresentation
import Canon.LanglandsStatement.Satake.Cohomology
import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.LanglandsStatement.Satake.DeterminantClass
import Canon.LanglandsStatement.Satake.PinnedEquivalence
import Canon.RingTheory.HopfAlgebra.Radical
import Canon.SatakeTheory.GrassmannianClass
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The geometric Satake equivalence with the pinned dual group

The Satake category is, as a symmetric monoidal category, that of the representations of the dual
group, in a way that turns cohomology, its weights and the Chern class of the determinant line
into the forgetful functor, the weights of the dual torus and the principal nilpotent of the
pinning; with this data the equivalence is unique up to a unique isomorphism, and the primitive
cohomology classes of the affine Grassmannian become the centraliser of the principal nilpotent.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry

namespace LanglandsStatement

/-- **Geometric Satake with the pinned dual group.** Let `G = Spec H` be a connected reductive
group over an algebraically closed field `k` of characteristic zero, `P` its Borel subgroup and
maximal torus (completed to a pinning, of which nothing else enters), and `(Spec Hd, Pd)` a
pinned group dual to it, with `e` the sum of its pinning vectors. The affine Grassmannian can be
realised in lattice ambient varieties by a family `ρ` with the adjoint representation in some
place `j`; for any such, the direct images along the inclusions of the levels are exact and have
fundamental classes, and for every family `γ` of them, with `H` the cohomology, `F_l` its part of
weight `l` and `c` the action of the Chern class of the `j`-th determinant line, there are a
monoidal structure whose product is convolution, a symmetry of it and a monoidal structure on `H`
adding weights and respecting the plain symmetry of vector spaces, such that:

* there are a symmetric monoidal linear equivalence `S` from the representations of `Spec Hd`
  and a monoidal isomorphism `β` from `H ∘ S` to the forgetful functor, taking each `F_l` to the
  `l`-weight space and `c` to the action of `e`;
* this `S` sends the irreducible representation of highest weight `l` to `IC_l`;
* a primitive class of degree two on the affine Grassmannian acts as `c` and has the image `e`;
* every class on the affine Grassmannian acts on `H`, and through `(S, β)` each primitive one has
  an image in the Lie algebra of `Spec Hd`; this map from the primitive part of the cohomology
  ring, a finite sum of classes of several degrees going to the sum of the images, is injective
  and its image is the centraliser of `e`;
* two such pairs `(S, β)` are related by exactly one monoidal isomorphism compatible with `β`.

First proved or stated (we believe): Ginzburg (1995), Perverse sheaves on a loop group and Langlands' duality; Mirković–Vilonen (2007), Geometric Langlands duality and representations of algebraic groups over commutative rings.
See more: zhu-intro-affine-grassmannians p.71
Convention: Gr is a lattice model by any family with the adjoint representation, H and c go by any fundamental classes, both shown to exist; convolution with its associativity is shown to be a monoidal structure; of the pinning of G only B and T enter.
Catalogue: qt-thm-w-gl-geometric-satake-with-pinning -/
theorem geometricSatake_pinning {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.Pinning k H X)
    {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)]
    (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ X)) (hdual : P.IsDual Pd) :
    (∃ (ρ : MatrixRealisation k H) (j : Fin ρ.count), ρ.IsAdjointRepresentation j) ∧
    ∀ (ρ : MatrixRealisation k H) (j : Fin ρ.count), ρ.IsAdjointRepresentation j →
    letI := fun n =>
      SheafOfModules.hasExt.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))
    ∃ (_ : ∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k)))
      (_ : ∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))),
    (∀ n, ∃ (e : ℕ) (γ : Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) e),
      IsFundamentalClass γ) ∧
    ∀ (d : ℕ → ℕ) (γ : ∀ n, Abelian.Ext (DModule.structureSheaf (ρ.latticeAmbient (n + 1) k)).obj
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj
          (DModule.structureSheaf (ρ.latticeAmbient n k)).obj) (d n)),
      (∀ n, IsFundamentalClass (γ n)) →
    let B := P.toBorelTorus
    ∃ (hc : ρ.CommutesWithCup γ (fun n => ρ.determinantClass j n))
      (M : MonoidalCategory (ρ.SatakeCategory B))
      (_ : SymmetricCategory (ρ.SatakeCategory B))
      (_ : (ρ.cohomology B γ).Braided)
      (wt : (ρ.cohomology B γ).Grading (X →+ ℤ)),
      (∃ _ : MonoidalPreadditive (ρ.SatakeCategory B),
        MonoidalLinear k (ρ.SatakeCategory B)) ∧
      ρ.IsConvolutionProduct B (fun A A' => A ⊗ A') ∧
      (∀ A l, wt.part A l = ρ.cohomologyWeightPart B γ A l) ∧ wt.IsMonoidal ∧
      let IsPair := IsPinnedEquivalence (ρ.cohomology B γ)
        (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom)
        (ρ.cohomologyCupMap B hc) Pd.torus Pd.principalNilpotent
      (∃ (S : FDComod k Hd ⥤ ρ.SatakeCategory B) (_ : S.Braided)
          (β : S ⋙ ρ.cohomology B γ ≅ FDComod.forgetModule),
        IsPair S β ∧
        (∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
          Simple V → Pd.IsHighestWeight V l →
            ρ.IsIntersectionCohomologySystem B l.toAddMonoidHom (S.obj V)) ∧
        (∃ x : SatakeTheory.LevelClasses ρ 2,
          SatakeTheory.IsPrimitiveClass ρ γ B x ∧
            SatakeTheory.IsActionOf ρ γ B x (ρ.cohomologyCupMap B hc) ∧
            SatakeTheory.IsLieAlgebraImage ρ γ B S β x Pd.principalNilpotent) ∧
        (∀ (a : ℕ), ∀ x ∈ SatakeTheory.grassmannianCohomology ρ γ a,
          ∃ η, SatakeTheory.IsActionOf ρ γ B x η) ∧
        (∀ (a : ℕ) (x : SatakeTheory.LevelClasses ρ a),
          SatakeTheory.IsPrimitiveClass ρ γ B x →
            ∃ ξ, SatakeTheory.IsLieAlgebraImage ρ γ B S β x ξ) ∧
        (∀ (s : Finset ℕ) (x : ∀ a, SatakeTheory.LevelClasses ρ a)
            (ξ : ℕ → HopfAlgebra.PointDerivation k Hd),
          (∀ a ∈ s, SatakeTheory.IsPrimitiveClass ρ γ B (x a) ∧
            SatakeTheory.IsLieAlgebraImage ρ γ B S β (x a) (ξ a)) →
          ∑ a ∈ s, ξ a = 0 → ∀ a ∈ s, x a = 0) ∧
        ∀ ζ : HopfAlgebra.PointDerivation k Hd, ⁅ζ, Pd.principalNilpotent⁆ = 0 ↔
          ∃ (s : Finset ℕ) (x : ∀ a, SatakeTheory.LevelClasses ρ a)
            (ξ : ℕ → HopfAlgebra.PointDerivation k Hd),
            (∀ a ∈ s, SatakeTheory.IsPrimitiveClass ρ γ B (x a) ∧
              SatakeTheory.IsLieAlgebraImage ρ γ B S β (x a) (ξ a)) ∧
            ζ = ∑ a ∈ s, ξ a) ∧
      ∀ (S S' : FDComod k Hd ⥤ ρ.SatakeCategory B) [S.Braided] [S'.Braided]
        (β : S ⋙ ρ.cohomology B γ ≅ FDComod.forgetModule)
        (β' : S' ⋙ ρ.cohomology B γ ≅ FDComod.forgetModule),
        IsPair S β → IsPair S' β' →
          ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧
            Functor.whiskerRight θ.hom (ρ.cohomology B γ) ≫ β'.hom = β.hom :=
  sorry

end LanglandsStatement

end

import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QCoh
import Canon.InfinityCat.TStructure
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.CommaFinal

/-!
# Cohomology twisted by a sheaf, as a functor

For a functor `Q` to the quasi-coherent sheaves on a prestack `Z`, a sheaf `x` on `Z` and an
integer `n` the functor `F ↦ Γ(Z, Q F ⊗ x)[n]` to sheaves on the point is characterised up to
natural equivalence: the tensor product is transport along coCartesian edges, and the global
sections are the values of a right adjoint of pullback from the point, naturally in `F`.

Here `k` is any commutative ring that contains the rational numbers, the prestacks are any, and the
functors start at any simplicial set; the source works over a field of characteristic zero, with
D-modules on stacks of bundles.  Right adjoints are read for maps of any
simplicial sets, the source's being infinity-categories.

## Main definitions

* `LanglandsStatement.IsTensorWith`: a functor is `F ↦ Q F ⊗ x`.
* `LanglandsStatement.IsRightAdjointOn`: a functor is a right adjoint on the values of another.
* `LanglandsStatement.IsTwistedCohomology`: a functor is `F ↦ Γ(Z, p^* (Q F) ⊗ χ^* x)[n]`.
* `LanglandsStatement.IsPullbackToPoint`: a functor is `Q` read at the point, for `Z` a point.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The functor `T` sends `F` to the tensor product of `Q F` with the sheaf `x`: it is the
composite of a functor to pairs of sheaves, with components `Q` and the constant `x`, and of the
transport along the map that merges two points.  In the source these are D-modules on the stack of
`N`-bundles, tensored with the exponential one by the star version, which for this sheaf is the
tensor product here, of quasi-coherent sheaves on the de Rham prestack, up to a shift; `Z`, `Q` and
`x` may be any.

See more: glc-i-construction-functor p.12
Convention: the tensor product is determined up to natural equivalence, so it is a condition on the functor; the pairs are the fibre of the symmetric monoidal family over the set with two elements. -/
def IsTensorWith {X : SSet.{u + 1}} {Z : Prestack k} (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (Q T : X ⟶ Prestack.QCoh Z) : Prop :=
  ∃ (W : X ⟶ fibre (Prestack.qcohProj Z) (NFin.pt 2))
    (F G₀ G₁ : (fibre (Prestack.qcohProj Z) (NFin.pt 2) : SSet.{u + 1}) ⟶ Prestack.QCoh Z),
    IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.fold 2) F ∧
      IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.rho 2 0) G₀ ∧
      IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.rho 2 1) G₁ ∧
      AreNaturallyEquivalent (W ≫ G₀) Q ∧ AreNaturallyEquivalent (W ≫ G₁) (SSet.const x) ∧
      AreNaturallyEquivalent (W ≫ F) T

/-- The functor `R` gives the values of a right adjoint of `π` at the values of `T`, naturally:
there is a natural map from `π R` to `T` whose component at each object makes the value of `R`
terminal among the objects with an edge from their image to the value of `T`.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.284.
See more: Riehl, Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Lurie, Higher Topos Theory, arXiv:math/0608040, Lemma 5.2.4.1
Convention: the slice is taken in its fat form; such a functor is unique up to natural equivalence. -/
def IsRightAdjointOn {X C D : SSet.{u}} (π : C ⟶ D) (T : X ⟶ D) (R : X ⟶ C) : Prop :=
  ∃ ε : X ⊗ Δ[1] ⟶ D, ι₀ ≫ ε = R ≫ π ∧ ι₁ ≫ ε = T ∧
    ∀ x : X _⦋0⦌, ∃ v : (overObjects π (T.app _ x)) _⦋0⦌,
      SSet.IsHomTerminal _ v ∧ (overObjects.base π (T.app _ x)).app _ v = R.app _ x ∧
        overObjects.homotopy (SSet.yonedaEquiv.symm v) = (SSet.const x ▷ Δ[1]) ≫ ε

/-- The functor `c` sends `F` to the cohomology `Γ(Z, p^* (Q F) ⊗ χ^* x)[n]`, a sheaf on the point,
for maps `p` and `χ` from `Z`; if these are not given they are identities.  On the de Rham prestack
of a space, whose quasi-coherent sheaves are the D-modules, this is de Rham cohomology.  The vacuum
coefficient of a half-twisted D-module `F` on `Bun_G` is the case
`Γ_dR(Bun_N, p^* F ⊗ χ^* e)[2 dim Bun_N]`, for `p` the map to `Bun_G`, `χ` the character of `Bun_N`
and `e` the exponential D-module on the line.

See more: glc-i-construction-functor p.12
Convention: C·(Bun_N, p^!F ⊗ χ^*e) for any Z, Q, x, n in place of (Bun_N)_dR, whose sheaves are D-modules, D-mod_½(Bun_G), e and 2 dim Bun_N; shifts are taken in the infinity-category of functors, where they are those of the values; sheaves on the point stand for complexes of modules over the ground ring. -/
def IsTwistedCohomology {X : SSet.{u + 1}} {Y A Z : Prestack k} (Q : X ⟶ Prestack.QCoh Y)
    (x : (Prestack.QCoh A : SSet.{u + 1}) _⦋0⦌) (n : ℤ)
    (c : X ⟶ Prestack.QCoh (Prestack.point k))
    (p : Z ⟶ Y := by exact eqToHom rfl) (χ : Z ⟶ A := by exact eqToHom rfl) : Prop :=
  ∃ (T : X ⟶ Prestack.QCoh Z) (c₀ : X ⟶ Prestack.QCoh (Prestack.point k)),
    IsTensorWith ((Prestack.underlyingPullback χ).app _ x) (Q ≫ Prestack.underlyingPullback p) T ∧
      IsRightAdjointOn (Prestack.underlyingPullback (Prestack.toPoint Z)) T c₀ ∧
      IsShift ((ihom X).obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})) n
        (homVertexEquiv _ _ c₀) (homVertexEquiv _ _ c)

/-- Without maps the cohomology is `Γ(Z, Q F ⊗ x)[n]`. -/
theorem isTwistedCohomology_iff {X : SSet.{u + 1}} {Z : Prestack k} {Q : X ⟶ Prestack.QCoh Z}
    {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    {c : X ⟶ Prestack.QCoh (Prestack.point k)} :
    IsTwistedCohomology Q x n c ↔
      ∃ (T : X ⟶ Prestack.QCoh Z) (c₀ : X ⟶ Prestack.QCoh (Prestack.point k)),
        IsTensorWith x Q T ∧
          IsRightAdjointOn (Prestack.underlyingPullback (Prestack.toPoint Z)) T c₀ ∧
          IsShift ((ihom X).obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})) n
            (homVertexEquiv _ _ c₀) (homVertexEquiv _ _ c) := by
  have h : Prestack.underlyingPullback (𝟙 Z) = 𝟙 _ := by
    rw [← cancel_mono (Prestack.QCoh Z).ι, Prestack.underlyingPullback, Subcomplex.lift_ι,
      Prestack.pullback_id, Category.comp_id, Category.id_comp]
  rw [IsTwistedCohomology, eqToHom_refl, h, Category.comp_id]
  rfl

/-- The functor `c` reads `Q` at the point: composed with pullback along the map from `Z` to the
point it is naturally equivalent to `Q`.  For `Z` a point this makes `c` the pullback of `Q` to
the point.

See more: glc-i-construction-functor p.12
Convention: stated without choosing the point, as pullback along the map to the point inverts the pullback to the point when Z is a point. -/
def IsPullbackToPoint {X : SSet.{u + 1}} {Z : Prestack k} (Q : X ⟶ Prestack.QCoh Z)
    (c : X ⟶ Prestack.QCoh (Prestack.point k)) : Prop :=
  AreNaturallyEquivalent (c ≫ Prestack.underlyingPullback (Prestack.toPoint Z)) Q

end LanglandsStatement

end

import Canon.AlgebraicGeometry.IndCoh.Singularities
import Mathlib.Algebra.MvPolynomial.Monad

universe u v w w'

open CategoryTheory Limits MvPolynomial Pretriangulated

namespace AlgebraicGeometry.QuasiSmooth

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] (f : τ → MvPolynomial σ k)

/-- The closed subset `Sing(Z)_{Z'} = cl(Sing(Z) ×_Z Z') ⊆ Sing(Z)` for the hypersurface section
`Z' = pt ×_{𝔸¹} Z` cut out by a function `g` on `Z`. It consists of the points `(x, ξ)` of
`Sing(Z)` with `g(x) = 0`, i.e. the zero locus in `Spec 𝒪(Sing Z)` of the pullback of `g`
along `Sing(Z) → Z`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §6.2.7, unnumbered.
Catalogue: rt-con-closed-subset-sing-z-twisted-object-f. -/
def singAlong (g : MvPolynomial σ k) : Set (PrimeSpectrum (SingRing f)) :=
  PrimeSpectrum.zeroLocus {algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (rename Sum.inl g)}

namespace CohomologicalOperators

variable {f} {E : Type w} [Category.{w'} E] [Preadditive E] [HasShift E ℤ] [HasZeroObject E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] (d : CohomologicalOperators f E)

/-- The distinguished triangle `F --g--> F → Cone(g) → F[1]` on the action of a function `g` on an
object `F` of `IndCoh(Z)`. The third vertex and the two remaining maps are a chosen completion
of `g_F`, so the triangle is defined up to non-unique isomorphism.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §6.2.7, unnumbered.
Catalogue: rt-con-closed-subset-sing-z-twisted-object-f. -/
noncomputable def scalarConeTriangle (g : MvPolynomial σ k) (F : E) : Triangle E :=
  Triangle.mk ((d.scalar g).app F)
    (distinguished_cocone_triangle ((d.scalar g).app F)).choose_spec.choose
    (distinguished_cocone_triangle ((d.scalar g).app F)).choose_spec.choose_spec.choose

/-- The twisted object `F' = Cone(g : F → F) ∈ Coh(Z)` of a coherent sheaf `F` and a function `g`
on `Z`. It is the third vertex of `scalarConeTriangle`, and it is coherent because `Coh(Z)` is a
triangulated subcategory.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §6.2.7, unnumbered.
Catalogue: rt-con-closed-subset-sing-z-twisted-object-f. -/
noncomputable def scalarCone [d.isCoh.IsTriangulated] (g : MvPolynomial σ k)
    (F : d.isCoh.FullSubcategory) : d.isCoh.FullSubcategory :=
  haveI := d.isClosedUnderIsomorphisms_isCoh
  ⟨(d.scalarConeTriangle g F.obj).obj₃, d.isCoh.ext_of_isTriangulatedClosed₃
    (d.scalarConeTriangle g F.obj)
    (distinguished_cocone_triangle _).choose_spec.choose_spec.choose_spec F.property F.property⟩

end CohomologicalOperators

/-- The data of the hypersurface test scheme that detects a point `(z, ξ)` of the singular support,
for the presentation `Z = pt ×_V U` with `U = 𝔸^σ`, `V = 𝔸^τ` and `s = f`. The data are:
* a point `z ∈ Z(k)`;
* a covector `0 ≠ ξ ∈ H^{-1}(T_z^* Z) = ker(df_z^*) ⊆ V^*`, so that `(z, ξ) ∈ Sing(Z)`;
* a function `φ : V → 𝔸¹` with `φ(pt) = 0` and differential `ξ` at `pt`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §7.3.5, unnumbered.
Catalogue: rt-con-hypersurface-test-scheme-detecting-singular-support-point. -/
structure HypersurfaceTest where
  /-- The point `z ∈ Z(k)`. -/
  z : σ → k
  /-- `z` lies on `Z`: `f(z) = 0`. -/
  eval_z (j : τ) : eval z (f j) = 0
  /-- The covector `ξ ∈ V^* = k^τ`. -/
  ξ : τ → k
  /-- `ξ ≠ 0`. -/
  ξ_ne_zero : ξ ≠ 0
  /-- `ξ ∘ df_z = 0`: `ξ ∈ H^{-1}(T_z^* Z)`, i.e. `(z, ξ) ∈ Sing(Z)`. -/
  jacobian_ξ (i : σ) : ∑ j, ξ j * eval z (pderiv i (f j)) = 0
  /-- The function `φ : V → 𝔸¹`. -/
  φ : MvPolynomial τ k
  /-- `φ` sends `pt` to `0`. -/
  eval_zero_φ : eval 0 φ = 0
  /-- The differential of `φ` at `pt` is `ξ`. -/
  eval_zero_pderiv_φ (j : τ) : eval 0 (pderiv j φ) = ξ j

namespace HypersurfaceTest

variable {f} (T : HypersurfaceTest f)

/-- The test scheme `Z'' = U ×^L_{𝔸¹} pt` attached to `(z, ξ)` and the chosen `φ`. It is the
derived zero locus in `U = 𝔸^σ` of the single function `φ ∘ s = φ(f₁, …, f_τ)`, presented by one
equation indexed by `PUnit` in the universe of `σ`. `Z ↪ Z''` is the closed embedding induced by
`φ`; its singularities are `Sing(Z'') = Spec (SingRing T.testScheme)`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and the geometric Langlands
conjecture*, §7.3.5, unnumbered.
Catalogue: rt-con-hypersurface-test-scheme-detecting-singular-support-point. -/
noncomputable def testScheme : PUnit.{v + 1} → MvPolynomial σ k :=
  fun _ => bind₁ f T.φ

end HypersurfaceTest

end AlgebraicGeometry.QuasiSmooth

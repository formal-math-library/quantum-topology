import Canon.Algebra.PDG.GrothendieckGroup
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.RingTheory.Support

universe u v w w'

open CategoryTheory Limits MvPolynomial DirectSum

namespace AlgebraicGeometry.QuasiSmooth

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] (f : τ → MvPolynomial σ k)

/-- The coordinate ring `𝒪(Sing Z) = Sym_{H⁰(𝒪_Z)} H¹(T_Z)` of the stack of singularities of the
derived zero locus `Z = 𝔸^σ ×^L_{𝔸^τ} {0}` of `f`. `H¹(T_Z)` is the cokernel of the Jacobian
`H⁰(𝒪_Z)^σ → H⁰(𝒪_Z)^τ`, so this is `k[x_σ, y_τ]` modulo the `f_j(x)` (the base `Z^cl`) and the
Jacobian relations `∑ⱼ (∂fⱼ/∂xᵢ)(x) yⱼ`, `i ∈ σ`. `Sing(Z) = Spec (SingRing f)`; its points over
`z ∈ Z^cl` are the `ξ ∈ H^{-1}(T*_z Z) = ker(df_z^*)`, and the grading by degree in `y` makes it
conical.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §B.3.3, unnumbered.
Catalogue: rt-con-stack-singularities-sing. -/
abbrev SingRing :=
  MvPolynomial (σ ⊕ τ) k ⧸ Ideal.span (Set.range (fun j => rename Sum.inl (f j)) ∪
    Set.range fun i : σ => ∑ j, rename Sum.inl (pderiv i (f j)) * X (Sum.inr j))

/-- The zero section `Z^cl ⊆ Sing(Z)`: the points with `ξ = 0`, the zero locus of the `y_j`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §B.3.3, unnumbered.
Catalogue: rt-con-stack-singularities-sing. -/
def zeroSection : Set (PrimeSpectrum (SingRing f)) :=
  PrimeSpectrum.zeroLocus
    (Set.range fun j : τ => algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (X (Sum.inr j)))

/-- A subset `N ⊆ Sing(Z)` is *conical Zariski-closed*: the zero locus of a set of polynomials each
homogeneous in the `y_j` (weight `0` on the `x_i`, `1` on the `y_j`), i.e. closed, `𝔾_m`-stable.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §B.3.3, unnumbered.
Catalogue: rt-con-stack-singularities-sing. -/
def IsConicalClosed (N : Set (PrimeSpectrum (SingRing f))) : Prop :=
  ∃ s : Set (MvPolynomial (σ ⊕ τ) k),
    (∀ p ∈ s, ∃ m, p.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1 : σ ⊕ τ → ℕ) m) ∧
      N = PrimeSpectrum.zeroLocus (algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) '' s)

variable {E : Type w} [Category.{w'} E] [Preadditive E] [HasShift E ℤ]

/-- The graded endomorphisms `End^*(M) = ⨁ₙ Hom(M, M[n])` of an object of a category with
a `ℤ`-shift, the degree-`n` part being Mathlib's `ShiftedHom M M n`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §21.1.5,
unnumbered.
Catalogue: rt-def-singular-support-3. -/
abbrev GradedEnd (M : E) := ⨁ n : ℤ, ShiftedHom M M n

variable (E) in
/-- The operators on the homotopy category `E` of `IndCoh(Z)` from which singular support is
computed, with a class `isCoh` of objects that is not yet said to be all of `Coh(Z)`; for that see
`CohomologicalOperators`. The functions on `𝔸^σ` act by endomorphisms of the identity, and each
generator `y_j` of `H¹(T_Z)` acts by a natural transformation `Id → [2]` (cohomological degree 2).
For each `M` this gives the `𝒪(Sing Z)`-module structure on `End^*(M)`: `a` acts in degree `n` by
`φ ↦ a_{M[n]} ∘ φ`, and `y_j` sends degree `n` to degree `n + 2` by `φ ↦ (y_j)_{M[n]} ∘ φ`. The
module laws force `f_j` and the Jacobian relations to act by zero. The operators are Hochschild
classes, so they commute with the shift (for `y_j` without sign, its degree `2` being even).
`End^*(M)` is a finite `𝒪(Sing Z)`-module for `M` in `isCoh` (Gulliksen, AG Thm 4.1.8), stated for
`k` a field and `σ` finite, the generality of the source. -/
structure _root_.ComplementaryLemmas.CohomologicalOperatorData where
  /-- `Coh(Z) ⊆ IndCoh(Z)`. -/
  isCoh : ObjectProperty E
  /-- `Coh(Z)` is closed under isomorphisms. -/
  isClosedUnderIsomorphisms_isCoh : isCoh.IsClosedUnderIsomorphisms
  /-- A function `a` on `𝔸^σ` acting on `IndCoh(Z)` (through `H⁰(𝒪_Z)`). -/
  scalar : MvPolynomial σ k → (𝟭 E ⟶ 𝟭 E)
  /-- The functions on `𝔸^σ` commute with the shift. -/
  scalar_app_shift (p : MvPolynomial σ k) (X : E) (a : ℤ) :
    (scalar p).app (X⟦a⟧) = ((scalar p).app X)⟦a⟧'
  /-- The operator `y_j : Id → [2]`. -/
  op : τ → (𝟭 E ⟶ shiftFunctor E (2 : ℤ))
  /-- The operators `y_j` commute with the shift (no sign: their degree `2` is even). -/
  op_app_shift (j : τ) (X : E) (a : ℤ) :
    (op j).app (X⟦a⟧) = ((op j).app X)⟦a⟧' ≫ (shiftFunctorComm E 2 a).hom.app X
  /-- `𝒪(Sing Z)` acting on `End^*(M)`. -/
  endModule (M : E) : Module (SingRing f) (GradedEnd M)
  smul_C (M : E) (a : MvPolynomial σ k) (n : ℤ) (φ : ShiftedHom M M n) :
    letI := endModule M
    algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (rename Sum.inl a) •
        DirectSum.of (fun n : ℤ => ShiftedHom M M n) n φ =
      DirectSum.of (fun n : ℤ => ShiftedHom M M n) n (φ ≫ (scalar a).app (M⟦n⟧))
  smul_X (M : E) (j : τ) (n : ℤ) (φ : ShiftedHom M M n) :
    letI := endModule M
    algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f) (X (Sum.inr j)) •
        DirectSum.of (fun n : ℤ => ShiftedHom M M n) n φ =
      DirectSum.of (fun n : ℤ => ShiftedHom M M n) (n + 2)
        (φ ≫ (op j).app (M⟦n⟧) ≫ (shiftFunctorAdd' E n 2 (n + 2) rfl).inv.app M)
  /-- Gulliksen: `End^*(M)` is a finite `𝒪(Sing Z)`-module for `M` coherent (`k` a field, `σ`
  finite). -/
  finite_endModule (M : E) (hM : isCoh M) (hk : IsField k) (hσ : Finite σ) :
    letI := endModule M
    Module.Finite (SingRing f) (GradedEnd M)

variable (E) in
/-- A system of cohomological operators for `Z` on a category `E` that stands for the homotopy
category of `IndCoh(Z)`: the operators of `ComplementaryLemmas.CohomologicalOperatorData`, where the
coherent objects `Coh(Z) ⊆ IndCoh(Z)` are exactly the compact objects of `E`, as they are in
`IndCoh(Z) = Ind(Coh(Z))`.

The operators of Arinkin and Gaitsgory are canonical; these laws do not determine them. Nothing
ties `E` to `Z`, and one category can carry several systems: on `IndCoh` of the affine line the
functions may act through a translation, and for `Z = pt ×_{𝔸²} pt` the operators `y₀` and `y₁`
may be exchanged. All that is defined from a system `d` below, its singular supports first of all,
depends on `d`. The canonical operators are `DerivedGeometry.DG.singularityAction`, and the singular
support that belongs to them is `DerivedGeometry.DG.singularSupport`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §21.1.5,
unnumbered.
Catalogue: rt-def-singular-support-3. -/
structure CohomologicalOperators extends ComplementaryLemmas.CohomologicalOperatorData f E where
  /-- `Coh(Z)` consists of the compact objects of `IndCoh(Z)`. -/
  isCoh_iff_isCompact (M : E) : isCoh M ↔ PDG.IsCompact.{w'} M

namespace CohomologicalOperators

variable {f} (d : CohomologicalOperators f E)

/-- The singular support `SingSupp(M) ⊆ Sing(Z)` of a coherent sheaf `M ∈ Coh(Z)`
(Arinkin–Gaitsgory), for the system `d` of cohomological operators: the support of
`End^*(M) = ⨁ₙ Ext^n(M, M)` as a module over `𝒪(Sing Z) = Sym H¹(T_Z)`. Conical and
Zariski-closed, `End^*(M)` being graded and finitely generated (Gulliksen). Another system on the
same category may give another subset.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §21.1.5,
unnumbered.
Catalogue: rt-def-singular-support-3. -/
def singSupp (M : d.isCoh.FullSubcategory) : Set (PrimeSpectrum (SingRing f)) :=
  letI := d.endModule M.obj
  Module.support (SingRing f) (GradedEnd M.obj)

/-- `Coh_N(Z) ⊆ Coh(Z)`: the full subcategory of coherent sheaves with `SingSupp(M) ⊆ N`, for
`N ⊆ Sing(Z)` conical Zariski-closed.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §21.1.6,
unnumbered.
Catalogue: rt-def-ind-coherent-sheaves-prescribed-singular-support. -/
def cohWithSupport (N : {N // IsConicalClosed f N}) : ObjectProperty d.isCoh.FullSubcategory :=
  fun M => d.singSupp M ⊆ N.1

section Pretriangulated

variable [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- `Coh(Z)` generates `IndCoh(Z)` as a localizing subcategory: every object lies in every
isomorphism-closed triangulated subcategory closed under coproducts (indexed by `Type w'`)
containing `Coh(Z)`, `IndCoh(Z) = Ind(Coh(Z))` being compactly generated by `Coh(Z)`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §21.1.6,
unnumbered.
Catalogue: rt-def-ind-coherent-sheaves-prescribed-singular-support. -/
structure _root_.ComplementaryLemmas.CohomologicalOperatorData.CohGenerates
    (d : ComplementaryLemmas.CohomologicalOperatorData f E) : Prop where
  generates (P : ObjectProperty E) : P.IsClosedUnderIsomorphisms → P.IsTriangulated →
    (∀ ι : Type w', P.IsClosedUnderColimitsOfShape (Discrete ι)) → d.isCoh ≤ P → ∀ F, P F

/-- `IndCoh_N(Z) ⊆ IndCoh(Z)`, the ind-completion of `Coh_N(Z)`: the localizing subcategory
generated by `Coh_N(Z)`, i.e. the objects lying in every isomorphism-closed triangulated
subcategory closed under coproducts (indexed by `Type w'`) containing `Coh_N(Z)`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, *The stack of local systems with
restricted variation and geometric Langlands theory with nilpotent singular support*, §21.1.6,
unnumbered.
Catalogue: rt-def-ind-coherent-sheaves-prescribed-singular-support. -/
def indCohWithSupport (N : {N // IsConicalClosed f N}) : ObjectProperty E :=
  fun F => ∀ P : ObjectProperty E, P.IsClosedUnderIsomorphisms → P.IsTriangulated →
    (∀ ι : Type w', P.IsClosedUnderColimitsOfShape (Discrete ι)) →
    (∀ M, d.cohWithSupport N M → P M.obj) → P F

end Pretriangulated

end CohomologicalOperators

end AlgebraicGeometry.QuasiSmooth

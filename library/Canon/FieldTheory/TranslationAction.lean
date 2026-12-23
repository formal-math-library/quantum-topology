/-
Smooth actions of translations on prefactorization algebras on Euclidean space.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.FieldTheory.Prefactorization
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Translations of a prefactorization algebra

A prefactorization algebra on `ℝⁿ` is translation invariant when translations give isomorphisms
between its values on an open and on the translated open, compatibly with all products, and the
products of translated elements depend smoothly on the translations, with derivatives given by
derivations `∂/∂xᵢ`. It is topological when these derivations are null homotopic by commuting
derivations of degree `-1`, and locally constant on balls when the maps of inclusions of open
balls are quasi-isomorphisms.

The values are convenient vector spaces, given by sets of linear forms, and all structure maps are
bounded, which for multilinear maps of convenient vector spaces is to be smooth. A family of
elements is smooth when each of the forms of it is.

## Main definitions

* `PrefactorizationAlgebra.Derivation`: derivations of a given degree.
* `PrefactorizationAlgebra.translateOpens`: the translate of an open subset.
* `PrefactorizationAlgebra.TranslationAction`: smooth actions of the translations.
* `PrefactorizationAlgebra.TranslationAction.TrivialisingHomotopy`: the data `η₁, …, ηₙ` of a
  topological theory.
* `PrefactorizationAlgebra.IsLocallyConstantOnBalls`: local constancy on open balls.
-/

universe v u w

open CategoryTheory TopologicalSpace
open scoped ContDiff

namespace PrefactorizationAlgebra

variable {R : Type u} [CommRing R]

section Derivation

variable {X : Type w} [TopologicalSpace X]

/-- A derivation of degree `k` of a prefactorization algebra: linear maps of degree `k` on all its
values that commute with the extension maps, satisfy the graded Leibniz rule for every product
of disjoint opens; so they kill the unit.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, 4.8: derivations of a prefactorization algebra)
Convention: the Leibniz rule is asked for products of two opens and of none, which give it for all finite families. -/
structure Derivation (F : PrefactorizationAlgebra.{v} R X) (k : ℤ) where
  /-- The map on the value of an open in each degree. -/
  app (U : Opens X) {p q : ℤ} (h : p + k = q) : (F.obj U).X p →ₗ[R] (F.obj U).X q
  app_extend {U V : Opens X} (hUV : U ≤ V) {p q : ℤ} (h : p + k = q) (a : (F.obj U).X p) :
    app V h ((F.extend hUV).f p a) = (F.extend hUV).f q (app U h a)
  app_mul {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (hd : Disjoint U V) {p q r s : ℤ}
    (hr : p + q = r) (hs : r + k = s) (a : (F.obj U).X p) (b : (F.obj V).X q) :
    app W hs (F.mul hU hV hd hr a b) =
      F.mul hU hV hd (by omega) (app U rfl a) b +
        (k * p).negOnePow • F.mul hU hV hd (by omega) a (app V rfl b)

/-- A derivation kills the unit, the unit being its own square. -/
theorem Derivation.app_one {F : PrefactorizationAlgebra.{v} R X} {k : ℤ} (D : F.Derivation k) :
    D.app ⊥ rfl F.one = 0 := by
  have h := D.app_mul (le_refl ⊥) (le_refl ⊥) disjoint_bot_left (zero_add 0) (s := 0 + k) rfl
    F.one F.one
  rw [mul_zero, Int.negOnePow_zero, one_smul, F.one_mul, F.one_mul, F.extend_refl,
    F.mul_comm (le_refl ⊥) (le_refl ⊥) disjoint_bot_left _ (D.app ⊥ rfl F.one) F.one, mul_zero,
    Int.negOnePow_zero, one_smul, F.one_mul, F.extend_refl] at h
  simpa using h

end Derivation

section Translation

variable {n : ℕ}

/-- The translate `x + U` of an open subset.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, 4.8: the translate of an open subset) -/
def translateOpens (x : EuclideanSpace ℝ (Fin n)) (U : Opens (EuclideanSpace ℝ (Fin n))) :
    Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨(fun y => y - x) ⁻¹' U, U.isOpen.preimage (continuous_id.sub continuous_const)⟩

/-- The tuples of translations that keep the opens `U j` inside `W` and pairwise disjoint: the
domain of the product of translated elements. -/
def translationDomain {k : ℕ} (U : Fin k → Opens (EuclideanSpace ℝ (Fin n)))
    (W : Opens (EuclideanSpace ℝ (Fin n))) : Set (Fin k → EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ j, translateOpens (x j) (U j) ≤ W) ∧
    Pairwise fun i j => Disjoint (translateOpens (x i) (U i)) (translateOpens (x j) (U j))}

/-- A smooth action of the translations of `ℝⁿ` on a prefactorization algebra whose values are
convenient vector spaces and whose structure maps are bounded: bounded isomorphisms from the value
of each open to that of its translates, forming an action and commuting with extension maps,
products and the unit, and bounded derivations `deriv i` of degree zero commuting with the
differential and with one another (an action of the abelian Lie algebra `ℝⁿ`), such that for opens
`U j` and elements `a j` of their values the product of the translates of the `a j` by `x j` is
smooth in `x` where it is defined, with partial derivative in the `i`-th coordinate of `x j` the
product in which `deriv i` is applied to `a j`.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, 4.8: smoothly translation-invariant prefactorization algebras)
Convention: differentiable values are convenient vector spaces given by the linear forms `probe`, with bounded structure maps, and a family is smooth when it is under each of these forms, the weak test of smoothness; it is asked on the interior of the domain of definition; `deriv` is a datum, as in the source. -/
structure TranslationAction [Algebra ℝ R]
    (F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n)))
    (probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)) where
  isConvenientOn (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) :
    letI := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
    IsConvenientOn (fun φ : probe U p => φ.1) Set.univ
  isScalarlyBoundedMap_d (U : Opens (EuclideanSpace ℝ (Fin n))) (p q : ℤ) :
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe U q => φ.1) Set.univ
      ((F.obj U).d p q)
  isScalarlyBounded_mul {U V W : Opens (EuclideanSpace ℝ (Fin n))} (hU : U ≤ W) (hV : V ≤ W)
    (hd : Disjoint U V) {p q r : ℤ} (hr : p + q = r) (A : Set ((F.obj U).X p))
    (B : Set ((F.obj V).X q)) (_ : IsScalarlyBounded (fun φ : probe U p => φ.1) A)
    (_ : IsScalarlyBounded (fun φ : probe V q => φ.1) B) :
    IsScalarlyBounded (fun φ : probe W r => φ.1)
      (Set.image2 (fun a b => F.mul hU hV hd hr a b) A B)
  /-- The translation by `x` from `U` to its translate `V`. -/
  translate {x : EuclideanSpace ℝ (Fin n)} {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (h : translateOpens x U = V) : F.obj U ⟶ F.obj V
  isScalarlyBoundedMap_translate {x : EuclideanSpace ℝ (Fin n)}
    {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : translateOpens x U = V) (p : ℤ) :
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe V p => φ.1) Set.univ
      ((translate h).f p)
  translate_zero {U : Opens (EuclideanSpace ℝ (Fin n))}
    (h : translateOpens (0 : EuclideanSpace ℝ (Fin n)) U = U) : translate h = 𝟙 (F.obj U)
  translate_add {x y : EuclideanSpace ℝ (Fin n)} {U V W : Opens (EuclideanSpace ℝ (Fin n))}
    (h : translateOpens x U = V) (h' : translateOpens y V = W)
    (h'' : translateOpens (x + y) U = W) : translate h ≫ translate h' = translate h''
  translate_extend {x : EuclideanSpace ℝ (Fin n)}
    {U U' V V' : Opens (EuclideanSpace ℝ (Fin n))} (h : translateOpens x U = V)
    (h' : translateOpens x U' = V') (hU : U ≤ U') (hV : V ≤ V') :
    translate h ≫ F.extend hV = F.extend hU ≫ translate h'
  translate_mul {x : EuclideanSpace ℝ (Fin n)}
    {U V W U' V' W' : Opens (EuclideanSpace ℝ (Fin n))} (hx : translateOpens x U = U')
    (hy : translateOpens x V = V') (hz : translateOpens x W = W') (hU : U ≤ W) (hV : V ≤ W)
    (hd : Disjoint U V) (hU' : U' ≤ W') (hV' : V' ≤ W') (hd' : Disjoint U' V') {p q r : ℤ}
    (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj V).X q) :
    (translate hz).f r (F.mul hU hV hd hr a b) =
      F.mul hU' hV' hd' hr ((translate hx).f p a) ((translate hy).f q b)
  translate_one {x : EuclideanSpace ℝ (Fin n)}
    (h : translateOpens x (⊥ : Opens (EuclideanSpace ℝ (Fin n))) = ⊥) :
    (translate h).f 0 F.one = F.one
  /-- The infinitesimal translation `∂/∂xᵢ`. -/
  deriv : Fin n → F.Derivation 0
  isScalarlyBoundedMap_deriv (i : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) :
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe U p => φ.1) Set.univ
      ((deriv i).app U (add_zero p))
  deriv_d (i : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p) :
    (deriv i).app U (add_zero (p + 1)) ((F.obj U).d p (p + 1) a) =
      (F.obj U).d p (p + 1) ((deriv i).app U (add_zero p) a)
  deriv_comm (i j : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ) (a : (F.obj U).X p) :
    (deriv i).app U (add_zero p) ((deriv j).app U (add_zero p) a) =
      (deriv j).app U (add_zero p) ((deriv i).app U (add_zero p) a)
  smooth {k : ℕ} (U : Fin k → Opens (EuclideanSpace ℝ (Fin n)))
    (W : Opens (EuclideanSpace ℝ (Fin n))) {p : Fin k → ℤ} {r : ℤ} (hr : ∑ j, p j = r)
    (a : ∀ j, (F.obj (U j)).X (p j)) (φ : (F.obj W).X r → ℝ) (_ : φ ∈ probe W r) :
    ∃ g : (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ,
      (∀ x (hx : x ∈ translationDomain U W),
        g x = φ (F.prod _ hx.1 hx.2 hr fun j => (translate rfl).f (p j) (a j))) ∧
      ContDiffOn ℝ ∞ g (interior (translationDomain U W)) ∧
      ∀ x (hx : x ∈ interior (translationDomain U W)) (j : Fin k) (i : Fin n),
        fderiv ℝ g x (Pi.single j (EuclideanSpace.single i 1)) =
          φ (F.prod _ (interior_subset hx).1 (interior_subset hx).2 hr fun l =>
            (translate rfl).f (p l)
              (Function.update a j ((deriv i).app (U j) (add_zero (p j)) (a j)) l))

/-- The linear forms of the values separate points. -/
theorem TranslationAction.separating [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n))}
    {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction probe) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (a b : (F.obj U).X p) (h : ∀ φ ∈ probe U p, φ a = φ b) : a = b := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
  have hc := τ.isConvenientOn U p
  refine sub_eq_zero.1 (hc.eq_zero _ trivial fun φ => ?_)
  have e := hc.map_add φ (a - b) trivial b trivial
  rw [sub_add_cancel, h φ φ.2] at e
  exact right_eq_add.1 e

/-- The linear forms of the values are linear over the real numbers. -/
theorem TranslationAction.probe_add [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n))}
    {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction probe) (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ)
    (φ : (F.obj U).X p → ℝ) (hφ : φ ∈ probe U p) (c : ℝ) (a b : (F.obj U).X p) :
    φ (algebraMap ℝ R c • a + b) = c * φ a + φ b := by
  let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ R)
  have hc := τ.isConvenientOn U p
  have e := hc.map_add ⟨φ, hφ⟩ (c • a) trivial b trivial
  rw [hc.map_smul ⟨φ, hφ⟩ c a trivial] at e
  exact e

/-- A trivialisation up to homotopy of the infinitesimal translations: bounded derivations `η i` of
degree `-1` that graded commute with one another and satisfy `d η i + η i d = ∂/∂xᵢ`.

See more: standard notion (Costello and Gwilliam, Factorization algebras in quantum field theory 1, 4.8: translations that are homotopically trivial; Elliott and Safronov, Topological twists of supersymmetric observables)
Convention: sources differ: the η i are asked to graded commute only with one another, as in the theorem on local constancy of topological theories; that they also commute with the deriv j and with translations, as in de Rham translation invariance, is not asked, so that such structures are special cases. -/
structure TranslationAction.TrivialisingHomotopy [Algebra ℝ R]
    {F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n))}
    {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}
    (τ : F.TranslationAction probe) where
  /-- The homotopy in the direction `i`. -/
  η : Fin n → F.Derivation (-1)
  isScalarlyBoundedMap_η (i : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ}
    (h : p + -1 = q) :
    IsScalarlyBoundedMap (fun φ : probe U p => φ.1) (fun φ : probe U q => φ.1) Set.univ
      ((η i).app U h)
  η_comm (i j : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) {p q r : ℤ} (h : p + -1 = q)
    (h' : q + -1 = r) (a : (F.obj U).X p) :
    (η i).app U h' ((η j).app U h a) = -(η j).app U h' ((η i).app U h a)
  η_d (i : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) {p q r : ℤ} (h : p + -1 = q)
    (h' : r + -1 = p) (a : (F.obj U).X p) :
    (F.obj U).d q p ((η i).app U h a) + (η i).app U h' ((F.obj U).d p r a) =
      (τ.deriv i).app U (add_zero p) a

/-- Local constancy on balls: for open balls `B ⊆ B'` the map from the value of `B` to that of
`B'` is a quasi-isomorphism.

See more: costello-gwilliam-factorization-algebra p.10
See more: costello-gwilliam-factorization-algebra p.3
Convention: the disks are the round discs D(x,r) of p.3 with r > 0, so the open balls; other opens homeomorphic to ℝⁿ are not asked. It is stated for any prefactorization algebra, as p.10 also uses it, so descent is no part of it. -/
def IsLocallyConstantOnBalls (F : PrefactorizationAlgebra.{v} R (EuclideanSpace ℝ (Fin n))) :
    Prop :=
  ∀ (c c' : EuclideanSpace ℝ (Fin n)) (r r' : ℝ), 0 < r → 0 < r' →
    ∀ (h : (⟨Metric.ball c r, Metric.isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin n))) ≤
      ⟨Metric.ball c' r', Metric.isOpen_ball⟩), QuasiIso (F.extend h)

end Translation

end PrefactorizationAlgebra

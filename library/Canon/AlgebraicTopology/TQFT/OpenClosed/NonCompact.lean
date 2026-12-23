import Canon.AlgebraicTopology.TQFT.Frobenius
import Canon.AlgebraicTopology.TQFT.OpenClosed.DGOperations
import Canon.Lemmas.ComplementaryLemmas.Cobar.Hochschild
import Canon.RingTheory.Frobenius.Trace
import Canon.RingTheory.GradedAlgebra.Coalgebra
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Open and closed strings on the cochain level, and non-compact theories

The branes of the Chas–Sullivan theory of a manifold `X` are its submanifolds.  The strings from
`Y` to `Z` form the cobar complex of the dg modules `Ω(Y)` and `Ω(Z)` over the dg algebra `Ω(X)` of
differential forms, and the closed strings form the Hochschild complex of `Ω(X)`.

## Main definitions

* `CobarComplex M N`: the cobar complex of two dg modules over a dg algebra;
* `ChasSullivanComplex A`: the Hochschild cochain complex of a dg algebra, with its product
  `hochschildCup`;
* `YonedaAInfinityCategory M`: the A∞-category of a family of dg modules;
* `SubmanifoldBrane`: a brane on a submanifold, on the level of cohomology;
* `NonCompactTQFT`: a theory that is defined on cobordisms with outgoing boundary only.
-/

open CategoryTheory MonoidalCategory Limits ClosedOrientedManifold DerivedGeometry
open ComplementaryLemmas ComplementaryLemmas.Cobar ComplementaryLemmas.DGOperations
open scoped TensorProduct

noncomputable section

universe u v

section Cobar

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- The differential from the cochains of degree `n` to those of degree `n + 1`. -/
def ComplementaryLemmas.Cobar.differential (M N : DGModule A) (n : ℤ) :
    cochains M N n →ₗ[k] cochains M N (n + 1) where
  toFun f := ⟨cobarD n f.1, f.2.1.cobarD n, f.2.2.cobarD⟩
  map_add' f g := Subtype.ext (funext₂ (cobarD_add n f.1 g.1))
  map_smul' c f := Subtype.ext (funext₂ (cobarD_smul n c f.1))

/-- The cobar resolution `B_A(M; N)` of two dg modules over a dg algebra `A`, the total complex of
`Hom(M; N) → Hom(A ⊗ M; N) → Hom(A ⊗ A ⊗ M; N) → ⋯`.  The strings from a submanifold `Y` of `X` to a
submanifold `Z` are the complex `B_{Ω(X)}(Ω(Y); Ω(Z))`.

A cochain of degree `n` is a family of maps `(a₁, …, aₚ, x) ↦ f(a₁, …, aₚ; x)` from
`A × ⋯ × A × M` to `N`, one for each `p`, that are linear in each variable and lower the sum of the
degrees by `n - p`.  Up to signs, its differential is `d f(a₁, …, aₚ; x) + a₁ f(a₂, …, aₚ; x)` plus
the values of `f` with `d aᵢ` in place of `aᵢ`, with `d x` in place of `x`, with `aᵢ aᵢ₊₁` in place
of two neighbours and with `aₚ x` in place of the last two.

See more: moore-segal-dbranes-ktheory-2d-tft p.42 ; moore-segal-dbranes-ktheory-2d-tft p.43
Convention: degrees are homological, so forms of degree `i` have degree `-i`. The differential displayed in the source is the whole one if `A`, `M` and `N` have degree zero. In general their own differentials are part of it, and the signs are those of letters with one degree more. -/
def CobarComplex (M N : DGModule A) : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of k (cochains M N n))
    (fun n => ModuleCat.ofHom (differential M N n)) fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun f : cochains M N n =>
        Subtype.ext (funext₂ (cobarD_cobarD f.2.1 n)))

/-- The Yoneda composition of a cochain `f` of degree `n` from `L` to `N` and a cochain `g` from `N`
to `P`: up to signs, its value at `(a₁, …, aₚ; x)` is the sum over `q` of
`g(a₁, …, a_q; f(a_{q+1}, …, aₚ; x))`.

See more: moore-segal-dbranes-ktheory-2d-tft p.43 -/
def yonedaComp (L N P : DGModule A) (n m : ℤ) :
    cochains L N n →ₗ[k] cochains N P m →ₗ[k] cochains L P (n + m) :=
  LinearMap.mk₂ k (fun f g => ⟨composite n g.1 f.1, g.2.1.composite f.2.1 n, g.2.2.composite f.2.2⟩)
    (fun f f' g => Subtype.ext (funext₂ (composite_add_right g.2.1 n f.1 f'.1)))
    (fun c f g => Subtype.ext (funext₂ (composite_smul_right g.2.1 n c f.1)))
    (fun f g g' => Subtype.ext (funext₂ (composite_add_left n g.1 g'.1 f.1)))
    (fun c f g => Subtype.ext (funext₂
      (composite_map n (DistribSMul.toAddMonoidHom P.carrier c) g.1 f.1)))

variable (A) in
/-- The functions `f` on words in `A` with values in `A` for which
`(a₁, …, aₚ; b) ↦ f(a₁, …, aₚ) b` is a cochain of degree `n`. -/
def ComplementaryLemmas.Cobar.hochschildCochains (n : ℤ) :
    Submodule k (List A.carrier → A.carrier) where
  carrier := {f | extend f ∈ cochains (DGModule.self A) (DGModule.self A) n}
  add_mem' {f g} hf hg := by
    change extend (f + g) ∈ cochains (DGModule.self A) (DGModule.self A) n
    rw [extend_add]
    exact add_mem hf hg
  zero_mem' := by
    change extend 0 ∈ cochains (DGModule.self A) (DGModule.self A) n
    rw [extend_zero]
    exact zero_mem _
  smul_mem' c f hf := by
    change extend (c • f) ∈ cochains (DGModule.self A) (DGModule.self A) n
    rw [extend_smul]
    exact Submodule.smul_mem _ c hf

variable (A) in
/-- The differential of a function `f` on words in `A` with values in `A`: that of the cochain
`(a₁, …, aₚ; b) ↦ f(a₁, …, aₚ) b`, at `b = 1`. -/
def ComplementaryLemmas.Cobar.hochschildDifferential (n : ℤ) :
    hochschildCochains A n →ₗ[k] hochschildCochains A (n + 1) where
  toFun f := ⟨fun l => cobarD (N := DGModule.self A) n (extend f.1) l (1 : A.carrier), by
    change extend _ ∈ cochains (DGModule.self A) (DGModule.self A) (n + 1)
    rw [cobarD_extend f.2]
    exact (differential _ _ n ⟨_, f.2⟩).2⟩
  map_add' f g := Subtype.ext (funext fun l => by
    change cobarD (N := DGModule.self A) n (extend (f.1 + g.1)) l (1 : A.carrier) = _
    rw [extend_add]
    exact cobarD_add n _ _ l _)
  map_smul' c f := Subtype.ext (funext fun l => by
    change cobarD (N := DGModule.self A) n (extend (c • f.1)) l (1 : A.carrier) = _
    rw [extend_smul]
    exact (cobarD_smul n c _ l _).trans (Algebra.smul_def (A := A.carrier) c _).symm)

/-- The closed string cochains of the Chas–Sullivan theory: the Hochschild complex of the dg algebra
`A = Ω(X)`.

A cochain of degree `n` is a family of maps `(a₁, …, aₚ) ↦ f(a₁, …, aₚ)` from `A × ⋯ × A` to `A`,
one for each `p`, that are linear in each variable and lower the sum of the degrees by `n - p`.  Up
to signs, its differential is `d f(a₁, …, aₚ) + a₁ f(a₂, …, aₚ) + f(a₁, …, aₚ₋₁) aₚ` plus the values
of `f` with `d aᵢ` in place of `aᵢ` and with `aᵢ aᵢ₊₁` in place of two neighbours.

See more: moore-segal-dbranes-ktheory-2d-tft p.43
Convention: the source also mentions the Hochschild complex of an A∞-category, which is equivalent to this one of the dg algebra `A`. Degrees and signs are those of `CobarComplex`, with `(a₁, …, aₚ; b) ↦ f(a₁, …, aₚ) b` as the cochain from `A` to `A`. -/
def ChasSullivanComplex (A : DGAlgCat.{u} k) : CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.of (fun n => ModuleCat.of k (hochschildCochains A n))
    (fun n => ModuleCat.ofHom (hochschildDifferential A n)) fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun f : hochschildCochains A n =>
        Subtype.ext (funext fun l => by
          change cobarD (N := DGModule.self A) (n + 1) (extend fun l =>
            cobarD (N := DGModule.self A) n (extend f.1) l (1 : A.carrier)) l (1 : A.carrier) = 0
          rw [cobarD_extend f.2]
          exact cobarD_cobarD (N := DGModule.self A) f.2.1 n l _))

/-- The product of the closed string algebra, for cochains `f` and `g` of degrees `m` and `n`: up to
signs, its value at `(a₁, …, aₚ)` is the sum over `q` of `f(a₁, …, a_q) g(a_{q+1}, …, aₚ)`.

See more: moore-segal-dbranes-ktheory-2d-tft p.43 -/
def hochschildCup {m n : ℤ} (f : hochschildCochains A m) (g : hochschildCochains A n) :
    hochschildCochains A (m + n) :=
  ⟨fun l => ((m * n).negOnePow : ℤ) •
    composite (N := DGModule.self A) n (extend f.1) (extend g.1) l (1 : A.carrier), by
    have h : extend (fun l => ((m * n).negOnePow : ℤ) •
        composite (N := DGModule.self A) n (extend f.1) (extend g.1) l (1 : A.carrier)) =
          ((m * n).negOnePow : ℤ) • composite (N := DGModule.self A) n (extend f.1) (extend g.1) :=
      funext₂ fun l b => (smul_mul_assoc _ _ _).trans
        (congrArg _ (composite_extend n f.1 g.1 l b).symm)
    change extend _ ∈ cochains (DGModule.self A) (DGModule.self A) (m + n)
    rw [h, add_comm]
    exact (((m * n).negOnePow : ℤ) • yonedaComp _ _ _ n m ⟨_, g.2⟩ ⟨_, f.2⟩).2⟩

variable (A) in
/-- The identity element of the closed string algebra: it is `1` at the empty word, and zero at all
others.

See more: moore-segal-dbranes-ktheory-2d-tft p.43 -/
def hochschildOne : hochschildCochains A 0 :=
  ⟨fun
    | [] => 1
    | _ :: _ => 0, by
    have h0 : ∀ x : A.carrier, (0 : A.carrier) * x = 0 := zero_mul
    refine ⟨⟨fun l c a b l' (x : A.carrier) => ?_, fun l c (x : A.carrier) (y : A.carrier) => ?_⟩,
      fun l e h m (x : A.carrier) hx => ?_⟩
    · rcases l with _ | ⟨e, l⟩ <;>
      · change 0 * x = algebraMap k A.carrier c * (0 * x) + 0 * x
        rw [h0, mul_zero, add_zero]
    · rcases l with _ | ⟨e, l⟩
      · change 1 * (algebraMap k A.carrier c * x + y) = algebraMap k A.carrier c * (1 * x) + 1 * y
        simp only [one_mul]
      · change 0 * (algebraMap k A.carrier c * x + y) = algebraMap k A.carrier c * (0 * x) + 0 * y
        rw [h0, h0, h0, mul_zero, add_zero]
    · rcases h with _ | ⟨ha, h⟩
      · have hx' : x ∈ A.deg m := hx
        change 1 * x ∈ A.deg _
        rw [one_mul]
        simpa using hx'
      · change 0 * x ∈ A.deg _
        rw [h0]
        exact zero_mem _⟩

variable {Obj : Type u} (M : Obj → DGModule A)

/-- The graded spaces of morphisms of the category of branes: the morphisms from `Y` to `Z` are the
sum of the terms of the cobar complex of `M Y` and `M Z`.

See more: moore-segal-dbranes-ktheory-2d-tft p.43 -/
def cobarQuiver : GradedLinearQuiver.{v, u} k where
  Obj := Obj
  Hom Y Z := DirectSum ℤ fun n => cochains (M Y) (M Z) n
  homDeg Y Z n := LinearMap.range (DirectSum.lof k ℤ (fun n => cochains (M Y) (M Z) n) n)
  isInternal Y Z := by
    let l := DirectSum.lof k ℤ (fun n => cochains (M Y) (M Z) n)
    let e := DFinsupp.mapRange.linearMap (R := k) fun n => (l n).rangeRestrict
    have he : ∀ n (m : cochains (M Y) (M Z) n),
        e (DirectSum.of (fun n => cochains (M Y) (M Z) n) n m) =
          DirectSum.of (fun n => LinearMap.range (l n)) n ⟨_, LinearMap.mem_range_self _ m⟩ :=
      fun n m => DFinsupp.mapRange_single (hf := fun i => map_zero _)
    refine Function.bijective_iff_has_inverse.2 ⟨e, fun x => ?_, fun x => ?_⟩
    · induction x using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]
      | of n y =>
        obtain ⟨y, m, rfl⟩ := y
        exact (congrArg e (DirectSum.coeAddMonoidHom_of _ _ _)).trans (he n m)
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    · induction x using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]
      | of n y => exact (congrArg _ (he n y)).trans (DirectSum.coeAddMonoidHom_of _ _ _)
      | add x y hx hy => rw [map_add, map_add, hx, hy]

namespace ComplementaryLemmas.Cobar

/-- The sum of the terms of the cobar complex of `M Y` and `M Z`. -/
abbrev TotalHom (Y Z : Obj) : Type u := DirectSum ℤ fun n => cochains (M Y) (M Z) n

/-- A cochain of degree `n` as an element of the sum. -/
abbrev single {Y Z : Obj} (n : ℤ) : cochains (M Y) (M Z) n →ₗ[k] TotalHom M Y Z :=
  DirectSum.lof k ℤ (fun n => cochains (M Y) (M Z) n) n

/-- The differential on the sum. -/
def totalD (Y Z : Obj) : TotalHom M Y Z →ₗ[k] TotalHom M Y Z :=
  DirectSum.toModule k ℤ _ fun n => single M (n + 1) ∘ₗ differential (M Y) (M Z) n

/-- The Yoneda composition on the sum, with the sign `(-1) ^ n` for a first cochain of degree
`n`. -/
def totalMul (Y Z W : Obj) : TotalHom M Y Z →ₗ[k] TotalHom M Z W →ₗ[k] TotalHom M Y W :=
  DirectSum.toModule k ℤ _ fun n => LinearMap.flip (DirectSum.toModule k ℤ _ fun i =>
    LinearMap.flip ((n.negOnePow : ℤ) •
      (yonedaComp (M Y) (M Z) (M W) n i).compr₂ (single M (n + i))))

theorem totalD_single {Y Z : Obj} {n : ℤ} (f : cochains (M Y) (M Z) n) :
    totalD M Y Z (single M n f) = single M (n + 1) (differential _ _ n f) := by
  rw [totalD, DirectSum.toModule_lof]
  rfl

theorem totalMul_single {Y Z W : Obj} {n i : ℤ} (f : cochains (M Y) (M Z) n)
    (g : cochains (M Z) (M W) i) : totalMul M Y Z W (single M n f) (single M i g) =
      (n.negOnePow : ℤ) • single M (n + i) (yonedaComp _ _ _ n i f g) := by
  rw [totalMul, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof]
  rfl

theorem single_congr {Y Z : Obj} {n i : ℤ} {f : cochains (M Y) (M Z) n}
    {g : cochains (M Y) (M Z) i} (h : n = i) (hfg : f.1 = g.1) : single M n f = single M i g := by
  subst h
  rw [Subtype.ext hfg]

theorem single_cast {Y Z : Obj} {n i : ℤ} (h : n = i) (f : cochains (M Y) (M Z) n) :
    single M n f = single M i ⟨f.1, h ▸ f.2⟩ :=
  single_congr M h rfl

theorem totalD_totalD {Y Z : Obj} {n : ℤ} (f : cochains (M Y) (M Z) n) :
    totalD M Y Z (totalD M Y Z (single M n f)) = 0 := by
  have h : differential _ _ (n + 1) (differential _ _ n f) = 0 :=
    Subtype.ext (funext₂ (cobarD_cobarD f.2.1 n))
  rw [totalD_single, totalD_single, h, map_zero]

theorem totalD_totalMul {Y Z W : Obj} {n i : ℤ} (f : cochains (M Y) (M Z) n)
    (g : cochains (M Z) (M W) i) :
    totalD M Y W (totalMul M Y Z W (single M n f) (single M i g)) +
        totalMul M Y Z W (totalD M Y Z (single M n f)) (single M i g) =
      (n.negOnePow : ℤ) • totalMul M Y Z W (single M n f) (totalD M Z W (single M i g)) := by
  rw [totalMul_single, map_zsmul, totalD_single, totalD_single, totalMul_single, totalD_single,
    totalMul_single, negOnePow_smul_self, single_cast M (add_right_comm n 1 i),
    single_cast M (add_assoc n i 1).symm]
  have e : ∀ (z w : ℤ) (a b : cochains (M Y) (M W) (n + i + 1)),
      z • single M _ a + w • single M _ b = single M _ (z • a + w • b) := fun z w a b => by
    rw [map_add, map_zsmul, map_zsmul]
  rw [e]
  refine congrArg _ (Subtype.ext (funext₂ fun l x => ?_))
  change (n.negOnePow : ℤ) • cobarD (n + i) (composite n g.1 f.1) l x +
    ((n + 1).negOnePow : ℤ) • composite (n + 1) g.1 (cobarD n f.1) l x =
      composite n (cobarD i g.1) f.1 l x
  rw [cobarD_composite g.2.1, smul_add, negOnePow_smul_self, Int.negOnePow_succ, Units.val_neg,
    neg_smul, add_neg_cancel_right]

theorem totalMul_totalMul {Y Z W U : Obj} {n i j : ℤ} (f : cochains (M Y) (M Z) n)
    (g : cochains (M Z) (M W) i) (h : cochains (M W) (M U) j) :
    totalMul M Y W U (totalMul M Y Z W (single M n f) (single M i g)) (single M j h) =
      (n.negOnePow : ℤ) •
        totalMul M Y Z U (single M n f) (totalMul M Z W U (single M i g) (single M j h)) := by
  have e := map_zsmul ((totalMul M Y W U).flip (single M j h)) (n.negOnePow : ℤ)
    (single M (n + i) (yonedaComp _ _ _ n i f g))
  rw [totalMul_single, ← LinearMap.flip_apply, e, LinearMap.flip_apply, totalMul_single,
    totalMul_single, map_zsmul, totalMul_single, single_cast M (add_assoc n i j).symm]
  simp only [smul_smul]
  refine congrArg₂ (· • ·) ?_ (congrArg _ (Subtype.ext (funext₂ fun l x => ?_)))
  · rw [Int.negOnePow_add, Units.val_mul]
    ring
  · exact (composite_assoc h.2.1 i n g.1 f.1 l x).symm

theorem isDG : IsDG (Q := cobarQuiver M) (totalD M) (totalMul M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro Y Z n _ ⟨f, rfl⟩
    exact ⟨_, (totalD_single M f).symm⟩
  · rintro Y Z W n i _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨(n.negOnePow : ℤ) • yonedaComp _ _ _ n i f g,
      (map_zsmul _ _ _).trans (totalMul_single M f g).symm⟩
  · rintro Y Z n _ ⟨f, rfl⟩
    exact totalD_totalD M f
  · rintro Y Z W n i _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact totalD_totalMul M f g
  · rintro Y Z W U n i j _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩ ⟨h, rfl⟩
    exact totalMul_totalMul M f g h

end ComplementaryLemmas.Cobar

/-- A homogeneous cochain as an arrow of `cobarQuiver M`.

See more: moore-segal-dbranes-ktheory-2d-tft p.43 -/
def cobarArrow {Y Z : Obj} {n : ℤ} (f : cochains (M Y) (M Z) n) :
    @Quiver.Hom (cobarQuiver M).Obj _ Y Z :=
  ⟨n, single M n f, f, rfl⟩

/-- The A∞-category of the branes `Y` with dg modules `M Y` over a dg algebra `A`.  For the
submanifolds `Y` of `X` these are `Ω(Y)` over `Ω(X)`.

The morphisms from `Y` to `Z` are the cochains of the cobar complex of `M Y` and `M Z`.  The first
operation is its differential, and the second is, with a sign, the Yoneda composition.

See more: moore-segal-dbranes-ktheory-2d-tft p.43
Convention: on these cochains the Yoneda composition is strictly associative, so all operations on three or more morphisms are zero. The second operation on `f` and `g`, with `f` of degree `n`, is `(-1)^n` times their composite. -/
def YonedaAInfinityCategory : AInfinityCategory (cobarQuiver M) :=
  (isDG M).toAInfinityCategory

end Cobar

section Brane

/-- A D-brane on a map `Y → X` of compact oriented manifolds, on the level of cohomology over a
field `k`.

The graded algebras `C = H*(X)` and `H = H*(Y)` are finite-dimensional and commutative up to the
sign of two odd classes.  The integrals over `X` and `Y` vanish outside the degrees `dimX` and
`dimY` and make `C` and `H` Frobenius algebras.  The pushforward is the adjoint of the pullback for
the two integrals.  The open strings are the matrices over `H` of size `rank`.

See more: moore-segal-dbranes-ktheory-2d-tft p.41
Convention: the coefficients are any field, not only the complex numbers, and any such algebras `C` and `H` are allowed. The constant `openConstant` of the open string trace is not zero, since the open strings are to form a Frobenius algebra. -/
structure SubmanifoldBrane {k C H : Type*} [Field k] [Ring C] [Algebra k C] [FiniteDimensional k C]
    [Ring H] [Algebra k H] [FiniteDimensional k H] (𝒞 : ℕ → Submodule k C) [GradedAlgebra 𝒞]
    (ℋ : ℕ → Submodule k H) [GradedAlgebra ℋ] where
  /-- `C` is graded commutative. -/
  commX : GradedAlgebra.IsGradedComm 𝒞
  /-- `H` is graded commutative. -/
  commY : GradedAlgebra.IsGradedComm ℋ
  /-- The dimension of `X`. -/
  dimX : ℕ
  /-- The dimension of `Y`. -/
  dimY : ℕ
  /-- The integral over `X`. -/
  integralX : C →ₗ[k] k
  /-- The integral over `Y`. -/
  integralY : H →ₗ[k] k
  /-- The integral over `X` vanishes outside the degree `dimX`. -/
  integralX_eq_zero : ∀ {i : ℕ} {c : C}, c ∈ 𝒞 i → i ≠ dimX → integralX c = 0
  /-- The integral over `Y` vanishes outside the degree `dimY`. -/
  integralY_eq_zero : ∀ {i : ℕ} {h : H}, h ∈ ℋ i → i ≠ dimY → integralY h = 0
  /-- The integral over `X` makes `C` a Frobenius algebra. -/
  integralX_isFrobeniusTrace : integralX.IsFrobeniusTrace
  /-- The integral over `Y` makes `H` a Frobenius algebra. -/
  integralY_isFrobeniusTrace : integralY.IsFrobeniusTrace
  /-- The pullback of classes from `X` to `Y`. -/
  pullback : C →ₐ[k] H
  /-- The pullback keeps the degree. -/
  pullback_mem : ∀ {i : ℕ} {c : C}, c ∈ 𝒞 i → pullback c ∈ ℋ i
  /-- The pushforward of classes from `Y` to `X`. -/
  pushforward : H →ₗ[k] C
  /-- The pushforward is the adjoint of the pullback. -/
  integralX_pushforward_mul : ∀ h c, integralX (pushforward h * c) = integralY (h * pullback c)
  /-- The size of the matrices. -/
  rank : ℕ
  /-- The factor of the open string trace. -/
  openConstant : k
  /-- The factor is a unit. -/
  openConstant_isUnit : IsUnit openConstant

namespace SubmanifoldBrane

variable {k C H : Type*} [Field k] [Ring C] [Algebra k C] [FiniteDimensional k C]
  [Ring H] [Algebra k H] [FiniteDimensional k H] {𝒞 : ℕ → Submodule k C} [GradedAlgebra 𝒞]
  {ℋ : ℕ → Submodule k H} [GradedAlgebra ℋ] (B : SubmanifoldBrane 𝒞 ℋ)

/-- The open algebra `H*(Y) ⊗ Mat_N` of the brane, the matrices over `H`.

See more: moore-segal-dbranes-ktheory-2d-tft p.41 -/
abbrev OpenAlgebra := Matrix (Fin B.rank) (Fin B.rank) H

/-- The open string trace `Ψ ↦ θ_o ∫_Y Tr Ψ`.

See more: moore-segal-dbranes-ktheory-2d-tft p.41 -/
def openTrace : B.OpenAlgebra →ₗ[k] k :=
  B.openConstant • (B.integralY ∘ₗ Matrix.traceLinearMap (Fin B.rank) k H)

/-- The map from closed to open strings that takes a class `c` to the matrix with its pullback on
the diagonal.

See more: moore-segal-dbranes-ktheory-2d-tft p.41 -/
def openInclusion : C →+* B.OpenAlgebra :=
  (Matrix.scalar (Fin B.rank)).comp (B.pullback : C →+* H)

/-- The map from open to closed strings, `Ψ ↦ θ_o f_*(Tr Ψ)`.

See more: moore-segal-dbranes-ktheory-2d-tft p.41 -/
def openAdjoint : B.OpenAlgebra →ₗ[k] C :=
  B.openConstant • (B.pushforward ∘ₗ Matrix.traceLinearMap (Fin B.rank) k H)

end SubmanifoldBrane

end Brane

variable {n : ℕ} {C : OrientedBordismCategory.{u} n}

/-- Every connected component of `W` meets the outgoing end.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.2, p. 43 prose.
Catalogue: qt-def-non-compact-theory. -/
def ClosedOrientedManifold.Cobordism.IsPositiveBoundary {Y₀ Y₁ : ClosedOrientedManifold.{u} n}
    (W : Cobordism Y₀ Y₁) : Prop :=
  ∀ w : W.W, ∃ y : Y₁, W.inclOut y ∈ connectedComponent w

/-- The cobordism classes with a representative every component of which meets the outgoing end.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.2, p. 43 prose.
Catalogue: qt-def-non-compact-theory. -/
def ClosedOrientedManifold.DisjointUnionMonoidal.positiveBoundary (S : DisjointUnionMonoidal C) :
    MorphismProperty S.Cob :=
  fun Y Y' f => ∃ W : Cobordism Y Y', W.toClass = f ∧ W.IsPositiveBoundary

/-- A non-compact theory: a symmetric monoidal theory `Z` defined only on the cobordisms every
component of which has non-empty outgoing boundary.
See more: Moore–Segal, D-branes and K-theory in 2D topological field theory, §6.2, p. 43 prose.
Catalogue: qt-def-non-compact-theory. -/
structure NonCompactTQFT (K : Type v) [Field K] (S : DisjointUnionMonoidal C) where
  obj : S.Cob → ModuleCat.{v} K
  map : ∀ {Y Y' : S.Cob} (f : Y ⟶ Y'), S.positiveBoundary f → (obj Y ⟶ obj Y')
  map_id : ∀ (Y : S.Cob) h, map (𝟙 Y) h = 𝟙 (obj Y)
  map_comp : ∀ {Y Y' Y'' : S.Cob} (f : Y ⟶ Y') (g : Y' ⟶ Y'') hf hg hfg,
    map (f ≫ g) hfg = map f hf ≫ map g hg
  ε : 𝟙_ (ModuleCat.{v} K) ⟶ obj (𝟙_ S.Cob)
  μ : ∀ Y Y' : S.Cob, obj Y ⊗ obj Y' ⟶ obj (Y ⊗ Y')
  isIso_ε : IsIso ε
  isIso_μ : ∀ Y Y', IsIso (μ Y Y')
  μ_natural : ∀ {X Y X' Y' : S.Cob} (f : X ⟶ Y) (g : X' ⟶ Y') hf hg hfg,
    (map f hf ⊗ₘ map g hg) ≫ μ Y Y' = μ X X' ≫ map (f ⊗ₘ g) hfg
  associativity : ∀ (X Y Z : S.Cob) h, μ X Y ▷ obj Z ≫ μ (X ⊗ Y) Z ≫ map (α_ X Y Z).hom h =
    (α_ (obj X) (obj Y) (obj Z)).hom ≫ obj X ◁ μ Y Z ≫ μ X (Y ⊗ Z)
  left_unitality : ∀ (X : S.Cob) h,
    (λ_ (obj X)).hom = ε ▷ obj X ≫ μ (𝟙_ S.Cob) X ≫ map (λ_ X).hom h
  right_unitality : ∀ (X : S.Cob) h,
    (ρ_ (obj X)).hom = obj X ◁ ε ≫ μ X (𝟙_ S.Cob) ≫ map (ρ_ X).hom h
  map_twist : ∀ (Y Y' : S.Cob) (W : Cobordism (Y ⊗ Y' : S.Cob) (Y' ⊗ Y : S.Cob)), S.IsTwist W →
    ∀ h (x : obj Y) (y : obj Y'),
      (μ Y Y' ≫ map W.toClass h).hom (x ⊗ₜ[K] y) = (μ Y' Y).hom (y ⊗ₜ[K] x)

end

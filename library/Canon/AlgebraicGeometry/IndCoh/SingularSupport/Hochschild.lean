import Canon.AlgebraicGeometry.IndCoh.Hochschild
import Canon.AlgebraicGeometry.IndCoh.QuasiSmooth
import Canon.AlgebraicGeometry.IndCoh.Singularities
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps

universe w w' u' v u v₂ u₂

open CategoryTheory Limits MonoidalCategory Opposite Simplicial MvPolynomial

set_option linter.checkUnivs false

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]

/-- An evenly graded commutative algebra `A = ⨁ᵢ 𝒜 i` (`𝒜 i` in cohomological degree `2i`) acting
on `c`: a map of graded algebras `A → ⨁ᵢ Ext^{2i}(c, c)`, additive, unital, multiplicative.
See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL(2)*, §0.4.2,
unnumbered.
Catalogue: rt-def-singular-support-9. -/
structure EvenExtAction {A : Type w} [CommRing A] (𝒜 : ℕ → AddSubgroup A) [GradedRing 𝒜]
    (c : C) where
  /-- `a ∈ 𝒜 i ↦ Hom(c, c[2i])`. -/
  toHom (i : ℕ) : 𝒜 i →+ ShiftedHom c c (2 * (i : ℤ))
  map_one : toHom 0 ⟨1, SetLike.GradedOne.one_mem⟩ =
    ShiftedHom.mk₀ _ (by simp only [Nat.cast_zero, mul_zero]) (𝟙 c)
  map_mul (i j : ℕ) (a : 𝒜 i) (b : 𝒜 j) :
    toHom (i + j) ⟨a * b, SetLike.GradedMul.mul_mem a.2 b.2⟩ =
      (toHom j b).comp (toHom i a) (by push_cast; ring)

/-- The singular support of `c` over `Spec A` (Quillen): the support of the graded `A`-module
`⨁ₙ Hom(c, c[n])`, `a` acting on `x` by `Σᵢ aᵢ · x` (`aᵢ` the components of `a`), i.e. the primes
containing the annihilator of some homogeneous `x` (componentwise, the degrees being distinct).
See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL(2)*, §0.4.2,
unnumbered.
Catalogue: rt-def-singular-support-9. -/
def EvenExtAction.support {A : Type w} [CommRing A] {𝒜 : ℕ → AddSubgroup A} [GradedRing 𝒜]
    {c : C} (φ : EvenExtAction 𝒜 c) : Set (PrimeSpectrum A) :=
  {p | ∃ (n : ℤ) (x : ShiftedHom c c n), ∀ a : A,
    (∀ i, x.comp (φ.toHom i (DirectSum.decompose 𝒜 a i)) rfl = 0) → a ∈ p.asIdeal}

namespace Triangulated.TStructure

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [MonoidalCategory C] (t : TStructure C)

/-- `L` is a line bundle: `⊗`-invertible and flat (`L ⊗ -` preserves the heart of `t`;
for `Z` derived, `O_Z` itself is not in the heart).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, Remark 2.2.9.
Catalogue: rt-def-virtual-dimension. -/
def IsLineBundle (L : C) : Prop :=
  (∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C)) ∧ ∀ M : C, t.heart M → t.heart (L ⊗ M)

/-- `n` is the virtual dimension of `Z` with dualizing complex `ω` (`C = QCoh(Z)`, `t` standard):
`ω[-n]` is a line bundle.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, Remark 2.2.9.
Catalogue: rt-def-virtual-dimension. -/
def IsVirtualDimension (ω : C) (n : ℤ) : Prop :=
  t.IsLineBundle (ω⟦-n⟧)

end Triangulated.TStructure

namespace Functor

omit [Preadditive C] [HasShift C ℤ] in
/-- `f : Z → W` is Gorenstein (for `fShriek = f^! : QCoh(W) → QCoh(Z)`): `f^!(O_W)` is
`⊗`-invertible. In `QCoh(Z)` the `⊗`-invertible objects are exactly the line bundles shifted by a
locally constant integer (an invertible module over a connective ring is locally a shift of a line
bundle), so this is the condition used in the source. A single global shift (`f^!(O_W)[-n]`
a line bundle for one `n`) would be narrower: `Z = pt ⊔ (pt ×^L_{𝔸¹} pt)`, with `ω_Z` equal to `O`
on one component and to `O[-1]` on the other, is quasi-smooth, hence Gorenstein (Corollary 2.2.8),
but no single shift of `ω_Z` is a line bundle. `f^!` is taken on `QCoh`, not on `IndCoh`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §2.2.6, unnumbered.
Catalogue: rt-def-gorenstein-morphism. -/
def IsGorenstein [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (fShriek : D ⥤ C) : Prop :=
  ∃ L' : C, Nonempty (fShriek.obj (𝟙_ D) ⊗ L' ≅ 𝟙_ C)

end Functor

end CategoryTheory

namespace AlgebraicGeometry

/-- The graded algebra `A = HC(pt/V) ⊗ Γ(U, O_U) = Sym(V) ⊗_k Γ(U, O_U)` (`HC(pt/V)` formal,
`Sym^i(V)` in degree `2i`, the grading `HochschildActingAlgebra.grading`), `R = Γ(U, O_U)`;
`Spec A = V^* × U`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.2, equations (5.8), (5.9).
Catalogue: rt-con-e2-algebra-hc-acting-hc. -/
abbrev HochschildActingAlgebra (k W R : Type u) [CommRing k] [AddCommGroup W] [Module k W]
    [CommRing R] [Algebra k R] : Type u :=
  TensorProduct k (SymmetricAlgebra k W) R

namespace HochschildActingAlgebra

open TensorProduct DirectSum

variable (k W R : Type u) [CommRing k] [AddCommGroup W] [Module k W] [CommRing R] [Algebra k R]

/-- `V ⊗ 1 ⊆ Sym(V) ⊗ R`, the generators of degree `1`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.2, equations (5.8), (5.9).
Catalogue: rt-con-e2-algebra-hc-acting-hc. -/
def generators : Submodule k (SymmetricAlgebra k W ⊗[k] R) :=
  Submodule.map (Algebra.TensorProduct.includeLeft : SymmetricAlgebra k W →ₐ[k] _).toLinearMap
    (LinearMap.range (SymmetricAlgebra.ι k W))

/-- `1 ⊗ R ⊆ Sym(V) ⊗ R`, the coefficients, of degree `0`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.2, equations (5.8), (5.9).
Catalogue: rt-con-e2-algebra-hc-acting-hc. -/
def coefficients : Subalgebra k (SymmetricAlgebra k W ⊗[k] R) :=
  (Algebra.TensorProduct.includeRight : R →ₐ[k] SymmetricAlgebra k W ⊗[k] R).range

/-- The grading of `A = Sym(V) ⊗ R`: the piece `Sym^i(V) ⊗ R`, spanned by the products of `i`
vectors `v ⊗ 1` and one `1 ⊗ r`, in degree `i` (cohomological degree `2i`, the convention of
`EvenExtAction`).
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.2, equations (5.8), (5.9).
Catalogue: rt-con-e2-algebra-hc-acting-hc. -/
def grading (i : ℕ) : Submodule k (SymmetricAlgebra k W ⊗[k] R) :=
  generators k W R ^ i * Subalgebra.toSubmodule (coefficients k W R)

variable {k W R}

/-- The grading is multiplicative.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.2, equations (5.8), (5.9).
Catalogue: rt-con-e2-algebra-hc-acting-hc. -/
instance gradedMonoid : SetLike.GradedMonoid (grading k W R) where
  one_mem := by
    have h := Submodule.mul_mem_mul (SetLike.GradedOne.one_mem (A := (generators k W R ^ ·)))
      ((Subalgebra.mem_toSubmodule (coefficients k W R)).2 (one_mem _))
    rwa [mul_one] at h
  mul_mem i j a b ha hb := by
    refine Submodule.mul_induction_on ha (fun p hp s hs => ?_) fun x y hx hy => ?_
    · refine Submodule.mul_induction_on hb (fun p' hp' s' hs' => ?_) fun x y hx hy => ?_
      · rw [mul_mul_mul_comm]
        refine Submodule.mul_mem_mul
          (SetLike.GradedMul.mul_mem (A := (generators k W R ^ ·)) hp hp') ?_
        exact (Subalgebra.mem_toSubmodule _).2
          (mul_mem ((Subalgebra.mem_toSubmodule _).1 hs) ((Subalgebra.mem_toSubmodule _).1 hs'))
      · rw [mul_add]
        exact add_mem hx hy
    · rw [add_mul]
      exact add_mem hx hy

variable (k W R) in
/-- `v ↦ v ⊗ 1` into the degree-`1` summand of `⨁ᵢ Sym^i(V) ⊗ R`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.2, equations (5.8), (5.9).
Catalogue: rt-con-e2-algebra-hc-acting-hc. -/
noncomputable def gradingι : W →ₗ[k] ⨁ i, grading k W R i :=
  DirectSum.lof k ℕ (fun i => grading k W R i) 1 ∘ₗ
    ((Algebra.TensorProduct.includeLeft : SymmetricAlgebra k W →ₐ[k] _).toLinearMap ∘ₗ
      SymmetricAlgebra.ι k W).codRestrict _ fun w => by
    have hw : SymmetricAlgebra.ι k W w ⊗ₜ (1 : R) ∈ generators k W R ^ 1 := by
      rw [Submodule.pow_one]
      exact ⟨_, LinearMap.mem_range_self _ w, rfl⟩
    have h := Submodule.mul_mem_mul hw
      ((Subalgebra.mem_toSubmodule (coefficients k W R)).2 (one_mem _))
    rwa [mul_one] at h

variable (k W R) in
/-- `r ↦ 1 ⊗ r` into the degree-`0` summand of `⨁ᵢ Sym^i(V) ⊗ R`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.2, equations (5.8), (5.9).
Catalogue: rt-con-e2-algebra-hc-acting-hc. -/
noncomputable def gradingIncludeRight : R →ₐ[k] ⨁ i, grading k W R i :=
  AlgHom.ofLinearMap (DirectSum.lof k ℕ (fun i => grading k W R i) 0 ∘ₗ
    LinearMap.codRestrict _
      (Algebra.TensorProduct.includeRight : R →ₐ[k] SymmetricAlgebra k W ⊗[k] R).toLinearMap
      fun r => by
        have h := Submodule.mul_mem_mul (SetLike.GradedOne.one_mem (A := (generators k W R ^ ·)))
          ((Subalgebra.mem_toSubmodule (coefficients k W R)).2 ⟨r, rfl⟩)
        rwa [one_mul] at h)
    (by
      rw [DirectSum.one_def]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext rfl rfl))
    (fun x y => by
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext rfl
        (show (1 : SymmetricAlgebra k W) ⊗ₜ (x * y) = (1 ⊗ₜ x) * (1 ⊗ₜ y) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul])))

variable (k W R) in
/-- `Sym(V) → ⨁ᵢ Sym^i(V) ⊗ R`, the lift of `gradingι`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.2, equations (5.8), (5.9).
Catalogue: rt-con-e2-algebra-hc-acting-hc. -/
noncomputable def gradingSym : SymmetricAlgebra k W →ₐ[k] ⨁ i, grading k W R i :=
  SymmetricAlgebra.lift (R := k) (M := W) (A := ⨁ i, grading k W R i) (gradingι k W R)

variable (k W R) in
/-- The decomposition `Sym(V) ⊗ R → ⨁ᵢ Sym^i(V) ⊗ R` into homogeneous components.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.2, equations (5.8), (5.9).
Catalogue: rt-con-e2-algebra-hc-acting-hc. -/
noncomputable def gradingDecompose : SymmetricAlgebra k W ⊗[k] R →ₐ[k] ⨁ i, grading k W R i :=
  Algebra.TensorProduct.lift (gradingSym k W R) (gradingIncludeRight k W R)
    fun _ _ => Commute.all (S := ⨁ i, grading k W R i) _ _

/-- `A = ⨁ᵢ Sym^i(V) ⊗ R` as a graded `k`-algebra.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.2, equations (5.8), (5.9).
Catalogue: rt-con-e2-algebra-hc-acting-hc. -/
noncomputable instance gradedAlgebra : GradedAlgebra (grading k W R) :=
  have hpow (i : ℕ) : generators k W R ^ i ≤ grading k W R i := fun x hx => by
    have h := Submodule.mul_mem_mul hx
      ((Subalgebra.mem_toSubmodule (coefficients k W R)).2 (one_mem _))
    rwa [mul_one] at h
  have hι (w : W) : SymmetricAlgebra.ι k W w ⊗ₜ (1 : R) ∈ grading k W R 1 :=
    hpow 1 (by
      rw [Submodule.pow_one]
      exact ⟨_, LinearMap.mem_range_self _ w, rfl⟩)
  have hr (r : R) : (1 : SymmetricAlgebra k W) ⊗ₜ r ∈ grading k W R 0 := by
    have h := Submodule.mul_mem_mul (SetLike.GradedOne.one_mem (A := (generators k W R ^ ·)))
      ((Subalgebra.mem_toSubmodule (coefficients k W R)).2 ⟨r, rfl⟩)
    rwa [one_mul] at h
  have hdι (w : W) : gradingDecompose k W R (SymmetricAlgebra.ι k W w ⊗ₜ 1) =
      DirectSum.of (fun i => grading k W R i) 1 ⟨_, hι w⟩ := by
    rw [gradingDecompose, Algebra.TensorProduct.lift_tmul, map_one]
    refine (mul_one (M := ⨁ i, grading k W R i) _).trans ?_
    rw [gradingSym, SymmetricAlgebra.lift_ι_apply]
    rfl
  have hdr (r : R) : gradingDecompose k W R ((1 : SymmetricAlgebra k W) ⊗ₜ r) =
      DirectSum.of (fun i => grading k W R i) 0 ⟨_, hr r⟩ := by
    rw [gradingDecompose, Algebra.TensorProduct.lift_tmul, map_one]
    refine (one_mul (M := ⨁ i, grading k W R i) _).trans ?_
    rfl
  have hdpow {i : ℕ} {x : SymmetricAlgebra k W ⊗[k] R} (hx : x ∈ generators k W R ^ i) :
      gradingDecompose k W R x = DirectSum.of (fun i => grading k W R i) i ⟨x, hpow i hx⟩ := by
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      rw [AlgHom.commutes, DirectSum.algebraMap_apply]
      rfl
    | add x y i hx hy ihx ihy =>
      rw [map_add, ihx, ihy, ← map_add]
      rfl
    | mem_mul m hm i x hx ih =>
      obtain ⟨_, ⟨w, rfl⟩, rfl⟩ := hm
      rw [map_mul, ih]
      erw [hdι]
      rw [DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm _ _) rfl)
  GradedAlgebra.ofAlgHom _ (gradingDecompose k W R)
    (by
      apply Algebra.TensorProduct.ext
      · apply SymmetricAlgebra.algHom_ext
        ext w
        change DirectSum.coeAlgHom _ (gradingDecompose k W R (SymmetricAlgebra.ι k W w ⊗ₜ 1)) = _
        rw [hdι, DirectSum.coeAlgHom_of]
        rfl
      · ext r
        change DirectSum.coeAlgHom _ (gradingDecompose k W R (1 ⊗ₜ r)) = _
        rw [hdr, DirectSum.coeAlgHom_of]
        rfl)
    fun i x => by
      obtain ⟨x, hx⟩ := x
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem m hm n hn =>
        obtain ⟨r, rfl⟩ := (Subalgebra.mem_toSubmodule _).1 hn
        rw [map_mul, hdpow hm]
        erw [hdr]
        rw [DirectSum.of_mul_of]
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_zero _) rfl)
      | add x hx y hy ihx ihy =>
        rw [map_add, ihx, ihy, ← map_add]
        rfl

/-- The grading of `A` on additive subgroups, the form in which `EvenExtAction` takes it.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.3.2, equations (5.8), (5.9).
Catalogue: rt-con-e2-algebra-hc-acting-hc. -/
noncomputable instance gradedRing : GradedRing fun i => (grading k W R i).toAddSubgroup where
  one_mem := SetLike.GradedOne.one_mem (A := grading k W R)
  mul_mem _ _ _ _ ha hb := SetLike.GradedMul.mul_mem (A := grading k W R) ha hb
  decompose' := DirectSum.decompose (grading k W R)
  left_inv := DirectSum.Decomposition.left_inv (ℳ := grading k W R)
  right_inv := DirectSum.Decomposition.right_inv (ℳ := grading k W R)

end HochschildActingAlgebra

/-- The structure map `V → pt` of a vector space scheme.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.1.2, with Remark 5.1.3.
Catalogue: rt-con-e2-algebra-hc. -/
noncomputable def vectorSpaceScheme.toPoint (k W : Type u) [Field k] [AddCommGroup W]
    [Module k W] : vectorSpaceScheme k W ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
  Over.homMk (vectorSpaceScheme k W).hom

namespace DerivedGeometry

variable {C₀ : Type u} [Category.{v} C₀] (D : DerivedGeometry.{v, u, v₂, u₂} C₀)
  {V : SSet.{u'}} {μ : V.MonoidalData} (S : SheafCategories.{w'} D.Ho V μ)
  (σ : μ.SymmetricData)

/-- `HC(X/V)`: for `p : V → X` with section `s`, the groupoid `G_{X/V} = X ×^L_V X`, its convolution
category `IndCoh(G_{X/V})` with unit `(Δ_X)_*^IndCoh(ω_X)`, and the E2-algebra
`A^IndCoh_{G_{X/V}}` of endomorphisms of the unit.

Source and target are the projections to `X`. The composable pairs are `X ×^L_V X ×^L_V X`, with the
projections `pr₁₂` and `pr₂₃` to the two arrows and `pr₁₃` to their composite. So the convolution of
`F` and `F'` is `pr₁₃_* (pr₁₂^! F ⊗^! pr₂₃^! F')`, in this order.

In the source `X` is a smooth stack and the E2-algebra is one in `QCoh(X)`; here `X` is an object of
`C₀`, a scheme, say, and the E2-algebra is one in `V`, complexes over the ground field, say, which
the source gets from its own by taking global sections.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §9.1.2.
Catalogue: rt-con-e2-algebra-hc-monoidal-category-indcoh-qcoh. -/
structure RelativeHochschild {X Y : C₀} (proj : Y ⟶ X) (sec : X ⟶ Y) where
  sec_proj : sec ≫ proj = 𝟙 X
  conv : S.IndCohGroupoidConvolution (D.hoObj (D.inclObj X))
    (D.hoObj (D.derivedFiberProduct sec sec))
  src_eq : conv.src = D.hoHom (derivedFiberProduct.fst D sec sec)
  tgt_eq : conv.tgt = D.hoHom (derivedFiberProduct.snd D sec sec)
  /-- The composable pairs are the threefold fibre product of `X` over `V`. -/
  pairs : conv.groupoid.pairs ≅
    D.hoObj ((D.tripleCube (D.inclEdge sec)).app _ (nerveEquiv.symm ⟨∅⟩))
  pairs_fst : pairs.hom ≫ D.hoHom (D.triplePr sec 2) = conv.groupoid.fst
  pairs_snd : pairs.hom ≫ D.hoHom (D.triplePr sec 0) = conv.groupoid.snd
  pairs_comp : pairs.hom ≫ D.hoHom (D.triplePr sec 1) = conv.groupoid.comp
  /-- The E2-algebra `HC(X/V)`. -/
  alg : conv.CochainAlgebra σ

/-- `HC(pt/V) = A^IndCoh_{G_{pt/V}}`, `G_{pt/V} = pt ×^L_V pt` over the origin: `HC(X/V)` for
`X = pt` and the section `pt → V` at `0`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.1.2, with Remark 5.1.3.
Catalogue: rt-con-e2-algebra-hc. -/
abbrev PointHochschild {k : Type u} [Field k]
    (D : DerivedGeometry.{u, u + 1, v₂, u₂} (Over (Spec (CommRingCat.of k))))
    (S : SheafCategories.{w'} D.Ho V μ) (W : Type u) [AddCommGroup W] [Module k W] :=
  D.RelativeHochschild S σ (vectorSpaceScheme.toPoint k W) (vectorSpaceScheme.origin k W)

end DerivedGeometry

namespace QuasiSmooth

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] {f : τ → MvPolynomial σ k}
  {E : Type w} [Category.{w'} E] [Preadditive E] [HasShift E ℤ] (d : CohomologicalOperators f E)

/-- `G(M)` on graded endomorphisms: `End^*(M)` as a module over `HC(pt/V) = Sym(V) = k[y_τ]`,
through the E2-maps `HC(pt/V) → HC(Z/U) → HC(Z)`, i.e. `y_j ↦ y_j ∈ 𝒪(Sing Z)`.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, §5.6.8, unnumbered (equivalence (5.11)).
Catalogue: rt-con-reformulation-f-g-via-hc-modules-e2-algebra-maps. -/
@[instance_reducible]
noncomputable def CohomologicalOperators.hcModule (M : E) :
    Module (MvPolynomial τ k) (GradedEnd M) :=
  letI := d.endModule M
  Module.compHom (GradedEnd M)
    ((algebraMap (MvPolynomial (σ ⊕ τ) k) (SingRing f)).comp (rename Sum.inr).toRingHom)

variable [HasZeroObject E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- The conical Zariski closure of `SingSupp(F) ⊆ Sing(Z)` for `F ∈ IndCoh(Z)`: the smallest
conical Zariski-closed `N` with `F ∈ IndCoh_N(Z)`, the intersection of all such `N`. It is not
`SingSupp(F)` itself, the BIK support over `Γ(Sing Z, O)` (not built: no local cohomology on the
homotopy category), which need not be closed for `F` not compact (on `pt ×^L_{𝔸¹} pt` the object
inverting `y` has support the generic point, and closure `Sing Z`); the two agree for `F` coherent.
See more: Arinkin–Gaitsgory, Singular support of coherent sheaves and the geometric Langlands
conjecture, Definition 4.1.4.
Catalogue: rt-def-singular-support-coherent-sheaf. -/
def CohomologicalOperators.indSingSupp (F : E) : Set (PrimeSpectrum (SingRing f)) :=
  ⋂ (N : {N // IsConicalClosed f N}) (_ : d.indCohWithSupport N F), N.1

end QuasiSmooth

end AlgebraicGeometry

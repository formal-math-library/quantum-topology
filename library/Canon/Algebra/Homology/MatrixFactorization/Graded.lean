import Canon.Algebra.Homology.MatrixFactorization.Arc
import Canon.Algebra.Homology.MatrixFactorization.Graded.Degree
import Mathlib.Data.PNat.Defs
import Mathlib.Algebra.MvPolynomial.PDeriv

universe v u

open CategoryTheory

namespace MvPolynomial

/-- The standing convention of §5: `R = k[xᵢ : i ∈ σ]` graded by `deg xᵢ = wt i > 0`, the degree-`n`
piece being the weighted homogeneous polynomials of weighted degree `n`.
Here `k` is any commutative ring and `σ` any type of variables, where the
source takes the field `k = ℚ` and finitely many variables. That `(xᵢ)` is the only maximal
homogeneous ideal needs `k` a field.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-not-standing-convention-r-is-now-a-graded-polynomial-ring-not-a. -/
abbrev positiveGrading (k : Type u) [CommRing k] {σ : Type*} (wt : σ → ℕ+) :
    ℤ → Submodule k (MvPolynomial σ k) :=
  weightedHomogeneousSubmodule k fun i => ((wt i : ℕ) : ℤ)

end MvPolynomial

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R]

/-- A graded (homogeneous) factorization of `w`: an `(R, w)`-duplex `M⁰ ⇄ M¹` whose modules are
free on bases with assigned integer degrees, and whose differentials are both homogeneous of
degree `δ` for these gradings, `R` being graded by `𝒜`.

See more: khovanov-rozansky-matrix-factorizations-i p.45
Convention: `𝒜` is the grading of `R` and `w` is in `𝒜 (2δ)`, `δ` the source's `n + 1`; neither is a hypothesis: for any other family or potential the same data are a stated default, which is read only when `𝒜` grades `R` and `w` has degree `2δ`. -/
structure GradedMatrixFactorization (𝒜 : ℤ → σ) (δ : ℤ) (w : R) extends Duplex.{v} R w where
  /-- Indices of the homogeneous basis of `M⁰`. -/
  ι₀ : Type v
  /-- Indices of the homogeneous basis of `M¹`. -/
  ι₁ : Type v
  /-- The homogeneous basis of `M⁰`. -/
  basis₀ : Module.Basis ι₀ R X₀
  /-- The homogeneous basis of `M¹`. -/
  basis₁ : Module.Basis ι₁ R X₁
  /-- The degrees of the basis of `M⁰`. -/
  deg₀ : ι₀ → ℤ
  /-- The degrees of the basis of `M¹`. -/
  deg₁ : ι₁ → ℤ
  d₀_isHomogeneous : d₀.IsHomogeneous 𝒜 basis₀ deg₀ basis₁ deg₁ δ
  d₁_isHomogeneous : d₁.IsHomogeneous 𝒜 basis₁ deg₁ basis₀ deg₀ δ

namespace GradedMatrixFactorization

variable [AddSubgroupClass σ R] {𝒜 : ℤ → σ} {δ : ℤ} {w : R}

/-- Homomorphisms of graded factorizations: duplex homomorphisms of degree `0`. -/
instance : Category (GradedMatrixFactorization.{v} 𝒜 δ w) where
  Hom M N := {f : M.toDuplex ⟶ N.toDuplex //
    f.f₀.IsHomogeneous 𝒜 M.basis₀ M.deg₀ N.basis₀ N.deg₀ 0 ∧
      f.f₁.IsHomogeneous 𝒜 M.basis₁ M.deg₁ N.basis₁ N.deg₁ 0}
  id M := ⟨𝟙 M.toDuplex, fun n x hx => by rw [add_zero]; exact hx,
    fun n x hx => by rw [add_zero]; exact hx⟩
  comp f g := ⟨f.1 ≫ g.1,
    fun n x hx => by have h := g.2.1 _ _ (f.2.1 n x hx); simp only [add_zero] at h ⊢; exact h,
    fun n x hx => by have h := g.2.2 _ _ (f.2.2 n x hx); simp only [add_zero] at h ⊢; exact h⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

section Preadditive

variable {M N : GradedMatrixFactorization.{v} 𝒜 δ w}

/-- The zero homomorphism of graded factorizations, the zero duplex map (of degree `0`). -/
instance : Zero (M ⟶ N) :=
  ⟨⟨0, fun _ _ _ _ => by
    simp only [Duplex.zero_f₀, LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact zero_mem _, fun _ _ _ _ => by
    simp only [Duplex.zero_f₁, LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact zero_mem _⟩⟩

/-- The sum of homomorphisms of graded factorizations (degree-`0` maps add), as duplex maps. -/
instance : Add (M ⟶ N) :=
  ⟨fun f g => ⟨f.1 + g.1, fun n x hx i => by
    simp only [Duplex.add_f₀, LinearMap.add_apply, map_add, Finsupp.coe_add, Pi.add_apply]
    exact add_mem (f.2.1 n x hx i) (g.2.1 n x hx i), fun n x hx i => by
    simp only [Duplex.add_f₁, LinearMap.add_apply, map_add, Finsupp.coe_add, Pi.add_apply]
    exact add_mem (f.2.2 n x hx i) (g.2.2 n x hx i)⟩⟩

/-- The negative of a homomorphism of graded factorizations, as a duplex map. -/
instance : Neg (M ⟶ N) :=
  ⟨fun f => ⟨-f.1, fun n x hx i => by
    simp only [Duplex.neg_f₀, LinearMap.neg_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply]
    exact neg_mem (f.2.1 n x hx i), fun n x hx i => by
    simp only [Duplex.neg_f₁, LinearMap.neg_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply]
    exact neg_mem (f.2.2 n x hx i)⟩⟩

/-- Homomorphisms of graded factorizations `M → N` form an abelian group, a subgroup of the
duplex homomorphisms. -/
instance : AddCommGroup (M ⟶ N) where
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  add_comm _ _ := Subtype.ext (add_comm _ _)

end Preadditive

/-- The category of graded factorizations is preadditive (composition is biadditive, as for
duplexes). -/
instance : Preadditive (GradedMatrixFactorization.{v} 𝒜 δ w) where
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add _ _ _ _ _ _)

/-- `f ≃ g`: a duplex homotopy `f - g = h d + d h` whose components have degree `-δ`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-graded-homogeneous-factorization. -/
def homotopic : HomRel (GradedMatrixFactorization.{v} 𝒜 δ w) := fun M N f g =>
  ∃ h : Duplex.Homotopy f.1 g.1, h.h₀.IsHomogeneous 𝒜 M.basis₀ M.deg₀ N.basis₁ N.deg₁ (-δ) ∧
    h.h₁.IsHomogeneous 𝒜 M.basis₁ M.deg₁ N.basis₀ N.deg₀ (-δ)

/-- Homotopy of graded factorizations is a congruence (homotopies of degree `-δ` negate, add and
compose with degree-`0` maps). -/
instance : Congruence (homotopic.{v} (𝒜 := 𝒜) (δ := δ) (w := w)) where
  equivalence :=
    { refl := fun _ => ⟨⟨0, 0, by rw [sub_self, LinearMap.zero_comp, LinearMap.comp_zero, add_zero],
        by rw [sub_self, LinearMap.zero_comp, LinearMap.comp_zero, add_zero]⟩,
        fun _ _ _ _ => by
          simp only [LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
          exact zero_mem _,
        fun _ _ _ _ => by
          simp only [LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
          exact zero_mem _⟩
      symm := fun ⟨h, hd₀, hd₁⟩ => ⟨⟨-h.h₀, -h.h₁,
        by rw [LinearMap.neg_comp, LinearMap.comp_neg, ← neg_add, ← h.eq₀, neg_sub],
        by rw [LinearMap.neg_comp, LinearMap.comp_neg, ← neg_add, ← h.eq₁, neg_sub]⟩,
        fun n x hx i => by
          simp only [LinearMap.neg_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply]
          exact neg_mem (hd₀ n x hx i),
        fun n x hx i => by
          simp only [LinearMap.neg_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply]
          exact neg_mem (hd₁ n x hx i)⟩
      trans := fun ⟨h, hd₀, hd₁⟩ ⟨h', hd₀', hd₁'⟩ => ⟨⟨h.h₀ + h'.h₀, h.h₁ + h'.h₁,
        by rw [LinearMap.add_comp, LinearMap.comp_add, add_add_add_comm, ← h.eq₀, ← h'.eq₀,
          sub_add_sub_cancel],
        by rw [LinearMap.add_comp, LinearMap.comp_add, add_add_add_comm, ← h.eq₁, ← h'.eq₁,
          sub_add_sub_cancel]⟩,
        fun n x hx i => by
          simp only [LinearMap.add_apply, map_add, Finsupp.coe_add, Pi.add_apply]
          exact add_mem (hd₀ n x hx i) (hd₀' n x hx i),
        fun n x hx i => by
          simp only [LinearMap.add_apply, map_add, Finsupp.coe_add, Pi.add_apply]
          exact add_mem (hd₁ n x hx i) (hd₁' n x hx i)⟩ }
  comp_left := fun {X Y Z} f g g' ⟨h, hd₀, hd₁⟩ => ⟨⟨h.h₀ ∘ₗ f.1.f₀, h.h₁ ∘ₗ f.1.f₁,
    LinearMap.ext fun x => by
      have e := LinearMap.congr_fun h.eq₀ (f.1.f₀ x)
      have c := LinearMap.congr_fun f.1.comm₀ x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at e c
      show g.1.f₀ (f.1.f₀ x) - g'.1.f₀ (f.1.f₀ x) = h.h₁ (f.1.f₁ (X.d₀ x)) + Z.d₁ (h.h₀ (f.1.f₀ x))
      rw [e, c],
    LinearMap.ext fun x => by
      have e := LinearMap.congr_fun h.eq₁ (f.1.f₁ x)
      have c := LinearMap.congr_fun f.1.comm₁ x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at e c
      show g.1.f₁ (f.1.f₁ x) - g'.1.f₁ (f.1.f₁ x) = h.h₀ (f.1.f₀ (X.d₁ x)) + Z.d₀ (h.h₁ (f.1.f₁ x))
      rw [e, c]⟩,
    fun n x hx => by have e := hd₀ _ _ (f.2.1 n x hx); rwa [add_zero] at e,
    fun n x hx => by have e := hd₁ _ _ (f.2.2 n x hx); rwa [add_zero] at e⟩
  comp_right := fun {X _ Z} f f' g ⟨h, hd₀, hd₁⟩ => ⟨⟨g.1.f₁ ∘ₗ h.h₀, g.1.f₀ ∘ₗ h.h₁,
    LinearMap.ext fun x => by
      have e := LinearMap.congr_fun h.eq₀ x
      have c := LinearMap.congr_fun g.1.comm₁ (h.h₀ x)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at e c
      show g.1.f₀ (f.1.f₀ x) - g.1.f₀ (f'.1.f₀ x) = g.1.f₀ (h.h₁ (X.d₀ x)) + Z.d₁ (g.1.f₁ (h.h₀ x))
      rw [← map_sub, e, map_add, c],
    LinearMap.ext fun x => by
      have e := LinearMap.congr_fun h.eq₁ x
      have c := LinearMap.congr_fun g.1.comm₀ (h.h₁ x)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply] at e c
      show g.1.f₁ (f.1.f₁ x) - g.1.f₁ (f'.1.f₁ x) = g.1.f₁ (h.h₀ (X.d₁ x)) + Z.d₀ (g.1.f₀ (h.h₁ x))
      rw [← map_sub, e, map_add, c]⟩,
    fun n x hx => by have e := g.2.2 _ _ (hd₀ n x hx); rwa [add_zero] at e,
    fun n x hx => by have e := g.2.1 _ _ (hd₁ n x hx); rwa [add_zero] at e⟩

variable (𝒜 δ w) in
/-- `hmf^all_w`: graded factorizations and degree-`0` maps modulo homotopy. Not `hmf_w`: no
finiteness of cohomology is asked.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations.

Convention: this is the larger category `hmf^all_w` of the source, from which `hmf_w` is made; `hmf_w` itself is its full subcategory `FiniteCohomologyHomotopyCategory`, of the factorizations with finite-dimensional cohomology. -/
abbrev HomotopyCategory : Type _ :=
  CategoryTheory.Quotient (homotopic.{v} (𝒜 := 𝒜) (δ := δ) (w := w))

/-- `hmf^all_w` is a category, the quotient by homotopy. -/
instance : Category (HomotopyCategory.{v} 𝒜 δ w) :=
  CategoryTheory.Quotient.category _

/-- `hmf^all_w` is preadditive: homotopies of degree `-δ` add componentwise, so the addition of
degree-`0` maps descends to homotopy classes (null-homotopic maps become `0`). -/
instance : Preadditive (HomotopyCategory.{v} 𝒜 δ w) :=
  CategoryTheory.Quotient.preadditive _ fun {X Y} f₁ f₂ g₁ g₂ ⟨h, hd₀, hd₁⟩ ⟨h', hd₀', hd₁'⟩ =>
    ⟨⟨h.h₀ + h'.h₀, h.h₁ + h'.h₁,
      show (f₁.1.f₀ + g₁.1.f₀) - (f₂.1.f₀ + g₂.1.f₀) = _ by
        rw [add_sub_add_comm, h.eq₀, h'.eq₀, LinearMap.add_comp, LinearMap.comp_add,
          add_add_add_comm],
      show (f₁.1.f₁ + g₁.1.f₁) - (f₂.1.f₁ + g₂.1.f₁) = _ by
        rw [add_sub_add_comm, h.eq₁, h'.eq₁, LinearMap.add_comp, LinearMap.comp_add,
          add_add_add_comm]⟩,
      fun n x hx i => by
        simp only [LinearMap.add_apply, map_add, Finsupp.coe_add, Pi.add_apply]
        exact add_mem (hd₀ n x hx i) (hd₀' n x hx i),
      fun n x hx i => by
        simp only [LinearMap.add_apply, map_add, Finsupp.coe_add, Pi.add_apply]
        exact add_mem (hd₁ n x hx i) (hd₁' n x hx i)⟩

/-- The grading shift `M{m}`: every basis vector raised in degree by `m` (so `M{m}_{j+m} = M_j`),
the duplex and the maps unchanged.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose).
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
def gradingShift (m : ℤ) :
    GradedMatrixFactorization.{v} 𝒜 δ w ⥤ GradedMatrixFactorization.{v} 𝒜 δ w where
  obj M := ⟨M.toDuplex, M.ι₀, M.ι₁, M.basis₀, M.basis₁, fun i => M.deg₀ i + m,
    fun i => M.deg₁ i + m,
    fun n x hx i => by
      convert M.d₀_isHomogeneous (n - m) x (fun j => by
        rw [show n - m - M.deg₀ j = n - (M.deg₀ j + m) by ring]; exact hx j) i using 2
      ring,
    fun n x hx i => by
      convert M.d₁_isHomogeneous (n - m) x (fun j => by
        rw [show n - m - M.deg₁ j = n - (M.deg₁ j + m) by ring]; exact hx j) i using 2
      ring⟩
  map {M N} f := ⟨f.1,
    fun n x hx i => by
      show N.basis₀.repr (f.1.f₀ x) i ∈ 𝒜 (n + 0 - (N.deg₀ i + m))
      rw [show n + 0 - (N.deg₀ i + m) = n - m + 0 - N.deg₀ i by ring]
      exact f.2.1 (n - m) x (fun j => by
        rw [show n - m - M.deg₀ j = n - (M.deg₀ j + m) by ring]; exact hx j) i,
    fun n x hx i => by
      show N.basis₁.repr (f.1.f₁ x) i ∈ 𝒜 (n + 0 - (N.deg₁ i + m))
      rw [show n + 0 - (N.deg₁ i + m) = n - m + 0 - N.deg₁ i by ring]
      exact f.2.2 (n - m) x (fun j => by
        rw [show n - m - M.deg₁ j = n - (M.deg₁ j + m) by ring]; exact hx j) i⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cohomological shift `M⟨1⟩`: `M⟨1⟩⁰ = M¹`, `M⟨1⟩¹ = M⁰` with their graded bases unchanged,
`d_{M⟨1⟩} = -d_M` (p. 19); maps swap components. It does not change gradings. p. 45's
`{a, b}⟨1⟩ = {b, a}{deg b - n - 1}` is the isomorphism `(1, -1)`, not equality.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 45, prose);
§3, p. 19: `d^i_{M⟨1⟩} = -d^{i+1}_M`.
Catalogue: qt-def-grading-shift-m-of-a-graded-factorization. -/
def parityShift : GradedMatrixFactorization.{v} 𝒜 δ w ⥤ GradedMatrixFactorization.{v} 𝒜 δ w where
  obj M := ⟨⟨M.X₁, M.X₀, -M.d₁, -M.d₀,
    by rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, M.d₀_comp_d₁],
    by rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, M.d₁_comp_d₀]⟩,
    M.ι₁, M.ι₀, M.basis₁, M.basis₀, M.deg₁, M.deg₀,
    fun n x hx i => by
      simp only [LinearMap.neg_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply]
      exact neg_mem (M.d₁_isHomogeneous n x hx i),
    fun n x hx i => by
      simp only [LinearMap.neg_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply]
      exact neg_mem (M.d₀_isHomogeneous n x hx i)⟩
  map {M N} f := ⟨⟨f.1.f₁, f.1.f₀,
    show f.1.f₀ ∘ₗ (-M.d₁) = (-N.d₁) ∘ₗ f.1.f₁ by
      rw [LinearMap.comp_neg, LinearMap.neg_comp, f.1.comm₁],
    show f.1.f₁ ∘ₗ (-M.d₀) = (-N.d₀) ∘ₗ f.1.f₀ by
      rw [LinearMap.comp_neg, LinearMap.neg_comp, f.1.comm₀]⟩, f.2.2, f.2.1⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The graded Koszul factorization `{a, b} = (R --a--> R{δ - p} --b--> R)` of `a b`, `a` of degree
`p`, `b` of degree `q`, `p + q = 2δ`: `M⁰ = R` generated in degree `0`, `M¹ = R` in degree `δ - p`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (pp. 45-46,
prose).
Catalogue: qt-def-graded-koszul-factorization-a-b-one-variable-case. -/
noncomputable def koszulPair [SetLike.GradedMonoid 𝒜] (a b : R) {p q : ℤ} (ha : a ∈ 𝒜 p)
    (hb : b ∈ 𝒜 q) (hpq : p + q = 2 * δ) : GradedMatrixFactorization.{u} 𝒜 δ (a * b) :=
  ⟨⟨ModuleCat.of R R, ModuleCat.of R R, LinearMap.mulLeft R a, LinearMap.mulLeft R b,
    LinearMap.ext fun x => show b * (a * x) = (a * b) * x by ring,
    LinearMap.ext fun x => show a * (b * x) = (a * b) * x by ring⟩,
    PUnit, PUnit, Module.Basis.singleton PUnit R, Module.Basis.singleton PUnit R,
    fun _ => 0, fun _ => δ - p,
    fun n x hx i => by
      have hx' := hx PUnit.unit
      simp only [Module.Basis.singleton_repr] at hx' ⊢
      show a * x ∈ _
      convert SetLike.GradedMul.mul_mem ha hx' using 2
      omega,
    fun n x hx i => by
      have hx' := hx PUnit.unit
      simp only [Module.Basis.singleton_repr] at hx' ⊢
      show b * x ∈ _
      convert SetLike.GradedMul.mul_mem hb hx' using 2
      omega⟩

variable {K : Type u} [CommRing K]

/-- The reduction `M/𝔪M = K ⊗_R M` along the augmentation `ε : R → K`, a 2-periodic complex
because `ε w = 0`.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 46, prose).
Catalogue: qt-def-graded-cohomology-h-m-of-a-homogeneous-factorization. -/
abbrev reduction (ε : R →+* K) (hw : ε w = 0) (M : GradedMatrixFactorization.{v} 𝒜 δ w) :
    TwoPeriodicComplex.{max u v} K where
  X₀ := (M.toDuplex.baseChange ε).X₀
  X₁ := (M.toDuplex.baseChange ε).X₁
  d₀ := (M.toDuplex.baseChange ε).d₀
  d₁ := (M.toDuplex.baseChange ε).d₁
  d₁_comp_d₀ := hw ▸ (M.toDuplex.baseChange ε).d₁_comp_d₀
  d₀_comp_d₁ := hw ▸ (M.toDuplex.baseChange ε).d₀_comp_d₁

/-- `M` has finite-dimensional cohomology: the `K`-module `H(K ⊗_R M)` of the reduced
2-periodic complex is finite.

See more: khovanov-rozansky-matrix-factorizations-i p.45
See more: khovanov-rozansky-matrix-factorizations-i p.81
Convention: `ε : R → K` is the augmentation onto the residue field `K = R/𝔪` at the maximal homogeneous ideal, so `K ⊗_R M = M/𝔪M`; for another `ε` the same formula is a stated default, outside the source's domain. -/
def HasFiniteDimensionalCohomology (ε : R →+* K) (hw : ε w = 0) :
    ObjectProperty (GradedMatrixFactorization.{v} 𝒜 δ w) := fun M =>
  Module.Finite K (TwoPeriodicComplex.cohomology (M.reduction ε hw))

/-- The category `hmf_w`: graded factorizations with finite-dimensional cohomology and
homotopy classes of degree-`0` homomorphisms between them.

See more: khovanov-rozansky-matrix-factorizations-i p.45
See more: khovanov-rozansky-matrix-factorizations-i p.81
Convention: `ε : R → K` is the augmentation onto the residue field `K = R/𝔪` at the maximal homogeneous ideal, the cohomology being that of `M/𝔪M`; other `ε` give a stated default, outside the source's domain. -/
abbrev FiniteCohomologyHomotopyCategory (ε : R →+* K) (hw : ε w = 0) : Type _ :=
  ObjectProperty.FullSubcategory fun X : HomotopyCategory.{v} 𝒜 δ w =>
    HasFiniteDimensionalCohomology ε hw X.as

/-- The graded factorization underlying an object of `hmf_w`. -/
abbrev FiniteCohomologyHomotopyCategory.toFactorization {ε : R →+* K} {hw : ε w = 0}
    (M : FiniteCohomologyHomotopyCategory.{v} (𝒜 := 𝒜) (δ := δ) ε hw) :
    GradedMatrixFactorization.{v} 𝒜 δ w :=
  M.obj.as

end GradedMatrixFactorization

namespace MvPolynomial

/-- `w` is a potential: `w ∈ 𝔪²` for `𝔪 = (xᵢ)`, and the Jacobian algebra `k[xᵢ]/(∂ᵢ w)` is
finite-dimensional over the field `k` (the ideal `(∂ᵢ w)` is written out here).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered (p. ~22); §5,
unnumbered (p. 44, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
def IsPotential {k : Type u} [Field k] {ι : Type*} [Finite ι] (w : MvPolynomial ι k) : Prop :=
  w ∈ Ideal.span (Set.range (X : ι → MvPolynomial ι k)) ^ 2 ∧
    Module.Finite k (MvPolynomial ι k ⧸ Ideal.span (Set.range fun i => pderiv i w))

end MvPolynomial

namespace KhovanovRozansky

open MvPolynomial

/-- A potential of §5: `w` weighted homogeneous of degree `2(n + 1)` for `deg xᵢ = wt i > 0`, and a
potential (`w ∈ 𝔪²`, finite-dimensional Jacobian algebra) over the field `k` in finitely many
variables.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §5, unnumbered (p. 44, prose).
Catalogue: qt-def-hmf-w-the-graded-homotopy-category-of-factorizations. -/
structure GradedPotential (k : Type u) [Field k] {ι : Type u} [Finite ι] (wt : ι → ℕ+)
    (n : ℕ) where
  /-- The polynomial. -/
  w : MvPolynomial ι k
  /-- `w` is weighted homogeneous of degree `2(n + 1)`. -/
  homogeneous : w ∈ positiveGrading k wt (2 * ((n : ℤ) + 1))
  /-- `w` is a potential. -/
  isPotential : w.IsPotential

end KhovanovRozansky

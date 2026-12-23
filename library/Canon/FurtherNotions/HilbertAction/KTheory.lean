/-
The equivariant K-theory of the Hilbert schemes of points of the plane.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The equivariant K-theory of the Hilbert schemes of the plane

For a finite set `s` of sizes consider the families of ideals `I_n` of `ℂ[x, y]`, one of colength
`n` for each `n ∈ s`, with `I_n ⊇ I_k` for `n ≤ k`: the Hilbert scheme of `n` points of the plane
for `s = {n}`, and the nested Hilbert scheme for `s = {n, n + 1}`.

A cell `(i, j)` stands for the monomial `x ^ j * y ^ i`, so that the cells of a Young diagram are
the monomials outside its ideal.  A finite set `M` of finite sets of monomials describes the affine
open set where every `B` in `M` is a basis of `ℂ[x, y] / I_n` for its size `n`.  The coordinates are
the coefficients of the monomials in these bases, and the relations say that the `I_n` are ideals
and contained in each other.  The open sets cover the space, and the intersection of two of them is
that of the union of their bases.

So a quasi-coherent sheaf with an action of the torus is given by its sections of each degree over
these open sets and by their products with homogeneous functions: it is a functor on the category
`Site s` of the open sets with a degree.

## Main definitions

* `Supplements.HilbertKTheory.Functions M`: the ring of functions on an open set, with the
  coefficients `coeff B m b`, its universal property `lift` and the action `scale` of the torus.
* `Supplements.HilbertKTheory.IsCoherent F`: `F` is an equivariant coherent sheaf.
* `Supplements.HilbertKTheory.structureSheaf s` and `FixedFlag.skyscraper c`: the structure sheaf and
  the skyscraper sheaves at the fixed points.
* `Supplements.HilbertKTheory.KTheory q t s`: the K-theory, with the characters `q` and `t` of the
  torus as scalars.
* `Supplements.HilbertKTheory q t`: the sum over all Hilbert schemes of the plane.
* `Supplements.fixedPointClass q t μ`: the class of the skyscraper sheaf at a fixed point.
-/

noncomputable section

namespace Supplements.HilbertKTheory

open CategoryTheory MvPolynomial

/-! ### The open sets -/

/-- The coordinates: for a set `B` in `M`, a monomial `m` and `b ∈ B`, the coefficient of `b` in `m`
modulo the ideal for which `B` is a basis of the quotient. -/
abbrev Coordinate (M : Finset (Finset (ℕ × ℕ))) : Type := (B : M) × (ℕ × ℕ) × B.1

/-- The relations between the coordinates: the members of `B` are the basis, and modulo an ideal
that contains that of `B` a multiple of a monomial has the coefficients of the same multiple of its
expansion in `B`. -/
def Relation (M : Finset (Finset (ℕ × ℕ))) (p : MvPolynomial (Coordinate M) ℂ) : Prop :=
  (∃ (B : M) (b b' : B.1), p = X ⟨B, b, b'⟩ - if b = b' then 1 else 0) ∨
    ∃ (B B' : M) (m e : ℕ × ℕ) (b' : B'.1), B'.1.card ≤ B.1.card ∧
      p = X ⟨B', m + e, b'⟩ - ∑ b : B.1, X ⟨B, m, b⟩ * X ⟨B', b + e, b'⟩

/-- The ring of functions on the families of ideals for which the members of `M` are bases of the
quotients. -/
def Functions (M : Finset (Finset (ℕ × ℕ))) : Type :=
  MvPolynomial (Coordinate M) ℂ ⧸ Ideal.span {p | Relation M p}

instance (M : Finset (Finset (ℕ × ℕ))) : CommRing (Functions M) :=
  inferInstanceAs (CommRing (_ ⧸ Ideal.span {p | Relation M p}))

instance (M : Finset (Finset (ℕ × ℕ))) : Algebra ℂ (Functions M) :=
  inferInstanceAs (Algebra ℂ (_ ⧸ Ideal.span {p | Relation M p}))

namespace Functions

variable {M M' M'' : Finset (Finset (ℕ × ℕ))}

/-- The coefficient of `b` in the monomial `m` modulo the ideal for which `B` is a basis. -/
def coeff (B : M) (m : ℕ × ℕ) (b : B.1) : Functions M := Ideal.Quotient.mk _ (X ⟨B, m, b⟩)

theorem coeff_basis (B : M) (b b' : B.1) : coeff B b b' = if b = b' then 1 else 0 := by
  have h : Ideal.Quotient.mk (Ideal.span {p | Relation M p})
      (X ⟨B, b, b'⟩ - if b = b' then 1 else 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl ⟨B, b, b', rfl⟩))
  rw [map_sub, sub_eq_zero] at h
  refine h.trans ?_
  split_ifs <;> simp <;> rfl

theorem coeff_add (B B' : M) (h : B'.1.card ≤ B.1.card) (m e : ℕ × ℕ) (b' : B'.1) :
    coeff B' (m + e) b' = ∑ b : B.1, coeff B m b * coeff B' (b + e) b' := by
  have h : Ideal.Quotient.mk (Ideal.span {p | Relation M p})
      (X ⟨B', m + e, b'⟩ - ∑ b : B.1, X ⟨B, m, b⟩ * X ⟨B', b + e, b'⟩) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr ⟨B, B', m, e, b', h, rfl⟩))
  rw [map_sub, sub_eq_zero, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [map_mul]
  rfl

section

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The universal property: coefficients with the relations give a map of algebras. -/
def lift (c : (B : M) → ℕ × ℕ → B.1 → A)
    (hb : ∀ B (b b' : B.1), c B b b' = if b = b' then 1 else 0)
    (hm : ∀ B B' : M, B'.1.card ≤ B.1.card → ∀ m e b',
      c B' (m + e) b' = ∑ b : B.1, c B m b * c B' (b + e) b') : Functions M →ₐ[ℂ] A :=
  Ideal.Quotient.liftₐ _ (aeval fun p => c p.1 p.2.1 p.2.2) <| by
    intro p hp
    change p ∈ RingHom.ker (aeval (R := ℂ) fun p : Coordinate M => c p.1 p.2.1 p.2.2)
    refine (Ideal.span_le.2 ?_) hp
    rintro _ (⟨B, b, b', rfl⟩ | ⟨B, B', m, e, b', h, rfl⟩)
    · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_X, hb]
      split_ifs <;> simp
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_sum, aeval_X, hm B B' h, sub_eq_zero]
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul, aeval_X, aeval_X]

@[simp]
theorem lift_coeff (c : (B : M) → ℕ × ℕ → B.1 → A) (hb hm) (B : M) (m : ℕ × ℕ) (b : B.1) :
    lift c hb hm (coeff B m b) = c B m b :=
  (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (aeval_X _ _)

@[ext]
theorem algHom_ext {f g : Functions M →ₐ[ℂ] A}
    (h : ∀ B m b, f (coeff B m b) = g (coeff B m b)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun p => h p.1 p.2.1 p.2.2)

end

/-- The character `q ^ a * t ^ b` of the torus for `w = (a, b)`. -/
def character (τ : ℂˣ × ℂˣ) (w : ℤ × ℤ) : ℂˣ := τ.1 ^ w.1 * τ.2 ^ w.2

/-- The degrees of the monomial `x ^ j * y ^ i` in `x` and `y`. -/
def degree (m : ℕ × ℕ) : ℤ × ℤ := (m.2, m.1)

/-- The restriction of functions to a smaller open set, after a dilation of the plane with the
torus. -/
def scale (h : M ⊆ M') (τ : ℂˣ × ℂˣ) : Functions M →ₐ[ℂ] Functions M' :=
  lift (fun B m b => (character τ (degree m - degree b) : ℂ) • coeff ⟨B, h B.2⟩ m b)
    (fun B b b' => by
      rw [coeff_basis ⟨B.1, h B.2⟩ b b']
      split_ifs with hb
      · simp [hb, character]
      · simp)
    fun B B' hB m e b' => by
      rw [coeff_add ⟨B.1, h B.2⟩ ⟨B'.1, h B'.2⟩ hB, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_mul_smul_comm, ← Units.val_mul]
      congr 2
      simp only [character, degree, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
      push_cast
      congr 2 <;> ring

@[simp]
theorem scale_coeff (h : M ⊆ M') (τ : ℂˣ × ℂˣ) (B : M) (m : ℕ × ℕ) (b : B.1) :
    scale h τ (coeff B m b) =
      (character τ (degree m - degree b) : ℂ) • coeff ⟨B, h B.2⟩ m b :=
  lift_coeff _ _ _ B m b

theorem character_one (w : ℤ × ℤ) : character 1 w = 1 := by simp [character]

theorem character_zero (τ : ℂˣ × ℂˣ) : character τ 0 = 1 := by simp [character]

theorem character_add (τ : ℂˣ × ℂˣ) (v w : ℤ × ℤ) :
    character τ (v + w) = character τ v * character τ w := by
  simp only [character, Prod.fst_add, Prod.snd_add, zpow_add]
  exact mul_mul_mul_comm _ _ _ _

theorem character_mul (σ τ : ℂˣ × ℂˣ) (w : ℤ × ℤ) :
    character (σ * τ) w = character σ w * character τ w := by
  simp only [character, Prod.fst_mul, Prod.snd_mul, mul_zpow]
  exact mul_mul_mul_comm _ _ _ _

theorem scale_scale (h : M ⊆ M') (h' : M' ⊆ M'') (σ τ : ℂˣ × ℂˣ) (f : Functions M) :
    scale h' τ (scale h σ f) = scale (h.trans h') (σ * τ) f := by
  refine DFunLike.congr_fun (f := (scale h' τ).comp (scale h σ)) (algHom_ext fun B m b => ?_) f
  simp only [AlgHom.comp_apply, scale_coeff, map_smul, smul_smul, character_mul, Units.val_mul]

theorem scale_one (f : Functions M) : scale (subset_refl M) 1 f = f := by
  refine DFunLike.congr_fun (g := AlgHom.id ℂ _) (algHom_ext fun B m b => ?_) f
  simp [character_one]

/-- The restriction of functions to a smaller open set. -/
abbrev res (h : M ⊆ M') : Functions M →ₐ[ℂ] Functions M' := scale h 1

/-- The functions of degree `w`. -/
def piece (M : Finset (Finset (ℕ × ℕ))) (w : ℤ × ℤ) : Submodule ℂ (Functions M) where
  carrier := {f | ∀ τ, scale (subset_refl M) τ f = (character τ w : ℂ) • f}
  add_mem' hf hg τ := by rw [map_add, hf, hg, smul_add]
  zero_mem' τ := by simp
  smul_mem' c f hf τ := by rw [map_smul, hf, smul_comm]

theorem one_mem_piece : (1 : Functions M) ∈ piece M 0 := fun τ => by simp [character_zero]

theorem mul_mem_piece {v w : ℤ × ℤ} {f g : Functions M} (hf : f ∈ piece M v)
    (hg : g ∈ piece M w) : f * g ∈ piece M (v + w) := fun τ => by
  rw [map_mul, hf, hg, smul_mul_smul_comm, character_add, Units.val_mul]

theorem res_mem_piece (h : M ⊆ M') {w : ℤ × ℤ} {f : Functions M} (hf : f ∈ piece M w) :
    res h f ∈ piece M' w := fun τ => by
  rw [scale_scale, one_mul, ← mul_one τ, ← scale_scale (subset_refl M) h, hf, map_smul, mul_one]

end Functions

open Functions

/-! ### The sheaves -/

/-- The affine open sets of the space of flags with the colengths in `s`, with a degree.  An open
set is given by its bases, at least one for each ideal. -/
def Site (s : Finset ℕ) : Type :=
  {M : Finset (Finset (ℕ × ℕ)) // M.image Finset.card = s} × ℤ × ℤ

variable {s : Finset ℕ}

namespace Site

/-- The bases of an open set. -/
abbrev chart (A : Site s) : Finset (Finset (ℕ × ℕ)) := A.1.1

/-- The degree. -/
abbrev weight (A : Site s) : ℤ × ℤ := A.2

theorem image_card (A : Site s) : A.chart.image Finset.card = s := A.1.2

/-- The open set with the bases `M` and the degree `w`. -/
abbrev mk (M : Finset (Finset (ℕ × ℕ))) (hM : M.image Finset.card = s) (w : ℤ × ℤ) : Site s :=
  (⟨M, hM⟩, w)

/-- The morphisms from `A` to `B`, where the open set of `B` is contained in that of `A`, are the
homogeneous functions on it that take sections of the degree of `A` to sections of that of `B`. -/
instance : Category (Site s) where
  Hom A B := {f : Functions B.chart // A.chart ⊆ B.chart ∧
    ∃ v, B.weight = A.weight + v ∧ f ∈ piece B.chart v}
  id A := ⟨1, subset_refl _, 0, (add_zero _).symm, one_mem_piece⟩
  comp f g := ⟨res g.2.1 f.1 * g.1, f.2.1.trans g.2.1, by
    obtain ⟨v, hv, hf⟩ := f.2.2
    obtain ⟨w, hw, hg⟩ := g.2.2
    exact ⟨v + w, by rw [hw, hv, add_assoc], mul_mem_piece (res_mem_piece _ hf) hg⟩⟩
  id_comp f := Subtype.ext (by simp)
  comp_id f := Subtype.ext (by simp [scale_one])
  assoc f g h := Subtype.ext (by simp [scale_scale, mul_assoc])

variable {A B C : Site s}

/-- The function. -/
abbrev Hom.fn (f : A ⟶ B) : Functions B.chart := f.1

theorem Hom.le (f : A ⟶ B) : A.chart ⊆ B.chart := f.2.1

theorem Hom.mem (f : A ⟶ B) : Hom.fn f ∈ piece B.chart (B.weight - A.weight) := by
  obtain ⟨v, hv, hf⟩ := f.2.2
  rwa [hv, add_sub_cancel_left]

/-- A function of the difference of the degrees as a morphism. -/
abbrev Hom.mk (h : A.chart ⊆ B.chart) (f : Functions B.chart)
    (hf : f ∈ piece B.chart (B.weight - A.weight)) : A ⟶ B :=
  ⟨f, h, B.weight - A.weight, (add_sub_cancel _ _).symm, hf⟩

@[ext]
theorem hom_ext {f g : A ⟶ B} (h : Hom.fn f = Hom.fn g) : f = g := Subtype.ext h

@[simp] theorem id_fn (A : Site s) : Hom.fn (𝟙 A) = 1 := rfl

@[simp] theorem comp_fn (f : A ⟶ B) (g : B ⟶ C) :
    Hom.fn (f ≫ g) = res (Hom.le g) (Hom.fn f) * Hom.fn g := rfl

/-- The same open set with the degree raised by `w`. -/
abbrev up (A : Site s) (w : ℤ × ℤ) : Site s := (A.1, A.2 + w)

/-- The same function between the raised degrees. -/
def Hom.up (f : A ⟶ B) (w : ℤ × ℤ) : A.up w ⟶ B.up w :=
  ⟨f.1, f.2.1, by
    obtain ⟨v, hv, hf⟩ := f.2.2
    exact ⟨v, show B.weight + w = A.weight + w + v by rw [hv, add_right_comm], hf⟩⟩

@[simp] theorem up_fn (f : A ⟶ B) (w : ℤ × ℤ) : Hom.fn (Hom.up f w) = Hom.fn f := rfl

theorem up_comp (f : A ⟶ B) (g : B ⟶ C) (w : ℤ × ℤ) :
    Hom.up (f ≫ g) w = Hom.up f w ≫ Hom.up g w := rfl

theorem up_id (A : Site s) (w : ℤ × ℤ) : Hom.up (𝟙 A) w = 𝟙 (A.up w) := rfl

/-- The raising of all degrees by `w`. -/
def shift (w : ℤ × ℤ) : Site s ⥤ Site s where
  obj A := A.up w
  map f := Hom.up f w

/-- A homogeneous function as a morphism. -/
def mulHom (A : Site s) {v : ℤ × ℤ} {u : Functions A.chart} (hu : u ∈ piece A.chart v) :
    A ⟶ A.up v :=
  ⟨u, subset_refl A.chart, v, rfl, hu⟩

end Site

open Site

/-- `F` is an equivariant coherent sheaf on the space of flags, given by its sections over the
affine open sets. These are exactly the functors of sections of the torus-equivariant coherent
sheaves on the scheme of flags (`Supplements.HilbertKTheory.isCoherent_siteSections_iff`,
`Supplements.HilbertKTheory.exists_iso_siteSections`). -/
def IsCoherent (F : Site s ⥤ ModuleCat.{0} ℂ) : Prop :=
  -- the products with functions are linear
  (∀ {A B : Site s} (c : ℂ) (f g h : A ⟶ B), Hom.fn h = c • Hom.fn f + Hom.fn g →
    F.map h = c • F.map f + F.map g) ∧
  -- the sections over a smaller open set are fractions, with denominators that are invertible there
  (∀ {A B : Site s} (ρ : A ⟶ B), Hom.fn ρ = 1 → ∀ y : F.obj B,
    ∃ (v : ℤ × ℤ) (u : Functions A.chart) (hu : u ∈ piece A.chart v) (x : F.obj (A.up v)),
      IsUnit (res (Hom.le ρ) u) ∧
        F.map (Hom.up ρ v) x = F.map (mulHom B (res_mem_piece (Hom.le ρ) hu)) y) ∧
  -- a section that vanishes there is killed by such a denominator
  (∀ {A B : Site s} (ρ : A ⟶ B), Hom.fn ρ = 1 → ∀ x : F.obj A, F.map ρ x = 0 →
    ∃ (v : ℤ × ℤ) (u : Functions A.chart) (hu : u ∈ piece A.chart v),
      IsUnit (res (Hom.le ρ) u) ∧ F.map (mulHom A hu) x = 0) ∧
  -- over each open set finitely many sections generate all
  ∀ A : Site s, ∃ (n : ℕ) (w : Fin n → ℤ × ℤ) (x : ∀ i, F.obj (A.up (w i))),
    ∀ (v : ℤ × ℤ) (y : F.obj (A.up v)), ∃ f : ∀ i, A.up (w i) ⟶ A.up v,
      y = ∑ i, F.map (f i) (x i)

section

variable {F : Site s ⥤ ModuleCat.{0} ℂ} {A B : Site s}

theorem IsCoherent.linear (hF : IsCoherent F) (c : ℂ) (f g h : A ⟶ B)
    (hfg : Hom.fn h = c • Hom.fn f + Hom.fn g) : F.map h = c • F.map f + F.map g :=
  hF.1 c f g h hfg

theorem IsCoherent.exists_fraction (hF : IsCoherent F) (ρ : A ⟶ B) (hρ : Hom.fn ρ = 1)
    (y : F.obj B) : ∃ (v : ℤ × ℤ) (u : Functions A.chart) (hu : u ∈ piece A.chart v)
      (x : F.obj (A.up v)), IsUnit (res (Hom.le ρ) u) ∧
        F.map (Hom.up ρ v) x = F.map (mulHom B (res_mem_piece (Hom.le ρ) hu)) y :=
  hF.2.1 ρ hρ y

theorem IsCoherent.exists_annihilator (hF : IsCoherent F) (ρ : A ⟶ B) (hρ : Hom.fn ρ = 1)
    (x : F.obj A) (hx : F.map ρ x = 0) : ∃ (v : ℤ × ℤ) (u : Functions A.chart)
      (hu : u ∈ piece A.chart v), IsUnit (res (Hom.le ρ) u) ∧ F.map (mulHom A hu) x = 0 :=
  hF.2.2.1 ρ hρ x hx

theorem IsCoherent.finite (hF : IsCoherent F) (A : Site s) :
    ∃ (n : ℕ) (w : Fin n → ℤ × ℤ) (x : ∀ i, F.obj (A.up (w i))),
      ∀ (v : ℤ × ℤ) (y : F.obj (A.up v)), ∃ f : ∀ i, A.up (w i) ⟶ A.up v,
        y = ∑ i, F.map (f i) (x i) :=
  hF.2.2.2 A

end

/-- The structure sheaf: its sections of degree `w` are the functions of degree `w`. -/
def structureSheaf (s : Finset ℕ) : Site s ⥤ ModuleCat.{0} ℂ where
  obj A := ModuleCat.of ℂ (piece A.chart A.weight)
  map {A B} f := ModuleCat.ofHom <|
    (LinearMap.mulRight ℂ (Hom.fn f) ∘ₗ (res (Hom.le f)).toLinearMap).restrict fun g hg => by
      have h := mul_mem_piece (res_mem_piece (Hom.le f) hg) (Hom.mem f)
      rwa [add_sub_cancel] at h
  map_id A := ModuleCat.hom_ext <| LinearMap.ext fun g => Subtype.ext <| by
    simp [LinearMap.restrict_apply, scale_one]
  map_comp f g := ModuleCat.hom_ext <| LinearMap.ext fun h => Subtype.ext <| by
    show res (Hom.le (f ≫ g)) h.1 * (res (Hom.le g) (Hom.fn f) * Hom.fn g) =
      res (Hom.le g) (res (Hom.le f) h.1 * Hom.fn f) * Hom.fn g
    rw [map_mul, scale_scale, one_mul, mul_assoc]

/-- The quotient of a functor by a family of subspaces. -/
def quotientFunctor {C : Type} [Category.{0} C] (F : C ⥤ ModuleCat.{0} ℂ)
    (p : ∀ A, Submodule ℂ (F.obj A))
    (hp : ∀ {A B} (f : A ⟶ B), p A ≤ (p B).comap (F.map f).hom) : C ⥤ ModuleCat.{0} ℂ where
  obj A := ModuleCat.of ℂ (F.obj A ⧸ p A)
  map f := ModuleCat.ofHom ((p _).mapQ (p _) (F.map f).hom (hp f))
  map_id A := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

/-! ### The K-theory -/

variable {K : Type*} [Field K] (q t : K)

/-- The relations between the classes of coherent sheaves: `[G] = [F] + [H]` for a short exact
sequence `0 → F → G → H → 0`, and a twist of the action by a character is the product with the
character.  The functions `x` and `y` have the characters `q⁻¹` and `t⁻¹`. -/
def KTheoryRelation (s : Finset ℕ)
    (r : {F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F} →₀ K) : Prop :=
  (∃ (F G H : {F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F}) (f : F.1 ⟶ G.1) (g : G.1 ⟶ H.1)
    (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact ∧
      r = .single G 1 - .single F 1 - .single H 1) ∨
  ∃ (F G : {F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F}) (w : ℤ × ℤ),
    Nonempty (G.1 ≅ shift w ⋙ F.1) ∧ r = .single G 1 - .single F (q ^ w.1 * t ^ w.2)

variable {q t} in
theorem KTheoryRelation.shortExact (F G H : {F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F})
    (f : F.1 ⟶ G.1) (g : G.1 ⟶ H.1) (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).ShortExact) :
    KTheoryRelation q t s (.single G 1 - .single F 1 - .single H 1) :=
  .inl ⟨F, G, H, f, g, w, h, rfl⟩

variable {q t} in
theorem KTheoryRelation.twist (F G : {F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F}) (w : ℤ × ℤ)
    (e : G.1 ≅ shift w ⋙ F.1) :
    KTheoryRelation q t s (.single G 1 - .single F (q ^ w.1 * t ^ w.2)) :=
  .inr ⟨F, G, w, ⟨e⟩, rfl⟩

/-- The equivariant K-theory of the space of flags with the colengths in `s`, with scalars in a
field that contains the characters `q` and `t` of the torus. It has the universal property of the
K-theory of the torus-equivariant coherent sheaves on the scheme of flags
(`Supplements.HilbertKTheory.IsSheafAdditive.existsUnique_linearMap`). That scheme is the nested
Hilbert scheme: its points with values in an algebra `A` are the flags of ideals of `A[y, x]` with
locally free quotients (`Supplements.HilbertKTheory.flagEquiv`). -/
def KTheory (s : Finset ℕ) : Type _ :=
  ({F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F} →₀ K) ⧸
    Submodule.span K {r | KTheoryRelation q t s r}

instance (s : Finset ℕ) : AddCommGroup (KTheory q t s) := inferInstanceAs (AddCommGroup (_ ⧸ _))

instance (s : Finset ℕ) : Module K (KTheory q t s) := inferInstanceAs (Module K (_ ⧸ _))

/-- The class of a linear combination of coherent sheaves. -/
def KTheory.mk (s : Finset ℕ) :
    ({F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F} →₀ K) →ₗ[K] KTheory q t s :=
  Submodule.mkQ _

theorem KTheory.mk_surjective : Function.Surjective (KTheory.mk q t s) :=
  Submodule.mkQ_surjective _

variable {q t} in
theorem KTheory.mk_eq_zero {r : {F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F} →₀ K}
    (h : KTheoryRelation q t s r) : KTheory.mk q t s r = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)

variable {q t} in
/-- The universal property: a linear map that respects the relations is one of the classes. -/
def KTheory.lift {V : Type*} [AddCommGroup V] [Module K V]
    (f : ({F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F} →₀ K) →ₗ[K] V)
    (h : ∀ r, KTheoryRelation q t s r → f r = 0) : KTheory q t s →ₗ[K] V :=
  Submodule.liftQ _ f (Submodule.span_le.2 h)

@[simp]
theorem KTheory.lift_mk {V : Type*} [AddCommGroup V] [Module K V]
    (f : ({F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F} →₀ K) →ₗ[K] V)
    (h : ∀ r, KTheoryRelation q t s r → f r = 0)
    (r : {F : Site s ⥤ ModuleCat.{0} ℂ // IsCoherent F} →₀ K) :
    KTheory.lift f h (KTheory.mk q t s r) = f r :=
  Submodule.liftQ_apply _ _ _

open scoped Classical in
/-- The class of a coherent sheaf, zero for other functors. -/
def sheafClass (F : Site s ⥤ ModuleCat.{0} ℂ) : KTheory q t s :=
  if h : IsCoherent F then KTheory.mk q t s (.single ⟨F, h⟩ 1) else 0

/-! ### The fixed points -/

/-- The values of functions at a flag of monomial ideals: the monomials outside the ideals are the
members of `M`, and the other monomials have the coefficients zero. -/
def fixedPoint {M : Finset (Finset (ℕ × ℕ))} (hM : ∀ B ∈ M, IsLowerSet (B : Set (ℕ × ℕ)))
    (hM' : ∀ B ∈ M, ∀ B' ∈ M, B'.card ≤ B.card → B' ⊆ B) : Functions M →ₐ[ℂ] ℂ :=
  lift (fun _ m b => if m = b then 1 else 0) (fun B b b' => if_congr Subtype.ext_iff.symm rfl rfl)
    fun B B' h m e b' => by
      by_cases hb : m + e = b'
      · have hm : m ∈ B.1 := hM' B.1 B.2 B'.1 B'.2 h <| hM B'.1 B'.2
          (hb ▸ ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ : m ≤ b') b'.2
        rw [if_pos hb, Finset.sum_eq_single ⟨m, hm⟩]
        · simp [hb]
        · intro b _ hb
          simp [Subtype.ext_iff] at hb
          simp [Ne.symm hb]
        · simp
      · rw [if_neg hb, Finset.sum_eq_zero]
        intro b _
        by_cases hm : m = b
        · simp [← hm, hb]
        · simp [hm]

/-- The fixed points of the torus, the flags of monomial ideals: the chains of Young diagrams with
the sizes in `s`. -/
def FixedFlag (s : Finset ℕ) : Type :=
  {c : Finset YoungDiagram // IsChain (· ≤ ·) (c : Set YoungDiagram) ∧
    c.image YoungDiagram.card = s}

namespace FixedFlag

/-- The sets of the monomials outside the ideals. -/
def frames (c : FixedFlag s) : Finset (Finset (ℕ × ℕ)) := c.1.image YoungDiagram.cells

/-- The values of functions at the fixed point. -/
def eval (c : FixedFlag s) : Functions c.frames →ₐ[ℂ] ℂ :=
  fixedPoint
    (fun B hB => by
      obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hB
      exact μ.isLowerSet)
    fun B hB B' hB' h => by
      obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 hB
      obtain ⟨μ', hμ', rfl⟩ := Finset.mem_image.1 hB'
      rcases c.2.1.total hμ' hμ with h' | h'
      · exact h'
      · exact (Finset.eq_of_subset_of_card_le h' h).ge

/-- The functions that vanish at the fixed point, all functions if it is not in the open set. -/
def vanishing (c : FixedFlag s) (A : Site s) : Submodule ℂ (piece A.chart A.weight) where
  carrier := {f | ∀ h : A.chart ⊆ c.frames, c.eval (res h f) = 0}
  add_mem' hf hg h := by simp [hf h, hg h]
  zero_mem' h := by simp
  smul_mem' r f hf h := by simp [hf h]

/-- The skyscraper sheaf at the fixed point, the functions modulo those that vanish there. -/
def skyscraper (c : FixedFlag s) : Site s ⥤ ModuleCat.{0} ℂ :=
  quotientFunctor (structureSheaf s) c.vanishing fun {A B} f g hg h => by
    show c.eval (res h (res (Hom.le f) g.1 * Hom.fn f)) = 0
    rw [map_mul, map_mul, scale_scale, one_mul, hg, zero_mul]

end FixedFlag

end Supplements.HilbertKTheory

namespace Supplements

open HilbertKTheory
open scoped DirectSum

variable {K : Type*} [Field K] (q t : K)

/-- The localised equivariant K-theory `K` of the Hilbert schemes of points of the plane, the sum
over the numbers `d` of points.  For each `d` it is the K-theory of the torus-equivariant coherent
sheaves on the scheme of these ideals, by the universal property: additive functions on these
sheaves, one for each `d`, extend uniquely to a linear map on `K`
(`Supplements.HilbertKTheory.existsUnique_linearMap`).  That scheme is the Hilbert scheme of `d`
points of the plane: its points with values in an algebra `A` are the ideals of `A[y, x]` with a
locally free quotient of rank `d` (`Supplements.HilbertKTheory.hilbertEquiv`).

It is spanned by the classes of the equivariant coherent sheaves.  The torus acts on the plane by
dilations, and `q` and `t` are the characters of the axes of points of the plane, so the functions
`x` and `y` have the characters `q⁻¹` and `t⁻¹`.

See more: gorsky-negut-refined-knot-invariants p.12
Convention: an equivariant coherent sheaf is given by its sections of each degree over the affine open sets of the ideals I with given monomials as a basis of ℂ[x, y]/I; any field with q, t stands for ℂ(q, t) (for q = 0 or t = 0 the space is 0); x and y have the characters q⁻¹ and t⁻¹. -/
abbrev HilbertKTheory : Type _ := ⨁ d : ℕ, KTheory q t {d}

/-- The class `I_μ` of the skyscraper sheaf at the fixed point of the diagram `μ`, the ideal of
`ℂ[x, y]` that is spanned by the monomials `x ^ j * y ^ i` with `(i, j)` outside of `μ`. For
algebraically independent `q` and `t` these classes are linearly independent:
`Supplements.HilbertKTheory.linearIndependent_fixedPointClass`.

See more: gorsky-negut-refined-knot-invariants p.13 -/
def fixedPointClass (μ : YoungDiagram) : HilbertKTheory q t :=
  .of (fun d : ℕ => KTheory q t {d}) μ.card <|
    sheafClass q t (FixedFlag.skyscraper ⟨{μ}, by simp, by simp⟩)

end Supplements

end

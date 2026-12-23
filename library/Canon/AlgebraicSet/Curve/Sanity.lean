/-
Tests for `Canon.AlgebraicSet.Curve`: the affine line as a curve, curves in affine space, the
points of a curve and of its coordinate ring, the function field, the places of the field of
rational functions, the ideal point of the line, and the hyperbola with its two ideal points.
-/
import Canon.AlgebraicSet.Curve
import Canon.AlgebraicSet.Zariski.Sanity
import Canon.Lemmas.AlgebraicSet.LineCurve
import Canon.Lemmas.AlgebraicSet.Nullstellensatz
import Canon.Lemmas.AlgebraicSet.PlaneCurve
import Canon.Lemmas.RingTheory.FibrePrime
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.Topology.KrullDimension

/-!
# Tests for curves, function fields, places and ideal points

The first model is the affine line over an algebraically closed field `k`
(`AlgebraicSet.lineCurve k`): it is the only curve in the line, its function field is
`RatFunc k`, the places of `RatFunc k` at the points `a : k` and at infinity are discrete
valuation rings containing `k`, and the point at infinity is the only ideal point of the line.
The second model is the hyperbola `x * y = 1` in the plane, a curve with exactly two ideal
points.

In an affine space the curves are the irreducible algebraic subsets of dimension one, and
every finitely generated domain of Krull dimension one is the coordinate ring of such a curve:
the curves are the affine ones among the integral varieties of dimension one. The
punctured line with the polynomial functions, and two copies of the line with the functions
that do not tell them apart, are not curves; on a curve a regular function without zeros is
invertible, a prime ideal containing the ideal of the curve is the ideal of its zero locus, and
the coordinate ring has Krull dimension one.
-/

namespace AlgebraicSet.CurveSanity

universe u

open Topology Polynomial

variable {k : Type*} [Field k] {V : Type*}

/-! ### Curves -/

/-- The regular functions on the model line are the polynomial functions. -/
theorem mem_line_iff (f : k → k) : f ∈ line k ↔ ∃ p : k[X], f = fun x => p.eval x :=
  Iff.rfl

/-- The regular function of a polynomial on the model line is its polynomial function. -/
theorem ofPoly_apply (p : k[X]) (x : k) : (line.ofPoly p : k → k) x = p.eval x :=
  rfl

/-- The model curve is the whole line. -/
theorem lineCurve_carrier [IsAlgClosed k] : (lineCurve k).carrier = Set.univ :=
  rfl

/-- The affine line over an algebraically closed field is a curve. -/
theorem exists_curve_line [IsAlgClosed k] : ∃ C : Curve (line k), C.carrier = Set.univ :=
  ⟨lineCurve k, rfl⟩

/-- Every curve in the affine line is the whole line: a point or a finite set is not a curve,
nor is a subset that is not closed. -/
theorem carrier_eq_univ_of_line [IsAlgClosed k] (C : Curve (line k)) :
    C.carrier = Set.univ := by
  rcases (line.isClosed_iff_finite_or_eq_univ _).1 C.isClosed with hfin | h
  · exfalso
    let _ := zariskiTopology (line k)
    have : T1Space k := ⟨line.isClosed_singleton⟩
    obtain ⟨a, ha⟩ := KrullDimCofinite.exists_eq_singleton_of_finite C.isIrreducible hfin
    have h1 := C.dim_eq_one
    rw [ha, dim_singleton] at h1
    exact zero_ne_one h1
  · exact h

/-- An algebraic set on which every function is regular is discrete and contains no curve. -/
theorem isEmpty_curve_top [IsAlgClosed k] : IsEmpty (Curve (⊤ : Subalgebra k (V → k))) :=
  ⟨fun C => by
    let _ := zariskiTopology (⊤ : Subalgebra k (V → k))
    have : DiscreteTopology V := discreteTopology_iff_forall_isClosed.2 isClosed_of_top
    have h1 := C.dim_eq_one
    have h2 : dim (⊤ : Subalgebra k (V → k)) C.carrier ≤ 0 :=
      topologicalKrullDim_zero_of_discreteTopology _
    rw [h1] at h2
    exact absurd h2 (by decide)⟩

/-- A curve has a point. -/
theorem carrier_nonempty [IsAlgClosed k] {A : Subalgebra k (V → k)} (C : Curve A) :
    C.carrier.Nonempty :=
  C.isIrreducible.1

section Cross

open ZariskiSanity

/-- The regular functions on the union of the two axes form a finitely generated algebra. -/
instance cross.finiteType : Algebra.FiniteType k (cross k) :=
  finiteType_adjoin (Set.toFinite _)

/-- The regular functions separate the points of the union of the two axes. -/
theorem cross.eq_of_forall_apply_eq (p q : Cross k)
    (h : ∀ f : cross k, (f : Cross k → k) p = (f : Cross k → k) q) : p = q :=
  Subtype.ext (Prod.ext (h cross.x) (h cross.y))

/-- Every homomorphism of `k`-algebras from the regular functions on the union of the two axes
to `k` is the evaluation at a point. -/
theorem cross.exists_forall_eq_apply (φ : cross k →ₐ[k] k) :
    ∃ p : Cross k, ∀ f : cross k, φ f = (f : Cross k → k) p := by
  have hxy : cross.x * cross.y = (0 : cross k) := Subtype.ext (funext fun p => p.2)
  refine ⟨⟨(φ cross.x, φ cross.y), by rw [← map_mul, hxy, map_zero]⟩, fun f => ?_⟩
  refine algHom_eq_eval_of_adjoin φ _ ?_ f
  rintro g (rfl | rfl)
  · rfl
  · rfl

end Cross

open ZariskiSanity in
/-- In the union of the two coordinate axes of the plane, the first axis is a curve. -/
theorem exists_curve_cross_fst [IsAlgClosed k] :
    ∃ C : Curve (cross k), C.carrier = {p : Cross k | p.1.2 = 0} :=
  ⟨⟨_, isZariskiClosed_cross_fst, dim_cross_axis,
    isIrreducible_of_infinite (cross k) cross.infinite_fst cross.inter_zeroLocus_finite_fst,
    finiteType_quotient _ _,
    existsUnique_eval_of_isClosed _ cross.eq_of_forall_apply_eq cross.exists_forall_eq_apply
      isZariskiClosed_cross_fst⟩, rfl⟩

open ZariskiSanity in
/-- The union of the two coordinate axes is not a curve: it is reducible. -/
theorem not_exists_curve_cross_univ [IsAlgClosed k] :
    ¬ ∃ C : Curve (cross k), C.carrier = Set.univ := by
  rintro ⟨C, hC⟩
  have h := C.isIrreducible
  rw [hC] at h
  rcases (@isPreirreducible_iff_isClosed_union_isClosed _ (zariskiTopology (cross k)) _).1 h.2
    _ _ isZariskiClosed_cross_fst isZariskiClosed_cross_snd
    (fun p _ => (mul_eq_zero.1 p.2).symm) with h1 | h1
  · have h2 : (⟨(0, 1), zero_mul 1⟩ : Cross k) ∈ {p : Cross k | p.1.2 = 0} := h1 trivial
    exact one_ne_zero h2
  · have h2 : (⟨(1, 0), mul_zero 1⟩ : Cross k) ∈ {p : Cross k | p.1.1 = 0} := h1 trivial
    exact one_ne_zero h2

/-! ### Curves in affine space -/

section AffineSpace

open ZariskiSanity

variable {σ : Type*}

/-- A subset of an algebraic set is irreducible for the Zariski topology. -/
def IsZariskiIrreducible (A : Subalgebra k (V → k)) (Z : Set V) : Prop :=
  @IsIrreducible V (zariskiTopology A) Z

/-- A curve is Zariski closed, irreducible and of dimension one. -/
theorem isZariskiClosed_isZariskiIrreducible_dim [IsAlgClosed k] {A : Subalgebra k (V → k)}
    (C : Curve A) :
    IsZariskiClosed A C.carrier ∧ IsZariskiIrreducible A C.carrier ∧ dim A C.carrier = 1 :=
  ⟨C.isClosed, C.isIrreducible, C.dim_eq_one⟩

/-- The polynomial function of a polynomial in several variables, as a homomorphism of
algebras from the polynomials to the regular functions on affine space. -/
noncomputable def ofMvPolyHom (σ k : Type*) [Field k] :
    MvPolynomial σ k →ₐ[k] affineSpace σ k where
  toFun := ofMvPoly
  map_one' := Subtype.ext (funext fun x => by simp [ofMvPoly])
  map_mul' p q := Subtype.ext (funext fun x => by simp [ofMvPoly])
  map_zero' := Subtype.ext (funext fun x => by simp [ofMvPoly])
  map_add' p q := Subtype.ext (funext fun x => by simp [ofMvPoly])
  commutes' r := Subtype.ext (funext fun x => by simp [ofMvPoly])

/-- Every regular function on affine space is a polynomial function. -/
theorem ofMvPolyHom_surjective : Function.Surjective (ofMvPolyHom σ k) := by
  rintro ⟨f, p, rfl⟩
  exact ⟨p, rfl⟩

/-- The regular functions on an affine space of finite dimension form a finitely generated
algebra. -/
instance affineSpace.finiteType [Finite σ] : Algebra.FiniteType k (affineSpace σ k) :=
  Algebra.FiniteType.of_surjective (ofMvPolyHom σ k) ofMvPolyHom_surjective

/-- The regular functions separate the points of affine space. -/
theorem affineSpace.eq_of_forall_apply_eq (x y : σ → k)
    (h : ∀ f : affineSpace σ k, (f : (σ → k) → k) x = (f : (σ → k) → k) y) : x = y :=
  funext fun i => by simpa [ofMvPoly] using h (ofMvPoly (MvPolynomial.X i))

/-- Every homomorphism of `k`-algebras from the regular functions on affine space to `k` is
the evaluation at a point, whose coordinates are the values of the coordinate functions. -/
theorem affineSpace.exists_forall_eq_apply (φ : affineSpace σ k →ₐ[k] k) :
    ∃ x : σ → k, ∀ f : affineSpace σ k, φ f = (f : (σ → k) → k) x := by
  refine ⟨fun i => φ (ofMvPoly (MvPolynomial.X i)), fun f => ?_⟩
  obtain ⟨p, rfl⟩ := ofMvPolyHom_surjective f
  have h : φ.comp (ofMvPolyHom σ k) =
      MvPolynomial.aeval fun i => φ (ofMvPoly (MvPolynomial.X i)) :=
    MvPolynomial.algHom_ext fun i => by simp [ofMvPolyHom]
  have h1 := congrArg (fun ψ : MvPolynomial σ k →ₐ[k] k => ψ p) h
  simpa [ofMvPolyHom, ofMvPoly, MvPolynomial.aeval_eq_eval] using h1

/-- In an affine space of finite dimension over an algebraically closed field, with the
polynomial functions, the curves are the irreducible algebraic subsets of dimension one: the
conditions on the coordinate ring hold for every algebraic subset. -/
theorem exists_curve_affineSpace_iff [IsAlgClosed k] [Finite σ] (Z : Set (σ → k)) :
    (∃ C : Curve (affineSpace σ k), C.carrier = Z) ↔
      AffineVariety.IsAlgebraicSet Z ∧ IsZariskiIrreducible (affineSpace σ k) Z ∧
        dim (affineSpace σ k) Z = 1 := by
  rw [← isZariskiClosed_affineSpace_iff]
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨C.isClosed, C.isIrreducible, C.dim_eq_one⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨Z, h1, h3, h2, finiteType_quotient _ _,
      existsUnique_eval_of_isClosed _ affineSpace.eq_of_forall_apply_eq
        affineSpace.exists_forall_eq_apply h1⟩, rfl⟩

/-- Every integral affine curve in the abstract sense is a curve: a finitely generated domain of
Krull dimension one over `k` is the coordinate ring of a curve in an affine space. -/
theorem exists_curve_affineSpace_of_domain [IsAlgClosed k] (R : Type*) [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (hR : ringKrullDim R = 1) :
    ∃ (n : ℕ) (C : Curve (affineSpace (Fin n) k)),
      Nonempty ((affineSpace (Fin n) k ⧸ vanishingIdeal (affineSpace (Fin n) k) C.carrier)
        ≃ₐ[k] R) := by
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType k R)
  have hinj : Function.Injective (ofMvPolyHom (Fin n) k) := fun p q h =>
    MvPolynomial.funext fun x => by
      simpa [ofMvPolyHom, ofMvPoly] using congrArg (fun f : affineSpace (Fin n) k => (f : _ → k) x) h
  let e := AlgEquiv.ofBijective (ofMvPolyHom (Fin n) k) ⟨hinj, ofMvPolyHom_surjective⟩
  let g : affineSpace (Fin n) k →ₐ[k] R := π.comp e.symm.toAlgHom
  have hg : Function.Surjective g := hπ.comp e.symm.surjective
  have hd : Ring.KrullDimLE 1 R := (Ring.krullDimLE_iff).2 hR.le
  have hnf : ¬ IsField R := fun h => by
    rw [ringKrullDim_eq_zero_of_isField h] at hR
    exact absurd hR (by norm_num)
  have hQp : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  have hnm : ¬ (RingHom.ker g).IsMaximal := fun hm => hnf (MulEquiv.isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 hm)
    (Ideal.quotientKerAlgEquivOfSurjective hg).symm.toMulEquiv)
  have hmax : ∀ Q' : Ideal (affineSpace (Fin n) k), Q'.IsPrime → RingHom.ker g < Q' →
      Q'.IsMaximal := by
    intro Q' hQ' hlt
    have hp : (Q'.map g).IsPrime := Ideal.map_isPrime_of_surjective hg hlt.le
    have hne : Q'.map g ≠ ⊥ := fun h => hlt.not_ge (Ideal.map_le_iff_le_comap.1 h.le)
    have hmx : (Q'.map g).IsMaximal := Ring.krullDimLE_one_iff_of_noZeroDivisors.1 hd _ hne hp
    have : ((Q'.map g).comap g).IsMaximal := Ideal.comap_isMaximal_of_surjective g hg
    rwa [Ideal.comap_map_of_surjective g hg, sup_eq_left.2] at this
    exact le_of_eq_of_le rfl hlt.le
  obtain ⟨C, -, hC⟩ := exists_curve_of_isPrime (affineSpace (Fin n) k)
    affineSpace.exists_forall_eq_apply affineSpace.eq_of_forall_apply_eq (RingHom.ker g) hnm hmax
  exact ⟨n, C, ⟨(Ideal.quotientEquivAlgOfEq k hC).trans
    (Ideal.quotientKerAlgEquivOfSurjective hg)⟩⟩

/-- The plane curve `F = 0` of an irreducible polynomial `F` in two variables over `k`: its
coordinate ring `k[X, Y] ⧸ (F)` is the coordinate ring of a curve. -/
theorem exists_curve_of_irreducible [IsAlgClosed k] (F : MvPolynomial (Fin 2) k)
    (hF : Irreducible F) :
    ∃ (n : ℕ) (C : Curve (affineSpace (Fin n) k)),
      Nonempty ((affineSpace (Fin n) k ⧸ vanishingIdeal (affineSpace (Fin n) k) C.carrier)
        ≃ₐ[k] (MvPolynomial (Fin 2) k ⧸ Ideal.span {F})) := by
  have hp : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.1 hF
  have : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  exact exists_curve_affineSpace_of_domain _
    (MvPolynomial.ringKrullDim_quotient_span_singleton_of_prime hp)

end AffineSpace

/-! ### The points of a curve and of its coordinate ring -/

section Points

variable [IsAlgClosed k] {A : Subalgebra k (V → k)} (C : Curve A)

/-- The points of a curve are the `k`-points of its coordinate ring: a homomorphism of
`k`-algebras from the regular functions to `k` that kills the ideal of the curve is the
evaluation at a point of the curve. -/
theorem exists_mem_carrier_forall_eq_apply (φ : A →ₐ[k] k)
    (hφ : vanishingIdeal A C.carrier ≤ RingHom.ker φ) :
    ∃ x ∈ C.carrier, ∀ f : A, φ f = (f : V → k) x := by
  obtain ⟨x, ⟨hx, hxe⟩, -⟩ := C.existsUnique_eval φ fun f hf => hφ hf
  exact ⟨x, hx, hxe⟩

/-- Distinct points of a curve are separated by a regular function. -/
theorem exists_apply_ne {x y : V} (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) (hxy : x ≠ y) :
    ∃ f : A, (f : V → k) x ≠ (f : V → k) y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨z, -, hz⟩ := C.existsUnique_eval
    ((Pi.evalAlgHom k (fun _ : V => k) x).comp A.val) fun f hf => hf x hx
  exact hxy ((hz x ⟨hx, fun _ => rfl⟩).trans (hz y ⟨hy, fun f => hcon f⟩).symm)

/-- The coordinate ring of a curve is Noetherian. -/
theorem isNoetherianRing_quotient_ideal : IsNoetherianRing (A ⧸ vanishingIdeal A C.carrier) :=
  have : Algebra.FiniteType k (A ⧸ vanishingIdeal A C.carrier) := C.finiteType
  Algebra.FiniteType.isNoetherianRing k (A ⧸ vanishingIdeal A C.carrier)

/-- A maximal ideal of regular functions that contains the ideal of a curve is the ideal of a
point of the curve. -/
theorem exists_eq_vanishingIdeal_singleton (m : Ideal A) [m.IsMaximal]
    (hm : vanishingIdeal A C.carrier ≤ m) :
    ∃ x ∈ C.carrier, m = vanishingIdeal A {x} := by
  have : Algebra.FiniteType k (A ⧸ vanishingIdeal A C.carrier) := C.finiteType
  have : Algebra.FiniteType k (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.factorₐ k hm)
      (Ideal.Quotient.factor_surjective hm)
  let _ := Ideal.Quotient.field m
  have hfin : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  have hint : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k (A ⧸ m)
  have hbij : Function.Bijective (algebraMap k (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k _) hbij
  let φ : A →ₐ[k] k := (e.symm : A ⧸ m →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)
  have hφ : ∀ f : A, φ f = 0 ↔ f ∈ m := fun f => by
    change e.symm (Ideal.Quotient.mk m f) = 0 ↔ _
    rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨x, ⟨hx, hxe⟩, -⟩ := C.existsUnique_eval φ fun f hf => (hφ f).2 (hm hf)
  refine ⟨x, hx, ?_⟩
  ext f
  rw [← hφ f, hxe f]
  exact ⟨fun h y hy => by rw [Set.mem_singleton_iff.1 hy]; exact h, fun h => h x rfl⟩

/-- The Nullstellensatz on a curve: a regular function without zeros on the curve is invertible
on the curve. -/
theorem exists_forall_mul_eq_one (f : A) (hf : ∀ x ∈ C.carrier, (f : V → k) x ≠ 0) :
    ∃ g : A, ∀ x ∈ C.carrier, (f : V → k) x * (g : V → k) x = 1 := by
  have htop : vanishingIdeal A C.carrier ⊔ Ideal.span {f} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨x, hx, rfl⟩ := exists_eq_vanishingIdeal_singleton C m (le_sup_left.trans hle)
    exact hf x hx (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)) x rfl)
  obtain ⟨h, hh, g', hg', hsum⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : A) ∈ _)
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hg'
  refine ⟨g, fun x hx => ?_⟩
  have h1 := congrArg (fun a : A => (a : V → k) x) hsum
  simp only [Subalgebra.coe_add, Pi.add_apply, Subalgebra.coe_mul, Pi.mul_apply,
    Subalgebra.coe_one, Pi.one_apply] at h1
  rw [hh x hx, zero_add] at h1
  rw [mul_comm]
  exact h1

/-- The Nullstellensatz on a curve: a prime ideal of regular functions that contains the ideal
of the curve is the ideal of its zero locus. -/
theorem vanishingIdeal_zeroLocus_of_isPrime (p : Ideal A) [p.IsPrime]
    (hp : vanishingIdeal A C.carrier ≤ p) :
    vanishingIdeal A (zeroLocus A (p : Set A)) = p := by
  refine le_antisymm (fun f hf => ?_) fun f hf x hx => hx f hf
  by_contra hfp
  have : Algebra.FiniteType k (A ⧸ vanishingIdeal A C.carrier) := C.finiteType
  have : Algebra.FiniteType k (A ⧸ p) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.factorₐ k hp)
      (Ideal.Quotient.factor_surjective hp)
  have hJ : IsJacobsonRing (A ⧸ p) := isJacobsonRing_of_finiteType (A := k)
  have hbot : (⊥ : Ideal (A ⧸ p)).jacobson = ⊥ := hJ.out Ideal.isRadical_bot
  have hne : Ideal.Quotient.mk p f ∉ (⊥ : Ideal (A ⧸ p)).jacobson := by
    rw [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hfp
  rw [Ideal.jacobson, Ideal.mem_sInf] at hne
  push Not at hne
  obtain ⟨M, ⟨-, hM⟩, hfM⟩ := hne
  have hmax : (Ideal.comap (Ideal.Quotient.mk p) M).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hpm : p ≤ Ideal.comap (Ideal.Quotient.mk p) M := fun g hg => by
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hg]
    exact M.zero_mem
  obtain ⟨x, hx, hm⟩ := exists_eq_vanishingIdeal_singleton C _ (hp.trans hpm)
  have hxZ : x ∈ zeroLocus A (p : Set A) := fun g hg => by
    have h1 : g ∈ vanishingIdeal A {x} := hm ▸ hpm hg
    exact h1 x rfl
  refine hfM ?_
  change f ∈ Ideal.comap (Ideal.Quotient.mk p) M
  rw [hm]
  intro y hy
  rw [Set.mem_singleton_iff.1 hy]
  exact hf x hxZ

/-- The zero locus of a prime ideal of regular functions that contains the ideal of a curve is
irreducible. -/
theorem isZariskiIrreducible_zeroLocus_of_isPrime (p : Ideal A) [hp' : p.IsPrime]
    (hp : vanishingIdeal A C.carrier ≤ p) : IsZariskiIrreducible A (zeroLocus A (p : Set A)) := by
  let _ := zariskiTopology A
  have key := vanishingIdeal_zeroLocus_of_isPrime C p hp
  constructor
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : (1 : A) ∈ vanishingIdeal A (zeroLocus A (p : Set A)) := by
      rw [hne]
      intro x hx
      exact absurd hx (Set.notMem_empty x)
    rw [key] at h1
    exact hp'.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro C₁ C₂ h₁ h₂ hsub
    by_contra hcon
    push Not at hcon
    obtain ⟨hc₁, hc₂⟩ := hcon
    rw [← zeroLocus_vanishingIdeal_of_isClosed A h₁] at hc₁
    rw [← zeroLocus_vanishingIdeal_of_isClosed A h₂] at hc₂
    obtain ⟨x, hx, hx1⟩ := Set.not_subset.1 hc₁
    obtain ⟨y, hy, hy2⟩ := Set.not_subset.1 hc₂
    simp only [zeroLocus, Set.mem_ofPred_eq, not_forall] at hx1 hy2
    obtain ⟨f, hf, hfx⟩ := hx1
    obtain ⟨g, hg, hgy⟩ := hy2
    have hfg : f * g ∈ p := by
      rw [← key]
      intro z hz
      rcases hsub hz with h | h
      · simp [hf z h]
      · simp [hg z h]
    rcases hp'.mem_or_mem hfg with h | h
    · exact hfx (hx f h)
    · exact hgy (hy g h)

/-- The dimension of a curve is the Krull dimension of its coordinate ring. -/
theorem dim_eq_ringKrullDim :
    dim A C.carrier = ringKrullDim (A ⧸ vanishingIdeal A C.carrier) := by
  let _ := zariskiTopology A
  rw [ringKrullDim, Order.krullDim_eq_of_orderIso
    (vanishingIdeal A C.carrier).primeSpectrumQuotientOrderIsoZeroLocus]
  change Order.krullDim (TopologicalSpace.IrreducibleCloseds ↥C.carrier) = _
  have hemb := C.isClosed.isClosedEmbedding_subtypeVal
  have hcl : ∀ W : TopologicalSpace.IrreducibleCloseds ↥C.carrier,
      zeroLocus A (vanishingIdeal A (Subtype.val '' (W : Set ↥C.carrier)) : Set A) =
        Subtype.val '' (W : Set ↥C.carrier) := fun W =>
    zeroLocus_vanishingIdeal_of_isClosed A (hemb.isClosedMap _ W.isClosed')
  apply le_antisymm
  · rw [← Order.krullDim_orderDual
      (α := ↥(PrimeSpectrum.zeroLocus (vanishingIdeal A C.carrier : Set A)))]
    refine Order.krullDim_le_of_strictMono (fun W => OrderDual.toDual
      ⟨⟨vanishingIdeal A (Subtype.val '' (W : Set ↥C.carrier)),
        vanishingIdeal_isPrime A _ (W.isIrreducible'.image _ continuous_subtype_val.continuousOn)⟩,
        ?_⟩) ?_
    · intro f hf
      rintro _ ⟨x, -, rfl⟩
      exact hf x.1 x.2
    · intro W₁ W₂ h
      rw [OrderDual.toDual_lt_toDual]
      refine lt_of_le_of_ne ?_ ?_
      · change vanishingIdeal A _ ≤ vanishingIdeal A _
        exact vanishingIdeal_anti A (Set.image_mono h.le)
      · intro heq
        have h1 : vanishingIdeal A (Subtype.val '' (W₂ : Set ↥C.carrier)) =
            vanishingIdeal A (Subtype.val '' (W₁ : Set ↥C.carrier)) :=
          congrArg (fun q : ↥(PrimeSpectrum.zeroLocus (vanishingIdeal A C.carrier : Set A)) =>
            q.1.asIdeal) heq
        have h2 : Subtype.val '' (W₂ : Set ↥C.carrier) = Subtype.val '' (W₁ : Set ↥C.carrier) := by
          rw [← hcl W₂, ← hcl W₁, h1]
        have h3 : (W₂ : Set ↥C.carrier) = (W₁ : Set ↥C.carrier) :=
          Subtype.val_injective.image_injective h2
        exact h.ne (SetLike.coe_injective h3.symm)
  · rw [← Order.krullDim_orderDual (α := TopologicalSpace.IrreducibleCloseds ↥C.carrier)]
    have hsub : ∀ p : ↥(PrimeSpectrum.zeroLocus (vanishingIdeal A C.carrier : Set A)),
        zeroLocus A (p.1.asIdeal : Set A) ⊆ C.carrier := fun p =>
      (zeroLocus_anti A p.2).trans (zeroLocus_vanishingIdeal_of_isClosed A C.isClosed).subset
    refine Order.krullDim_le_of_strictMono (fun p => OrderDual.toDual
      ⟨Subtype.val ⁻¹' zeroLocus A (p.1.asIdeal : Set A), ⟨?_, ?_⟩,
        (isClosed_zeroLocus A _).preimage continuous_subtype_val⟩) ?_
    · obtain ⟨x, hx⟩ := (isZariskiIrreducible_zeroLocus_of_isPrime C p.1.asIdeal p.2).1
      exact ⟨⟨x, hsub p hx⟩, hx⟩
    · rw [isPreirreducible_iff_isClosed_union_isClosed]
      intro D₁ D₂ h₁ h₂ hD
      have hirr := (isZariskiIrreducible_zeroLocus_of_isPrime C p.1.asIdeal p.2).2
      rw [isPreirreducible_iff_isClosed_union_isClosed] at hirr
      rcases hirr _ _ (hemb.isClosedMap _ h₁) (hemb.isClosedMap _ h₂) (fun x hx => by
        rcases hD (show (⟨x, hsub p hx⟩ : ↥C.carrier) ∈ _ from hx) with h | h
        · exact Or.inl ⟨_, h, rfl⟩
        · exact Or.inr ⟨_, h, rfl⟩) with h | h
      · left
        intro x hx
        obtain ⟨y, hy, hyx⟩ := h hx
        rwa [← Subtype.ext hyx]
      · right
        intro x hx
        obtain ⟨y, hy, hyx⟩ := h hx
        rwa [← Subtype.ext hyx]
    · intro p q h
      rw [OrderDual.toDual_lt_toDual]
      have hpq : p.1.asIdeal ≤ q.1.asIdeal := h.le
      refine lt_of_le_of_ne ?_ ?_
      · intro x hx
        exact zeroLocus_anti A hpq hx
      · intro heq
        have h1 : (Subtype.val ⁻¹' zeroLocus A (q.1.asIdeal : Set A) : Set ↥C.carrier) =
            Subtype.val ⁻¹' zeroLocus A (p.1.asIdeal : Set A) :=
          congrArg (fun W : TopologicalSpace.IrreducibleCloseds ↥C.carrier => (W : Set ↥C.carrier))
            heq
        have h2 : zeroLocus A (q.1.asIdeal : Set A) = zeroLocus A (p.1.asIdeal : Set A) := by
          ext x
          constructor
          · intro hx
            have : (⟨x, hsub q hx⟩ : ↥C.carrier) ∈
                (Subtype.val ⁻¹' zeroLocus A (q.1.asIdeal : Set A) : Set ↥C.carrier) := hx
            rw [h1] at this
            exact this
          · intro hx
            have : (⟨x, hsub p hx⟩ : ↥C.carrier) ∈
                (Subtype.val ⁻¹' zeroLocus A (p.1.asIdeal : Set A) : Set ↥C.carrier) := hx
            rw [← h1] at this
            exact this
        have h3 : q.1.asIdeal = p.1.asIdeal := by
          have hq := q.1.isPrime
          have hp := p.1.isPrime
          rw [← vanishingIdeal_zeroLocus_of_isPrime C q.1.asIdeal q.2,
            ← vanishingIdeal_zeroLocus_of_isPrime C p.1.asIdeal p.2, h2]
        exact h.ne (Subtype.ext (PrimeSpectrum.ext h3.symm))

/-- The coordinate ring of a curve has Krull dimension one. -/
theorem ringKrullDim_quotient_ideal : ringKrullDim (A ⧸ vanishingIdeal A C.carrier) = 1 := by
  rw [← dim_eq_ringKrullDim, C.dim_eq_one]

/-- The fraction field of a finitely generated domain of Krull dimension one over a field has
transcendence degree one. -/
theorem trdeg_fractionField_eq_one {k : Type*} {R K : Type u} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] [Field K] [Algebra k K] [Algebra R K]
    [IsScalarTower k R K] [IsFractionRing R K] (hd : ringKrullDim R = 1) :
    Algebra.trdeg k K = 1 := by
  have hle : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.2 (le_of_eq hd)
  have halg : Algebra.IsAlgebraic R K := IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have hfR : FaithfulSMul k R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap k R).injective
  have hfK : FaithfulSMul R K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsFractionRing.injective R K)
  have h2 := trdeg_add_eq k R (A := K)
  rw [trdeg_eq_zero (R := R) (A := K), add_zero] at h2
  rw [← h2]
  refine le_antisymm (Algebra.FiniteType.trdeg_le_one_of_krullDimLE_one k _)
    (Cardinal.one_le_iff_ne_zero.2 fun h0 => ?_)
  have : Algebra.IsAlgebraic k R := trdeg_eq_zero_iff.1 h0
  have : Algebra.IsIntegral k R := Algebra.isAlgebraic_iff_isIntegral.1 this
  have h1 := ringKrullDim_eq_zero_of_isField
    ((Algebra.IsIntegral.isField_iff_isField (algebraMap k R).injective).1 (Field.toIsField k))
  rw [hd] at h1
  exact one_ne_zero h1

/-- The function field of a curve has transcendence degree one over the constants: a curve is
a variety of dimension one also for the dimension that is measured on rational functions. -/
theorem trdeg_functionField_eq_one : Algebra.trdeg k C.functionField = 1 := by
  have : Algebra.FiniteType k (A ⧸ vanishingIdeal A C.carrier) := C.finiteType
  exact trdeg_fractionField_eq_one (k := k) (R := A ⧸ vanishingIdeal A C.carrier)
    (K := C.functionField) (ringKrullDim_quotient_ideal C)

end Points

/-- The punctured line: the nonzero elements of `k`. -/
def Punctured (k : Type*) [Field k] : Type _ :=
  {x : k // x ≠ 0}

/-- The polynomial functions on the punctured line: the algebra generated by the coordinate.
The inverse of the coordinate is not among them. -/
def punctured (k : Type*) [Field k] : Subalgebra k (Punctured k → k) :=
  Algebra.adjoin k {fun x => x.1}

/-- A regular function on the punctured line, for the polynomial functions, is a polynomial in
the coordinate. -/
theorem punctured.exists_eval {f : Punctured k → k} (hf : f ∈ punctured k) :
    ∃ p : k[X], ∀ x : Punctured k, f x = p.eval x.1 := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rw [Set.mem_singleton_iff.1 hf]
    exact ⟨X, fun x => by simp⟩
  | algebraMap r => exact ⟨C r, fun x => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, fun x => by simp [hp x, hq x]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p * q, fun x => by simp [hp x, hq x]⟩

/-- The punctured line with the polynomial functions is not a curve: the origin is a point of
its coordinate ring that is missing, and the coordinate has no zero without being invertible.
With the inverse of the coordinate among the regular functions it is the hyperbola, which is a
curve. -/
theorem not_exists_curve_punctured_univ [IsAlgClosed k] :
    ¬ ∃ C : Curve (punctured k), C.carrier = Set.univ := by
  rintro ⟨C, hC⟩
  obtain ⟨g, hg⟩ := exists_forall_mul_eq_one C
    ⟨fun x => x.1, Algebra.subset_adjoin rfl⟩ fun x _ => x.2
  obtain ⟨p, hp⟩ := punctured.exists_eval g.2
  have h : X * p - 1 = 0 := by
    by_contra hne
    refine ((Set.finite_singleton (0 : k)).infinite_compl.mono ?_)
      (Polynomial.finite_setOfPred_isRoot hne)
    intro t ht
    have h1 : t * (g : Punctured k → k) ⟨t, ht⟩ = 1 := hg ⟨t, ht⟩ (hC ▸ trivial)
    rw [hp ⟨t, ht⟩] at h1
    simp [h1]
  have h0 := congrArg (Polynomial.eval 0) h
  simp at h0

/-- The polynomial functions in the coordinate on two copies of the line: they do not tell the
two copies apart. -/
def doubled (k : Type*) [Field k] : Subalgebra k (k × Bool → k) :=
  Algebra.adjoin k {fun x => x.1}

/-- A regular function on the doubled line takes the same value on the two copies of a
point. -/
theorem doubled.apply_eq {f : k × Bool → k} (hf : f ∈ doubled k) (a : k) (b b' : Bool) :
    f (a, b) = f (a, b') := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf => rw [Set.mem_singleton_iff.1 hf]
  | algebraMap r => rfl
  | add f g _ _ hf hg => simp [hf, hg]
  | mul f g _ _ hf hg => simp [hf, hg]

/-- Two copies of the line, with functions that do not separate them, do not form a curve: the
points of a curve are separated by the regular functions. -/
theorem not_exists_curve_doubled_univ [IsAlgClosed k] :
    ¬ ∃ C : Curve (doubled k), C.carrier = Set.univ := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf⟩ := exists_apply_ne C (x := (0, true)) (y := (0, false)) (hC ▸ trivial)
    (hC ▸ trivial) (by simp)
  exact hf (doubled.apply_eq f.2 0 true false)

/-! ### The ideal of the functions that vanish on a curve -/

section Ideal

variable [IsAlgClosed k] {A : Subalgebra k (V → k)} (C : Curve A)

/-- A curve is the zero locus of the ideal of the regular functions that vanish on it. -/
theorem zeroLocus_ideal : zeroLocus A (vanishingIdeal A C.carrier : Set A) = C.carrier :=
  zeroLocus_vanishingIdeal_of_isClosed A C.isClosed

/-- The regular functions that vanish on a curve form a prime ideal. -/
theorem ideal_isPrime : (vanishingIdeal A C.carrier).IsPrime :=
  inferInstance

end Ideal

/-- The ideal of the affine line is zero: no regular function other than zero vanishes on it. -/
theorem ideal_lineCurve [IsAlgClosed k] : vanishingIdeal (line k) (lineCurve k).carrier = ⊥ :=
  line.vanishingIdeal_eq_bot_of_infinite Set.infinite_univ

/-- The ideal of the affine line is not the ideal of any of its points. -/
theorem ideal_lineCurve_ne_vanishingIdeal_singleton [IsAlgClosed k] (a : k) :
    vanishingIdeal (line k) (lineCurve k).carrier ≠ vanishingIdeal (line k) {a} := by
  rw [ideal_lineCurve]
  intro h
  have h1 : line.ofPoly (X - C a) ∈ vanishingIdeal (line k) {a} := by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    simp [line.ofPoly_apply]
  rw [← h, Ideal.mem_bot] at h1
  have h2 := congrArg (fun f : line k => (f : k → k) (a + 1)) h1
  simp [line.ofPoly_apply] at h2

/-! ### The function field -/

section FunctionField

variable [IsAlgClosed k] {A : Subalgebra k (V → k)} (C : Curve A)

/-- The function field of a curve is the field of fractions of its coordinate ring, the
quotient of the regular functions by the functions vanishing on the curve. -/
theorem functionField_isFractionRing :
    IsFractionRing (A ⧸ vanishingIdeal A C.carrier) C.functionField :=
  inferInstance

/-- A regular function is zero in the function field exactly when it vanishes on the curve. -/
theorem algebraMap_eq_zero_iff (f : A) :
    algebraMap A C.functionField f = 0 ↔ ∀ x ∈ C.carrier, (f : V → k) x = 0 :=
  C.algebraMap_functionField_eq_zero_iff f

/-- Two regular functions define the same rational function exactly when they agree on the
curve. -/
theorem algebraMap_eq_iff (f g : A) :
    algebraMap A C.functionField f = algebraMap A C.functionField g ↔
      ∀ x ∈ C.carrier, (f : V → k) x = (g : V → k) x := by
  rw [← sub_eq_zero, ← map_sub, algebraMap_eq_zero_iff]
  refine forall₂_congr fun x _ => ?_
  simp [sub_eq_zero]

/-- The restrictions to a curve of two regular functions, that is their images
`C.restrict f` and `C.restrict g` in the function field, are the same rational function exactly
when the two functions take the same value at every point of the curve. -/
theorem restrict_eq_restrict_iff (f g : A) :
    C.restrict f = C.restrict g ↔ ∀ x ∈ C.carrier, (f : V → k) x = (g : V → k) x :=
  C.restrict_eq_restrict_iff f g

/-- Every rational function on a curve is a quotient of two regular functions, the denominator
not vanishing identically on the curve. -/
theorem exists_eq_div (z : C.functionField) :
    ∃ f g : A, algebraMap A C.functionField g ≠ 0 ∧
      z = algebraMap A C.functionField f / algebraMap A C.functionField g :=
  C.exists_eq_algebraMap_div z

/-- The constants of the function field are the constant functions. -/
theorem algebraMap_algebraMap (c : k) :
    algebraMap A C.functionField (algebraMap k A c) = algebraMap k C.functionField c :=
  (IsScalarTower.algebraMap_apply k A C.functionField c).symm

/-- A nonzero constant is not zero in the function field. -/
theorem algebraMap_ne_zero {c : k} (hc : c ≠ 0) : algebraMap k C.functionField c ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap k C.functionField).injective).2 hc

end FunctionField

/-- The function field of the affine line is the field of rational functions in one variable:
under the identification, a polynomial corresponds to its polynomial function. -/
theorem lineFieldEquiv_algebraMap [IsAlgClosed k] (p : k[X]) :
    lineFieldEquiv k (algebraMap k[X] (RatFunc k) p) =
      algebraMap (line k) (lineCurve k).functionField (line.ofPoly p) :=
  (lineCurve k).ratFuncEquiv_algebraMap _ _ _ p

/-- On the line, the coordinate function is not a constant of the function field. -/
theorem algebraMap_ofPoly_X_ne_algebraMap [IsAlgClosed k] (c : k) :
    algebraMap (line k) (lineCurve k).functionField (line.ofPoly X) ≠
      algebraMap k (lineCurve k).functionField c := by
  rw [← algebraMap_algebraMap, Ne, algebraMap_eq_iff]
  intro h
  have h1 := h (c + 1) trivial
  simp [line.ofPoly_apply] at h1

/-! ### Places -/

section Place

variable {K : Type*} [Field K] [Algebra k K]

/-- The valuation ring of a place is not the whole field: some function has a pole there. -/
theorem ring_ne_top (x : Place k K) : x.ring ≠ ⊤ := by
  intro h
  have key : ∀ z : K, z ∈ x.ring := by
    rw [h]
    exact fun z => ValuationSubring.mem_top z
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible x.ring
  have hπ0 : (π : K) ≠ 0 := by simpa using hπ.ne_zero
  exact hπ.not_isUnit
    (IsUnit.of_mul_eq_one ⟨(π : K)⁻¹, key _⟩ (Subtype.ext (mul_inv_cancel₀ hπ0)))

/-- A field has no place over itself. -/
theorem isEmpty_place_self : IsEmpty (Place K K) :=
  ⟨fun x => ring_ne_top x (by
    ext z
    simpa using x.algebraMap_mem z)⟩

/-- At a place, a function or its inverse is regular. -/
theorem mem_or_inv_mem (x : Place k K) (z : K) : z ∈ x.ring ∨ z⁻¹ ∈ x.ring :=
  x.ring.mem_or_inv_mem z

/-- The inverse of a constant is regular at every place. -/
theorem inv_algebraMap_mem (x : Place k K) (c : k) : (algebraMap k K c)⁻¹ ∈ x.ring := by
  rw [← map_inv₀]
  exact x.algebraMap_mem _

end Place

/-- The model place at a point `a` of the line is the valuation ring of the `(X - a)`-adic
valuation of the field of rational functions. -/
theorem placeAt_ring (a : k) :
    (placeAt a).ring = ((Polynomial.idealXSubC a).valuation (RatFunc k)).valuationSubring :=
  rfl

/-- The prime ideal of the model place at `a` is generated by `X - a`. -/
theorem idealXSubC_asIdeal (a : k) : (Polynomial.idealXSubC a).asIdeal = Ideal.span {X - C a} :=
  rfl

/-- The model place at infinity is the valuation ring of the valuation at infinity of the
field of rational functions, `f ↦ deg f`. -/
theorem placeInfty_ring :
    (placeInfty k).ring =
      (@RatFunc.inftyValuation k _ (Classical.decEq (RatFunc k))).valuationSubring :=
  rfl

/-- Polynomials are regular at the place of a point of the line. -/
theorem algebraMap_mem_placeAt (a : k) (p : k[X]) :
    algebraMap k[X] (RatFunc k) p ∈ (placeAt a).ring :=
  RatFunc.algebraMap_mem_ringAt a p

/-- The function `1 / (X - a)` has a pole at the place of `a`. -/
theorem inv_X_sub_C_notMem_placeAt (a : k) :
    (algebraMap k[X] (RatFunc k) (X - C a))⁻¹ ∉ (placeAt a).ring :=
  RatFunc.inv_X_sub_C_notMem_ringAt a

/-- Distinct points of the line give distinct places. -/
theorem placeAt_ring_injective {a b : k} (h : (placeAt a).ring = (placeAt b).ring) : a = b := by
  by_contra hab
  have h1 : (algebraMap k[X] (RatFunc k) (X - C a))⁻¹ ∈ (placeAt b).ring :=
    RatFunc.inv_X_sub_C_mem_ringAt hab
  rw [← h] at h1
  exact inv_X_sub_C_notMem_placeAt a h1

/-- A polynomial is regular at infinity exactly when it is constant. -/
theorem algebraMap_mem_placeInfty_iff (p : k[X]) :
    algebraMap k[X] (RatFunc k) p ∈ (placeInfty k).ring ↔ p.natDegree = 0 :=
  RatFunc.algebraMap_mem_ringAtInfty_iff p

/-- The place at infinity is not the place of a point of the line. -/
theorem placeInfty_ring_ne_placeAt (a : k) : (placeInfty k).ring ≠ (placeAt a).ring := by
  intro h
  have h1 := algebraMap_mem_placeAt a (X : k[X])
  rw [← h, algebraMap_mem_placeInfty_iff] at h1
  simp at h1

/-! ### Ideal points -/

section IdealPoint

/-- A point of the smooth projective model is not an ideal point exactly when every regular
function is regular there. -/
theorem not_isIdealPoint_iff [IsAlgClosed k] {A : Subalgebra k (V → k)} (C : Curve A)
    (x : Place k C.functionField) :
    ¬ C.IsIdealPoint x ↔ ∀ f : A, algebraMap A C.functionField f ∈ x.ring := by
  simp [Curve.IsIdealPoint]

/-- When the regular functions are generated by a set `S`, a point is an ideal point exactly
when one of the generators has a pole there. -/
theorem isIdealPoint_iff_of_adjoin_eq_top [IsAlgClosed k] {A : Subalgebra k (V → k)} (C : Curve A)
    (x : Place k C.functionField) (S : Set A) (hS : Algebra.adjoin k S = ⊤) :
    C.IsIdealPoint x ↔ ∃ f ∈ S, algebraMap A C.functionField f ∉ x.ring := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra hcon
    push Not at hcon
    have key : ∀ g ∈ Algebra.adjoin k S, algebraMap A C.functionField g ∈ x.ring := by
      intro g hg
      induction hg using Algebra.adjoin_induction with
      | mem g hg => exact hcon g hg
      | algebraMap r =>
        rw [← IsScalarTower.algebraMap_apply]
        exact x.algebraMap_mem r
      | add g h _ _ hg hh =>
        rw [map_add]
        exact x.ring.add_mem _ _ hg hh
      | mul g h _ _ hg hh =>
        rw [map_mul]
        exact x.ring.mul_mem _ _ hg hh
    exact hf (key f (hS ▸ Algebra.mem_top))
  · rintro ⟨f, -, hf⟩
    exact ⟨f, hf⟩

/-- Whether a point is ideal depends only on its local ring. -/
theorem isIdealPoint_congr [IsAlgClosed k] {A : Subalgebra k (V → k)} (C : Curve A)
    {x x' : Place k C.functionField} (h : x.ring = x'.ring) :
    C.IsIdealPoint x ↔ C.IsIdealPoint x' := by
  simp only [Curve.IsIdealPoint, h]

variable (k) [IsAlgClosed k]

/-- A polynomial function is regular at a place of the line exactly when the polynomial is
regular at the corresponding place of the field of rational functions. -/
theorem algebraMap_mem_linePlace_iff (y : Place k (RatFunc k)) (p : k[X]) :
    algebraMap (line k) (lineCurve k).functionField (line.ofPoly p) ∈ (linePlace k y).ring ↔
      algebraMap k[X] (RatFunc k) p ∈ y.ring :=
  (lineCurve k).algebraMap_mem_placeOfRatFunc_iff _ _ _ y p

/-- A rational function on the line is regular at a model place of the line exactly when the
corresponding rational function in one variable is regular at the place it comes from. -/
theorem lineFieldEquiv_mem_linePlace_iff (y : Place k (RatFunc k)) (z : RatFunc k) :
    lineFieldEquiv k z ∈ (linePlace k y).ring ↔ z ∈ y.ring :=
  (lineCurve k).ratFuncEquiv_mem_placeOfRatFunc_iff _ _ _ y z

/-- The point at infinity is an ideal point of the affine line: the coordinate function has a
pole there. -/
theorem isIdealPoint_linePlace_placeInfty :
    (lineCurve k).IsIdealPoint (linePlace k (placeInfty k)) := by
  refine ⟨line.ofPoly X, ?_⟩
  rw [algebraMap_mem_linePlace_iff, algebraMap_mem_placeInfty_iff]
  simp

/-- The points of the affine line are not ideal points: every regular function is regular
there. -/
theorem not_isIdealPoint_linePlace_placeAt (a : k) :
    ¬ (lineCurve k).IsIdealPoint (linePlace k (placeAt a)) := by
  rintro ⟨f, hf⟩
  obtain ⟨p, rfl⟩ := line.exists_eq_ofPoly f
  exact hf ((algebraMap_mem_linePlace_iff k _ p).2 (algebraMap_mem_placeAt a p))

/-- A zero is no pole: at the point `a` of the line the function `X - a` vanishes, so that the
inverse of its restriction is not regular there, and still `a` is not an ideal point. -/
theorem inv_restrict_notMem_and_not_isIdealPoint_linePlace_placeAt (a : k) :
    ((lineCurve k).restrict (line.ofPoly (X - C a)))⁻¹ ∉ (linePlace k (placeAt a)).ring ∧
      ¬ (lineCurve k).IsIdealPoint (linePlace k (placeAt a)) := by
  refine ⟨?_, not_isIdealPoint_linePlace_placeAt k a⟩
  rw [Curve.restrict, ← lineFieldEquiv_algebraMap, ← map_inv₀, lineFieldEquiv_mem_linePlace_iff]
  exact inv_X_sub_C_notMem_placeAt a

/-- The point at infinity is the only ideal point of the affine line. -/
theorem isIdealPoint_lineCurve_iff (x : Place k (lineCurve k).functionField) :
    (lineCurve k).IsIdealPoint x ↔ x.ring = (linePlace k (placeInfty k)).ring := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨p, rfl⟩ := line.exists_eq_ofPoly f
    exact ring_eq_linePlace_placeInfty_of_notMem k x p hf
  · intro h
    exact (isIdealPoint_congr _ h).2 (isIdealPoint_linePlace_placeInfty k)

/-- The points of the smooth projective model of the affine line are the points of the line and
the point at infinity: the model is the projective line. -/
theorem ring_eq_linePlace (x : Place k (lineCurve k).functionField) :
    x.ring = (linePlace k (placeInfty k)).ring ∨
      ∃ a : k, x.ring = (linePlace k (placeAt a)).ring :=
  ring_eq_linePlace_placeInfty_or_placeAt k x

/-- The places of the points of the line and the place at infinity are pairwise distinct points
of the smooth projective model of the line. -/
theorem linePlace_ring_injective {y y' : Place k (RatFunc k)}
    (h : (linePlace k y).ring = (linePlace k y').ring) : y.ring = y'.ring := by
  ext z
  rw [← lineFieldEquiv_mem_linePlace_iff k y z, ← lineFieldEquiv_mem_linePlace_iff k y' z, h]

end IdealPoint

/-! ### A plane curve with two ideal points: the hyperbola -/

/-- The hyperbola: the points `(x, y)` of the plane with `x * y = 1`. -/
def Hyperbola (k : Type*) [Field k] : Type _ :=
  {p : k × k // p.1 * p.2 = 1}

/-- The regular functions on the hyperbola: the algebra generated by the two coordinate
functions. -/
def hyperbola (k : Type*) [Field k] : Subalgebra k (Hyperbola k → k) :=
  Algebra.adjoin k {fun p => p.1.1, fun p => p.1.2}

/-- The first coordinate, as a regular function on the hyperbola. -/
def hyperbola.x : hyperbola k :=
  ⟨fun p => p.1.1, Algebra.subset_adjoin (Set.mem_insert _ _)⟩

/-- The second coordinate, as a regular function on the hyperbola. -/
def hyperbola.y : hyperbola k :=
  ⟨fun p => p.1.2, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩

/-- A polynomial in the first coordinate, as a regular function on the hyperbola. -/
noncomputable def hyperbola.ofPoly : k[X] →ₐ[k] hyperbola k :=
  Polynomial.aeval hyperbola.x

/-- The value of a polynomial in the first coordinate at a point of the hyperbola. -/
theorem hyperbola.ofPoly_apply (p : k[X]) (q : Hyperbola k) :
    (hyperbola.ofPoly p : Hyperbola k → k) q = p.eval q.1.1 := by
  have h := Polynomial.aeval_algHom_apply
    ((Pi.evalAlgHom k (fun _ : Hyperbola k => k) q).comp (hyperbola k).val) hyperbola.x p
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h
  simpa [hyperbola.x, hyperbola.ofPoly] using h.symm

/-- The first coordinate of a point of the hyperbola is not zero. -/
theorem Hyperbola.fst_ne_zero (q : Hyperbola k) : q.1.1 ≠ 0 :=
  left_ne_zero_of_mul_eq_one q.2

/-- The second coordinate of a point of the hyperbola is the inverse of the first. -/
theorem Hyperbola.snd_eq (q : Hyperbola k) : q.1.2 = q.1.1⁻¹ :=
  eq_inv_of_mul_eq_one_right q.2

/-- Every regular function on the hyperbola is a polynomial in the first coordinate divided by
a power of it. -/
theorem hyperbola.exists_eval {f : Hyperbola k → k} (hf : f ∈ hyperbola k) :
    ∃ (p : k[X]) (n : ℕ), ∀ q : Hyperbola k, q.1.1 ^ n * f q = p.eval q.1.1 := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | rfl
    · exact ⟨X, 0, fun q => by simp⟩
    · exact ⟨1, 1, fun q => by simpa using q.2⟩
  | algebraMap r => exact ⟨C r, 0, fun q => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p₁, n₁, h₁⟩ := hf
    obtain ⟨p₂, n₂, h₂⟩ := hg
    refine ⟨X ^ n₂ * p₁ + X ^ n₁ * p₂, n₁ + n₂, fun q => ?_⟩
    simp only [Pi.add_apply, eval_add, eval_mul, eval_pow, eval_X, ← h₁ q, ← h₂ q]
    ring
  | mul f g _ _ hf hg =>
    obtain ⟨p₁, n₁, h₁⟩ := hf
    obtain ⟨p₂, n₂, h₂⟩ := hg
    refine ⟨p₁ * p₂, n₁ + n₂, fun q => ?_⟩
    simp only [Pi.mul_apply, eval_mul, ← h₁ q, ← h₂ q]
    ring

/-- The first coordinate separates the points of the hyperbola. -/
theorem Hyperbola.ext {q q' : Hyperbola k} (h : q.1.1 = q'.1.1) : q = q' :=
  Subtype.ext (Prod.ext h (by rw [q.snd_eq, q'.snd_eq, h]))

/-- A nonzero regular function on the hyperbola has finitely many zeros. -/
theorem hyperbola.finite_zeroLocus {f : hyperbola k} (hf : f ≠ 0) :
    (zeroLocus (hyperbola k) {f}).Finite := by
  classical
  obtain ⟨p, n, hp⟩ := hyperbola.exists_eval f.2
  have hp0 : p ≠ 0 := by
    rintro rfl
    apply hf
    apply Subtype.ext
    funext q
    have h := hp q
    rw [eval_zero, mul_eq_zero] at h
    exact h.resolve_left (pow_ne_zero _ q.fst_ne_zero)
  refine Set.Finite.of_finite_image ((p.roots.toFinset.finite_toSet).subset ?_)
    (f := fun q : Hyperbola k => q.1.1) fun q _ q' _ h => Hyperbola.ext h
  rintro _ ⟨q, hq, rfl⟩
  have h0 : (f : Hyperbola k → k) q = 0 := hq f rfl
  have h := hp q
  rw [h0, mul_zero] at h
  simpa [Polynomial.mem_roots hp0] using h.symm

/-- Points of the hyperbola are Zariski closed. -/
theorem hyperbola.isClosed_singleton (q : Hyperbola k) :
    IsClosed[zariskiTopology (hyperbola k)] ({q} : Set (Hyperbola k)) := by
  refine (AlgebraicSet.isClosed_iff (hyperbola k) _).2
    ⟨{hyperbola.x - algebraMap k (hyperbola k) q.1.1}, ?_⟩
  ext p
  simp only [Set.mem_singleton_iff, zeroLocus, forall_eq, Set.mem_ofPred_eq]
  constructor
  · rintro rfl
    simp [hyperbola.x]
  · intro h1
    exact Hyperbola.ext (by simpa [hyperbola.x, sub_eq_zero] using h1)

/-- Over an infinite field the hyperbola has infinitely many points. -/
theorem Hyperbola.infinite_univ [Infinite k] : (Set.univ : Set (Hyperbola k)).Infinite := by
  have h0 : ({0}ᶜ : Set k).Infinite := (Set.finite_singleton 0).infinite_compl
  have : Infinite ({0}ᶜ : Set k) := h0.to_subtype
  have hinj : Function.Injective (fun t : ({0}ᶜ : Set k) =>
      (⟨(t.1, t.1⁻¹), mul_inv_cancel₀ t.2⟩ : Hyperbola k)) :=
    fun a b h => Subtype.ext (congrArg (fun p : Hyperbola k => p.1.1) h)
  exact Set.infinite_univ_iff.2 (Infinite.of_injective _ hinj)

/-- The regular functions on the hyperbola form a finitely generated algebra. -/
instance hyperbola.finiteType : Algebra.FiniteType k (hyperbola k) :=
  finiteType_adjoin (Set.toFinite _)

/-- The regular functions separate the points of the hyperbola. -/
theorem hyperbola.eq_of_forall_apply_eq (p q : Hyperbola k)
    (h : ∀ f : hyperbola k, (f : Hyperbola k → k) p = (f : Hyperbola k → k) q) : p = q :=
  Hyperbola.ext (h hyperbola.x)

/-- Every homomorphism of `k`-algebras from the regular functions on the hyperbola to `k` is
the evaluation at a point: the value of the first coordinate is invertible, its inverse being
the value of the second. -/
theorem hyperbola.exists_forall_eq_apply (φ : hyperbola k →ₐ[k] k) :
    ∃ p : Hyperbola k, ∀ f : hyperbola k, φ f = (f : Hyperbola k → k) p := by
  have hxy : hyperbola.x * hyperbola.y = (1 : hyperbola k) := Subtype.ext (funext fun p => p.2)
  refine ⟨⟨(φ hyperbola.x, φ hyperbola.y), by rw [← map_mul, hxy, map_one]⟩, fun f => ?_⟩
  refine algHom_eq_eval_of_adjoin φ _ ?_ f
  rintro g (rfl | rfl)
  · rfl
  · rfl

/-- The hyperbola over an algebraically closed field, as a curve. -/
noncomputable def hyperbolaCurve (k : Type*) [Field k] [IsAlgClosed k] :
    Curve (hyperbola k) where
  carrier := Set.univ
  isClosed := @isClosed_univ _ (zariskiTopology (hyperbola k))
  isIrreducible := isIrreducible_of_infinite (hyperbola k) Hyperbola.infinite_univ
    (inter_zeroLocus_finite_of_ne_zero (hyperbola k) fun _ hf => hyperbola.finite_zeroLocus hf)
  dim_eq_one := dim_eq_one_of_infinite (hyperbola k) Hyperbola.infinite_univ
    (inter_zeroLocus_finite_of_ne_zero (hyperbola k) fun _ hf => hyperbola.finite_zeroLocus hf)
    fun q _ => hyperbola.isClosed_singleton q
  finiteType := finiteType_quotient _ _
  existsUnique_eval := existsUnique_eval_of_isClosed _ hyperbola.eq_of_forall_apply_eq
    hyperbola.exists_forall_eq_apply (@isClosed_univ _ (zariskiTopology (hyperbola k)))

section HyperbolaPlaces

variable (k) [IsAlgClosed k]

/-- A polynomial in the first coordinate that vanishes on the hyperbola is zero. -/
theorem hyperbola.eq_zero_of_ofPoly_apply_eq_zero (p : k[X])
    (h : ∀ q ∈ (hyperbolaCurve k).carrier, (hyperbola.ofPoly p : Hyperbola k → k) q = 0) :
    p = 0 := by
  by_contra hp
  refine ((Set.finite_singleton (0 : k)).infinite_compl.mono ?_)
    (Polynomial.finite_setOfPred_isRoot hp)
  intro t ht
  exact (hyperbola.ofPoly_apply p ⟨(t, t⁻¹), mul_inv_cancel₀ ht⟩).symm.trans (h _ trivial)

/-- Every regular function on the hyperbola is a quotient of two polynomials in the first
coordinate. -/
theorem hyperbola.exists_ofPoly_mul_eq (f : hyperbola k) :
    ∃ p q : k[X], q ≠ 0 ∧ ∀ x ∈ (hyperbolaCurve k).carrier,
      (hyperbola.ofPoly q : Hyperbola k → k) x * (f : Hyperbola k → k) x =
        (hyperbola.ofPoly p : Hyperbola k → k) x := by
  obtain ⟨p, n, hp⟩ := hyperbola.exists_eval f.2
  exact ⟨p, X ^ n, pow_ne_zero _ X_ne_zero, fun x _ => by
    simp [hyperbola.ofPoly_apply, hp x]⟩

/-- The function field of the hyperbola is the field of rational functions in the first
coordinate. -/
noncomputable def hyperbolaFieldEquiv : RatFunc k ≃ₐ[k] (hyperbolaCurve k).functionField :=
  (hyperbolaCurve k).ratFuncEquiv hyperbola.ofPoly (hyperbola.eq_zero_of_ofPoly_apply_eq_zero k)
    (hyperbola.exists_ofPoly_mul_eq k)

/-- A place of the field of rational functions, as a place of the function field of the
hyperbola. -/
noncomputable def hyperbolaPlace (y : Place k (RatFunc k)) :
    Place k (hyperbolaCurve k).functionField :=
  (hyperbolaCurve k).placeOfRatFunc hyperbola.ofPoly
    (hyperbola.eq_zero_of_ofPoly_apply_eq_zero k) (hyperbola.exists_ofPoly_mul_eq k) y

/-- Under the identification of the function field of the hyperbola with the field of rational
functions, a polynomial corresponds to the polynomial in the first coordinate. -/
theorem hyperbolaFieldEquiv_algebraMap (p : k[X]) :
    hyperbolaFieldEquiv k (algebraMap k[X] (RatFunc k) p) =
      algebraMap (hyperbola k) (hyperbolaCurve k).functionField (hyperbola.ofPoly p) :=
  (hyperbolaCurve k).ratFuncEquiv_algebraMap _ _ _ p

/-- A rational function on the hyperbola is regular at a model place exactly when the
corresponding rational function in one variable is regular at the place it comes from. -/
theorem hyperbolaFieldEquiv_mem_hyperbolaPlace_iff (y : Place k (RatFunc k)) (z : RatFunc k) :
    hyperbolaFieldEquiv k z ∈ (hyperbolaPlace k y).ring ↔ z ∈ y.ring :=
  (hyperbolaCurve k).ratFuncEquiv_mem_placeOfRatFunc_iff _ _ _ y z

/-- In the function field of the hyperbola, the second coordinate is the inverse of the
first. -/
theorem algebraMap_hyperbola_y :
    algebraMap (hyperbola k) (hyperbolaCurve k).functionField hyperbola.y =
      hyperbolaFieldEquiv k (algebraMap k[X] (RatFunc k) X)⁻¹ := by
  have h1 : hyperbola.ofPoly X * hyperbola.y = (1 : hyperbola k) := by
    refine Subtype.ext (funext fun q => ?_)
    have h2 := hyperbola.ofPoly_apply (X : k[X]) q
    simp only [eval_X] at h2
    change ((hyperbola.ofPoly X : hyperbola k) : Hyperbola k → k) q * q.1.2 = 1
    rw [h2]
    exact q.2
  rw [map_inv₀, hyperbolaFieldEquiv_algebraMap]
  exact eq_inv_of_mul_eq_one_right (by rw [← map_mul, h1, map_one])

/-- Every regular function on the hyperbola is, in the function field, a polynomial in the
first coordinate divided by a power of it. -/
theorem exists_algebraMap_hyperbola_eq (f : hyperbola k) :
    ∃ (p : k[X]) (n : ℕ), algebraMap (hyperbola k) (hyperbolaCurve k).functionField f =
      hyperbolaFieldEquiv k
        (algebraMap k[X] (RatFunc k) p * ((algebraMap k[X] (RatFunc k) X)⁻¹) ^ n) := by
  obtain ⟨p, n, hp⟩ := hyperbola.exists_eval f.2
  refine ⟨p, n, ?_⟩
  have h1 : hyperbola.ofPoly (X ^ n) * f = hyperbola.ofPoly p := by
    refine Subtype.ext (funext fun q => ?_)
    change ((hyperbola.ofPoly (X ^ n) : hyperbola k) : Hyperbola k → k) q *
      (f : Hyperbola k → k) q = _
    rw [hyperbola.ofPoly_apply, hyperbola.ofPoly_apply, eval_pow, eval_X]
    exact hp q
  have h0 : hyperbolaFieldEquiv k (algebraMap k[X] (RatFunc k) X) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (hyperbolaFieldEquiv k).injective,
      map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))]
    exact X_ne_zero
  rw [map_mul, map_pow, map_inv₀, hyperbolaFieldEquiv_algebraMap, hyperbolaFieldEquiv_algebraMap,
    ← h1, map_mul, map_pow hyperbola.ofPoly, map_pow]
  rw [hyperbolaFieldEquiv_algebraMap] at h0
  rw [mul_right_comm, ← mul_pow, mul_inv_cancel₀ h0, one_pow, one_mul]

/-- The point at infinity of the first coordinate is an ideal point of the hyperbola: the first
coordinate has a pole there. -/
theorem isIdealPoint_hyperbolaPlace_placeInfty :
    (hyperbolaCurve k).IsIdealPoint (hyperbolaPlace k (placeInfty k)) := by
  refine ⟨hyperbola.ofPoly X, ?_⟩
  unfold Curve.restrict
  rw [← hyperbolaFieldEquiv_algebraMap, hyperbolaFieldEquiv_mem_hyperbolaPlace_iff]
  change algebraMap k[X] (RatFunc k) X ∉ RatFunc.ringAtInfty k
  rw [RatFunc.algebraMap_mem_ringAtInfty_iff]
  simp

/-- The point where the first coordinate vanishes is an ideal point of the hyperbola: the
second coordinate has a pole there. -/
theorem isIdealPoint_hyperbolaPlace_placeAt_zero :
    (hyperbolaCurve k).IsIdealPoint (hyperbolaPlace k (placeAt 0)) := by
  refine ⟨hyperbola.y, ?_⟩
  unfold Curve.restrict
  rw [algebraMap_hyperbola_y, hyperbolaFieldEquiv_mem_hyperbolaPlace_iff]
  have h := RatFunc.inv_X_sub_C_notMem_ringAt (0 : k)
  rwa [map_zero, sub_zero] at h

/-- The points of the hyperbola are not ideal points: every regular function is regular at the
place where the first coordinate takes a nonzero value `a`. -/
theorem not_isIdealPoint_hyperbolaPlace_placeAt {a : k} (ha : a ≠ 0) :
    ¬ (hyperbolaCurve k).IsIdealPoint (hyperbolaPlace k (placeAt a)) := by
  rintro ⟨f, hf⟩
  obtain ⟨p, n, hpn⟩ := exists_algebraMap_hyperbola_eq k f
  apply hf
  unfold Curve.restrict
  rw [hpn, hyperbolaFieldEquiv_mem_hyperbolaPlace_iff]
  have h1 : (algebraMap k[X] (RatFunc k) X)⁻¹ ∈ (placeAt a).ring := by
    have h := RatFunc.inv_X_sub_C_mem_ringAt (a := a) (b := 0) ha.symm
    rwa [map_zero, sub_zero] at h
  exact (placeAt a).ring.mul_mem _ _ (RatFunc.algebraMap_mem_ringAt a p)
    ((placeAt a).ring.pow_mem h1 n)

/-- The hyperbola has exactly two ideal points: the point where the first coordinate has a pole
and the point where it vanishes. -/
theorem isIdealPoint_hyperbolaCurve_iff (x : Place k (hyperbolaCurve k).functionField) :
    (hyperbolaCurve k).IsIdealPoint x ↔
      x.ring = (hyperbolaPlace k (placeInfty k)).ring ∨
        x.ring = (hyperbolaPlace k (placeAt 0)).ring := by
  constructor
  · rintro ⟨f, hf⟩
    by_cases hX : algebraMap (hyperbola k) (hyperbolaCurve k).functionField
        (hyperbola.ofPoly X) ∈ x.ring
    · right
      have h := (hyperbolaCurve k).ring_eq_placeOfRatFunc_placeAt_of_inv_notMem
        hyperbola.ofPoly (hyperbola.eq_zero_of_ofPoly_apply_eq_zero k)
        (hyperbola.exists_ofPoly_mul_eq k) x 0 hX
      refine h fun hinv => hf ?_
      obtain ⟨p, n, hpn⟩ := exists_algebraMap_hyperbola_eq k f
      rw [map_zero, sub_zero] at hinv
      unfold Curve.restrict
      rw [hpn, map_mul, map_pow, map_inv₀, hyperbolaFieldEquiv_algebraMap,
        hyperbolaFieldEquiv_algebraMap]
      exact x.ring.mul_mem _ _
        ((hyperbolaCurve k).algebraMap_mem_of_algebraMap_X_mem hyperbola.ofPoly x hX p)
        (x.ring.pow_mem hinv n)
    · left
      exact (hyperbolaCurve k).ring_eq_placeOfRatFunc_placeInfty_of_notMem _ _ _ x X hX
  · rintro (h | h)
    · exact (isIdealPoint_congr _ h).2 (isIdealPoint_hyperbolaPlace_placeInfty k)
    · exact (isIdealPoint_congr _ h).2 (isIdealPoint_hyperbolaPlace_placeAt_zero k)

end HyperbolaPlaces

end AlgebraicSet.CurveSanity

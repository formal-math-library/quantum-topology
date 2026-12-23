/-
The Nullstellensatz for affine algebraic sets given by their algebra of regular functions:
points and maximal ideals, zero loci of prime ideals, curves and prime ideals of dimension one.
-/
import Canon.AlgebraicSet.Curve
import Canon.Lemmas.AlgebraicSet.Basic
import Canon.Lemmas.AlgebraicSet.FunctionField
import Canon.Lemmas.AlgebraicSet.Line
import Canon.Lemmas.Unicity.Density
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# The Nullstellensatz for affine algebraic sets

Let `V` be a set with an algebra `A` of regular functions with values in a field `k`, as in
`Canon.AlgebraicSet.Zariski`. The algebraic set is affine when `A` is finitely generated, the
regular functions separate the points, and every homomorphism of `k`-algebras `A → k` is the
evaluation at a point; these are the hypotheses `hsep` and `hsurj` below. Over an algebraically
closed field the ideals of `A` and the closed subsets of `V` then correspond as usual.

## Main statements

* `AlgebraicSet.vanishingIdeal_singleton_isMaximal`,
  `AlgebraicSet.exists_vanishingIdeal_singleton_eq`: the vanishing ideals of the points are the
  maximal ideals.
* `AlgebraicSet.vanishingIdeal_zeroLocus_of_isRadical`: a radical ideal is the vanishing ideal
  of its zero locus.
* `AlgebraicSet.isIrreducible_zeroLocus_of_isPrime`: the zero locus of a prime ideal is
  irreducible.
* `AlgebraicSet.Curve.isMaximal_of_ideal_lt`, `AlgebraicSet.Curve.krullDimLE_one_quotient_ideal`,
  `AlgebraicSet.Curve.not_isMaximal_ideal`: the coordinate ring of an irreducible curve has
  Krull dimension one.
* `AlgebraicSet.exists_curve_of_isPrime`: conversely the zero locus of a prime ideal that is not
  maximal, all primes strictly above which are maximal, is an irreducible curve.
-/

open Topology

namespace AlgebraicSet

variable {k : Type*} [Field k] {V : Type*} (A : Subalgebra k (V → k))

/-- The vanishing ideal of a point is a maximal ideal. -/
theorem vanishingIdeal_singleton_isMaximal (x : V) : (vanishingIdeal A {x}).IsMaximal := by
  have h : vanishingIdeal A {x} =
      RingHom.ker ((Pi.evalAlgHom k (fun _ : V => k) x).comp A.val : A →ₐ[k] k) := by
    ext f
    rw [mem_vanishingIdeal_singleton, RingHom.mem_ker]
    rfl
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k A c, by simp⟩

section Separates

variable (hsep : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y)
include hsep

/-- When the regular functions separate the points, the points are Zariski closed. -/
theorem isClosed_singleton_of_separates (x : V) : IsClosed[zariskiTopology A] ({x} : Set V) := by
  rw [isClosed_iff]
  refine ⟨Set.range fun f : A => f - algebraMap k A ((f : V → k) x), ?_⟩
  ext y
  rw [Set.mem_singleton_iff, mem_zeroLocus, Set.forall_mem_range]
  constructor
  · rintro rfl f
    simp
  · intro h
    refine hsep y x fun f => ?_
    have := h f
    simpa [sub_eq_zero] using this

/-- When the regular functions separate the points, a point is determined by its vanishing
ideal. -/
theorem vanishingIdeal_singleton_injective {x y : V}
    (h : vanishingIdeal A {x} = vanishingIdeal A {y}) : x = y := by
  refine hsep x y fun f => ?_
  have h1 : f - algebraMap k A ((f : V → k) y) ∈ vanishingIdeal A {y} := by
    rw [mem_vanishingIdeal_singleton]
    simp
  rw [← h, mem_vanishingIdeal_singleton] at h1
  simpa [sub_eq_zero] using h1

end Separates

section Nullstellensatz

variable [IsAlgClosed k] [Algebra.FiniteType k A]
  (hsurj : ∀ φ : A →ₐ[k] k, ∃ x : V, ∀ f : A, φ f = (f : V → k) x)
include hsurj

/-- In an algebraic set whose points are the `k`-points of its finitely generated algebra of
regular functions, every maximal ideal is the vanishing ideal of a point. -/
theorem exists_vanishingIdeal_singleton_eq (𝔪 : Ideal A) [𝔪.IsMaximal] :
    ∃ x : V, vanishingIdeal A {x} = 𝔪 := by
  obtain ⟨φ, hφ⟩ := Unicity.exists_algHom_ker_eq (k := k) 𝔪
  obtain ⟨x, hx⟩ := hsurj φ
  refine ⟨x, ?_⟩
  rw [← hφ]
  ext f
  rw [mem_vanishingIdeal_singleton, RingHom.mem_ker]
  exact ⟨fun h => (hx f).trans h, fun h => (hx f).symm.trans h⟩

/-- **Nullstellensatz.** In an algebraic set whose points are the `k`-points of its finitely
generated algebra of regular functions, a radical ideal is the vanishing ideal of its zero
locus. -/
theorem vanishingIdeal_zeroLocus_of_isRadical {I : Ideal A} (hI : I.IsRadical) :
    vanishingIdeal A (zeroLocus A (I : Set A)) = I := by
  refine le_antisymm (fun f hf => ?_) (fun f hf x hx => hx f hf)
  have hJ : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have hjac : I.jacobson = I := hJ.out hI
  rw [← hjac, Ideal.jacobson, Submodule.mem_sInf]
  rintro 𝔪 ⟨hle, h𝔪⟩
  obtain ⟨x, rfl⟩ := exists_vanishingIdeal_singleton_eq A hsurj 𝔪
  rw [mem_vanishingIdeal_singleton]
  exact hf x fun g hg => (mem_vanishingIdeal_singleton A).1 (hle hg)

/-- The zero locus of a proper ideal is not empty. -/
theorem zeroLocus_nonempty_of_ne_top {I : Ideal A} (hI : I ≠ ⊤) :
    (zeroLocus A (I : Set A)).Nonempty := by
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨x, rfl⟩ := exists_vanishingIdeal_singleton_eq A hsurj 𝔪
  exact ⟨x, fun g hg => (mem_vanishingIdeal_singleton A).1 (hle hg)⟩

/-- The zero locus of a prime ideal is irreducible. -/
theorem isIrreducible_zeroLocus_of_isPrime (Q : Ideal A) [hQ : Q.IsPrime] :
    @IsIrreducible V (zariskiTopology A) (zeroLocus A (Q : Set A)) := by
  let _ := zariskiTopology A
  refine ⟨zeroLocus_nonempty_of_ne_top A hsurj hQ.ne_top, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro Z₁ Z₂ h₁ h₂ hsub
  by_contra hcon
  push Not at hcon
  obtain ⟨hc₁, hc₂⟩ := hcon
  have key : ∀ Z : Set V, IsClosed Z → ¬ zeroLocus A (Q : Set A) ⊆ Z →
      ∃ f ∈ vanishingIdeal A Z, f ∉ Q := by
    intro Z hZ hnot
    by_contra hall
    push Not at hall
    apply hnot
    rw [← zeroLocus_vanishingIdeal_of_isClosed A hZ]
    exact zeroLocus_anti A hall
  obtain ⟨f₁, hf₁, hf₁Q⟩ := key Z₁ h₁ hc₁
  obtain ⟨f₂, hf₂, hf₂Q⟩ := key Z₂ h₂ hc₂
  have hprod : f₁ * f₂ ∈ Q := by
    rw [← vanishingIdeal_zeroLocus_of_isRadical A hsurj hQ.isRadical]
    intro x hx
    rcases hsub hx with h | h
    · simp [hf₁ x h]
    · simp [hf₂ x h]
  rcases hQ.mem_or_mem hprod with h | h
  · exact hf₁Q h
  · exact hf₂Q h

variable (hsep : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y)
include hsep

/-- On an irreducible curve in an affine algebraic set, every prime ideal that strictly contains
the ideal of the curve is maximal. -/
theorem Curve.isMaximal_of_ideal_lt (C : Curve A) {𝔮 : Ideal A} [h𝔮 : 𝔮.IsPrime]
    (hlt : vanishingIdeal A C.carrier < 𝔮) : 𝔮.IsMaximal := by
  have hZi := isIrreducible_zeroLocus_of_isPrime A hsurj 𝔮
  have hI := vanishingIdeal_zeroLocus_of_isRadical A hsurj h𝔮.isRadical
  have hZC : zeroLocus A (𝔮 : Set A) ⊆ C.carrier := by
    rw [← zeroLocus_vanishingIdeal_of_isClosed A C.isClosed]
    exact zeroLocus_anti A hlt.le
  have hne : zeroLocus A (𝔮 : Set A) ≠ C.carrier := by
    intro heq
    rw [heq] at hI
    exact hlt.ne hI
  obtain ⟨p, hp⟩ := hZi.1
  have hsing : zeroLocus A (𝔮 : Set A) = {p} := by
    refine Set.Subset.antisymm (fun q hq => ?_) (Set.singleton_subset_iff.2 hp)
    by_contra hqp
    exact hne (C.eq_carrier_of_isIrreducible_of_ne (isClosed_singleton_of_separates A hsep) hZi
      (isClosed_zeroLocus A _) hZC hq hp hqp)
  rw [hsing] at hI
  rw [← hI]
  exact vanishingIdeal_singleton_isMaximal A p

/-- In an affine algebraic set, the zero locus of a prime ideal `Q` that is not maximal, all
prime ideals strictly above which are maximal, is an irreducible curve with ideal `Q`. -/
theorem exists_curve_of_isPrime (Q : Ideal A) [hQ : Q.IsPrime] (hQmax : ¬ Q.IsMaximal)
    (hmax : ∀ Q' : Ideal A, Q'.IsPrime → Q < Q' → Q'.IsMaximal) :
    ∃ D : Curve A, D.carrier = zeroLocus A (Q : Set A) ∧ vanishingIdeal A D.carrier = Q := by
  have hI : vanishingIdeal A (zeroLocus A (Q : Set A)) = Q :=
    vanishingIdeal_zeroLocus_of_isRadical A hsurj hQ.isRadical
  have hirr := isIrreducible_zeroLocus_of_isPrime A hsurj Q
  have hpt := isClosed_singleton_of_separates A hsep
  have hinf : (zeroLocus A (Q : Set A)).Infinite := by
    intro hfin
    let _ := zariskiTopology A
    have : T1Space V := ⟨hpt⟩
    obtain ⟨a, ha⟩ := KrullDimCofinite.exists_eq_singleton_of_finite hirr hfin
    rw [ha] at hI
    exact hQmax (hI ▸ vanishingIdeal_singleton_isMaximal A a)
  have hfin : ∀ f : A, f ∉ vanishingIdeal A (zeroLocus A (Q : Set A)) →
      (zeroLocus A (Q : Set A) ∩ zeroLocus A {f}).Finite := by
    intro f hf
    rw [hI] at hf
    have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    have hfinmin := Ideal.finite_minimalPrimes_of_isNoetherianRing A (Q ⊔ Ideal.span {f})
    refine Set.Finite.of_finite_image (f := fun x => vanishingIdeal A {x})
      (hfinmin.subset ?_) ?_
    · rintro _ ⟨x, ⟨hxQ, hxf⟩, rfl⟩
      have hle : Q ⊔ Ideal.span {f} ≤ vanishingIdeal A {x} := by
        refine sup_le (fun g hg => (mem_vanishingIdeal_singleton A).2 (hxQ g hg)) ?_
        rw [Ideal.span_singleton_le_iff_mem]
        exact (mem_vanishingIdeal_singleton A).2 (hxf f rfl)
      have hxmax := vanishingIdeal_singleton_isMaximal A x
      have hxprime := hxmax.isPrime
      obtain ⟨𝔭, h𝔭, h𝔭le⟩ := Ideal.exists_minimalPrimes_le hle
      have h𝔭prime : 𝔭.IsPrime := h𝔭.1.1
      have hlt : Q < 𝔭 := lt_of_le_of_ne (le_sup_left.trans h𝔭.1.2) fun heq =>
        hf (heq ▸ h𝔭.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)))
      have h𝔭max := hmax 𝔭 h𝔭prime hlt
      have heq : 𝔭 = vanishingIdeal A {x} := h𝔭max.eq_of_le hxmax.ne_top h𝔭le
      change vanishingIdeal A {x} ∈ _
      rw [← heq]
      exact h𝔭
    · intro x _ y _ hxy
      exact vanishingIdeal_singleton_injective A hsep hxy
  exact ⟨{ carrier := zeroLocus A (Q : Set A)
           isClosed := isClosed_zeroLocus A _
           dim_eq_one := dim_eq_one_of_infinite A hinf hfin fun x _ => hpt x
           isIrreducible := hirr
           finiteType := finiteType_quotient A _
           existsUnique_eval := existsUnique_eval_of_isClosed A hsep hsurj
             (isClosed_zeroLocus A _) }, rfl, hI⟩

end Nullstellensatz


section Dimension

variable [IsAlgClosed k] (hsep : ∀ x y : V, (∀ f : A, (f : V → k) x = (f : V → k) y) → x = y)
include hsep

/-- The ideal of an irreducible curve is not maximal. -/
theorem Curve.not_isMaximal_ideal (C : Curve A) : ¬ (vanishingIdeal A C.carrier).IsMaximal := by
  intro hmax
  obtain ⟨x, hx⟩ := C.isIrreducible.1
  have hle : vanishingIdeal A C.carrier ≤ vanishingIdeal A {x} :=
    vanishingIdeal_anti A (Set.singleton_subset_iff.2 hx)
  have heq : vanishingIdeal A C.carrier = vanishingIdeal A {x} :=
    hmax.eq_of_le (vanishingIdeal_singleton_isMaximal A x).ne_top hle
  have hcar : C.carrier = {x} := by
    rw [← zeroLocus_vanishingIdeal_of_isClosed A C.isClosed]
    rw [heq, zeroLocus_vanishingIdeal_of_isClosed A (isClosed_singleton_of_separates A hsep x)]
  have h1 := C.dim_eq_one
  rw [hcar, dim_singleton] at h1
  exact zero_ne_one h1

variable [Algebra.FiniteType k A]
  (hsurj : ∀ φ : A →ₐ[k] k, ∃ x : V, ∀ f : A, φ f = (f : V → k) x)
include hsurj

/-- The coordinate ring of an irreducible curve in an affine algebraic set has Krull dimension
at most one. -/
theorem Curve.krullDimLE_one_quotient_ideal (C : Curve A) :
    Ring.KrullDimLE 1 (A ⧸ vanishingIdeal A C.carrier) := by
  refine Ring.KrullDimLE.mk₁' fun 𝔭 h𝔭 h𝔭' => ?_
  have hprime : (𝔭.comap (Ideal.Quotient.mk (vanishingIdeal A C.carrier))).IsPrime :=
    Ideal.comap_isPrime _ _
  have hmc : (𝔭.comap (Ideal.Quotient.mk (vanishingIdeal A C.carrier))).map
      (Ideal.Quotient.mk (vanishingIdeal A C.carrier)) = 𝔭 :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective 𝔭
  have hlt : vanishingIdeal A C.carrier <
      𝔭.comap (Ideal.Quotient.mk (vanishingIdeal A C.carrier)) := by
    refine lt_of_le_of_ne (fun f hf => ?_) fun heq => h𝔭 ?_
    · rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hf]
      exact zero_mem _
    · rw [← hmc, ← heq, Ideal.map_quotient_self]
  have hmax := Curve.isMaximal_of_ideal_lt A hsurj hsep C hlt
  rw [← hmc]
  refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    hmax).resolve_left ?_
  rw [hmc]
  exact h𝔭'.ne_top

end Dimension

end AlgebraicSet

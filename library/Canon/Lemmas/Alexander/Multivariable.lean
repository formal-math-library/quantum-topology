/-
Lemmas on the Alexander module of a group with a surjection onto a commutative group, and on the
multivariable Alexander polynomials of links in the 3-sphere.
-/
import Canon.Alexander.Multivariable
import Canon.Lemmas.RingTheory.ModuleOrderTransport
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Alexander.MultiSplitExtension

/-!
# Multivariable Alexander modules and polynomials: lemmas

## Group rings

* `AddMonoidAlgebra.int_isUnit_iff`: the units of the integral group ring of a commutative group
  with the two-unique-sums property (such as `ℤⁿ` or `ℚⁿ`) are the basis elements and their
  negatives, the monomials `± t^a`.
* `AddMonoidAlgebra.eq_zero_of_mapDomain_neg_single_mul`: a nonzero element symmetric up to sign
  under the inversion of the group stays so after multiplication by a monomial `± t^c` only for
  `c = 0`.

## The Alexander module of `(G, ψ)`

* `Alexander.MultiModule.mk`: the class of an element of the kernel; `Alexander.single_smul_mk`:
  the basis element `ψ g` of the group ring sends the class of `k` to the class of `g * k * g⁻¹`.
* `Alexander.MultiModule.liftLinear`: linear maps out of the Alexander module.
* `Alexander.isOrder_multiModule_congr`: the orders of the Alexander module depend only on the
  isomorphism class of `(G, ψ)`, also under a change of the commutative group.
* `Alexander.isOrder_multiModule_iff_isUnit_of_injective`: for injective `ψ` the module is zero
  and its orders are the units.
* `Alexander.MultiModule.ofSplitModule`: every module over the group ring of `A` is the Alexander
  module of a semidirect product with `A`.

## Links in the 3-sphere

* `Knot.Link.IsMultivariableAlexanderPolynomial.associated`: the multivariable Alexander
  polynomial of a link with path-connected complement is determined up to units.
* `Knot.Link.IsMultivariableAlexanderPolynomial.isAlexanderPolynomial`: for a knot, the
  multivariable Alexander polynomials are Alexander polynomials of the complement.
* `Knot.Link.IsSymmetrizedAlexanderPolynomial.eq_or_eq_neg`: a nonzero symmetrised multivariable
  Alexander polynomial is determined up to sign.
* `Knot.Link.IsSymmetrizedAlexanderPolynomial.exists_int`: the monomial factor of a symmetrised
  multivariable Alexander polynomial has half-integral exponents.
* `Knot.SphereTube.isMultivariableAlexanderPolynomial_greatCircle_iff`,
  `Knot.SphereTube.isSymmetrizedAlexanderPolynomial_greatCircle_iff`: the unknot has the units for
  multivariable Alexander polynomials and `± 1` for symmetrised ones.
-/

open scoped Manifold
open Metric

namespace AddMonoidAlgebra

variable {A : Type*} [AddCommGroup A] [TwoUniqueSums A]

/-- In the group ring of a commutative group with the two-unique-sums property (such as a
torsion-free one), a factor of `1` is a basis element or the negative of one. -/
theorem exists_single_of_mul_eq_one {f g : AddMonoidAlgebra ℤ A} (h : f * g = 1) :
    ∃ a : A, f = single a 1 ∨ f = single a (-1) := by
  classical
  have hf : f ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact zero_ne_one h
  have hg : g ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h
    exact zero_ne_one h
  have hfs : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hf (coeff_injective h0)
  have hgs : g.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 => hg (coeff_injective h0)
  have hcard : ¬ 1 < f.coeff.support.card * g.coeff.support.card := by
    intro hlt
    obtain ⟨p1, hp1, p2, hp2, hne, hu1, hu2⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card hlt
    rw [Finset.mem_product] at hp1 hp2
    have c1 := coeff_mul_add_of_uniqueAdd hu1
    have c2 := coeff_mul_add_of_uniqueAdd hu2
    rw [h] at c1 c2
    have n1 : f.coeff p1.1 * g.coeff p1.2 ≠ 0 :=
      mul_ne_zero (Finsupp.mem_support_iff.1 hp1.1) (Finsupp.mem_support_iff.1 hp1.2)
    have n2 : f.coeff p2.1 * g.coeff p2.2 ≠ 0 :=
      mul_ne_zero (Finsupp.mem_support_iff.1 hp2.1) (Finsupp.mem_support_iff.1 hp2.2)
    have z1 : p1.1 + p1.2 = 0 := by
      by_contra hz
      rw [one_def, coeff_single, Finsupp.single_apply, if_neg (Ne.symm hz)] at c1
      exact n1 c1.symm
    have z2 : p2.1 + p2.2 = 0 := by
      by_contra hz
      rw [one_def, coeff_single, Finsupp.single_apply, if_neg (Ne.symm hz)] at c2
      exact n2 c2.symm
    have h3 := hu1 hp2.1 hp2.2 (z2.trans z1.symm)
    exact hne (Prod.ext h3.1.symm h3.2.symm)
  have hcf : f.coeff.support.card = 1 := by
    have h1 := Finset.card_pos.2 hfs
    have h2 := Finset.card_pos.2 hgs
    nlinarith
  have hcg : g.coeff.support.card = 1 := by
    have h1 := Finset.card_pos.2 hfs
    have h2 := Finset.card_pos.2 hgs
    nlinarith
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcf
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hcg
  have hfa : f = single a (f.coeff a) := by
    apply coeff_injective
    rw [coeff_single]
    exact Finsupp.eq_single_iff.2 ⟨ha.le, rfl⟩
  have hgb : g = single b (g.coeff b) := by
    apply coeff_injective
    rw [coeff_single]
    exact Finsupp.eq_single_iff.2 ⟨hb.le, rfl⟩
  rw [hfa, hgb, single_mul_single] at h
  have h4 : f.coeff a * g.coeff b = 1 := by
    have h5 := congrArg (fun p : AddMonoidAlgebra ℤ A => p.coeff (a + b)) h
    simp only [coeff_single, Finsupp.single_eq_same] at h5
    by_cases hab : a + b = 0
    · rw [h5, one_def, coeff_single, hab, Finsupp.single_eq_same]
    · rw [one_def, coeff_single, Finsupp.single_apply, if_neg (Ne.symm hab)] at h5
      rw [h5, single_zero] at h
      exact absurd h zero_ne_one
  refine ⟨a, ?_⟩
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h4) with h6 | h6
  · left
    rw [hfa, h6]
  · right
    rw [hfa, h6]

/-- The units of the integral group ring of a commutative group with the two-unique-sums
property (such as a torsion-free one) are the basis elements and their negatives. -/
theorem int_isUnit_iff {f : AddMonoidAlgebra ℤ A} :
    IsUnit f ↔ ∃ a : A, f = single a 1 ∨ f = single a (-1) := by
  constructor
  · intro hf
    obtain ⟨g, hg⟩ := hf.exists_right_inv
    exact exists_single_of_mul_eq_one hg
  · rintro ⟨a, rfl | rfl⟩
    · refine IsUnit.of_mul_eq_one (single (-a) 1) ?_
      rw [single_mul_single, add_neg_cancel, mul_one]
      rfl
    · refine IsUnit.of_mul_eq_one (single (-a) (-1)) ?_
      rw [single_mul_single, add_neg_cancel]
      rfl

omit [TwoUniqueSums A] in
/-- Pushing forward along a map of the exponents commutes with negation. -/
theorem mapDomain_neg' {B : Type*} (f : A → B) (p : AddMonoidAlgebra ℤ A) :
    mapDomain f (-p) = -mapDomain f p := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mapDomain_add, neg_add_cancel, mapDomain_zero]

/-- In the integral group ring of a commutative group without elements of order two, with the
two-unique-sums property, let `p ≠ 0` be symmetric up to sign under the inversion `a ↦ -a` of the
group.  If the product of `p` with a basis element `c`, up to sign, is again symmetric up to sign,
then `c = 0`. -/
theorem eq_zero_of_mapDomain_neg_single_mul (h2 : ∀ c : A, c + c = 0 → c = 0)
    {p : AddMonoidAlgebra ℤ A} (hp : p ≠ 0) {c : A} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hsym : mapDomain (fun s : A => -s) p = p ∨ mapDomain (fun s : A => -s) p = -p)
    (hsym' : mapDomain (fun s : A => -s) (single c ε * p) = single c ε * p ∨
      mapDomain (fun s : A => -s) (single c ε * p) = -(single c ε * p)) : c = 0 := by
  have hmul : mapDomain (fun s : A => -s) (single c ε * p) =
      single (-c) ε * mapDomain (fun s : A => -s) p := by
    have h := mapDomain_mul (R := ℤ) (negAddMonoidHom : A →+ A) (single c ε) p
    have h1 : mapDomain (fun s : A => -s) (single c ε * p) =
        mapDomain (fun s : A => -s) (single c ε) * mapDomain (fun s : A => -s) p := h
    rw [h1, mapDomain_single]
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> decide
  have key : ∃ δ : ℤ, δ ≠ 0 ∧ (single (-c) ε : AddMonoidAlgebra ℤ A) * p = single c δ * p := by
    rw [hmul] at hsym'
    rcases hsym with h1 | h1 <;> rcases hsym' with h3 | h3 <;> rw [h1] at h3
    · exact ⟨ε, hε0, h3⟩
    · refine ⟨-ε, neg_ne_zero.2 hε0, ?_⟩
      rw [h3, single_neg, neg_mul]
    · refine ⟨-ε, neg_ne_zero.2 hε0, ?_⟩
      rw [single_neg, neg_mul, ← h3, mul_neg, neg_neg]
    · refine ⟨ε, hε0, ?_⟩
      rw [mul_neg] at h3
      exact neg_injective h3
  obtain ⟨δ, hδ, hkey⟩ := key
  have h4 : (single (-c) ε : AddMonoidAlgebra ℤ A) = single c δ := mul_right_cancel₀ hp hkey
  have h5 := congrArg (fun q : AddMonoidAlgebra ℤ A => q.coeff c) h4
  simp only [coeff_single, Finsupp.single_eq_same] at h5
  have h6 : -c = c := by
    classical
    by_contra hne
    rw [Finsupp.single_apply, if_neg hne] at h5
    exact hδ h5.symm
  apply h2
  nth_rewrite 1 [← h6]
  exact neg_add_cancel c

/-- The coefficient of `t^v` in the image of a polynomial under the inversion of the variables
is its coefficient of `t^(-v)`. -/
theorem coeff_mapDomain_neg {A : Type*} [AddCommGroup A] (p : AddMonoidAlgebra ℤ A) (v : A) :
    (AddMonoidAlgebra.mapDomain (fun w : A => -w) p).coeff v = p.coeff (-v) := by
  have h := Finsupp.mapDomain_apply (neg_injective (G := A)) p.coeff (-v)
  rw [neg_neg] at h
  exact h

end AddMonoidAlgebra

namespace Alexander

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A]
  (ψ : G →* Multiplicative A) (hψ : Function.Surjective ψ)

/-- The class in the Alexander module of an element of the kernel of `ψ`. -/
def MultiModule.mk (k : ψ.ker) : MultiModule ψ hψ :=
  Additive.ofMul (Abelianization.of k)

/-- Every element of the Alexander module is the class of an element of the kernel. -/
theorem MultiModule.mk_surjective : Function.Surjective (MultiModule.mk ψ hψ) := by
  intro x
  obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective
    (Additive.toMul (show Additive (Abelianization ψ.ker) from x))
  exact ⟨k, rfl⟩

/-- The class of a product in the kernel is the sum of the classes. -/
theorem MultiModule.mk_mul (k l : ψ.ker) :
    MultiModule.mk ψ hψ (k * l) = MultiModule.mk ψ hψ k + MultiModule.mk ψ hψ l :=
  rfl

/-- The class of the unit element is zero. -/
theorem MultiModule.mk_one : MultiModule.mk ψ hψ 1 = 0 :=
  rfl

/-- Two elements of the kernel have the same class exactly when they differ by an element of
the commutator subgroup of the kernel. -/
theorem MultiModule.mk_eq_mk_iff (k l : ψ.ker) :
    MultiModule.mk ψ hψ k = MultiModule.mk ψ hψ l ↔ k⁻¹ * l ∈ commutator ψ.ker :=
  (QuotientGroup.eq (s := commutator ψ.ker) (a := k) (b := l))

/-- To prove a property of all elements of the Alexander module it suffices to prove it for the
classes of the elements of the kernel. -/
theorem MultiModule.induction_on {motive : MultiModule ψ hψ → Prop}
    (x : MultiModule ψ hψ) (h : ∀ k : ψ.ker, motive (MultiModule.mk ψ hψ k)) : motive x := by
  obtain ⟨k, rfl⟩ := MultiModule.mk_surjective ψ hψ x
  exact h k

/-- The element `ψ g` of `A` acts on the abelianised kernel as conjugation by `g`. -/
theorem multiDeckAction_apply (g : G) : multiDeckAction ψ hψ (ψ g) = conjAb ψ.ker g := by
  unfold multiDeckAction
  have h : (QuotientGroup.quotientKerEquivOfSurjective ψ hψ).symm (ψ g) = (g : G ⧸ ψ.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, h, QuotientGroup.lift_mk]

/-- The basis element `a` of the group ring, with an integer coefficient `c`, acts on the
Alexander module as `c` times the element `a` of `A`. -/
theorem single_smul (a : A) (c : ℤ) (x : MultiModule ψ hψ) :
    (AddMonoidAlgebra.single a c : AddMonoidAlgebra ℤ A) • x =
      c • multiDeckAction ψ hψ (Multiplicative.ofAdd a) x := by
  change (AddMonoidAlgebra.lift ℤ (Module.End ℤ (Additive (Abelianization ψ.ker))) A
      (multiDeckAction ψ hψ)) (AddMonoidAlgebra.single a c) x = _
  rw [AddMonoidAlgebra.lift_single]
  rfl

/-- The basis element `ψ g` of the group ring sends the class of `k` to the class of
`g * k * g⁻¹`, for every `g : G`. -/
theorem single_smul_mk (g : G) (k : ψ.ker) :
    (AddMonoidAlgebra.single (ψ g).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • MultiModule.mk ψ hψ k =
      MultiModule.mk ψ hψ ⟨g * k * g⁻¹, (MonoidHom.normal_ker ψ).conj_mem k k.2 g⟩ := by
  rw [single_smul, one_smul, ofAdd_toAdd, multiDeckAction_apply]
  rfl

/-- If `ψ` is injective, the Alexander module of `(G, ψ)` is zero. -/
theorem subsingleton_multiModule_of_injective (hinj : Function.Injective ψ) :
    Subsingleton (MultiModule ψ hψ) := by
  refine ⟨fun x y => ?_⟩
  induction x using MultiModule.induction_on with
  | h k =>
    induction y using MultiModule.induction_on with
    | h l =>
      have hk : k = l := by
        apply Subtype.ext
        apply hinj
        rw [k.2, l.2]
      rw [hk]

variable {B : Type*} [AddCommGroup B]

/-- The additive map out of the Alexander module induced by a homomorphism from the kernel of `ψ`
to an additive commutative group `B`, written multiplicatively. -/
def MultiModule.lift (f : ψ.ker →* Multiplicative B) : MultiModule ψ hψ →+ B :=
  show Additive (Abelianization ψ.ker) →+ B from MonoidHom.toAdditiveLeft (Abelianization.lift f)

/-- The induced additive map sends the class of `k` to `f k`. -/
theorem MultiModule.lift_mk (f : ψ.ker →* Multiplicative B) (k : ψ.ker) :
    MultiModule.lift ψ hψ f (MultiModule.mk ψ hψ k) = (f k).toAdd :=
  rfl

/-- An additive map `f` from the Alexander module to a module over a ring `S` is semilinear with
respect to a ring homomorphism `σ` from the group ring to `S` as soon as
`f (a • x) = σ a • f x` for the basis elements `a` of the group ring and the classes `x` of the
elements of the kernel. -/
theorem MultiModule.map_smul_of_single {S : Type*} [Ring S] [_root_.Module S B]
    (σ : AddMonoidAlgebra ℤ A →+* S) (f : MultiModule ψ hψ →+ B)
    (h : ∀ (a : A) (k : ψ.ker),
      f ((AddMonoidAlgebra.single a (1 : ℤ) : AddMonoidAlgebra ℤ A) • MultiModule.mk ψ hψ k) =
        σ (AddMonoidAlgebra.single a (1 : ℤ)) • f (MultiModule.mk ψ hψ k))
    (p : AddMonoidAlgebra ℤ A) (x : MultiModule ψ hψ) : f (p • x) = σ p • f x := by
  induction p using AddMonoidAlgebra.induction_on with
  | of a =>
    induction x using MultiModule.induction_on with
    | h k => exact h a k
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | smul c p hp => rw [smul_assoc, map_zsmul, hp, map_zsmul, smul_assoc]

variable [_root_.Module (AddMonoidAlgebra ℤ A) B]

/-- The linear map out of the Alexander module induced by a homomorphism `f` from the kernel of
`ψ` to a module `B` over the group ring, written multiplicatively, such that
`f (g * k * g⁻¹) = ψ g • f k` for all `g : G` and all `k` in the kernel. -/
def MultiModule.liftLinear (f : ψ.ker →* Multiplicative B)
    (hf : ∀ (g : G) (k : ψ.ker),
      (f ⟨g * k * g⁻¹, (MonoidHom.normal_ker ψ).conj_mem k k.2 g⟩).toAdd =
        (AddMonoidAlgebra.single (ψ g).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • (f k).toAdd) :
    MultiModule ψ hψ →ₗ[AddMonoidAlgebra ℤ A] B :=
  { MultiModule.lift ψ hψ f with
    map_smul' := by
      refine MultiModule.map_smul_of_single ψ hψ (RingHom.id _) _ fun a k => ?_
      obtain ⟨g, hg⟩ := hψ (Multiplicative.ofAdd a)
      have h1 := single_smul_mk ψ hψ g k
      rw [hg, toAdd_ofAdd] at h1
      rw [h1, MultiModule.lift_mk, MultiModule.lift_mk, hf, hg, toAdd_ofAdd]
      rfl }

/-- The induced linear map sends the class of `k` to `f k`. -/
theorem MultiModule.liftLinear_mk (f : ψ.ker →* Multiplicative B)
    (hf : ∀ (g : G) (k : ψ.ker),
      (f ⟨g * k * g⁻¹, (MonoidHom.normal_ker ψ).conj_mem k k.2 g⟩).toAdd =
        (AddMonoidAlgebra.single (ψ g).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • (f k).toAdd)
    (k : ψ.ker) :
    MultiModule.liftLinear ψ hψ f hf (MultiModule.mk ψ hψ k) = (f k).toAdd :=
  rfl

section congr

variable {H : Type*} [Group H] {B : Type*} [AddCommGroup B]
  (ψ' : H →* Multiplicative B) (hψ' : Function.Surjective ψ')

/-- The isomorphism between the kernels of `ψ` and `ψ'` induced by a group isomorphism `e` that
carries the one kernel onto the other. -/
def multiKerCongr (e : G ≃* H) (h : ∀ g, ψ' (e g) = 1 ↔ ψ g = 1) : ψ.ker ≃* ψ'.ker where
  toFun k := ⟨e k, (h k).2 k.2⟩
  invFun k := ⟨e.symm k, (h _).1 (by rw [MulEquiv.apply_symm_apply]; exact k.2)⟩
  left_inv k := by ext; simp
  right_inv k := by ext; simp
  map_mul' k l := by ext; simp

/-- The additive isomorphism of Alexander modules induced by a group isomorphism `e` that carries
the kernel of `ψ` onto the kernel of `ψ'`: the class of `k` goes to the class of `e k`. -/
noncomputable def MultiModule.addEquiv (e : G ≃* H) (h : ∀ g, ψ' (e g) = 1 ↔ ψ g = 1) :
    MultiModule ψ hψ ≃+ MultiModule ψ' hψ' :=
  show Additive (Abelianization ψ.ker) ≃+ Additive (Abelianization ψ'.ker) from
    MulEquiv.toAdditive (multiKerCongr ψ ψ' e h).abelianizationCongr

/-- The induced additive isomorphism sends the class of `k` to the class of `e k`. -/
theorem MultiModule.addEquiv_mk (e : G ≃* H) (h : ∀ g, ψ' (e g) = 1 ↔ ψ g = 1) (k : ψ.ker) :
    MultiModule.addEquiv ψ hψ ψ' hψ' e h (MultiModule.mk ψ hψ k) =
      MultiModule.mk ψ' hψ' (multiKerCongr ψ ψ' e h k) :=
  rfl

/-- If a group isomorphism `e : G ≃ H` and an isomorphism `α : A ≃ B` of commutative groups
satisfy `ψ' ∘ e = α ∘ ψ`, the induced additive isomorphism of Alexander modules is semilinear
with respect to the isomorphism of group rings induced by `α`. -/
theorem MultiModule.addEquiv_smul (e : G ≃* H) (α : A ≃+ B)
    (h : ∀ g, (ψ' (e g)).toAdd = α (ψ g).toAdd)
    (h' : ∀ g, ψ' (e g) = 1 ↔ ψ g = 1) (p : AddMonoidAlgebra ℤ A) (x : MultiModule ψ hψ) :
    MultiModule.addEquiv ψ hψ ψ' hψ' e h' (p • x) =
      AddMonoidAlgebra.mapDomainRingEquiv ℤ α p • MultiModule.addEquiv ψ hψ ψ' hψ' e h' x := by
  refine MultiModule.map_smul_of_single ψ hψ
    (AddMonoidAlgebra.mapDomainRingEquiv ℤ α : AddMonoidAlgebra ℤ A →+* AddMonoidAlgebra ℤ B)
    (MultiModule.addEquiv ψ hψ ψ' hψ' e h').toAddMonoidHom (fun a k => ?_) p x
  obtain ⟨g, hg⟩ := hψ (Multiplicative.ofAdd a)
  have h1 := single_smul_mk ψ hψ g k
  rw [hg, toAdd_ofAdd] at h1
  have h2 := single_smul_mk ψ' hψ' (e g) (multiKerCongr ψ ψ' e h' k)
  rw [h, hg, toAdd_ofAdd] at h2
  simp only [AddEquiv.coe_toAddMonoidHom, RingEquiv.coe_toRingHom,
    AddMonoidAlgebra.mapDomainRingEquiv_single]
  rw [h1, MultiModule.addEquiv_mk, MultiModule.addEquiv_mk, h2]
  congr 1
  ext
  simp [multiKerCongr]

/-- The orders of the Alexander module depend only on the isomorphism class of `(G, ψ)`: if a
group isomorphism `e : G ≃ H` and an isomorphism `α : A ≃ B` of commutative groups satisfy
`ψ' ∘ e = α ∘ ψ`, then `Δ` is an order of the Alexander module of `(G, ψ)` exactly when its image
under the isomorphism of group rings induced by `α` is an order of that of `(H, ψ')`. -/
theorem isOrder_multiModule_congr (e : G ≃* H) (α : A ≃+ B)
    (h : ∀ g, (ψ' (e g)).toAdd = α (ψ g).toAdd) (Δ : AddMonoidAlgebra ℤ A) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ B) (MultiModule ψ' hψ')
        (AddMonoidAlgebra.mapDomainRingEquiv ℤ α Δ) ↔
      _root_.Module.IsOrderB (AddMonoidAlgebra ℤ A) (MultiModule ψ hψ) Δ := by
  have h' : ∀ g, ψ' (e g) = 1 ↔ ψ g = 1 := by
    intro g
    rw [← toAdd_eq_zero (x := ψ' (e g)), h, ← toAdd_eq_zero (x := ψ g)]
    exact map_eq_zero_iff α α.injective
  exact _root_.Module.isOrder_ringEquiv_iff (AddMonoidAlgebra.mapDomainRingEquiv ℤ α)
    (MultiModule.addEquiv ψ hψ ψ' hψ' e h') (MultiModule.addEquiv_smul ψ hψ ψ' hψ' e α h h')

/-- If `ψ` is injective, the orders of the Alexander module of `(G, ψ)` are the units of the
group ring. -/
theorem isOrder_multiModule_iff_isUnit_of_injective (hinj : Function.Injective ψ)
    (Δ : AddMonoidAlgebra ℤ A) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ A) (MultiModule ψ hψ) Δ ↔ IsUnit Δ :=
  haveI := subsingleton_multiModule_of_injective ψ hψ hinj
  _root_.Module.isOrder_iff_isUnit_of_subsingleton

end congr

section split

open SemidirectProduct

variable (A) (M : Type*) [AddCommGroup M] [_root_.Module (AddMonoidAlgebra ℤ A) M]

/-- Every module `M` over the group ring of a commutative group `A` is an Alexander module: that
of the semidirect product `M ⋊ A`, in which `a : A` acts on `M` as multiplication by the basis
element `a`, with its projection onto `A`. -/
noncomputable def MultiModule.ofSplitModule :
    MultiModule
      (rightHom : Multiplicative M ⋊[singleAut A M] Multiplicative A →* Multiplicative A)
      rightHom_surjective ≃ₗ[AddMonoidAlgebra ℤ A] M :=
  LinearEquiv.ofBijective
    (MultiModule.liftLinear _ _ (multiKerLeft (singleAut A M)) (by
      intro g k
      rw [multiKerLeft_conj, mul_comm, inv_mul_cancel_left]
      rfl))
    (by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro y hy
        induction y using MultiModule.induction_on with
        | h k =>
          rw [MultiModule.liftLinear_mk] at hy
          have h1 : k = 1 := by
            rw [← multiKerInl_multiKerLeft (singleAut A M) k]
            have h2 : multiKerLeft (singleAut A M) k = 1 := Multiplicative.toAdd.injective hy
            rw [h2, map_one]
          rw [h1]
          rfl
      · intro m
        refine ⟨MultiModule.mk _ _ (multiKerInl (singleAut A M) (Multiplicative.ofAdd m)), ?_⟩
        rw [MultiModule.liftLinear_mk, multiKerLeft_multiKerInl]
        rfl)

/-- The equivalence `Alexander.MultiModule.ofSplitModule` sends the class of an element of the
kernel to its component in `M`. -/
theorem MultiModule.ofSplitModule_mk
    (k : (rightHom : Multiplicative M ⋊[singleAut A M] Multiplicative A →*
      Multiplicative A).ker) :
    MultiModule.ofSplitModule A M (MultiModule.mk _ _ k) = (k.1.left).toAdd :=
  rfl

end split
/-- A homomorphism from a group to `ℤⁿ` that sends given elements `m i` to the basis vectors is
determined on every element whose image under another such homomorphism `ψ` it knows: two
homomorphisms `ψ`, `ψ'` to `ℤⁿ` with `ker ψ ≤ ker ψ'` that both send `m i` to the `i`-th basis
vector are equal. -/
theorem eq_of_apply_eq_single {G : Type*} [Group G] {n : ℕ}
    (ψ ψ' : G →* Multiplicative (Fin n → ℤ)) (hker : ψ.ker ≤ ψ'.ker) (m : Fin n → G)
    (hm : ∀ i, ψ (m i) = Multiplicative.ofAdd (Pi.single i 1))
    (hm' : ∀ i, ψ' (m i) = Multiplicative.ofAdd (Pi.single i 1)) : ψ' = ψ := by
  ext1 g
  set c : Fin n → ℤ := (ψ g).toAdd with hc
  set s : G := (List.ofFn fun i => m i ^ c i).prod with hs
  have key : ∀ χ : G →* Multiplicative (Fin n → ℤ),
      (∀ i, χ (m i) = Multiplicative.ofAdd (Pi.single i 1)) → χ s = Multiplicative.ofAdd c := by
    intro χ hχ
    rw [hs, map_list_prod, List.map_ofFn, List.prod_ofFn]
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod, toAdd_ofAdd]
    ext j
    simp only [Function.comp_apply, map_zpow, hχ, toAdd_zpow, toAdd_ofAdd, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h1 : ψ (g⁻¹ * s) = 1 := by
    rw [map_mul, map_inv, key ψ hm, hc, ofAdd_toAdd, inv_mul_cancel]
  have h2 : ψ' (g⁻¹ * s) = 1 := hker h1
  rw [map_mul, map_inv, inv_mul_eq_one] at h2
  rw [h2, key ψ' hm', hc, ofAdd_toAdd]

end Alexander

namespace Knot

namespace Link

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Every Laurent polynomial associated with a multivariable Alexander polynomial of a link is
one. -/
theorem IsMultivariableAlexanderPolynomial.of_associated {Δ Δ' : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (h : L.IsMultivariableAlexanderPolynomial Δ) (ha : Associated Δ Δ') :
    L.IsMultivariableAlexanderPolynomial Δ' := by
  obtain ⟨x, ψ, hψ, hker, hmer, hΔ⟩ := h
  exact ⟨x, ψ, hψ, hker, hmer, hΔ.of_associated ha⟩

/-- Moving the base point along a path of the complement carries meridians to meridians. -/
theorem IsMeridian.map_path {i : Fin n} {x y : L.complement}
    {g : FundamentalGroup L.complement x} (h : L.IsMeridian i g) (δ : Path x y) :
    L.IsMeridian i (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) := by
  obtain ⟨T, hT, γ, rfl⟩ := h
  exact ⟨T, hT, γ.trans δ, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans γ δ _⟩

/-- Any two multivariable Alexander polynomials of a link with path-connected complement are
associated: the polynomial is determined by the link up to multiplication by a unit. -/
theorem IsMultivariableAlexanderPolynomial.associated [PathConnectedSpace L.complement]
    {Δ Δ' : AddMonoidAlgebra ℤ (Fin n → ℤ)} (h : L.IsMultivariableAlexanderPolynomial Δ)
    (h' : L.IsMultivariableAlexanderPolynomial Δ') : Associated Δ Δ' := by
  obtain ⟨x, ψ, hψ, hker, hmer, hΔ⟩ := h
  obtain ⟨x', ψ', hψ', hker', hmer', hΔ'⟩ := h'
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  have hT : ∀ i, L.IsMeridian i (T.meridianClass i) := fun i =>
    ⟨T, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩
  set τ := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x x')
    with hτ
  set m : Fin n → FundamentalGroup L.complement x := fun i =>
    FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath _ x)
      (T.meridianClass i) with hm
  have hmi : ∀ i, L.IsMeridian i (m i) := fun i => (hT i).map_path _
  have hle : ψ.ker ≤ (ψ'.comp τ.toMonoidHom).ker := by
    rw [hker]
    exact Abelianization.commutator_subset_ker _
  have heq : ψ'.comp τ.toMonoidHom = ψ :=
    Alexander.eq_of_apply_eq_single ψ _ hle m (fun i => hmer i _ (hmi i))
      fun i => hmer' i _ ((hmi i).map_path _)
  have h2 := (Alexander.isOrder_multiModule_congr ψ hψ ψ' hψ' τ (AddEquiv.refl _)
    (fun g => by rw [← heq]; rfl) Δ).2 hΔ
  have h3 : ∀ p : AddMonoidAlgebra ℤ (Fin n → ℤ),
      AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.refl (Fin n → ℤ)) p = p := by
    intro p
    induction p using AddMonoidAlgebra.induction_on with
    | of a => exact AddMonoidAlgebra.mapDomainRingEquiv_single _ _ _
    | add p q hp hq => rw [map_add, hp, hq]
    | smul c p hp => rw [map_zsmul, hp]
  rw [h3] at h2
  exact h2.associated hΔ'

/-- If the group of a link is commutative at every base point, every multivariable Alexander
polynomial of the link is a unit. -/
theorem IsMultivariableAlexanderPolynomial.isUnit_of_commutator_eq_bot
    (hc : ∀ x : L.complement, commutator (FundamentalGroup L.complement x) = ⊥)
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)} (h : L.IsMultivariableAlexanderPolynomial Δ) :
    IsUnit Δ := by
  obtain ⟨x, ψ, hψ, hker, -, hΔ⟩ := h
  have hinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).1 (hker.trans (hc x))
  exact (Alexander.isOrder_multiModule_iff_isUnit_of_injective ψ hψ hinj Δ).1 hΔ

/-- If the group of a link, at some base point, is identified with `ℤⁿ` in such a way that the
meridians of the `i`-th component go to the `i`-th basis vector, then every unit is a
multivariable Alexander polynomial of the link. -/
theorem isMultivariableAlexanderPolynomial_of_mulEquiv {x : L.complement}
    (e : FundamentalGroup L.complement x ≃* Multiplicative (Fin n → ℤ))
    (hmer : ∀ (i : Fin n) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
      e g = Multiplicative.ofAdd (Pi.single i 1))
    {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)} (hΔ : IsUnit Δ) :
    L.IsMultivariableAlexanderPolynomial Δ := by
  have h1 : e.toMonoidHom.ker = ⊥ := (MonoidHom.ker_eq_bot_iff _).2 e.injective
  refine ⟨x, e.toMonoidHom, e.surjective, ?_, hmer, ?_⟩
  · rw [h1]
    symm
    rw [eq_bot_iff, ← h1]
    exact Abelianization.commutator_subset_ker _
  · exact (Alexander.isOrder_multiModule_iff_isUnit_of_injective _ _ e.injective Δ).2 hΔ

/-- For a knot, a link with one component, the multivariable Alexander polynomials are Alexander
polynomials of the complement of the knot, when the variable `t₀` is identified with the variable
`T` of the Laurent polynomials in one variable. -/
theorem IsMultivariableAlexanderPolynomial.isAlexanderPolynomial
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} [PathConnectedSpace K.complement]
    {Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)} (h : K.IsMultivariableAlexanderPolynomial Δ) :
    Alexander.IsAlexanderPolynomial K.complement
      (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.funUnique (Fin 1) ℤ) Δ) := by
  obtain ⟨x, ψ, hψ, hker, -, hΔ⟩ := h
  set α : (Fin 1 → ℤ) ≃+ ℤ := AddEquiv.funUnique (Fin 1) ℤ with hα
  set φ : FundamentalGroup K.complement x →* Multiplicative ℤ :=
    (AddMonoidHom.toMultiplicative α.toAddMonoidHom).comp ψ with hφd
  have hφ : Function.Surjective φ := by
    intro z
    obtain ⟨g, hg⟩ := hψ (Multiplicative.ofAdd (α.symm z.toAdd))
    refine ⟨g, ?_⟩
    rw [hφd, MonoidHom.comp_apply, hg]
    exact congrArg Multiplicative.ofAdd (α.apply_symm_apply _)
  refine ⟨inferInstance, x, φ, hφ, ?_, ?_⟩
  · rw [← hker]
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hφd, MonoidHom.comp_apply]
    constructor
    · intro h1
      have h2 : α (ψ g).toAdd = 0 := congrArg Multiplicative.toAdd h1
      have h3 : (ψ g).toAdd = 0 := (map_eq_zero_iff α α.injective).1 h2
      exact congrArg Multiplicative.ofAdd h3
    · intro h1
      rw [h1, map_one]
  · exact (Alexander.isOrder_multiModule_congr ψ hψ φ hφ (MulEquiv.refl _) α (fun g => rfl) Δ).2 hΔ

/-- The negative of a symmetrised multivariable Alexander polynomial of a link is one. -/
theorem IsSymmetrizedAlexanderPolynomial.neg {Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)}
    (h : L.IsSymmetrizedAlexanderPolynomial Δ) : L.IsSymmetrizedAlexanderPolynomial (-Δ) := by
  obtain ⟨Δ₀, s, hΔ₀, rfl, hsym⟩ := h
  refine ⟨-Δ₀, s, hΔ₀.of_associated ⟨-1, by simp⟩, ?_, ?_⟩
  · rw [AddMonoidAlgebra.mapDomain_neg', mul_neg]
  · rcases hsym with h1 | h1
    · left
      rw [AddMonoidAlgebra.mapDomain_neg', h1]
    · right
      rw [AddMonoidAlgebra.mapDomain_neg', h1]

/-- A symmetrised multivariable Alexander polynomial of a link with path-connected complement
that is not zero is determined by the link up to sign. -/
theorem IsSymmetrizedAlexanderPolynomial.eq_or_eq_neg [PathConnectedSpace L.complement]
    {Δ Δ' : AddMonoidAlgebra ℤ (Fin n → ℚ)} (h : L.IsSymmetrizedAlexanderPolynomial Δ)
    (h' : L.IsSymmetrizedAlexanderPolynomial Δ') (h0 : Δ ≠ 0) : Δ' = Δ ∨ Δ' = -Δ := by
  obtain ⟨Δ₀, s, hΔ₀, hΔ, hsym⟩ := h
  obtain ⟨Δ₀', s', hΔ₀', hΔ', hsym'⟩ := h'
  obtain ⟨u, hu⟩ := hΔ₀.associated hΔ₀'
  obtain ⟨b, hb⟩ := AddMonoidAlgebra.int_isUnit_iff.1 u.isUnit
  have hι : ∀ p q : AddMonoidAlgebra ℤ (Fin n → ℤ),
      AddMonoidAlgebra.mapDomain (fun (s : Fin n → ℤ) (i : Fin n) => (s i : ℚ)) (p * q) =
        AddMonoidAlgebra.mapDomain (fun (s : Fin n → ℤ) (i : Fin n) => (s i : ℚ)) p *
          AddMonoidAlgebra.mapDomain (fun (s : Fin n → ℤ) (i : Fin n) => (s i : ℚ)) q :=
    fun p q => AddMonoidAlgebra.mapDomain_mul (R := ℤ) ((Int.castAddHom ℚ).compLeft (Fin n)) p q
  obtain ⟨ε, hε, hbε⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (u : AddMonoidAlgebra ℤ (Fin n → ℤ)) = AddMonoidAlgebra.single b ε := by
    rcases hb with hb | hb
    · exact ⟨1, Or.inl rfl, hb⟩
    · exact ⟨-1, Or.inr rfl, hb⟩
  set c : Fin n → ℚ := fun i => s' i + (b i : ℚ) - s i with hc
  have hΔ'' : Δ' = AddMonoidAlgebra.single c ε * Δ := by
    rw [hΔ', hΔ, ← hu, hι, hbε, AddMonoidAlgebra.mapDomain_single,
      mul_comm (AddMonoidAlgebra.mapDomain _ Δ₀), ← mul_assoc, AddMonoidAlgebra.single_mul_single,
      ← mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul, mul_one]
    congr 2
    ext i
    simp only [hc, Pi.add_apply]
    ring
  have hc0 : c = 0 := by
    refine AddMonoidAlgebra.eq_zero_of_mapDomain_neg_single_mul (fun d hd => ?_) h0 hε hsym ?_
    · ext i
      have h1 := congrFun hd i
      simp only [Pi.add_apply, Pi.zero_apply] at h1 ⊢
      linarith
    · rw [← hΔ'']
      exact hsym'
  rw [hΔ'', hc0]
  rcases hε with rfl | rfl
  · left
    rw [← AddMonoidAlgebra.one_def, one_mul]
  · right
    rw [AddMonoidAlgebra.single_neg, ← AddMonoidAlgebra.one_def, neg_one_mul]

/-- A symmetrised multivariable Alexander polynomial of a link is the product of a multivariable
Alexander polynomial of the link with a monomial whose exponents are half-integral: the symmetry
leaves no other monomial factor. -/
theorem IsSymmetrizedAlexanderPolynomial.exists_int {Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)}
    (h : L.IsSymmetrizedAlexanderPolynomial Δ) :
    ∃ (Δ₀ : AddMonoidAlgebra ℤ (Fin n → ℤ)) (a : Fin n → ℤ),
      L.IsMultivariableAlexanderPolynomial Δ₀ ∧
        Δ = AddMonoidAlgebra.single (fun i => (a i : ℚ) / 2) (1 : ℤ) *
          AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ₀ := by
  classical
  obtain ⟨Δ₀, s, hΔ₀, rfl, hsym⟩ := h
  by_cases h0 : Δ₀ = 0
  · subst h0
    refine ⟨0, 0, hΔ₀, ?_⟩
    rw [AddMonoidAlgebra.mapDomain_zero, mul_zero, mul_zero]
  have hcoeff : ∀ u : Fin n → ℤ,
      (AddMonoidAlgebra.single s (1 : ℤ) *
        AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ₀).coeff
          (s + fun i => (u i : ℚ)) = Δ₀.coeff u := by
    intro u
    rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_cancel_left]
    have hinj : Function.Injective (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) :=
      fun u v huv => funext fun i => Int.cast_injective (congrFun huv i)
    exact Finsupp.mapDomain_apply hinj Δ₀.coeff u
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, Δ₀.coeff u₀ ≠ 0 := by
    by_contra hne
    exact h0 (AddMonoidAlgebra.ext (Finsupp.ext fun u => not_not.1 fun hu => hne ⟨u, hu⟩))
  have h1 : (AddMonoidAlgebra.single s (1 : ℤ) *
      AddMonoidAlgebra.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ₀).coeff
        (-(s + fun i => (u₀ i : ℚ))) ≠ 0 := by
    rw [← AddMonoidAlgebra.coeff_mapDomain_neg]
    rcases hsym with h2 | h2
    · rw [h2, hcoeff]
      exact hu₀
    · rw [h2, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hcoeff]
      exact neg_ne_zero.2 hu₀
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at h1
  have h2 : -s + -(s + fun i => (u₀ i : ℚ)) ∈
      (Finsupp.mapDomain (fun (u : Fin n → ℤ) (i : Fin n) => (u i : ℚ)) Δ₀.coeff).support :=
    Finsupp.mem_support_iff.2 h1
  obtain ⟨u₁, -, hu₁⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h2)
  refine ⟨Δ₀, fun i => -(u₀ i + u₁ i), hΔ₀, ?_⟩
  congr 2
  ext i
  have h3 := congrFun hu₁ i
  simp only [Pi.add_apply, Pi.neg_apply] at h3
  push_cast
  linarith

/-- If `1` is a multivariable Alexander polynomial of a link, it is also a symmetrised one. -/
theorem IsMultivariableAlexanderPolynomial.isSymmetrizedAlexanderPolynomial_one
    (h : L.IsMultivariableAlexanderPolynomial 1) : L.IsSymmetrizedAlexanderPolynomial 1 := by
  refine ⟨1, 0, h, ?_, Or.inl ?_⟩
  · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    ext i
    simp
  · rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.mapDomain_single, neg_zero]

/-- If `1` is a multivariable Alexander polynomial of a link with path-connected complement, the
symmetrised multivariable Alexander polynomials of the link are `1` and `-1`. -/
theorem isSymmetrizedAlexanderPolynomial_iff_of_one [PathConnectedSpace L.complement]
    (h : L.IsMultivariableAlexanderPolynomial 1) (Δ : AddMonoidAlgebra ℤ (Fin n → ℚ)) :
    L.IsSymmetrizedAlexanderPolynomial Δ ↔ Δ = 1 ∨ Δ = -1 := by
  have h1 := h.isSymmetrizedAlexanderPolynomial_one
  constructor
  · intro hΔ
    exact h1.eq_or_eq_neg hΔ one_ne_zero
  · rintro (rfl | rfl)
    · exact h1
    · exact h1.neg

end Link

namespace SphereTube

open Link

/-- A meridian of the great circle of the 3-sphere has integer `1` in the group of the great
circle. -/
theorem groupEquiv_of_isMeridian {x : greatCircle.complement}
    {g : FundamentalGroup greatCircle.complement x} (h : greatCircle.IsMeridian 0 g) :
    groupEquiv x g = Multiplicative.ofAdd 1 := by
  obtain ⟨T, hT, γ, rfl⟩ := h
  rw [groupEquiv_transport]
  refine groupEquiv_meridian_of_preservesOrientation T hT (T.torusLoop 0 1 0) fun s => ?_
  show T 0 (_, _) = T 0 (_, _)
  congr 2
  · simp
  · simp

/-- **The multivariable Alexander polynomial of the unknot.**  The multivariable Alexander
polynomials of the great circle of the 3-sphere, a link with one component, are the units of
`ℤ[t₀^{±1}]`. -/
theorem isMultivariableAlexanderPolynomial_greatCircle_iff
    (Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) :
    greatCircle.IsMultivariableAlexanderPolynomial Δ ↔ IsUnit Δ := by
  refine ⟨fun h => h.isUnit_of_commutator_eq_bot commutator_group_eq_bot, fun h => ?_⟩
  obtain ⟨x⟩ := (inferInstance : PathConnectedSpace greatCircle.complement).nonempty
  refine isMultivariableAlexanderPolynomial_of_mulEquiv
    ((groupEquiv x).trans (AddEquiv.toMultiplicative (AddEquiv.funUnique (Fin 1) ℤ).symm))
    (fun i g hg => ?_) h
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rw [MulEquiv.trans_apply, groupEquiv_of_isMeridian hg]
  apply congrArg Multiplicative.ofAdd
  ext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  exact (Pi.single_eq_same (M := fun _ : Fin 1 => ℤ) 0 1).symm

/-- The symmetrised multivariable Alexander polynomials of the great circle of the 3-sphere, the
unknot, are `1` and `-1`. -/
theorem isSymmetrizedAlexanderPolynomial_greatCircle_iff (Δ : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) :
    greatCircle.IsSymmetrizedAlexanderPolynomial Δ ↔ Δ = 1 ∨ Δ = -1 :=
  Link.isSymmetrizedAlexanderPolynomial_iff_of_one
    ((isMultivariableAlexanderPolynomial_greatCircle_iff 1).2 isUnit_one) Δ

end SphereTube

end Knot

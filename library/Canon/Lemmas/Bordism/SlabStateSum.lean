/-
The operator of a slab of a Morse decomposition as a state sum.
-/
import Canon.Bordism.Morse
import Canon.Lemmas.Frobenius.StateSumMaps

/-!
# The operator of a slab is a state sum

The operator `BordismB.morseOperator.cospan` of a slab of a Morse decomposition is defined by a
formula on pure tensors: in every component the entries of the incoming circles are multiplied,
and the product is spread over the outgoing circles with copies of the copairing `Δ 1`, placed at
the first outgoing circle of the component and each of the others.  This file shows that, for a
commutative Frobenius algebra, it is the state sum `FrobeniusAlgebra.stateSum` of the cospan
formed by the circles and the components of the slab, with genus `0` on every component.

## Main results

* `BordismB.morseOperator.counitPow_mul_cospanFun`: the pairing of a value of the operator of a
  slab with a pure tensor is the form `FrobeniusAlgebra.cospanForm` of the cospan with genera
  `0`.  The copairings of a component form a star on its outgoing circles, and the state sum on
  a forest (`FrobeniusAlgebra.sum_prod_counit_eq`) contracts each star to its centre.
* `BordismB.morseOperator.cospan_eq_stateSum`: the operator of a slab is the state sum of its
  cospan with genera `0`, when the components are the elements of a finite type and each of them
  meets a circle.
* `BordismB.morseOperator.cospan_comp_injective`: the operator of a slab depends only on the
  pattern in which the circles lie in the components, not on the type that names the components.
* `BordismB.morseOperator.cospan_eq_stateSum_of_injective`: the two combined, for components named
  by the elements of any type.
-/

open scoped TensorProduct BigOperators
open Coalgebra

noncomputable section

namespace BordismB

namespace morseOperator

open FrobeniusAlgebra

section Names

variable {k C : Type*} [CommSemiring k] [CommSemiring C] [Algebra k C] [Coalgebra k C]
  {P P' : Type*} {m m' : ℕ}

/-- Every outgoing circle has a first outgoing circle in its component. -/
theorem exists_isFirst (out : Fin m' → P) (b : Fin m') :
    ∃ b₀, out b₀ = out b ∧ IsFirst out b₀ := by
  classical
  have hne : (Finset.univ.filter fun b' => out b' = out b).Nonempty := ⟨b, by simp⟩
  obtain ⟨b₁, hb₁, hmin⟩ := (Finset.univ.filter fun b' => out b' = out b).exists_minimal hne
  have hb₁' : out b₁ = out b := (Finset.mem_filter.1 hb₁).2
  refine ⟨b₁, hb₁', fun b' hb' h => ?_⟩
  have hmem : b' ∈ Finset.univ.filter fun b'' => out b'' = out b :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h.trans hb₁'⟩
  exact absurd (hmin hmem hb'.le) (not_le.2 hb')

/-- A component has at most one first outgoing circle. -/
theorem IsFirst.eq_of_eq {out : Fin m' → P} {b b' : Fin m'} (h : IsFirst out b)
    (h' : IsFirst out b') (e : out b = out b') : b = b' := by
  rcases lt_trichotomy b b' with hlt | heq | hgt
  · exact absurd e (h' b hlt)
  · exact heq
  · exact absurd e.symm (h b' hgt)

/-- The product over the incoming circles of a component, as a product over a filter. -/
theorem fiberProd_eq [DecidableEq P] (inc : Fin m → P) (x : Fin m → C) (K : P) :
    fiberProd C inc x K = ∏ i with inc i = K, x i := by
  unfold fiberProd
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext i
  simp

variable {ι : P → P'}

/-- Renaming the components injectively does not change which outgoing circles are the first
of their components. -/
theorem isFirst_comp_iff (hι : Function.Injective ι) (out : Fin m' → P) (b : Fin m') :
    IsFirst (ι ∘ out) b ↔ IsFirst out b := by
  unfold IsFirst
  simp only [Function.comp_apply, ne_eq, hι.eq_iff]

/-- Renaming the components injectively does not change the products over their incoming
circles. -/
theorem fiberProd_comp (hι : Function.Injective ι) (inc : Fin m → P) (x : Fin m → C) (K : P) :
    fiberProd C (ι ∘ inc) x (ι K) = fiberProd C inc x K := by
  unfold fiberProd
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, hι.eq_iff]

variable (k) in
/-- Renaming the components injectively does not change the values of the operator of a slab on
pure tensors. -/
theorem cospanFun_comp (hι : Function.Injective ι) (inc : Fin m → P) (out : Fin m' → P)
    (x : Fin m → C) : cospanFun k C (ι ∘ inc) (ι ∘ out) x = cospanFun k C inc out x := by
  classical
  unfold cospanFun
  have h1 : (Finset.univ.image (ι ∘ inc)).filter (fun K => K ∉ Set.range (ι ∘ out)) =
      ((Finset.univ.image inc).filter fun K => K ∉ Set.range out).image ι := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply, Set.mem_range]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨inc i, ⟨⟨i, rfl⟩, fun ⟨o, ho⟩ => h ⟨o, congrArg ι ho⟩⟩, rfl⟩
    · rintro ⟨K', ⟨⟨i, rfl⟩, h⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, fun ⟨o, ho⟩ => h ⟨o, hι ho⟩⟩
  rw [h1, Finset.prod_image fun _ _ _ _ h => hι h]
  simp only [fiberProd_comp hι, isFirst_comp_iff hι, Function.comp_apply, hι.eq_iff]

variable (k C) in
/-- The operator of a slab depends only on the pattern in which the circles lie in the
components: it does not change when the components are renamed injectively. -/
theorem cospan_comp_injective (ι : P → P') (hι : Function.Injective ι) (inc : Fin m → P)
    (out : Fin m' → P) : cospan k C (ι ∘ inc) (ι ∘ out) = cospan k C inc out := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a => ?_)
  rw [LinearMap.compMultilinearMap_apply, LinearMap.compMultilinearMap_apply, cospan, cospan,
    PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
  exact cospanFun_comp k hι inc out a

end Names

variable (k C : Type*) [CommRing k] [CommRing C] [Algebra k C] [Coalgebra k C]

variable {P : Type*} {m m' : ℕ}

/-- The copairing placed in two tensor factors, for an expression `Δ 1 = ∑ x j ⊗ y j`. -/
theorem copairAt_eq_sum {J : Type*} [Fintype J] (x y : J → C)
    (hxy : ∑ j, x j ⊗ₜ[k] y j = comul (1 : C)) (b' b : Fin m') :
    copairAt k C b' b =
      ∑ j, PiTensorProduct.tprod k (Pi.mulSingle b' (x j) * Pi.mulSingle b (y j)) := by
  unfold copairAt
  rw [← hxy, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  rfl

variable [FrobeniusAlgebra k C] [Fintype P] [DecidableEq P]

/-- The pairing of a value of the operator of a slab with a pure tensor is the form of the cospan
of the slab with genera `0`, provided every component meets a circle. -/
theorem counitPow_mul_cospanFun (inc : Fin m → P) (out : Fin m' → P)
    (hcover : ∀ p, p ∈ Set.range inc ∪ Set.range out) (a : Fin m → C) (c : Fin m' → C) :
    counitPow (counit : C →ₗ[k] k) (Fin m')
        (PiTensorProduct.tprod k c * cospanFun k C inc out a) =
      cospanForm k C inc out 0 a c := by
  classical
  obtain ⟨S, hS'⟩ := exists_comul_one_eq_sum k C
  have hS : ∑ j : S, (j : C × C).1 ⊗ₜ[k] (j : C × C).2 = comul (1 : C) := by
    rw [Finset.sum_coe_sort S fun i => i.1 ⊗ₜ[k] i.2]
    exact hS'
  have hxy := sum_counit_mul_smul Finset.univ _ _ hS
  -- the copairings of the slab are the edges of a forest of stars on the outgoing circles
  let E := {r : Fin m' × Fin m' // IsFirst out r.1 ∧ r.1 < r.2 ∧ out r.1 = out r.2}
  obtain ⟨T, R, hT, hR, hfun⟩ : ∃ (T : Finset P) (R : Finset (Fin m' × Fin m')),
      (∀ K, K ∈ T ↔ (∃ i, inc i = K) ∧ K ∉ Set.range out) ∧
      (∀ r, r ∈ R ↔ IsFirst out r.1 ∧ r.1 < r.2 ∧ out r.1 = out r.2) ∧
      cospanFun k C inc out a =
        (∏ K ∈ T, counit (R := k) (fiberProd C inc a K)) •
          (PiTensorProduct.tprod k (fun b => if IsFirst out b then fiberProd C inc a (out b)
            else 1) * ∏ r ∈ R, copairAt k C r.1 r.2) :=
    ⟨_, _, fun K => by simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and],
      fun r => by simp only [Finset.mem_filter, Finset.mem_univ, true_and], rfl⟩
  -- the product of the copairings is a sum over the labellings of the edges
  have h1 : ∏ r ∈ R, copairAt k C r.1 r.2 =
      ∑ l : E → S, PiTensorProduct.tprod k (fun b =>
        (∏ e : E with e.1.1 = b, ((l e : S) : C × C).1) *
          ∏ e : E with e.1.2 = b, ((l e : S) : C × C).2) := by
    rw [Finset.prod_subtype R hR fun r => copairAt k C r.1 r.2]
    simp only [copairAt_eq_sum k C _ _ hS]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← PiTensorProduct.tprod_prod]
    congr 1
    funext b
    simp only [Finset.prod_apply, Pi.mul_apply, Pi.mulSingle_apply, Finset.prod_mul_distrib,
      Finset.prod_filter, eq_comm (a := b)]
    congr 1
  -- so the pairing is a state sum on the forest
  have h2 : counitPow (counit : C →ₗ[k] k) (Fin m')
        (PiTensorProduct.tprod k c * cospanFun k C inc out a) =
      (∏ K ∈ T, counit (R := k) (fiberProd C inc a K)) *
        ∑ l : E → S, ∏ b, counit (R := k)
          ((c b * if IsFirst out b then fiberProd C inc a (out b) else 1) *
            (∏ e : E with e.1.1 = b, ((l e : S) : C × C).1) *
              ∏ e : E with e.1.2 = b, ((l e : S) : C × C).2) := by
    rw [hfun, h1, mul_smul_comm, map_smul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod, counitPow_tprod]
    refine Finset.prod_congr rfl fun b _ => congrArg _ ?_
    simp only [Pi.mul_apply]
    ring
  rw [h2]
  -- the components of the forest are the components of the slab that meet an outgoing circle
  let κ : Fin m' → Set.range out := Set.rangeFactorization out
  have hκ : ∀ e : E, κ e.1.1 = κ e.1.2 := fun e => Subtype.ext e.2.2.2
  have hjoin : ∀ β : Fin m', ∃ b₀, out b₀ = out β ∧ IsFirst out b₀ ∧
      Relation.EqvGen (fun a b => ∃ e : E, e.1.1 = a ∧ e.1.2 = b) b₀ β := by
    intro β
    obtain ⟨b₀, hb₀, hfirst⟩ := exists_isFirst out β
    refine ⟨b₀, hb₀, hfirst, ?_⟩
    rcases lt_trichotomy b₀ β with hlt | heq | hgt
    · exact Relation.EqvGen.rel _ _ ⟨⟨(b₀, β), hfirst, hlt, hb₀⟩, rfl, rfl⟩
    · subst heq
      exact Relation.EqvGen.refl _
    · exact absurd hb₀.symm (hfirst β hgt)
  have hconn : ∀ β β', κ β = κ β' →
      Relation.EqvGen (fun a b => ∃ e : E, e.1.1 = a ∧ e.1.2 = b) β β' := by
    intro β β' h
    have h' : out β = out β' := congrArg Subtype.val h
    obtain ⟨b₀, hb₀, hf, hj⟩ := hjoin β
    obtain ⟨b₁, hb₁, hf', hj'⟩ := hjoin β'
    have hb : b₀ = b₁ := hf.eq_of_eq hf' (hb₀.trans (h'.trans hb₁.symm))
    subst hb
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hj) hj'
  have hsum := sum_prod_counit_eq (counit : C →ₗ[k] k) (fun j : S => (j : C × C).1)
    (fun j : S => (j : C × C).2) hxy
    (fun b => c b * if IsFirst out b then fiberProd C inc a (out b) else 1)
    (fun e : E => e.1.1) (fun e : E => e.1.2) κ hκ Set.rangeFactorization_surjective hconn
  -- every component of the forest is a tree: it has one vertex more than it has edges
  have hexp : ∀ p : Set.range out,
      Fintype.card {e : E // κ e.1.1 = p} + 1 - Fintype.card {β // κ β = p} = 0 := by
    intro p
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b₀, hb₀, hfirst⟩ := exists_isFirst out b
    have hb₀p : κ b₀ = p := Subtype.ext (hb₀.trans hb)
    let f : {e : E // κ e.1.1 = p} → {β // κ β = p} :=
      fun e => ⟨e.1.1.2, (hκ e.1).symm.trans e.2⟩
    have hf : Function.Injective f := by
      intro e e' h
      have h2 : e.1.1.2 = e'.1.1.2 := congrArg Subtype.val h
      have h1 : e.1.1.1 = e'.1.1.1 :=
        e.1.2.1.eq_of_eq e'.1.2.1 (by rw [e.1.2.2.2, e'.1.2.2.2, h2])
      exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
    have hnot : (⟨b₀, hb₀p⟩ : {β // κ β = p}) ∉ Set.range f := by
      rintro ⟨e, he⟩
      have h2 : e.1.1.2 = b₀ := congrArg Subtype.val he
      exact hfirst e.1.1.1 (h2 ▸ e.1.2.2.1) (h2 ▸ e.1.2.2.2)
    have := Fintype.card_lt_of_injective_of_notMem f hf hnot
    exact Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt this)
  -- the weights of a tree multiply to the entries of the component
  have hprod : ∀ p : Set.range out,
      ∏ β with κ β = p, (c β * if IsFirst out β then fiberProd C inc a (out β) else 1) =
        (∏ β with out β = p.1, c β) * fiberProd C inc a p.1 := by
    intro p
    obtain ⟨b, hb⟩ := p.2
    obtain ⟨b₀, hb₀, hfirst⟩ := exists_isFirst out b
    have hfil : (Finset.univ.filter fun β => κ β = p) =
        Finset.univ.filter fun β => out β = p.1 :=
      Finset.filter_congr fun β _ => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [Finset.prod_mul_distrib, hfil]
    congr 1
    rw [Finset.prod_eq_single b₀]
    · rw [if_pos hfirst, hb₀, hb]
    · intro β hβ hne
      rw [if_neg]
      intro hβf
      exact hne (hβf.eq_of_eq hfirst (by rw [hb₀, hb]; exact (Finset.mem_filter.1 hβ).2))
    · intro h
      exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ b₀, hb₀.trans hb⟩)).elim
  rw [hsum]
  simp only [hexp, pow_zero, one_mul, hprod]
  unfold cospanForm
  simp only [Pi.zero_apply, pow_zero, one_mul]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun p => p ∈ Set.range out, mul_comm]
  congr 1
  · rw [Finset.prod_subtype (Finset.univ.filter fun p => p ∈ Set.range out)
      (p := fun p => p ∈ Set.range out) fun p => by simp]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [mul_comm, fiberProd_eq]
  · refine Finset.prod_congr ?_ fun K hK => ?_
    · ext K
      rw [hT, Finset.mem_filter]
      refine ⟨fun h => ⟨Finset.mem_univ _, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      rcases hcover K with hK | hK
      · exact hK
      · exact absurd hK h.2
    · have hempty : (Finset.univ.filter fun o => out o = K) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun o _ ho => ?_
        exact (Finset.mem_filter.1 hK).2 ⟨o, ho⟩
      rw [hempty, Finset.prod_empty, mul_one, fiberProd_eq]

/-- **The operator of a slab is a state sum.** If every component of the slab meets an incoming
or an outgoing circle, the operator of the slab for a commutative Frobenius algebra is the state
sum of the cospan of its circles and components, with genus `0` on every component. -/
theorem cospan_eq_stateSum (inc : Fin m → P) (out : Fin m' → P)
    (hcover : ∀ p, p ∈ Set.range inc ∪ Set.range out) :
    cospan k C inc out = stateSum k C inc out 0 := by
  refine eq_stateSum_of_counitPow_mul k C inc out 0 _ fun a c => ?_
  have hc : cospan k C inc out (PiTensorProduct.tprod k a) = cospanFun k C inc out a := by
    rw [cospan, PiTensorProduct.lift.tprod]
    rfl
  rw [hc, counitPow_mul_cospanFun k C inc out hcover a c]

/-- **The operator of a slab is a state sum**, for components named by the elements of any type
`P'`: if `ι` identifies a finite type `P` with the set of components, so that the incoming
circle `a` lies in the component `ι (inc a)` and the outgoing circle `b` in `ι (out b)`, and if
every component meets an incoming or an outgoing circle, then the operator of the slab is the
state sum of the cospan `inc`, `out` with genus `0` on every component. -/
theorem cospan_eq_stateSum_of_injective {P' : Type*} {ι : P → P'} (hι : Function.Injective ι)
    (inc' : Fin m → P') (out' : Fin m' → P') (inc : Fin m → P) (out : Fin m' → P)
    (hinc : ∀ a, ι (inc a) = inc' a) (hout : ∀ b, ι (out b) = out' b)
    (hcover : ∀ p, p ∈ Set.range inc ∪ Set.range out) :
    cospan k C inc' out' = stateSum k C inc out 0 := by
  obtain rfl : ι ∘ inc = inc' := funext hinc
  obtain rfl : ι ∘ out = out' := funext hout
  rw [cospan_comp_injective k C ι hι, cospan_eq_stateSum k C inc out hcover]

end morseOperator

end BordismB

import Canon.Lemmas.DerivedGeometry.BaseChange.CellModules
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Mathlib.Data.List.FinRange
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Cells of degree one with zero differential

Adjoining finitely many cells of degree one with zero differential to an algebra with discrete
homology gives an exterior algebra on homology: in each degree a free module over `H₀`, on the
monomials in the cells of that degree, the top one being the product of the cells.

* `DerivedGeometry.CellExtension.exists_basis_monomials`: the bases.
* `DerivedGeometry.CellExtension.exists_exterior_basis`: the cells and their product.
-/

universe u

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : CommDGAlgCat.{u} k} (E : CellExtension C)
  (hval : ∀ i, E.val i = 0)

include hval in
/-- The monomials in cells with zero differential are cycles. -/
theorem d_monomialElement (e : E.Index →₀ ℕ) : E.total.obj.d (E.monomialElement e) = 0 := by
  have hmul : ∀ x y : E.total.obj.carrier, E.total.obj.d x = 0 → E.total.obj.d y = 0 →
      E.total.obj.d (x * y) = 0 := fun x y hx hy => by
    rw [Twist.d_mul, hx, hy, zero_mul, mul_zero, add_zero]
  let S : Submonoid E.total.obj.carrier :=
    { carrier := {x | E.total.obj.d x = 0}
      one_mem' := DGAlgCat.d_unit _
      mul_mem' := fun {x y} hx hy => hmul x y hx hy }
  have h : orderedMonomial (fun i => E.gen i) e ∈ S := by
    refine list_prod_mem (M := E.total.obj.carrier) fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact pow_mem (show E.gen i ∈ S from (E.d_gen i).trans (hval i)) _
  exact (congrArg E.total.obj.d (FreeExtension.orderedMonomial_gen e).symm).trans h

include hval in
/-- With zero differentials on the cells the differential acts on the coefficients. -/
theorem coeff_d_of_val_eq_zero (p : FreeExtension C E.degree)
    (e : FreeExtension.Exponent E.degree) :
    FreeExtension.coeff e (FreeExtension.deriv E.val_mem p) =
      C.obj.d (FreeExtension.coeff e p) := by
  induction p using FreeExtension.induction_homogeneous with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mono f i a ha =>
    have h := FreeExtension.deriv_mul E.val_mem (FreeExtension.monomial C E.degree f 1)
      (FreeExtension.monomial_mem_deg (N := i) ha
        (by simp : i + FreeExtension.weight E.degree 0 = i))
    rw [← FreeExtension.monomial_eq_mul, FreeExtension.deriv_coeff,
      show FreeExtension.deriv E.val_mem (FreeExtension.monomial C E.degree f 1) = 0 from
        E.d_monomialElement hval f, mul_zero, smul_zero, add_zero,
      ← FreeExtension.monomial_eq_mul] at h
    rw [h]
    by_cases hf : f = e.1
    · subst hf
      rw [FreeExtension.coeff_monomial_self, FreeExtension.coeff_monomial_self]
    · rw [FreeExtension.coeff_monomial_of_ne hf, FreeExtension.coeff_monomial_of_ne hf, map_zero]

include hval in
/-- The coefficients of a cycle are cycles. -/
theorem coeff_mem_cycles_of_val_eq_zero {n : ℤ} {p : E.total.obj.carrier}
    (hp : p ∈ homogeneousCycles E.total n) (e : FreeExtension.Exponent E.degree) :
    FreeExtension.coeff e p ∈
      homogeneousCycles C (n - FreeExtension.weight E.degree e.1) :=
  ⟨FreeExtension.mem_deg.1 hp.1 e, (E.coeff_d_of_val_eq_zero hval p e).symm.trans
    ((congrArg (FreeExtension.coeff e) hp.2).trans (map_zero (FreeExtension.coeff e)))⟩

include hval in
/-- An element whose coefficients bound is a boundary, and conversely. -/
theorem mem_boundaries_iff_coeff {n : ℤ} {p : E.total.obj.carrier} :
    p ∈ homogeneousBoundaries E.total n ↔ ∀ e : FreeExtension.Exponent E.degree,
      FreeExtension.coeff e p ∈
        homogeneousBoundaries C (n - FreeExtension.weight E.degree e.1) := by
  classical
  refine ⟨fun ⟨w, hw, hdw⟩ e => ⟨FreeExtension.coeff e w, ?_,
    (E.coeff_d_of_val_eq_zero hval w e).symm.trans (congrArg (FreeExtension.coeff e) hdw)⟩,
    fun h => ?_⟩
  · rw [sub_add_eq_add_sub]
    exact FreeExtension.mem_deg.1 hw e
  · choose w hw hdw using h
    let P : FreeExtension.Exponent E.degree →₀ C.obj.carrier := p
    refine ⟨∑ e ∈ P.support, FreeExtension.monomial C E.degree e.1 (w e),
      Submodule.sum_mem (FreeExtension.deg C E.degree (n + 1)) fun e _ =>
        FreeExtension.monomial_mem_deg (hw e) (by ring), ?_⟩
    refine FreeExtension.ext fun f => (E.coeff_d_of_val_eq_zero hval _ f).trans ?_
    refine (congrArg C.obj.d (map_sum (FreeExtension.coeff f) _ _)).trans ((map_sum C.obj.d _ _).trans ?_)
    rw [Finset.sum_eq_single f (fun e _ he => by
        rw [FreeExtension.coeff_monomial_of_ne (Subtype.coe_injective.ne he), map_zero])
      fun hf => ?_]
    · rw [FreeExtension.coeff_monomial_self]
      exact hdw f
    · rw [FreeExtension.coeff_monomial_self, hdw]
      exact Finsupp.notMem_support_iff.1 hf

/-- A monomial times a cycle of degree zero is the term with that coefficient. -/
theorem monomialElement_mul_zeroCycle (e : E.Index →₀ ℕ) (c : zeroCycles C) :
    E.monomialElement e * (zeroCyclesMap E.incl c).1 =
      FreeExtension.monomial C E.degree e c.1 := by
  refine (E.monomialElement_mul_incl e c.1).trans (congrArg _ ?_)
  rw [FreeExtension.degreeSign_pow_apply _ c.2.1, mul_zero, Int.negOnePow_zero, Units.val_one,
    one_smul]

/-- The class of a monomial in cells with zero differential. -/
noncomputable def monomialClass (e : FreeExtension.Exponent E.degree) {n : ℤ}
    (he : (FreeExtension.weight E.degree e.1 : ℤ) = n) : E.total.homologyModule n :=
  toHomologyModule E.total n
    ⟨E.monomialElement e.1, he ▸ E.monomialElement_mem e.1, E.d_monomialElement hval e.1⟩

section Discrete

variable (hC : ∀ q : ℤ, q ≠ 0 → homogeneousCycles C q ≤ homogeneousBoundaries C q)
  (hdeg : ∀ i, E.degree i = 1)

include hdeg in
/-- Cells of degree one occur at most once in a monomial. -/
theorem exponent_le_one (e : FreeExtension.Exponent E.degree) (i : E.Index) : e.1 i ≤ 1 :=
  e.2 i (by rw [hdeg]; exact odd_one)

include hdeg in
/-- The degree of a monomial in cells of degree one is their number. -/
theorem weight_eq_card_support (e : FreeExtension.Exponent E.degree) :
    FreeExtension.weight E.degree e.1 = e.1.support.card := by
  rw [Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := E.exponent_le_one hdeg e i
  have := Finsupp.mem_support_iff.1 hi
  show e.1 i * E.degree i = 1
  rw [hdeg]
  omega

include hdeg in
/-- A monomial in cells of degree one is given by the set of its cells. -/
theorem support_injective : Function.Injective
    fun e : FreeExtension.Exponent E.degree => e.1.support := fun e e' h => by
  refine Subtype.ext (Finsupp.ext fun i => ?_)
  have := E.exponent_le_one hdeg e i
  have := E.exponent_le_one hdeg e' i
  have hi : e.1 i = 0 ↔ e'.1 i = 0 := by
    rw [← Finsupp.notMem_support_iff, ← Finsupp.notMem_support_iff]
    exact Iff.of_eq (congrArg (fun s : Finset E.Index => i ∉ s) h)
  omega

/-- The monomial of a set of cells. -/
noncomputable def setExponent (s : Finset E.Index) : FreeExtension.Exponent E.degree := by
  classical
  exact ⟨∑ i ∈ s, Finsupp.single i 1, fun j _ => by
    rw [Finsupp.finsetSum_apply]
    exact (Finset.sum_le_sum fun i _ => le_of_eq Finsupp.single_apply).trans
      (by rw [Finset.sum_ite_eq']; split <;> simp)⟩

theorem support_setExponent (s : Finset E.Index) : (E.setExponent s).1.support = s := by
  classical
  ext j
  simp [setExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]

include hval hC hdeg in
/-- The base gives all classes of degree zero. -/
theorem exists_eq_zeroCycleClass_incl (x : E.total.homologyZero) :
    ∃ c : zeroCycles C, x = zeroCycleClass E.total (zeroCyclesMap E.incl c) := by
  classical
  obtain ⟨z, rfl⟩ := zeroCycleClass_surjective x
  let z₀ : FreeExtension.Exponent E.degree := ⟨0, FreeExtension.isAllowed_zero⟩
  have hz := E.coeff_mem_cycles_of_val_eq_zero hval (n := 0) (p := z.1) z.2 z₀
  rw [FreeExtension.weight_zero, Nat.cast_zero, sub_zero] at hz
  refine ⟨⟨_, hz⟩, ?_⟩
  rw [← sub_eq_zero, ← map_sub, zeroCycleClass_eq_zero_iff_mem]
  have hb : z.1 - (zeroCyclesMap E.incl ⟨_, hz⟩).1 ∈ homogeneousBoundaries E.total 0 := by
    refine (E.mem_boundaries_iff_coeff hval).2 fun e => ?_
    by_cases he : e = z₀
    · subst he
      convert zero_mem (homogeneousBoundaries C _) using 1
      refine (map_sub (FreeExtension.coeff z₀) _ _).trans (sub_eq_zero.2 ?_)
      exact (FreeExtension.coeff_monomial_self z₀ _).symm
    · have h0 : FreeExtension.weight E.degree e.1 ≠ 0 := fun h => he <| by
        rw [E.weight_eq_card_support hdeg, Finset.card_eq_zero, Finsupp.support_eq_empty] at h
        exact Subtype.ext h
      refine hC _ (by omega) ?_
      have := E.coeff_mem_cycles_of_val_eq_zero hval (n := 0) (p := z.1) z.2 e
      convert this using 1
      refine (map_sub (FreeExtension.coeff e) _ _).trans ?_
      rw [show FreeExtension.coeff e (zeroCyclesMap E.incl ⟨_, hz⟩).1 = 0 from
        FreeExtension.coeff_monomial_of_ne (fun h => he (Subtype.ext h.symm)) _, sub_zero]
  obtain ⟨w, hw, hdw⟩ := hb
  exact ⟨w, by simpa using hw, hdw⟩

include hval hC hdeg in
/-- With cells of degree one and zero differential, `H₀` is that of the base. -/
theorem bijective_homologyZeroMap_incl : Function.Bijective (homologyZeroMap E.incl) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨c, rfl⟩ := zeroCycleClass_surjective x
    rw [homologyZeroMap_zeroCycleClass, zeroCycleClass_eq_zero_iff_mem] at hx
    obtain ⟨w, hw, hdw⟩ := hx
    rw [zeroCycleClass_eq_zero_iff_mem]
    let z₀ : FreeExtension.Exponent E.degree := ⟨0, FreeExtension.isAllowed_zero⟩
    have h := FreeExtension.mem_deg.1 hw z₀
    rw [FreeExtension.weight_zero, Nat.cast_zero, sub_zero] at h
    exact ⟨_, h, (E.coeff_d_of_val_eq_zero hval w z₀).symm.trans
      ((congrArg (FreeExtension.coeff z₀) hdw).trans (FreeExtension.coeff_monomial_self z₀ _))⟩
  · obtain ⟨c, hc⟩ := E.exists_eq_zeroCycleClass_incl hval hC hdeg x
    exact ⟨zeroCycleClass C c, hc.symm⟩

variable [Fintype E.Index]

set_option synthInstance.maxHeartbeats 100000 in
include hval hC hdeg in
/-- **The homology is free on the monomials.** -/
theorem exists_basis_monomials (n : ℤ) :
    ∃ b : Module.Basis {e : FreeExtension.Exponent E.degree //
        (FreeExtension.weight E.degree e.1 : ℤ) = n}
      E.total.homologyZero (E.total.homologyModule n),
      ∀ e, b e = E.monomialClass hval e.1 e.2 := by
  classical
  have : Finite (FreeExtension.Exponent E.degree) :=
    Finite.of_injective _ (E.support_injective hdeg)
  let _ := Fintype.ofFinite
    {e : FreeExtension.Exponent E.degree // (FreeExtension.weight E.degree e.1 : ℤ) = n}
  -- every class of degree zero comes from the base
  have hsurj := E.exists_eq_zeroCycleClass_incl hval hC hdeg
  let v := fun e : {e : FreeExtension.Exponent E.degree //
    (FreeExtension.weight E.degree e.1 : ℤ) = n} => E.monomialClass hval e.1 e.2
  let term : (_ → zeroCycles C) → E.total.obj.carrier := fun c =>
    ∑ e : {e : FreeExtension.Exponent E.degree //
      (FreeExtension.weight E.degree e.1 : ℤ) = n},
      FreeExtension.monomial C E.degree e.1.1 (c e).1
  have hterm : ∀ c, term c ∈ homogeneousCycles E.total n := fun c =>
    Submodule.sum_mem _ fun e _ => by
      have hm : E.monomialElement e.1.1 ∈ homogeneousCycles E.total n :=
        ⟨(congrArg E.total.obj.deg e.2).le (E.monomialElement_mem e.1.1),
          E.d_monomialElement hval e.1.1⟩
      have h := mul_zeroCycle_mem_cycles hm (zeroCyclesMap E.incl (c e))
      rw [E.monomialElement_mul_zeroCycle e.1.1 (c e)] at h
      exact h
  have hsum : ∀ c, ∑ e, zeroCycleClass E.total (zeroCyclesMap E.incl (c e)) • v e =
      toHomologyModule E.total n ⟨term c, hterm c⟩ := fun c => by
    refine Eq.trans (Finset.sum_congr rfl fun e _ =>
      (toHomologyModule_mul n _ (zeroCyclesMap E.incl (c e))).symm) ?_
    rw [← map_sum]
    refine congrArg _ (Subtype.ext ?_)
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun e _ => E.monomialElement_mul_zeroCycle e.1.1 (c e)
  have hcoeff : ∀ c, ∀ f : FreeExtension.Exponent E.degree,
      FreeExtension.coeff f (term c) =
        if h : (FreeExtension.weight E.degree f.1 : ℤ) = n then (c ⟨f, h⟩).1 else 0 := fun c f => by
    refine (map_sum (FreeExtension.coeff f) _ _).trans ?_
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨f, h⟩ (fun e _ he => FreeExtension.coeff_monomial_of_ne
        (fun h' => he (Subtype.ext (Subtype.ext h'))) _) (by simp)]
      exact FreeExtension.coeff_monomial_self f _
    · exact Finset.sum_eq_zero fun e _ => FreeExtension.coeff_monomial_of_ne
        (fun h' => h ((Subtype.ext h' : e.1 = f) ▸ e.2)) _
  have hli : LinearIndependent E.total.homologyZero v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    choose c hc using fun e => hsurj (a e)
    simp only [hc] at ha ⊢
    rw [hsum, toHomologyModule_eq_zero_iff, E.mem_boundaries_iff_coeff hval] at ha
    intro e
    have h := ha e.1
    rw [hcoeff, dif_pos e.2, e.2, sub_self] at h
    obtain ⟨w, hw, hdw⟩ := h
    rw [zeroCycleClass_eq_zero_iff_mem]
    exact ⟨E.incl.hom.toAlgHom w, E.incl.hom.map_mem (by simpa using hw),
      (E.incl.hom.map_d w).symm.trans (congrArg _ hdw)⟩
  refine ⟨Module.Basis.mk hli fun x _ => ?_, fun e => Module.Basis.mk_apply hli _ e⟩
  rw [Submodule.mem_span_range_iff_exists_fun]
  obtain ⟨⟨p, hp⟩, rfl⟩ := toHomologyModule_surjective n x
  have hz : ∀ e : {e : FreeExtension.Exponent E.degree //
      (FreeExtension.weight E.degree e.1 : ℤ) = n},
      FreeExtension.coeff e.1 p ∈ homogeneousCycles C 0 := fun e => by
    have := E.coeff_mem_cycles_of_val_eq_zero hval hp e.1
    rwa [e.2, sub_self] at this
  refine ⟨fun e => zeroCycleClass E.total (zeroCyclesMap E.incl ⟨_, hz e⟩), ?_⟩
  rw [hsum fun e => ⟨_, hz e⟩, ← sub_eq_zero, ← map_sub, toHomologyModule_eq_zero_iff]
  refine (E.mem_boundaries_iff_coeff hval).2 fun f => ?_
  show FreeExtension.coeff f (term (fun e => ⟨_, hz e⟩) - p) ∈ _
  rw [show FreeExtension.coeff f (term (fun e => ⟨_, hz e⟩) - p) = _ from
    map_sub (FreeExtension.coeff f) _ _, hcoeff]
  split_ifs with h
  · rw [sub_self]
    exact zero_mem _
  · rw [zero_sub]
    exact neg_mem (hC _ (by omega) (E.coeff_mem_cycles_of_val_eq_zero hval hp f))

omit [Fintype E.Index] in
/-- The class of a product of cycles is the product of their classes. -/
theorem exists_homologyClass_list_prod (l : List E.Index) (hd : ∀ i, E.total.obj.d (E.gen i) = 0) :
    ∃ h : (l.map fun i => E.gen i).prod ∈ E.total.obj.cycles,
      RingCon.mkₐ k E.total.obj.homologyIdeal.ringCon ⟨(l.map fun i => E.gen i).prod, h⟩ =
        (l.map fun i => homologyClass E.total (E.degree i : ℤ) ⟨E.gen i, E.gen_mem i, hd i⟩).prod := by
  let g : E.Index → E.total.obj.cycles := fun i =>
    ⟨E.gen i, mem_cycles_of_homogeneous (q := (E.degree i : ℤ)) ⟨E.gen_mem i, hd i⟩⟩
  have h : ((l.map g).prod : E.total.obj.carrier) = (l.map fun i => E.gen i).prod := by
    rw [show ((l.map g).prod : E.total.obj.carrier) = E.total.obj.cycles.val (l.map g).prod
      from rfl, map_list_prod, List.map_map]
    rfl
  refine ⟨h ▸ (l.map g).prod.2, ?_⟩
  rw [show (⟨(l.map fun i => E.gen i).prod, h ▸ (l.map g).prod.2⟩ : E.total.obj.cycles) =
    (l.map g).prod from Subtype.ext h.symm, map_list_prod, List.map_map]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
include hval hC hdeg in
/-- **The exterior algebra.** The homology vanishes outside the degrees up to the number `d` of
cells, is free of finite rank in each degree, and for some basis of degree one the product is a
basis of degree `d`. -/
theorem exists_exterior_basis {d : ℕ} (hd : Fintype.card E.Index = d) :
    (∀ n : ℤ, n < 0 ∨ (d : ℤ) < n → Subsingleton (E.total.homologyModule n)) ∧
    (∀ n : ℤ, Module.Free E.total.homologyZero (E.total.homologyModule n) ∧
      Module.Finite E.total.homologyZero (E.total.homologyModule n)) ∧
    ∃ e : Module.Basis (Fin d) E.total.homologyZero (E.total.homologyModule 1),
    ∃ t : Module.Basis Unit E.total.homologyZero (E.total.homologyModule d),
      (t () : E.total.obj.homology) = (List.ofFn fun i => (e i : E.total.obj.homology)).prod := by
  classical
  have : Finite (FreeExtension.Exponent E.degree) :=
    Finite.of_injective _ (E.support_injective hdeg)
  choose b hb using fun n => E.exists_basis_monomials hval hC hdeg n
  refine ⟨fun n hn => ?_, fun n => ⟨.of_basis (b n), .of_basis (b n)⟩, ?_⟩
  · have : IsEmpty {e : FreeExtension.Exponent E.degree //
        (FreeExtension.weight E.degree e.1 : ℤ) = n} := ⟨fun ⟨e, he⟩ => by
      have := E.weight_eq_card_support hdeg e
      have : e.1.support.card ≤ d := hd ▸ Finset.card_le_univ _
      omega⟩
    exact (b n).repr.toEquiv.subsingleton
  -- the cells in their order, and their monomials
  let l : List E.Index := (Finset.univ : Finset E.Index).sort (· ≤ ·)
  have hlen : l.length = d := (Finset.length_sort _).trans hd
  let ε : Fin d ≃ E.Index := (finCongr hlen.symm).trans
    (List.Nodup.getEquivOfForallMemList l (Finset.sort_nodup _ _)
      fun i => (Finset.mem_sort _).2 (Finset.mem_univ i))
  have hw1 : ∀ i : E.Index,
      (FreeExtension.weight E.degree (E.setExponent {i}).1 : ℤ) = 1 := fun i => by
    rw [E.weight_eq_card_support hdeg, support_setExponent, Finset.card_singleton, Nat.cast_one]
  let ι₁ : E.Index ≃ {e : FreeExtension.Exponent E.degree //
      (FreeExtension.weight E.degree e.1 : ℤ) = 1} := Equiv.ofBijective
    (fun i => ⟨E.setExponent {i}, hw1 i⟩) ⟨fun i j h => by
      have := congrArg (fun e : {e : FreeExtension.Exponent E.degree //
        (FreeExtension.weight E.degree e.1 : ℤ) = 1} => e.1.1.support) h
      simpa [support_setExponent] using this, fun ⟨e, he⟩ => by
      rw [E.weight_eq_card_support hdeg, Nat.cast_eq_one, Finset.card_eq_one] at he
      obtain ⟨i, hi⟩ := he
      exact ⟨i, Subtype.ext (E.support_injective hdeg
        ((E.support_setExponent {i}).trans hi.symm))⟩⟩
  have hwd : (FreeExtension.weight E.degree (E.setExponent Finset.univ).1 : ℤ) = d := by
    rw [E.weight_eq_card_support hdeg, support_setExponent, Finset.card_univ, hd]
  let _ : Unique {e : FreeExtension.Exponent E.degree //
      (FreeExtension.weight E.degree e.1 : ℤ) = d} :=
    { default := ⟨E.setExponent Finset.univ, hwd⟩
      uniq := fun ⟨e, he⟩ => Subtype.ext (E.support_injective hdeg (by
        rw [E.weight_eq_card_support hdeg, Nat.cast_inj, ← hd] at he
        exact (Finset.eq_univ_of_card _ he).trans (E.support_setExponent _).symm)) }
  refine ⟨(b 1).reindex (ι₁.symm.trans ε.symm),
    (b d).reindex (Equiv.ofUnique _ Unit), ?_⟩
  rw [Module.Basis.reindex_apply, hb, Subsingleton.elim ((Equiv.ofUnique _ Unit).symm ())
    (⟨E.setExponent Finset.univ, hwd⟩ : {e : FreeExtension.Exponent E.degree //
      (FreeExtension.weight E.degree e.1 : ℤ) = d})]
  have hgen : ∀ i, E.total.obj.d (E.gen i) = 0 := fun i => (E.d_gen i).trans (hval i)
  have hsingle : ∀ i : E.Index, E.monomialElement (E.setExponent {i}).1 = E.gen i := fun i => by
    simp only [setExponent, Finset.sum_singleton]
    rfl
  have hfac : (List.ofFn fun j : Fin d =>
      (((b 1).reindex (ι₁.symm.trans ε.symm)) j : E.total.obj.homology)) =
      l.map fun i => homologyClass E.total (E.degree i : ℤ) ⟨E.gen i, E.gen_mem i, hgen i⟩ := by
    refine List.ext_getElem (by simp [hlen]) fun m h₁ h₂ => ?_
    rw [List.getElem_ofFn, List.getElem_map, Module.Basis.reindex_apply, hb]
    exact congrArg (RingCon.mkₐ k E.total.obj.homologyIdeal.ringCon) (Subtype.ext (hsingle _))
  rw [hfac]
  obtain ⟨hm, hprod⟩ := E.exists_homologyClass_list_prod l hgen
  rw [← hprod]
  refine congrArg (RingCon.mkₐ k E.total.obj.homologyIdeal.ringCon) (Subtype.ext ?_)
  show E.monomialElement (E.setExponent Finset.univ).1 = _
  refine (FreeExtension.orderedMonomial_gen _).symm.trans ?_
  show ((((E.setExponent Finset.univ).1.support).sort (· ≤ ·)).map fun i =>
    E.gen i ^ (E.setExponent Finset.univ).1 i).prod = _
  rw [support_setExponent]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  rw [show (E.setExponent Finset.univ).1 i = 1 by
    simp [setExponent, Finsupp.finsetSum_apply, Finsupp.single_apply], pow_one]

end Discrete

end DerivedGeometry.CellExtension

/-
The polynomials pulled back along composite and along rooted graphs of births and saddles.
-/
import Canon.Lemmas.Combinatorics.SaddleGraph
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Pulling back along graphs of births and saddles

Pulling back along one graph on top of another is pulling back along one and then along the
other.  If every component of a graph has a lower vertex and the graph has as many saddles as
births, it pulls `1` back to `1`: of all the ways to give each saddle one of its ends, exactly one
takes every birth once.  With one saddle more it pulls `1` back to a linear form that is not zero.

## Main results

* `SaddleGraph.pullback_comp`, `SaddleGraph.pullback_ofMap`, `SaddleGraph.euler_comp`;
* `SaddleGraph.pullback_one_of_isRooted`, `SaddleGraph.exists_pullback_one_eq_sum`.
-/

noncomputable section

open MvPolynomial Finsupp

namespace SaddleGraph

variable {ι κ μ β β' : Type*}

/-- Every polynomial in two kinds of variables is a sum of products of one in each kind. -/
theorem induction_on_mul {P : MvPolynomial (ι ⊕ β) ℤ → Prop} (p : MvPolynomial (ι ⊕ β) ℤ)
    (hmul : ∀ a b, P (rename Sum.inl a * rename Sum.inr b))
    (hadd : ∀ p q, P p → P q → P (p + q)) : P p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => exact hadd p q hp hq
  | monomial s c =>
    have e : s = mapDomain Sum.inl (sumFinsuppEquivProdFinsupp s).1 +
        mapDomain Sum.inr (sumFinsuppEquivProdFinsupp s).2 := by
      ext (x | x)
      · rw [Finsupp.add_apply, mapDomain_apply Sum.inl_injective,
          mapDomain_of_notMem_range _ _ (by simp), add_zero]
        rfl
      · rw [Finsupp.add_apply, mapDomain_apply Sum.inr_injective,
          mapDomain_of_notMem_range _ _ (by simp), zero_add]
        rfl
    have h := hmul (monomial (sumFinsuppEquivProdFinsupp s).1 c)
      (monomial (sumFinsuppEquivProdFinsupp s).2 1)
    rw [rename_monomial, rename_monomial, monomial_mul, mul_one, ← e] at h
    exact h

section coeff

variable [Fintype β] [Fintype β']

/-- The coefficient of the product of all the variables in a product of the two kinds. -/
theorem coeff_one_rename_mul (a : MvPolynomial β ℤ) (b : MvPolynomial β' ℤ) :
    coeff (Finsupp.equivFunOnFinite.symm 1) (rename Sum.inl a * rename Sum.inr b) =
      coeff (Finsupp.equivFunOnFinite.symm 1) a * coeff (Finsupp.equivFunOnFinite.symm 1) b := by
  induction a using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, coeff_add, hp, hq]
  | monomial s c =>
    induction b using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, mul_add, coeff_add, hp, hq]
    | monomial t d =>
      classical
      have hst : (mapDomain (Sum.inl : β → β ⊕ β') s + mapDomain Sum.inr t =
          Finsupp.equivFunOnFinite.symm 1) ↔
            s = Finsupp.equivFunOnFinite.symm 1 ∧ t = Finsupp.equivFunOnFinite.symm 1 := by
        constructor
        · intro h
          constructor <;> ext x
          · simpa [mapDomain_apply Sum.inl_injective, mapDomain_of_notMem_range] using
              DFunLike.congr_fun h (Sum.inl x)
          · simpa [mapDomain_apply Sum.inr_injective, mapDomain_of_notMem_range] using
              DFunLike.congr_fun h (Sum.inr x)
        · rintro ⟨rfl, rfl⟩
          ext (x | x) <;>
            simp [mapDomain_apply Sum.inl_injective, mapDomain_apply Sum.inr_injective,
              mapDomain_of_notMem_range]
      rw [rename_monomial, rename_monomial, monomial_mul, coeff_monomial, coeff_monomial,
        coeff_monomial]
      by_cases hs : s = Finsupp.equivFunOnFinite.symm 1 <;>
        by_cases ht : t = Finsupp.equivFunOnFinite.symm 1
      · rw [if_pos (hst.2 ⟨hs, ht⟩), if_pos hs, if_pos ht]
      all_goals rw [if_neg fun h => by simp_all [hst.1 h]]; simp [hs, ht]

/-- The coefficient of the births is additive. -/
theorem bornCoeff_add (p q : MvPolynomial (ι ⊕ β) ℤ) :
    bornCoeff ι β (p + q) = bornCoeff ι β p + bornCoeff ι β q := by
  simp [bornCoeff]

/-- The coefficient of the product of the births in a product of the two kinds of variables. -/
theorem bornCoeff_rename_mul (a : MvPolynomial ι ℤ) (b : MvPolynomial β ℤ) :
    bornCoeff ι β (rename Sum.inl a * rename Sum.inr b) =
      a * C (coeff (Finsupp.equivFunOnFinite.symm 1) b) := by
  have hl := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inl (R := ℤ) (S₁ := β) (S₂ := ι)) b
  have hr := AlgHom.congr_fun (sumAlgEquiv_comp_rename_inr (R := ℤ) (S₁ := β) (S₂ := ι)) a
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IsScalarTower.coe_toAlgHom',
    algebraMap_eq] at hl hr
  rw [bornCoeff, map_mul, rename_rename, rename_rename,
    show Sum.swap ∘ (Sum.inl : ι → ι ⊕ β) = Sum.inr from rfl,
    show Sum.swap ∘ (Sum.inr : β → ι ⊕ β) = Sum.inl from rfl, map_mul, hl, hr, coeff_C_mul]
  congr 1

/-- Pulling back along composite graphs, before the roots are put in. -/
theorem bornCoeff_rename_comp (r : κ → ι ⊕ β) (P : MvPolynomial (ι ⊕ β) ℤ)
    (Q : MvPolynomial (κ ⊕ β') ℤ) :
    bornCoeff ι (β ⊕ β') (rename (Sum.map id Sum.inl) P *
        rename (Sum.elim (Sum.map id Sum.inl ∘ r) (Sum.inr ∘ Sum.inr)) Q) =
      bornCoeff ι β (P * rename r (bornCoeff κ β' Q)) := by
  induction Q using induction_on_mul with
  | hadd p q hp hq => simp only [map_add, mul_add, bornCoeff_add, hp, hq]
  | hmul a b =>
    rw [bornCoeff_rename_mul, map_mul, map_mul, rename_C, rename_rename, rename_rename,
      Sum.elim_comp_inl, Sum.elim_comp_inr, ← rename_rename r, ← mul_assoc, ← map_mul,
      ← mul_assoc]
    generalize P * rename r a = R
    induction R using induction_on_mul with
    | hadd p q hp hq => simp only [map_add, add_mul, bornCoeff_add, hp, hq]
    | hmul a' b' =>
      rw [map_mul, rename_rename, rename_rename, mul_assoc, mul_assoc,
        show C (σ := ι ⊕ β) (coeff (Finsupp.equivFunOnFinite.symm 1) b) =
          rename Sum.inr (C (coeff (Finsupp.equivFunOnFinite.symm 1) b)) from (rename_C _ _).symm,
        ← map_mul, bornCoeff_rename_mul, mul_comm b', coeff_C_mul]
      have e : rename (Sum.map id Sum.inl ∘ Sum.inr) b' * rename (Sum.inr ∘ Sum.inr) b =
          rename (Sum.inr : β ⊕ β' → ι ⊕ (β ⊕ β')) (rename Sum.inl b' * rename Sum.inr b) := by
        rw [map_mul, rename_rename, rename_rename]
        rfl
      rw [e, show Sum.map id Sum.inl ∘ (Sum.inl : ι → ι ⊕ β) =
          (Sum.inl : ι → ι ⊕ (β ⊕ β')) from rfl,
        bornCoeff_rename_mul, coeff_one_rename_mul, mul_comm (coeff _ b')]

omit [Fintype β] [Fintype β'] in
/-- The coefficients of a product of the two kinds of variables. -/
theorem coeff_rename_inl_mul_rename_inr (a : MvPolynomial ι ℤ) (b : MvPolynomial β ℤ)
    (t : ι →₀ ℕ) (s : β →₀ ℕ) :
    coeff (mapDomain Sum.inl t + mapDomain Sum.inr s) (rename Sum.inl a * rename Sum.inr b) =
      coeff t a * coeff s b := by
  classical
  induction a using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, coeff_add, hp, hq]
  | monomial t' c =>
    induction b using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, mul_add, coeff_add, hp, hq]
    | monomial s' d =>
      have hiff : (mapDomain (Sum.inl : ι → ι ⊕ β) t' + mapDomain Sum.inr s' =
          mapDomain Sum.inl t + mapDomain Sum.inr s) ↔ t' = t ∧ s' = s := by
        refine ⟨fun h => ⟨Finsupp.ext fun x => ?_, Finsupp.ext fun x => ?_⟩,
          fun ⟨h₁, h₂⟩ => by rw [h₁, h₂]⟩
        · simpa [mapDomain_apply Sum.inl_injective, mapDomain_of_notMem_range] using
            DFunLike.congr_fun h (Sum.inl x)
        · simpa [mapDomain_apply Sum.inr_injective, mapDomain_of_notMem_range] using
            DFunLike.congr_fun h (Sum.inr x)
      rw [rename_monomial, rename_monomial, monomial_mul, coeff_monomial, coeff_monomial,
        coeff_monomial, ite_mul, mul_ite, mul_zero, zero_mul, ← ite_and]
      exact if_congr hiff rfl rfl

end coeff

/-- **Pulling back along one graph on top of another.** -/
theorem pullback_comp (g : SaddleGraph ι κ) (g' : SaddleGraph κ μ) (q : MvPolynomial μ ℤ) :
    (g.comp g').pullback q = g.pullback (g'.pullback q) := by
  let σ := Sum.elim (Sum.map id (Sum.inl (β := g'.born)) ∘ g.root) (Sum.inr ∘ Sum.inr)
  have hp : (g.comp g').poly = rename (Sum.map id Sum.inl) g.poly * rename σ g'.poly := by
    simp only [poly, comp, Multiset.map_add, map_multiset_prod, Multiset.map_map,
      Function.comp_def, map_add, rename_X, σ]
    exact Multiset.prod_add _ _
  change bornCoeff ι (g.born ⊕ g'.born) _ = _
  rw [pullback, pullback, ← bornCoeff_rename_comp, map_mul, rename_rename]
  exact congrArg (bornCoeff ι (g.born ⊕ g'.born))
    ((congrArg (· * rename (σ ∘ g'.root) q) hp).trans (mul_assoc _ _ _))

/-- A graph without births and saddles renames the variables. -/
theorem pullback_ofMap (e : κ → ι) (q : MvPolynomial κ ℤ) :
    (ofMap e).pullback q = rename e q := by
  have h := bornCoeff_rename_mul (β := Empty) (rename e q) 1
  rw [map_one, mul_one, rename_rename] at h
  rw [coeff_one, if_pos (Subsingleton.elim _ _), map_one, mul_one] at h
  exact (congrArg (bornCoeff ι Empty) (one_mul (rename (Sum.inl ∘ e) q))).trans h

/-- The Euler characteristics of stacked graphs add. -/
theorem euler_comp (g : SaddleGraph ι κ) (g' : SaddleGraph κ μ) :
    (g.comp g').euler = g.euler + g'.euler := by
  show ((Fintype.card (g.born ⊕ g'.born) : ℕ) : ℤ) - _ = _
  rw [Fintype.card_sum]
  simp [euler, comp]
  exact add_sub_add_comm _ _ _ _

section rooted

variable {V : Type*}

/-- The births `B` of a family `E` of saddles are rooted: each is joined to a vertex outside. -/
private def EndsRooted (B : Finset V) (E : Multiset (V × V)) : Prop :=
  ∀ x, ∃ y ∉ B, Relation.EqvGen (fun v w => (v, w) ∈ E) x y

open scoped Classical in
/-- Rooted ends, with a birth, have a saddle from a birth to a vertex that is not one, and are
rooted without the two. -/
private theorem EndsRooted.exists_leaf {B : Finset V} {E : Multiset (V × V)}
    (hB : EndsRooted B E) (hne : B.Nonempty) :
    ∃ e E' v i, E = e ::ₘ E' ∧ v ∈ B ∧ i ∉ B ∧ X (R := ℤ) e.1 + X e.2 = X v + X i ∧
      EndsRooted (B.erase v) E' := by
  -- some saddle joins a birth to a vertex that is not one, or every birth would be closed off
  obtain ⟨e, he, hcase⟩ : ∃ e ∈ E, (e.1 ∈ B ∧ e.2 ∉ B) ∨ (e.1 ∉ B ∧ e.2 ∈ B) := by
    by_contra hc
    push Not at hc
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, hxy⟩ := hB x
    suffices x ∈ B ↔ y ∈ B from hy (this.1 hx)
    clear hy hx
    induction hxy with
    | rel v w h => exact ⟨fun hv => (hc _ h).1 hv, fun hw => by_contra fun hv => (hc _ h).2 hv hw⟩
    | refl v => rfl
    | symm v w _ ih => exact ih.symm
    | trans v w u _ _ ih ih' => exact ih.trans ih'
  obtain ⟨E', rfl⟩ := Multiset.exists_cons_of_mem he
  obtain ⟨v, i, hv, hi, hends⟩ : ∃ v i, v ∈ B ∧ i ∉ B ∧
      ((e.1 = v ∧ e.2 = i) ∨ (e.1 = i ∧ e.2 = v)) := by
    rcases hcase with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨_, _, h₁, h₂, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, h₂, h₁, .inr ⟨rfl, rfl⟩⟩
  have hB' : EndsRooted (B.erase v) E' := by
    intro x
    let Good := fun x => ∃ y ∉ B.erase v, Relation.EqvGen (fun a b => (a, b) ∈ E') x y
    obtain ⟨y, hy, hxy⟩ := hB x
    suffices Good x ↔ Good y from
      this.2 ⟨y, fun h => hy (Finset.mem_of_mem_erase h), .refl y⟩
    clear hy
    induction hxy with
    | rel a b hab =>
      rcases Multiset.mem_cons.1 hab with rfl | hab
      · have hgood : ∀ z, z = v ∨ z = i → Good z := fun z hz => ⟨z, by
          rcases hz with rfl | rfl <;> simp [hi], .refl z⟩
        rcases hends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact iff_of_true (hgood _ (.inl h₁)) (hgood _ (.inr h₂))
        · exact iff_of_true (hgood _ (.inr h₁)) (hgood _ (.inl h₂))
      · exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, .trans _ _ _ (.symm _ _ (.rel _ _ hab)) h⟩,
          fun ⟨y, hy, h⟩ => ⟨y, hy, .trans _ _ _ (.rel _ _ hab) h⟩⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  refine ⟨e, E', v, i, rfl, hv, hi, ?_, hB'⟩
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact add_comm _ _

open scoped Classical in
/-- For rooted ends exactly one choice of an end at each saddle takes every birth once. -/
private theorem coeff_prod_of_endsRooted (E : Multiset (V × V)) :
    ∀ B : Finset V, EndsRooted B E → B.card ≤ Multiset.card E ∧
      (B.card = Multiset.card E →
        coeff (∑ b ∈ B, single b 1) (E.map fun e => X (R := ℤ) e.1 + X e.2).prod = 1) := by
  induction h : Multiset.card E generalizing E with
  | zero =>
    intro B hB
    obtain rfl := Multiset.card_eq_zero.1 h
    obtain rfl : B = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨y, hy, hxy⟩ := hB x
      have : x = y := by
        clear hy hx
        induction hxy with
        | rel v w h => simp at h
        | refl v => rfl
        | symm v w _ ih => exact ih.symm
        | trans v w u _ _ ih ih' => exact ih.trans ih'
      exact hy (this ▸ hx)
    simp
  | succ n ih =>
    intro B hB
    rcases B.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Nat.zero_le _, fun hc => absurd hc (by simp)⟩
    obtain ⟨e, E', v, i, rfl, hv, hi, hX, hB'⟩ := hB.exists_leaf hne
    rw [Multiset.card_cons, Nat.add_right_cancel_iff] at h
    obtain ⟨hle, heq⟩ := ih E' h (B.erase v) hB'
    rw [Finset.card_erase_of_mem hv] at hle heq
    refine ⟨by omega, fun hc => ?_⟩
    have hsum : ∑ b ∈ B, single b 1 = single v 1 + ∑ b ∈ B.erase v, single b (1 : ℕ) :=
      (Finset.add_sum_erase _ _ hv).symm
    rw [Multiset.map_cons, Multiset.prod_cons, hX, add_mul, coeff_add, hsum, coeff_X_mul,
      heq (by omega), coeff_X_mul', if_neg, add_zero]
    intro his
    refine hi (by_contra fun hiB => ?_)
    rw [← hsum, Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at his
    exact his (Finset.sum_eq_zero fun b hb => single_eq_of_ne (fun h => hiB (h ▸ hb)))

/-- No coefficient of a product of sums of two variables is negative. -/
private theorem coeff_prod_nonneg (E : Multiset (V × V)) :
    ∀ s, 0 ≤ coeff s (E.map fun e => X (R := ℤ) e.1 + X e.2).prod := by
  classical
  induction E using Multiset.induction_on with
  | empty => intro s; rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]; split_ifs <;> simp
  | cons e E ih =>
    intro s
    rw [Multiset.map_cons, Multiset.prod_cons, add_mul, coeff_add, coeff_X_mul', coeff_X_mul']
    refine add_nonneg ?_ ?_ <;> split_ifs <;> simp [ih]

open scoped Classical in
/-- For rooted ends with one saddle more than births some choice of an end at each saddle takes
every birth once and one other vertex. -/
private theorem exists_coeff_prod_pos (E : Multiset (V × V)) :
    ∀ B : Finset V, EndsRooted B E → Multiset.card E = B.card + 1 → ∃ j ∉ B,
      0 < coeff (single j 1 + ∑ b ∈ B, single b 1)
        (E.map fun e => X (R := ℤ) e.1 + X e.2).prod := by
  induction h : Multiset.card E generalizing E with
  | zero => intro B _ hc; omega
  | succ n ih =>
    intro B hB hc
    rcases B.eq_empty_or_nonempty with rfl | hne
    · obtain rfl : n = 0 := by simpa using hc
      obtain ⟨e, rfl⟩ := Multiset.card_eq_one.1 h
      refine ⟨e.1, Finset.notMem_empty _, ?_⟩
      rw [Finset.sum_empty, add_zero, Multiset.map_singleton, Multiset.prod_singleton, coeff_add,
        coeff_X, coeff_X, if_pos rfl]
      split_ifs <;> norm_num
    obtain ⟨e, E', v, i, rfl, hv, hi, hX, hB'⟩ := hB.exists_leaf hne
    rw [Multiset.card_cons, Nat.add_right_cancel_iff] at h
    obtain ⟨j, hj, hpos⟩ := ih E' h (B.erase v) hB'
      (by rw [Finset.card_erase_of_mem hv]; have := Finset.card_pos.2 hne; omega)
    have hsum : ∑ b ∈ B, single b 1 = single v 1 + ∑ b ∈ B.erase v, single b (1 : ℕ) :=
      (Finset.add_sum_erase _ _ hv).symm
    rw [Multiset.map_cons, Multiset.prod_cons, hX]
    by_cases hjB : j ∈ B
    · -- then `j` is the birth: the saddle takes its other end
      obtain rfl : j = v := by_contra fun hne => hj (Finset.mem_erase.2 ⟨hne, hjB⟩)
      refine ⟨i, hi, ?_⟩
      rw [add_mul, coeff_add, hsum, coeff_X_mul (p := _) _ i]
      refine add_pos_of_nonneg_of_pos ?_ hpos
      rw [coeff_X_mul']
      split_ifs <;> simp [coeff_prod_nonneg]
    · refine ⟨j, hjB, ?_⟩
      rw [add_mul, coeff_add, hsum, add_left_comm, coeff_X_mul]
      refine add_pos_of_pos_of_nonneg hpos ?_
      rw [coeff_X_mul']
      split_ifs <;> simp [coeff_prod_nonneg]

/-- The product of the sums at the saddles is homogeneous of their number. -/
private theorem isHomogeneous_prod_X_add_X (E : Multiset (V × V)) :
    (Multiset.map (fun e : V × V => X (R := ℤ) e.1 + X e.2) E).prod.IsHomogeneous
      (Multiset.card E) := by
  induction E using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero]
    exact isHomogeneous_one _ _
  | cons e E ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm (Multiset.card E)]
    exact IsHomogeneous.mul (IsHomogeneous.add (isHomogeneous_X ℤ e.1) (isHomogeneous_X ℤ e.2)) ih

section born

variable [Fintype β]

/-- The coefficients of the coefficient of the product of the births. -/
theorem coeff_bornCoeff (t : ι →₀ ℕ) (p : MvPolynomial (ι ⊕ β) ℤ) :
    coeff t (bornCoeff ι β p) =
      coeff (mapDomain Sum.inl t + mapDomain Sum.inr (Finsupp.equivFunOnFinite.symm 1)) p := by
  induction p using induction_on_mul with
  | hadd p q hp hq => rw [bornCoeff_add, coeff_add, coeff_add, hp, hq]
  | hmul a b => rw [bornCoeff_rename_mul, mul_comm a, coeff_C_mul, mul_comm _ (coeff t a), coeff_rename_inl_mul_rename_inr]

/-- The coefficient of the product of the births of a form is a form of lower degree. -/
theorem isHomogeneous_bornCoeff {n : ℕ} {p : MvPolynomial (ι ⊕ β) ℤ}
    (hp : p.IsHomogeneous (n + Fintype.card β)) : (bornCoeff ι β p).IsHomogeneous n := by
  intro t ht
  rw [coeff_bornCoeff] at ht
  have h : (mapDomain Sum.inl t + mapDomain Sum.inr (Finsupp.equivFunOnFinite.symm 1) :
      ι ⊕ β →₀ ℕ).degree = n + Fintype.card β := by
    simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hp ht
  rw [map_add, degree_mapDomain, degree_mapDomain,
    show (Finsupp.equivFunOnFinite.symm 1 : β →₀ ℕ).degree = Fintype.card β by
      simp [Finsupp.degree_eq_sum]] at h
  simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using (Nat.add_right_cancel h : t.degree = n)

/-- The exponent of the product of all births. -/
private theorem sum_single_map_inr :
    ∑ b ∈ Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩, single (b : ι ⊕ β) 1 =
      mapDomain Sum.inr (Finsupp.equivFunOnFinite.symm 1) := by
  classical
  ext (x | x) <;> simp [mapDomain_apply Sum.inr_injective, mapDomain_of_notMem_range,
    Finsupp.finsetSum_apply, Finset.sum_map, single_apply]

end born

/-- The births of a rooted graph are rooted ends of its saddles. -/
private theorem endsRooted_born (g : SaddleGraph ι κ) (hr : g.IsRooted) :
    EndsRooted (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) g.edges := by
  rintro (i | b)
  · exact ⟨.inl i, by simp, .refl _⟩
  · obtain ⟨i, hi⟩ := hr b
    exact ⟨.inl i, by simp, .symm _ _ (Quot.eqvGen_exact hi)⟩

/-- **A rooted graph with as many births as saddles pulls `1` back to `1`.** -/
theorem pullback_one_of_isRooted (g : SaddleGraph ι κ) (hr : g.IsRooted) (he : g.euler = 0) :
    g.pullback 1 = 1 := by
  classical
  let B : Finset (ι ⊕ g.born) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hB : EndsRooted B g.edges := endsRooted_born g hr
  have hcard : B.card = Multiset.card g.edges := by
    simp only [B, Finset.card_map, Finset.card_univ]
    have := he
    simp only [euler, sub_eq_zero, Nat.cast_inj] at this
    exact this
  have hone : coeff (∑ b ∈ B, single b 1) g.poly = 1 := (coeff_prod_of_endsRooted _ B hB).2 hcard
  have hhom : g.poly.IsHomogeneous (Fintype.card g.born) := by
    have : Fintype.card g.born = Multiset.card g.edges := by simpa [B] using hcard
    rw [this]
    exact isHomogeneous_prod_X_add_X g.edges
  rw [pullback, map_one, mul_one]
  have h0 := (isHomogeneous_bornCoeff (n := 0) (by simpa using hhom))
  rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h0.totalDegree_le), coeff_bornCoeff,
    mapDomain_zero, zero_add, ← sum_single_map_inr, hone, map_one]

/-- **A rooted graph with one saddle more than births pulls `1` back to a linear form that is
not zero.** -/
theorem exists_pullback_one_eq_sum [Fintype ι] (g : SaddleGraph ι κ) (hr : g.IsRooted)
    (he : g.euler = -1) : ∃ c : ι → ℤ, c ≠ 0 ∧ g.pullback 1 = ∑ i, c i • X i := by
  classical
  let B : Finset (ι ⊕ g.born) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hcard : Multiset.card g.edges = B.card + 1 := by
    simp only [B, Finset.card_map, Finset.card_univ]
    unfold euler at he
    omega
  obtain ⟨j, hj, hpos⟩ := exists_coeff_prod_pos _ B (endsRooted_born g hr) hcard
  obtain ⟨i, rfl⟩ : ∃ i, j = Sum.inl i := by
    rcases j with i | b
    · exact ⟨i, rfl⟩
    · exact absurd (by simp [B]) hj
  have hhom : (bornCoeff ι g.born g.poly).IsHomogeneous 1 := by
    refine isHomogeneous_bornCoeff ?_
    have : Multiset.card g.edges = 1 + Fintype.card g.born := by
      rw [hcard, add_comm, Finset.card_map, Finset.card_univ]
    rw [← this]
    exact isHomogeneous_prod_X_add_X g.edges
  refine ⟨fun i => coeff (single i 1) (bornCoeff ι g.born g.poly), fun h => hpos.ne' ?_, ?_⟩
  · have := congrFun h i
    rw [coeff_bornCoeff, mapDomain_single, ← sum_single_map_inr] at this
    exact this
  · rw [pullback, map_one, mul_one]
    ext s
    simp only [coeff_sum, coeff_smul, coeff_X, smul_eq_mul]
    by_cases hs : ∃ i, single i 1 = s
    · obtain ⟨i, rfl⟩ := hs
      simp [single_left_inj]
    · push Not at hs
      rw [Finset.sum_eq_zero fun i _ => by rw [if_neg (hs i), mul_zero]]
      by_contra hne
      have hd : s.degree = 1 := by
        simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hhom hne
      obtain ⟨i, hi⟩ := (Finsupp.sum_eq_one_iff s).1 hd
      exact hs i hi.symm

end rooted

end SaddleGraph

end

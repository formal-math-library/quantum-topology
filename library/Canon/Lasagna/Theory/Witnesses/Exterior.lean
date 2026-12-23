/-
A lasagna algebra in which odd labels have products that are not zero.
-/
import Canon.Lasagna.Theory

/-!
# The exterior lasagna algebra

For `N = 1` the module of every link is the exterior algebra on two generators `a` and `b` of
bidegrees `(1, 0)` and `(1, 1)`, and a diagram multiplies its labels in the order of its balls.

A monomial is determined by its bidegree `p`: it contains `b` if `p.2 = 1` and `a` if
`p.1 - p.2 = 1`.

## Main definitions

* `Lasagna.Exterior.piece R p`: the part of bidegree `p` of the exterior algebra.
* `Lasagna.Exterior.theory R`: the lasagna algebra.
-/

open scoped DirectSum Manifold

noncomputable section

namespace Lasagna.Exterior

/-- The bidegrees of the monomials `1`, `a`, `b` and `ab`. -/
def IsMonomial (p : ℤ × ℤ) : Prop :=
  (0 ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1

variable (R : Type) [CommRing R]

/-- The part of bidegree `p` of the exterior algebra: the multiples of the monomial. -/
def piece (p : ℤ × ℤ) : Submodule R R where
  carrier := {x | IsMonomial p ∨ x = 0}
  zero_mem' := Or.inr rfl
  add_mem' := by
    rintro x y (h | rfl) (h' | rfl)
    exacts [Or.inl h, Or.inl h, Or.inl h', Or.inr (add_zero 0)]
  smul_mem' := by
    rintro c x (h | rfl)
    exacts [Or.inl h, Or.inr (smul_zero c)]

variable {R}

theorem of_eq_of {p q : ℤ × ℤ} {x : piece R p} {y : piece R q} (h : x.1 = y.1)
    (hpq : y.1 ≠ 0 → p = q) :
    DirectSum.of (fun p => ↥(piece R p)) p x = DirectSum.of (fun p => ↥(piece R p)) q y := by
  by_cases hy : y.1 = 0
  · obtain rfl : x = 0 := Subtype.ext (h.trans hy)
    obtain rfl : y = 0 := Subtype.ext hy
    rw [map_zero, map_zero]
  · obtain rfl := hpq hy
    obtain rfl := Subtype.ext h
    rfl

theorem eq_of_of_eq {p q : ℤ × ℤ} {x : piece R p} {y : piece R q}
    (h : DirectSum.of (fun p => ↥(piece R p)) p x = DirectSum.of (fun p => ↥(piece R p)) q y) :
    x.1 = y.1 ∧ (y.1 ≠ 0 → p = q) := by
  rcases eq_or_ne p q with rfl | hpq
  · exact ⟨congrArg Subtype.val (DirectSum.of_injective (β := fun p => ↥(piece R p)) _ h),
      fun _ => rfl⟩
  · have hx := congrArg (fun z : ⨁ p, piece R p => (z p).1) h
    have hy := congrArg (fun z : ⨁ p, piece R p => (z q).1) h
    simp only [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hpq,
      DirectSum.of_eq_of_ne _ _ _ hpq.symm, ZeroMemClass.coe_zero] at hx hy
    exact ⟨hx.trans hy, fun h0 => absurd hy.symm h0⟩

/-! ### Signs -/

/-- The sign of a product of two monomials: each `a` of the second passes each `b` of the first. -/
def pairSign (p q : ℤ × ℤ) : ℤˣ := (-1) ^ (p.2 * (q.1 - q.2))

/-- The sign of the product of monomials of bidegrees `d`, in their order. -/
def orderSign {ι : Type} [Fintype ι] [LinearOrder ι] (d : ι → ℤ × ℤ) : ℤˣ :=
  ∏ i, ∏ j, if i < j then pairSign (d i) (d j) else 1

/-- Exchanging two monomials without a common generator costs the sign of their degrees. -/
theorem pairSign_swap {p q : ℤ × ℤ} (ha : (p.1 - p.2) * (q.1 - q.2) = 0) (hb : p.2 * q.2 = 0) :
    pairSign q p = (-1) ^ (p.1 * q.1) * pairSign p q := by
  have e : p.1 * q.1 + p.2 * (q.1 - q.2) =
      q.2 * (p.1 - p.2) + (p.2 * (q.1 - q.2) + p.2 * (q.1 - q.2)) := by
    linear_combination ha + hb
  rw [pairSign, pairSign, ← zpow_add, e, zpow_add, Even.neg_one_zpow ⟨_, rfl⟩, mul_one]

variable {ι : Type} [Fintype ι]

theorem pairSign_sum (d : ι → ℤ × ℤ) (q : ℤ × ℤ) :
    pairSign (∑ i, d i) q = ∏ i, pairSign (d i) q := by
  classical
  have key : ∀ s : Finset ι, pairSign (∑ i ∈ s, d i) q = ∏ i ∈ s, pairSign (d i) q := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [pairSign]
    | insert i s hi h =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← h, pairSign, Prod.snd_add, add_mul,
        zpow_add]
      rfl
  exact key _

/-- Renumbering monomials without common generators costs the Koszul sign. -/
theorem orderSign_comp {ι' : Type} [Fintype ι'] [LinearOrder ι] [LinearOrder ι'] (e : ι ≃ ι')
    (d : ι' → ℤ × ℤ) (h : ∀ i j, i ≠ j →
      (((d i).1 - (d i).2) * ((d j).1 - (d j).2) = 0 ∧ (d i).2 * (d j).2 = 0)) :
    orderSign d = koszulSign e (fun i => d (e i)) * orderSign fun i => d (e i) := by
  have h1 : orderSign d = ∏ i, ∏ j, if e i < e j then pairSign (d (e i)) (d (e j)) else 1 :=
    (e.prod_comp _).symm.trans (Finset.prod_congr rfl fun i _ => (e.prod_comp _).symm)
  have h2 : ∀ i j, (if e i < e j then pairSign (d (e i)) (d (e j)) else 1) =
      (if i < j ∧ e i < e j then pairSign (d (e i)) (d (e j)) else 1) *
        if j < i ∧ e i < e j then pairSign (d (e i)) (d (e j)) else 1 := fun i j => by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, hij.asymm]
    · simp
    · simp [hij, hij.asymm]
  rw [h1, koszulSign, orderSign]
  simp only [h2, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j => if j < i ∧ e i < e j then _ else _)]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rcases lt_or_gt_of_ne (e.injective.ne hij.ne) with he | he
    · simp [hij, he, he.asymm]
    · obtain ⟨ha, hb⟩ := h (e i) (e j) (e.injective.ne hij.ne)
      simp [hij, he, he.asymm, pairSign_swap ha hb]
  · simp [hij]

section order

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂]

theorem orderSign_sum (d₁ : ι₁ → ℤ × ℤ) (d₂ : ι₂ → ℤ × ℤ) :
    letI := sumOrder ι₁ ι₂
    letI := optionOrder ι₂
    orderSign (Sum.elim d₁ d₂) =
      orderSign d₁ * orderSign fun i : Option ι₂ => i.elim (∑ i, d₁ i) d₂ := by
  let lt₁ : LT (ι₁ ⊕ ι₂) := (sumOrder ι₁ ι₂).toLT
  let lt₂ : LT (Option ι₂) := (optionOrder ι₂).toLT
  have a1 : ∀ i j : ι₁, lt₁.lt (.inl i) (.inl j) ↔ i < j := fun _ _ => Sum.Lex.inl_lt_inl_iff
  have a2 : ∀ i j : ι₂, lt₁.lt (.inr i) (.inr j) ↔ i < j := fun _ _ => Sum.Lex.inr_lt_inr_iff
  have a3 : ∀ (i : ι₁) (j : ι₂), lt₁.lt (.inl i) (.inr j) := Sum.Lex.inl_lt_inr
  have a4 : ∀ (i : ι₁) (j : ι₂), ¬ lt₁.lt (.inr j) (.inl i) := fun _ _ => Sum.Lex.not_inr_lt_inl
  have b1 : ∀ i j : ι₂, lt₂.lt (some i) (some j) ↔ i < j := fun _ _ => WithBot.coe_lt_coe
  have b2 : ∀ j : ι₂, lt₂.lt none (some j) := WithBot.bot_lt_coe
  have b3 : ∀ j : ι₂, ¬ lt₂.lt (some j) none := fun j => WithBot.not_lt_bot _
  simp only [orderSign, Fintype.prod_sum_type, Fintype.prod_option, a1, a2, a3, a4, b1, b2, b3,
    Sum.elim_inl, Sum.elim_inr, Option.elim_none, Option.elim_some, if_true, if_false,
    lt_irrefl, Finset.prod_const_one, one_mul, pairSign_sum, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j => pairSign (d₁ i) (d₂ j)), mul_assoc, one_mul]

end order

/-- In a product that is not zero no two factors have a common generator. -/
theorem disjoint_of_isMonomial {d : ι → ℤ × ℤ} (h : ∀ i, IsMonomial (d i))
    (hs : IsMonomial (∑ i, d i)) {i j : ι} (hij : i ≠ j) :
    ((d i).1 - (d i).2) * ((d j).1 - (d j).2) = 0 ∧ (d i).2 * (d j).2 = 0 := by
  classical
  have key : ∀ f : ι → ℤ, (∀ i, 0 ≤ f i) → ∑ i, f i ≤ 1 → f i * f j = 0 := fun f hf h1 => by
    have h2 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
      fun k _ _ => hf k).trans h1
    rw [Finset.sum_pair hij] at h2
    rcases (hf i).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
    · rw [show f j = 0 by linarith [hf j], mul_zero]
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hs
  rw [Prod.fst_sum, Prod.snd_sum, ← Finset.sum_sub_distrib] at h1
  rw [Prod.snd_sum] at h2
  exact ⟨key _ (fun i => (h i).1.1) h1, key _ (fun i => (h i).2.1) h2⟩

theorem isMonomial_left {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {d₁ : ι₁ → ℤ × ℤ}
    {d₂ : ι₂ → ℤ × ℤ} (h₁ : ∀ i, IsMonomial (d₁ i)) (h₂ : ∀ i, IsMonomial (d₂ i))
    (hs : IsMonomial (∑ i, d₁ i + ∑ i, d₂ i)) : IsMonomial (∑ i, d₁ i) := by
  have k : ∀ {ι : Type} [Fintype ι] (d : ι → ℤ × ℤ), (∀ i, IsMonomial (d i)) →
      0 ≤ (∑ i, d i).1 - (∑ i, d i).2 ∧ 0 ≤ (∑ i, d i).2 := fun d h => by
    rw [Prod.fst_sum, Prod.snd_sum, ← Finset.sum_sub_distrib]
    exact ⟨Finset.sum_nonneg fun i _ => (h i).1.1, Finset.sum_nonneg fun i _ => (h i).2.1⟩
  obtain ⟨⟨-, h1⟩, -, h2⟩ := hs
  obtain ⟨ha, hb⟩ := k d₁ h₁
  obtain ⟨ha', hb'⟩ := k d₂ h₂
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  exact ⟨⟨ha, by linarith⟩, hb, by linarith⟩

/-! ### The lasagna algebra -/

theorem degree_one (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (d : ι → ℤ × ℤ) :
    S.degree 1 d = ∑ i, d i := by
  simp [Surface.degree, Prod.ext_iff]

variable [LinearOrder ι]

open Classical in
/-- The coefficient of the product of the monomials of bidegrees `d`: a sign, or zero if two of them
have a common generator. -/
def coefficient (R : Type) [CommRing R] (d : ι → ℤ × ℤ) : R :=
  if IsMonomial (∑ i, d i) then ((orderSign d : ℤ) : R) else 0

/-- The product in the exterior algebra. -/
def product (d : ι → ℤ × ℤ) (q : ℤ × ℤ) (hq : q = ∑ i, d i) :
    MultilinearMap R (fun i => piece R (d i)) (piece R q) :=
  (coefficient R d • (MultilinearMap.mkPiAlgebra R ι R).compLinearMap
    fun i => (piece R (d i)).subtype).codRestrict _ fun v => by
      by_cases h : IsMonomial q
      · exact Or.inl h
      · right
        simp [coefficient, ← hq, h]

theorem product_apply (d : ι → ℤ × ℤ) (q : ℤ × ℤ) (hq : q = ∑ i, d i) (v : ∀ i, piece R (d i)) :
    (product d q hq v).1 = coefficient R d * ∏ i, (v i).1 :=
  rfl

theorem product_renumber {ι' : Type} [Fintype ι'] [LinearOrder ι'] (e : ι ≃ ι') {d : ι → ℤ × ℤ}
    {d' : ι' → ℤ × ℤ} {q q' : ℤ × ℤ} (hq : q = ∑ i, d i) (hq' : q' = ∑ i, d' i)
    (v : ∀ i, piece R (d i)) (v' : ∀ i, piece R (d' i))
    (h : ∀ i, (v' (e i)).1 = (v i).1 ∧ ((v i).1 ≠ 0 → d' (e i) = d i)) :
    DirectSum.of (fun p => ↥(piece R p)) q' (product d' q' hq' v') =
      (koszulSign e d : ℤ) • DirectSum.of (fun p => ↥(piece R p)) q (product d q hq v) := by
  have hprod : ∏ i, (v' i).1 = ∏ i, (v i).1 :=
    (e.prod_comp fun i => (v' i).1).symm.trans (Finset.prod_congr rfl fun i _ => (h i).1)
  rw [← map_zsmul]
  by_cases hv : ∃ i, (v i).1 = 0
  · obtain ⟨i, hi⟩ := hv
    have h0 := Finset.prod_eq_zero (f := fun i => (v i).1) (Finset.mem_univ i) hi
    have hx : (product d q hq v) = 0 := Subtype.ext (by rw [product_apply, h0, mul_zero]; rfl)
    have hx' : (product d' q' hq' v') = 0 :=
      Subtype.ext (by rw [product_apply, hprod, h0, mul_zero]; rfl)
    rw [hx, hx', smul_zero, map_zero, map_zero]
  · push Not at hv
    obtain rfl : (fun i => d' (e i)) = d := funext fun i => (h i).2 (hv i)
    have hsum : ∑ i, d' (e i) = ∑ i, d' i := e.sum_comp d'
    obtain rfl : q' = q := by rw [hq, hq', hsum]
    congr 1
    refine Subtype.ext ?_
    change coefficient R d' * ∏ i, (v' i).1 =
      (koszulSign e (fun i => d' (e i)) : ℤ) • (coefficient R (fun i => d' (e i)) * ∏ i, (v i).1)
    rw [hprod, ← smul_mul_assoc, coefficient, coefficient, hsum]
    split_ifs with hs
    · have hm : ∀ i, IsMonomial (d' i) := fun i => by
        obtain ⟨i, rfl⟩ := e.surjective i
        exact (v i).2.resolve_right (hv i)
      rw [orderSign_comp e d' fun i j hij => disjoint_of_isMonomial hm hs hij]
      simp
    · rw [smul_zero]

theorem product_comp {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂]
    (d₁ : ι₁ → ℤ × ℤ) (d₂ : ι₂ → ℤ × ℤ) (v₁ : ∀ i, piece R (d₁ i)) (v₂ : ∀ i, piece R (d₂ i)) :
    letI := sumOrder ι₁ ι₂
    letI := optionOrder ι₂
    coefficient R (Sum.elim d₁ d₂) * ((∏ i, (v₁ i).1) * ∏ i, (v₂ i).1) =
      coefficient R (fun i : Option ι₂ => i.elim (∑ i, d₁ i) d₂) *
        ((coefficient R d₁ * ∏ i, (v₁ i).1) * ∏ i, (v₂ i).1) := by
  let _ := sumOrder ι₁ ι₂
  let _ := optionOrder ι₂
  by_cases hv : (∃ i, (v₁ i).1 = 0) ∨ ∃ i, (v₂ i).1 = 0
  · rcases hv with ⟨i, hi⟩ | ⟨i, hi⟩
    · simp [Finset.prod_eq_zero (f := fun i => (v₁ i).1) (Finset.mem_univ i) hi]
    · simp [Finset.prod_eq_zero (f := fun i => (v₂ i).1) (Finset.mem_univ i) hi]
  · push Not at hv
    have h₁ : ∀ i, IsMonomial (d₁ i) := fun i => (v₁ i).2.resolve_right (hv.1 i)
    have h₂ : ∀ i, IsMonomial (d₂ i) := fun i => (v₂ i).2.resolve_right (hv.2 i)
    have hs := orderSign_sum d₁ d₂
    have e₁ : ∑ i, Sum.elim d₁ d₂ i = ∑ i, d₁ i + ∑ i, d₂ i := Fintype.sum_sum_type _
    have e₂ : ∑ i : Option ι₂, i.elim (∑ i, d₁ i) d₂ = ∑ i, d₁ i + ∑ i, d₂ i :=
      Fintype.sum_option _
    rw [coefficient, coefficient, coefficient, e₁, e₂]
    split_ifs with h h'
    · rw [hs]
      push_cast
      ring
    · exact absurd (isMonomial_left h₁ h₂ h) h'
    all_goals simp

/-- The exterior lasagna algebra: the module of every link is the exterior algebra on `a` and `b`,
and a diagram multiplies its labels in the order of its balls. -/
def theory (R : Type) [CommRing R] : Theory.{0} R 1 where
  space _ p := ModuleCat.of R (piece R p)
  transport _ _ _ _ _ _ := LinearEquiv.refl R _
  transport_refl' _ _ _ _ _ := rfl
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  evaluate D d := product d _ (degree_one D.surface d)
  evaluate_isotopic' := by
    intro ι _ _ L T D D' _ d v
    exact of_eq_of (x := product d _ (degree_one D'.surface d) v)
      (y := product d _ (degree_one D.surface d) v) rfl
      fun _ => (degree_one D'.surface d).trans (degree_one D.surface d).symm
  evaluate_natural' D D' _ e _ _ _ _ _ _ _ _ d d' v v' h :=
    product_renumber e (degree_one D.surface d) (degree_one D'.surface d') v v'
      fun i => eq_of_of_eq (h i)
  evaluate_radial' {K} D _ p x := by
    have hd : D.surface.degree 1 (fun _ : Unit => p) = p := by simp [degree_one]
    refine of_eq_of ?_ fun _ => hd
    rw [product_apply, coefficient]
    rcases x.2 with hp | h0
    · simp [hp, orderSign]
    · simp [h0]
  evaluate_comp' {ι₁ ι₂} _ _ _ _ {L₁ L₂ K T} D₁ D₂ D _ d₁ d₂ v₁ v₂ := by
    let _ := sumOrder ι₁ ι₂
    let _ := optionOrder ι₂
    have h₁ := degree_one D₁.surface d₁
    refine of_eq_of ?_ fun _ => ?_
    · rw [product_apply, product_apply, Fintype.prod_sum_type, Fintype.prod_option]
      have := product_comp d₁ d₂ v₁ v₂
      rw [← h₁] at this
      exact this
    · rw [degree_one, degree_one]
      simp [h₁]

end Lasagna.Exterior

end

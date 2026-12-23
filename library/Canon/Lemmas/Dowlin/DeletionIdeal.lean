/-
The relation ideal across a destabilisation.
-/
import Canon.Lemmas.Dowlin.DestabilisedGrid

/-!
# The relation ideal across a destabilisation

The pair split off by a destabilisation lies in the relation ideal, and by the chain rule for the
potential the relation ideal lies in the ideal of the pair and of the relations of the small grid
(`Grid.relationIdeal_le_span_sup`).  Conversely a relation of the small grid lies in the large
ideal `P` as soon as no weight of a cell of degree one does
(`Grid.relationIdeal_deletedWeight_le`), and this condition passes to the small grid
(`Grid.deletedWeight_notMem`).

## Main results

* `Grid.cutFirst_mem_relationIdeal`, `Grid.cutSecond_mem_relationIdeal`.
* `Grid.relationIdeal_le_span_sup`, `Grid.relationIdeal_deletedWeight_le`,
  `Grid.deletedWeight_notMem`.
-/

open Finset Function TrivSqZeroExt

namespace Grid

variable {n : ℕ} {A : Type*} [CommRing A] {c j : Fin n} {w : Fin (n + 1) × Fin (n + 1) → A}
  {up : Bool} {zi : A}

/-- The two columns of the block differ. -/
theorem blockCol_not_ne (c : Fin n) (b : Bool) : blockCol c (!b) ≠ blockCol c b := by
  cases b <;> simp [blockCol, Fin.ext_iff]

/-- The two rows of the block differ. -/
theorem blockRow_not_ne (j : Fin n) (b : Bool) : blockRow j (!b) ≠ blockRow j b := by
  cases b <;> simp [blockRow, Fin.ext_iff]

/-- The column is one of the two columns of the block. -/
theorem blockCol_eq_or (c : Fin n) (b : Bool) :
    blockCol c b = c.castSucc ∨ blockCol c b = c.succ := by
  cases b <;> simp [blockCol]

/-- A column of the block is one column or the other. -/
theorem eq_blockCol_iff (c : Fin n) (b : Bool) (x : Fin (n + 1)) :
    x = c.castSucc ∨ x = c.succ ↔ x = blockCol c b ∨ x = blockCol c (!b) := by
  cases b <;> simp [blockCol, or_comm]

/-- A row of the block is one row or the other. -/
theorem eq_blockRow_iff (j : Fin n) (b : Bool) (x : Fin (n + 1)) :
    x = j.castSucc ∨ x = j.succ ↔ x = blockRow j b ∨ x = blockRow j (!b) := by
  cases b <;> simp [blockRow, or_comm]

/-- The row product with one cell of the block left out. -/
theorem prod_update_row (b : Bool) :
    ∏ x, update w (blockCol c b, blockRow j up) 1 (x, blockRow j up) =
      w (blockCol c (!b), blockRow j up) * rowProd (c.succ, j.succ) w (blockRow j up) := by
  rw [← prod_mul_prod_compl ({blockCol c (!b)} : Finset (Fin (n + 1))), prod_singleton,
    update_of_ne (by simp [Prod.ext_iff, blockCol_not_ne]), rowProd,
    ← prod_mul_prod_compl ({blockCol c (!b)} : Finset (Fin (n + 1)))
      (fun z => offBlock w (c.succ, j.succ) (z, blockRow j up)), prod_singleton,
    offBlock_succ_apply, if_pos ⟨blockCol_eq_or c _, blockRow_eq_or j up⟩, one_mul]
  congr 1
  refine prod_congr rfl fun x hx => ?_
  rw [mem_compl, mem_singleton] at hx
  rw [offBlock_succ_apply, update_apply]
  simp [eq_blockCol_iff c b x, hx, blockRow_eq_or j up]

/-- The column product with one cell of the block left out. -/
theorem prod_update_col (b : Bool) :
    ∏ y, update w (blockCol c b, blockRow j up) 1 (blockCol c b, y) =
      w (blockCol c b, blockRow j (!up)) * colProd (c.succ, j.succ) w (blockCol c b) := by
  rw [← prod_mul_prod_compl ({blockRow j (!up)} : Finset (Fin (n + 1))), prod_singleton,
    update_of_ne (by simp [Prod.ext_iff, blockRow_not_ne]), colProd,
    ← prod_mul_prod_compl ({blockRow j (!up)} : Finset (Fin (n + 1)))
      (fun z => offBlock w (c.succ, j.succ) (blockCol c b, z)), prod_singleton,
    offBlock_succ_apply, if_pos ⟨blockCol_eq_or c _, blockRow_eq_or j _⟩, one_mul]
  congr 1
  refine prod_congr rfl fun x hx => ?_
  rw [mem_compl, mem_singleton] at hx
  rw [offBlock_succ_apply, update_apply]
  simp [eq_blockRow_iff j up x, hx, blockCol_eq_or c b]

/-- **The first scalar is a relation.** -/
theorem cutFirst_mem_relationIdeal : cutFirst c j w up ∈ relationIdeal w := by
  have h := potentialDerivative_mem_relationIdeal w (blockCol c (!up), blockRow j up)
  rw [potentialDerivative, prod_update_row, prod_update_col, Bool.not_not] at h
  exact h

section Chain

variable (hz : zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1)
include hz

/-- **The second scalar is a relation.** -/
theorem cutSecond_mem_relationIdeal : cutSecond c j w up zi ∈ relationIdeal w := by
  have h := Ideal.mul_mem_left _ zi
    (potentialDerivative_mem_relationIdeal w (blockCol c up, blockRow j up))
  rw [potentialDerivative, prod_update_row, prod_update_col] at h
  convert h using 1
  rw [cutSecond]
  linear_combination (-(w (blockCol c (!up), blockRow j up))) * hz

/-- The inverse of the deleted row, moved infinitesimally. -/
theorem exists_perturbInv (v : Fin (n + 1) × Fin (n + 1)) :
    ∃ ζ : DualNumber A, ζ * rowProd (c.succ, j.succ) (perturbWeight w v) (blockRow j up) = 1 ∧
      ζ.fst = zi ∧ ((v.2 ≠ blockRow j up ∨ v.1 = c.castSucc ∨ v.1 = c.succ) → ζ.snd = 0) := by
  set u := rowProd (c.succ, j.succ) (perturbWeight w v) (blockRow j up)
  have hu : u.fst = rowProd (c.succ, j.succ) w (blockRow j up) := by
    rw [show u.fst = fstHom A A A u from rfl]
    refine (map_rowProd_succ c j (perturbWeight w v) (fstHom A A A).toRingHom _).trans ?_
    congr 1
    funext p
    simp
  refine ⟨inl zi + inr (-(zi * zi * u.snd)), TrivSqZeroExt.ext ?_ ?_, by simp, fun hv => ?_⟩
  · simp [hu, hz]
  · simp [hu]
    linear_combination (-(zi * u.snd)) * hz
  · have h0 : u.snd = 0 := by
      rw [show u = rowProd (c.succ, j.succ) (fun p => inl (w p)) (blockRow j up) from
        prod_congr rfl fun x _ => by
          rw [offBlock_succ_apply, offBlock_succ_apply]
          split_ifs with hx
          · rfl
          · refine perturbWeight_of_ne w fun e => hx ?_
            rcases hv with hv | hv
            · exact absurd (congrArg Prod.snd e).symm hv
            · exact ⟨(congrArg Prod.fst e) ▸ hv, blockRow_eq_or j up⟩]
      rw [show (fun p => inl (w p)) = ⇑(inlHom A A) ∘ w from rfl,
        ← map_rowProd_succ c j w (inlHom A A) (blockRow j up)]
      simp
    simp [h0]

omit hz in
/-- **The chain rule.**  A relation of the large grid is a combination of the relations of the
small grid with the changes of its weights, up to the pair. -/
theorem sum_snd_sub_mem_span {v : Fin (n + 1) × Fin (n + 1)} {ζ : DualNumber A}
    (hζ : ζ * rowProd (c.succ, j.succ) (perturbWeight w v) (blockRow j up) = 1)
    (hζ₁ : ζ.fst = zi) :
    (∑ q, (deletedWeight c j (perturbWeight w v) up ζ q).snd *
        potentialDerivative (deletedWeight c j w up zi) q) - potentialDerivative w v ∈
      Ideal.span {cutFirst c j w up, cutSecond c j w up zi} := by
  have h := congrArg (fun x : DualNumber A => x.snd)
    (potential_eq_add_cutFirst_mul (perturbWeight w v) hζ)
  have hfst : ∀ p, (perturbWeight w v p).fst = w p := fst_perturbWeight w v
  have hcomp : ⇑(fstHom A A A).toRingHom ∘ perturbWeight w v = w := funext fun p => hfst p
  have h1 : (fun q => (deletedWeight c j (perturbWeight w v) up ζ q).fst) =
      deletedWeight c j w up zi := funext fun q => by
    refine (map_deletedWeight c j (perturbWeight w v) up ζ (fstHom A A A).toRingHom q).trans ?_
    rw [hcomp]
    simp [hζ₁]
  have hf : (cutFirst c j (perturbWeight w v) up).fst = cutFirst c j w up :=
    (map_cutFirst c j (perturbWeight w v) up (fstHom A A A).toRingHom).trans (by rw [hcomp])
  have hg : (cutSecond c j (perturbWeight w v) up ζ).fst = cutSecond c j w up zi :=
    (map_cutSecond c j (perturbWeight w v) up ζ (fstHom A A A).toRingHom).trans (by
      rw [hcomp]; simp [hζ₁])
  simp only [snd_potential_perturbWeight] at h
  simp only [snd_add, DualNumber.snd_mul, snd_potential, h1, hf,
    hg] at h
  refine Ideal.mem_span_pair.2 ⟨-(cutSecond c j (perturbWeight w v) up ζ).snd,
    -(cutFirst c j (perturbWeight w v) up).snd, ?_⟩
  linear_combination h

/-- **The relations of the large grid** lie in the ideal of the pair and the relations of the
small grid. -/
theorem relationIdeal_le_span_sup :
    relationIdeal w ≤ Ideal.span {cutFirst c j w up, cutSecond c j w up zi} ⊔
      relationIdeal (deletedWeight c j w up zi) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨ζ, hζ, hζ₁, -⟩ := exists_perturbInv hz v
  have h := sum_snd_sub_mem_span hζ hζ₁
  set s := ∑ q, (deletedWeight c j (perturbWeight w v) up ζ q).snd *
    potentialDerivative (deletedWeight c j w up zi) q
  have hs : s ∈ relationIdeal (deletedWeight c j w up zi) :=
    sum_mem fun q _ => Ideal.mul_mem_left _ _ (potentialDerivative_mem_relationIdeal _ q)
  rw [show potentialDerivative w v = -(s - potentialDerivative w v) + s by ring]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (neg_mem h)) (Submodule.mem_sup_right hs)

/-- If moving `v` moves only the small cell `q`, the change times its relation is a relation. -/
theorem snd_mul_potentialDerivative_mem {v : Fin (n + 1) × Fin (n + 1)} {ζ : DualNumber A}
    (hζ : ζ * rowProd (c.succ, j.succ) (perturbWeight w v) (blockRow j up) = 1)
    (hζ₁ : ζ.fst = zi) {q : Fin n × Fin n}
    (hq : ∀ q', q' ≠ q → (deletedWeight c j (perturbWeight w v) up ζ q').snd = 0) :
    (deletedWeight c j (perturbWeight w v) up ζ q).snd *
      potentialDerivative (deletedWeight c j w up zi) q ∈ relationIdeal w := by
  have h := sum_snd_sub_mem_span hζ hζ₁
  rw [Fintype.sum_eq_single q fun q' hq' => by rw [hq q' hq', zero_mul]] at h
  have hle : Ideal.span {cutFirst c j w up, cutSecond c j w up zi} ≤ relationIdeal w :=
    Ideal.span_le.2 (Set.insert_subset cutFirst_mem_relationIdeal
      (Set.singleton_subset_iff.2 (cutSecond_mem_relationIdeal hz)))
  simpa using add_mem (hle h) (potentialDerivative_mem_relationIdeal w v)

/-- Moving a cell outside the block and the deleted row moves only the cell it is merged into,
by the product of the other cells merged with it. -/
theorem prod_erase_mul_potentialDerivative_mem {v : Fin (n + 1) × Fin (n + 1)}
    (hv : (c.predAbove v.1, j.predAbove v.2) ≠ (c, j)) (hvr : v.2 ≠ blockRow j up) :
    (∏ p ∈ (univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
        (c.predAbove p.1, j.predAbove p.2) = (c.predAbove v.1, j.predAbove v.2)).erase v, w p) *
      potentialDerivative (deletedWeight c j w up zi) (c.predAbove v.1, j.predAbove v.2) ∈
        relationIdeal w := by
  obtain ⟨ζ, hζ, hζ₁, hζ₂⟩ := exists_perturbInv hz v
  convert snd_mul_potentialDerivative_mem hz hζ hζ₁ (q := (c.predAbove v.1, j.predAbove v.2))
    fun q' hq' => ?_ using 2
  · rw [deletedWeight_of_ne hv, snd_finset_prod, sum_eq_single v]
    · simp
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (by simp) h
  · by_cases hc : q' = (c, j)
    · subst hc
      have hne : ∀ a b, (blockCol c a, blockRow j b) ≠ v := fun a b e => hv (by
        rw [← e, (predAbove_eq_self_iff c _).2 (blockCol_eq_or c a),
          (predAbove_eq_self_iff j _).2 (blockRow_eq_or j b)])
      rw [deletedWeight_self, cutCentre, perturbWeight_of_ne w (hne _ _),
        perturbWeight_of_ne w (hne _ _)]
      simp [hζ₂ (Or.inl hvr)]
    · rw [deletedWeight_of_ne hc, snd_finset_prod]
      refine sum_eq_zero fun p hp => ?_
      have hpv : p ≠ v := fun e => hq' (by rw [← (mem_filter.1 hp).2, e])
      simp [hpv]

/-- Moving one of the two kept cells of the block moves only the centre. -/
theorem mul_potentialDerivative_centre_mem (b : Bool) :
    zi * w (blockCol c b, blockRow j (!up)) *
      potentialDerivative (deletedWeight c j w up zi) (c, j) ∈ relationIdeal w := by
  set v := (blockCol c (!b), blockRow j (!up)) with hv
  obtain ⟨ζ, hζ, hζ₁, hζ₂⟩ := exists_perturbInv hz v
  have hζ0 : ζ.snd = 0 := hζ₂ (Or.inl (blockRow_not_ne j up))
  convert snd_mul_potentialDerivative_mem hz hζ hζ₁ (q := (c, j)) fun q' hq' => ?_ using 2
  · rw [deletedWeight_self, cutCentre]
    have h1 : (blockCol c b, blockRow j (!up)) ≠ v := fun e =>
      blockCol_not_ne c b (congrArg Prod.fst e).symm
    cases b <;> cases up <;>
      simp [hv, blockCol, blockRow, hζ0, hζ₁, Fin.ext_iff] <;> ring
  · rw [deletedWeight_of_ne hq', snd_finset_prod]
    refine sum_eq_zero fun p hp => ?_
    have hpv : p ≠ v := fun e => hq' (by
      rw [← (mem_filter.1 hp).2, e]
      exact Prod.ext ((predAbove_eq_self_iff c _).2 (blockCol_eq_or c _))
        ((predAbove_eq_self_iff j _).2 (blockRow_eq_or j _)))
    simp [hpv]

end Chain

/-! ### Ideals containing the relations -/

section Field

variable {σ : Type*} {K : Type*} [Field K] {d : Fin (n + 1) × Fin (n + 1) → ℕ}
  (h : IsCrossingless d) {w : Fin (n + 1) × Fin (n + 1) → MvPolynomial σ K}
  {zi : MvPolynomial σ K} (hu : ∀ p, d p = 0 → IsUnit (w p))
  (hr : d (c.castSucc, blockRow j up) + d (c.succ, blockRow j up) = 2)
  (hz : zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1)
  {P : Ideal (MvPolynomial σ K)} (hP : ∀ v, d v = 1 → w v ∉ P)

include h hu hr hz in
/-- A relation at a cell of degree two is zero or a unit. -/
theorem potentialDerivative_deletedWeight_eq_zero_or_isUnit {q : Fin n × Fin n}
    (hq : deleteRowDegree c (blockRow j up) d q = 2) :
    potentialDerivative (deletedWeight c j w up zi) q = 0 ∨
      IsUnit (potentialDerivative (deletedWeight c j w up zi) q) := by
  have h' := h.deleteRowDegree hr
  have hunit := isUnit_deletedWeight h hr hu (IsUnit.of_mul_eq_one _ hz)
  have hrow : IsUnit (∏ x, update (deletedWeight c j w up zi) q 1 (x, q.2)) := by
    refine IsUnit.prod_iff.2 fun x _ => ?_
    by_cases hx : x = q.1
    · subst hx; simp
    · rw [update_of_ne (fun e => hx (by rw [← e]))]
      refine hunit _ ?_
      have hle := add_le_sum (f := fun z => deleteRowDegree c (blockRow j up) d (z, q.2))
        (fun _ _ => Nat.zero_le _) (mem_univ x) (mem_univ q.1) hx
      rw [h'.row_sum q.2, Prod.mk.eta, hq] at hle
      grind
  have hcol : IsUnit (∏ y, update (deletedWeight c j w up zi) q 1 (q.1, y)) := by
    refine IsUnit.prod_iff.2 fun x _ => ?_
    by_cases hx : x = q.2
    · subst hx; simp
    · rw [update_of_ne (fun e => hx (by rw [← e]))]
      refine hunit _ ?_
      have hle := add_le_sum (f := fun z => deleteRowDegree c (blockRow j up) d (q.1, z))
        (fun _ _ => Nat.zero_le _) (mem_univ x) (mem_univ q.2) hx
      rw [h'.col_sum q.1, Prod.mk.eta, hq] at hle
      grind
  obtain ⟨a, -, ha⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hrow
  obtain ⟨b, -, hb⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hcol
  rw [potentialDerivative, ha, hb, ← map_sub]
  by_cases he : a - b = 0
  · exact Or.inl (by simp [he])
  · exact Or.inr ((Ne.isUnit he).map _)

include h hu hr hz hP in
/-- A relation with two multipliers of total degree at most two lies in an ideal that contains
their products with it and neither multiplier of degree one. -/
theorem potentialDerivative_mem_of_two {q : Fin n × Fin n} {v v' : Fin (n + 1) × Fin (n + 1)}
    (hd : deleteRowDegree c (blockRow j up) d q = d v + d v')
    (hv : w v * potentialDerivative (deletedWeight c j w up zi) q ∈ P)
    (hv' : w v' * potentialDerivative (deletedWeight c j w up zi) q ∈ P) :
    potentialDerivative (deletedWeight c j w up zi) q ∈ P := by
  have hle : d v + d v' ≤ 2 := by
    rw [← hd, ← (h.deleteRowDegree hr).row_sum q.2]
    exact single_le_sum (f := fun z => deleteRowDegree c (blockRow j up) d (z, q.2))
      (fun _ _ => Nat.zero_le _) (mem_univ q.1)
  rcases Nat.eq_zero_or_pos (d v) with h0 | h0
  · exact (Ideal.unit_mul_mem_iff_mem P (hu v h0)).1 hv
  rcases Nat.eq_zero_or_pos (d v') with h1 | h1
  · exact (Ideal.unit_mul_mem_iff_mem P (hu v' h1)).1 hv'
  rcases potentialDerivative_deletedWeight_eq_zero_or_isUnit h hu hr hz (q := q) (by grind) with
    he | he
  · rw [he]; exact P.zero_mem
  · exact absurd ((Ideal.mul_unit_mem_iff_mem P he).1 hv) (hP v (by grind))

include h hu hr hz hP in
/-- **The relations of the small grid** lie in every ideal containing those of the large one but
no weight of degree one. -/
theorem relationIdeal_deletedWeight_le (hle : relationIdeal w ≤ P) :
    relationIdeal (deletedWeight c j w up zi) ≤ P := by
  have hzi : IsUnit zi := IsUnit.of_mul_eq_one _ hz
  refine Ideal.span_le.2 ?_
  rintro _ ⟨q, rfl⟩
  by_cases hc : q = (c, j)
  · subst hc
    have key : ∀ b, w (blockCol c b, blockRow j (!up)) *
        potentialDerivative (deletedWeight c j w up zi) (c, j) ∈ P := fun b => by
      have := hle (mul_potentialDerivative_centre_mem hz b)
      rw [mul_assoc] at this
      exact (Ideal.unit_mul_mem_iff_mem P hzi).1 this
    refine potentialDerivative_mem_of_two h hu hr hz hP ?_ (key true) (key false)
    rw [deleteRowDegree_apply h (blockRow_eq_or j up) hr, sum_eq_zero, zero_add, if_pos rfl,
      succAbove_blockRow]
    · rfl
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp
      exact if_pos ⟨(predAbove_eq_self_iff c _).1 hp.1, (predAbove_eq_self_iff j _).1 hp.2⟩
  -- a cell merged from cells outside the block
  have key : ∀ v, (c.predAbove v.1, j.predAbove v.2) = q → v.2 ≠ blockRow j up →
      (∏ p ∈ (univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
        (c.predAbove p.1, j.predAbove p.2) = q).erase v, w p) *
          potentialDerivative (deletedWeight c j w up zi) q ∈ P := fun v hv hvr => by
    subst hv
    exact hle (prod_erase_mul_potentialDerivative_mem hz hc hvr)
  obtain ⟨x, y⟩ := q
  by_cases hy : y = j
  · subst hy
    have hx : x ≠ c := fun e => hc (by rw [e])
    have hfib : ∀ l, c.predAbove l = x → l ≠ c.castSucc ∧ l ≠ c.succ := fun l hl =>
      not_or.1 fun e => hx (hl.symm.trans ((predAbove_eq_self_iff c l).2 e))
    obtain ⟨l, hl⟩ : ∃ l, c.predAbove l = x := Fin.predAbove_surjective c x
    have hv := key (l, blockRow y (!up)) (by
      simp [hl, (predAbove_eq_self_iff y _).2 (blockRow_eq_or y _)]) (blockRow_not_ne y up)
    refine (Ideal.unit_mul_mem_iff_mem P (IsUnit.prod_iff.2 fun p hp => ?_)).1 hv
    simp only [mem_erase, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp
    obtain ⟨hne, hp1, hp2⟩ := hp
    have hpl : p.1 = l := eq_of_predAbove_eq_of_ne (hp1.trans hl.symm) (by rw [hp1]; exact hx)
    refine hu p ?_
    rcases (eq_blockRow_iff y up p.2).1 ((predAbove_eq_self_iff y _).1 hp2) with e | e
    · rw [← Prod.mk.eta (p := p), e]
      exact h.eq_zero_of_row hr (hfib _ hp1).1 (hfib _ hp1).2
    · exact absurd (Prod.ext hpl e) hne
  · obtain ⟨y', hy'⟩ : ∃ y', j.predAbove y' = y := Fin.predAbove_surjective j y
    have hrow : ∀ p, j.predAbove p = y → p = y' := fun p hp =>
      eq_of_predAbove_eq_of_ne (hp.trans hy'.symm) (by rw [hp]; exact hy)
    have hyr : y' ≠ blockRow j up := fun e =>
      hy (hy'.symm.trans ((predAbove_eq_self_iff j _).2 (e ▸ blockRow_eq_or j up)))
    by_cases hx : x = c
    · subst hx
      have hfib : univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
          (x.predAbove p.1, j.predAbove p.2) = (x, y)) = {(x.castSucc, y'), (x.succ, y')} := by
        ext ⟨p1, p2⟩
        simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, mem_insert, mem_singleton]
        rw [predAbove_eq_self_iff]
        constructor
        · rintro ⟨e1, e2⟩
          rcases e1 with e1 | e1
          · exact Or.inl ⟨e1, hrow _ e2⟩
          · exact Or.inr ⟨e1, hrow _ e2⟩
        · rintro (⟨e1, rfl⟩ | ⟨e1, rfl⟩)
          · exact ⟨Or.inl e1, hy'⟩
          · exact ⟨Or.inr e1, hy'⟩
      have hne : (x.castSucc, y') ≠ (x.succ, y') := by simp [Fin.ext_iff]
      have h1 := key (x.succ, y') (by simp [hy']) hyr
      have h2 := key (x.castSucc, y') (by simp [hy']) hyr
      rw [hfib] at h1 h2
      rw [erase_insert_of_ne hne, erase_singleton, insert_empty, prod_singleton] at h1
      rw [erase_insert (by simp [hne]), prod_singleton] at h2
      refine potentialDerivative_mem_of_two h hu hr hz hP ?_ h1 h2
      rw [deleteRowDegree_apply h (blockRow_eq_or j up) hr, if_neg hc, add_zero, hfib,
        sum_pair hne, if_neg, if_neg]
      all_goals
        rintro ⟨-, e⟩
        exact hy (hy'.symm.trans ((predAbove_eq_self_iff j _).2 e))
    · obtain ⟨l, hl⟩ : ∃ l, c.predAbove l = x := Fin.predAbove_surjective c x
      have hv := key (l, y') (by simp [hl, hy']) hyr
      rwa [prod_eq_one, one_mul] at hv
      intro p hp
      simp only [mem_erase, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp
      exact absurd (Prod.ext (eq_of_predAbove_eq_of_ne (hp.2.1.trans hl.symm)
        (by rw [hp.2.1]; exact hx)) (hrow _ hp.2.2)) hp.1

include h hu hr hz hP in
/-- **The weights of degree one of the small grid** are outside the ideal as well. -/
theorem deletedWeight_notMem {q : Fin n × Fin n}
    (hq : deleteRowDegree c (blockRow j up) d q = 1) : deletedWeight c j w up zi q ∉ P := by
  rw [deleteRowDegree_apply h (blockRow_eq_or j up) hr] at hq
  by_cases hc : q = (c, j)
  · subst hc
    rw [sum_eq_zero, zero_add, if_pos rfl, succAbove_blockRow] at hq
    · rw [deletedWeight_self, cutCentre]
      have hzi : IsUnit zi := IsUnit.of_mul_eq_one _ hz
      have h2 :
          d (blockCol c up, blockRow j (!up)) + d (blockCol c (!up), blockRow j (!up)) = 1 := by
        cases up <;> simp [blockCol] at hq ⊢ <;> grind
      rcases Nat.eq_zero_or_pos (d (blockCol c up, blockRow j (!up))) with h0 | h0
      · rw [Ideal.unit_mul_mem_iff_mem P ((hu _ h0).mul hzi)]
        exact hP _ (by grind)
      · rw [mul_assoc, Ideal.mul_unit_mem_iff_mem P (hzi.mul (hu _ (by grind)))]
        exact hP _ (by grind)
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hp
      exact if_pos ⟨(predAbove_eq_self_iff c _).1 hp.1, (predAbove_eq_self_iff j _).1 hp.2⟩
  · rw [if_neg hc, add_zero] at hq
    rw [deletedWeight_of_ne hc]
    rw [sum_congr rfl (g := d) fun p hp => if_neg fun e => hc ((mem_filter.1 hp).2.symm.trans
      (Prod.ext ((predAbove_eq_self_iff c _).2 e.1) ((predAbove_eq_self_iff j _).2 e.2)))] at hq
    obtain ⟨p, hp, hp0⟩ := exists_ne_zero_of_sum_ne_zero (f := d)
      (s := univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
        (c.predAbove p.1, j.predAbove p.2) = q) (hq.trans_ne one_ne_zero)
    rw [← add_sum_erase _ _ hp] at hq
    have hs : ∑ p' ∈ (univ.filter fun p : Fin (n + 1) × Fin (n + 1) =>
        (c.predAbove p.1, j.predAbove p.2) = q).erase p, d p' = 0 := by grind
    rw [← mul_prod_erase _ _ hp, Ideal.mul_unit_mem_iff_mem P (IsUnit.prod_iff.2 fun p' hp' =>
      hu p' (sum_eq_zero_iff.1 hs p' hp'))]
    exact hP p (by grind)

end Field

end Grid

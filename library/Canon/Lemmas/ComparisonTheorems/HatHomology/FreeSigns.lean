/-
The signs of the rectangles without an `O` are those of a sign assignment, or their homology is
killed by two.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.FreeSquares
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.TileSurface.AvoidingComplex

/-!
# Two kinds of signs on a grid

Let a function `σ` give signs to the empty rectangles of a grid diagram so that the squares without
an `O` anticommute.  Up to gauge it is, on the rectangles without an `O`, a sign assignment times a
function `χ` on the cells.  If `χ` is not trivial, then for some `O` the signed count of the
rectangles through it is a homotopy between zero and twice the identity of the complex of the
rectangles without an `O`, the row and the column of the `O` now adding up.  So the homology of this
complex is killed by two.

This is how the system of orientations of a Heegaard diagram for which the homology is free is
recognised on a grid (compare Sarkar, *A note on sign conventions in link Floer homology*).

## Main results

* `ComparisonTheorems.HatHomology.exists_gauge_or_two_smul_mem_range`: the two kinds of signs.
-/

namespace ComparisonTheorems.HatHomology

open Equiv Grid FarFloer.Signs Finsupp

variable {n : ℕ}

/-- A sign assignment with the sign of every state changed by `f`. -/
def regauge (S : SignAssignment n) (f : Perm (Fin n) → ℤˣ) : SignAssignment n where
  sign r := f r.src * f r.tgt * S.sign r
  sq r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 := by
    have h := S.sq r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6
    rw [mul_mul_mul_comm, h, mul_mul_mul_comm (f r₁'.src * f r₁'.tgt), h1, h2, h3, h4]
    generalize f r₁'.src = a, f r₂.src = b, f r₂'.tgt = c, f r₂'.src = d,
      S.sign r₁' * S.sign r₂' = e
    revert a b c d e
    decide
  vert r₁ r₂ h1 h2 := by
    obtain ⟨a, b, hab, h3⟩ := h2
    obtain ⟨el, er⟩ := cols_of_juxt_eq_vAnnulus h1 h3
    have ht : r₂.tgt = r₁.src := by
      rw [r₂.tgt_eq, ← h1, r₁.tgt_eq, el, er, mul_assoc, swap_mul_self, mul_one]
    rw [mul_mul_mul_comm, S.vert r₁ r₂ h1 ⟨a, b, hab, h3⟩, h1, ht, mul_comm (f r₂.src),
      Int.units_mul_self, one_mul]
  horiz r₁ r₂ h1 h2 := by
    obtain ⟨a, b, hab, h3⟩ := h2
    obtain ⟨el, er⟩ := cols_of_juxt_eq_hAnnulus h3
    have ht : r₂.tgt = r₁.src := by
      rw [r₂.tgt_eq, ← h1, r₁.tgt_eq, el, er, mul_assoc, swap_comm r₁.rect.right, swap_mul_self,
        mul_one]
    rw [mul_mul_mul_comm, S.horiz r₁ r₂ h1 ⟨a, b, hab, h3⟩, h1, ht, mul_comm (f r₂.src),
      Int.units_mul_self, one_mul]

/-- The signed count of the empty rectangles with a weight that depends on their cells. -/
noncomputable def weightedCount (S : EmptyRectB n → ℤˣ) (w : (Fin n × Fin n → ℤ) → ℤ) :
    (Perm (Fin n) →₀ ℤ) →ₗ[ℤ] (Perm (Fin n) →₀ ℤ) :=
  linearCombination ℤ fun x => ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
    single r.tgt ((S r : ℤ) * w r.rect.chain)

/-- The weighted count on a state. -/
theorem weightedCount_single (S : EmptyRectB n → ℤˣ) (w : (Fin n × Fin n → ℤ) → ℤ)
    (x : Perm (Fin n)) (c : ℤ) : weightedCount S w (single x c) =
      c • ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        single r.tgt ((S r : ℤ) * w r.rect.chain) := by
  rw [weightedCount, linearCombination_single]

/-- **Two weighted counts.**  If the weights of the two orders in which a domain is covered by two
rectangles add up to a weight of the domain, then only the rows and columns remain. -/
theorem weightedCount_comp_add (S : SignAssignment n) {w₁ w₂ W : (Fin n × Fin n → ℤ) → ℤ}
    (h : ∀ r₁ r₂ : EmptyRectB n, w₁ r₁.rect.chain * w₂ r₂.rect.chain +
      w₂ r₁.rect.chain * w₁ r₂.rect.chain = W (juxt r₁ r₂)) (v : Perm (Fin n) →₀ ℤ) :
    weightedCount S.sign w₂ (weightedCount S.sign w₁ v) +
        weightedCount S.sign w₁ (weightedCount S.sign w₂ v) =
      (∑ i, (W (hAnnulus i (finRotate n i)) - W (vAnnulus i (finRotate n i)))) • v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, smul_add]
    rw [← ha, ← hb]
    abel
  | single x c =>
    have key := S.sum_juxt (fun C y => single y (c * W C)) x
    have hcomp : ∀ w₁ w₂ : (Fin n × Fin n → ℤ) → ℤ,
        weightedCount S.sign w₂ (weightedCount S.sign w₁ (single x c)) =
        ∑ r₁ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
          ∑ r₂ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
            ((S.sign r₁ * S.sign r₂ : ℤˣ) : ℤ) •
              single r₂.tgt (c * (w₁ r₁.rect.chain * w₂ r₂.rect.chain)) := fun w₁ w₂ => by
      rw [weightedCount_single, map_smul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [weightedCount_single, smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [smul_single, smul_single, smul_eq_mul, smul_eq_mul]
      push_cast
      ring_nf
    rw [hcomp, hcomp, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun r₁ _ => ?_).trans (key.trans ?_)
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [← smul_add, ← single_add, ← mul_add, h]
    · rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← single_sub, ← mul_sub, smul_single, smul_eq_mul, mul_comm]

variable (G : Diagram n) (χ : Fin n × Fin n → ℤˣ)

open Classical in
/-- The value of `χ` on the chains with multiplicities `v` at the `O`s. -/
noncomputable def weightThrough (v : Fin n → ℤ) (C : Fin n × Fin n → ℤ) : ℤ :=
  if ∀ i, C (i, G.O i) = v i then (chainValue χ C : ℤ) else 0

/-- The weights with one `O` and without an `O` add up. -/
theorem weightThrough_single_mul (c : Fin n) (r₁ r₂ : EmptyRectB n) :
    weightThrough G χ 0 r₁.rect.chain * weightThrough G χ (Pi.single c 1) r₂.rect.chain +
        weightThrough G χ (Pi.single c 1) r₁.rect.chain * weightThrough G χ 0 r₂.rect.chain =
      weightThrough G χ (Pi.single c 1) (juxt r₁ r₂) := by
  let G' : Diagram n := ⟨G.X, G.O, fun i => (G.O_ne_X i).symm⟩
  have h := Diagram.chainCond_add_single (G := G') (Z := ∅) r₁.rect.chain_eq_zero_or_eq_one
    r₂.rect.chain_eq_zero_or_eq_one c
  simp only [Diagram.ChainCond, Finset.notMem_empty, false_imp_iff, imp_true_iff, and_true,
    funext_iff] at h
  have hne : ∀ r : EmptyRectB n, (∀ i, r.rect.chain (i, G.O i) = (0 : Fin n → ℤ) i) →
      ¬ ∀ i, r.rect.chain (i, G.O i) = (Pi.single c 1 : Fin n → ℤ) i := fun r h0 h1 => by
    have := (h0 c).symm.trans (h1 c)
    simp at this
  have hj : (∀ i, juxt r₁ r₂ (i, G.O i) = (Pi.single c 1 : Fin n → ℤ) i) ↔ _ := h
  simp only [weightThrough]
  by_cases h1 : ∀ i, r₁.rect.chain (i, G.O i) = (0 : Fin n → ℤ) i
  · rw [if_pos h1, if_neg (hne r₁ h1), zero_mul, add_zero]
    by_cases h2 : ∀ i, r₂.rect.chain (i, G.O i) = (Pi.single c 1 : Fin n → ℤ) i
    · rw [if_pos h2, if_pos (hj.2 (Or.inr ⟨h1, h2⟩)), juxt, chainValue_add, Units.val_mul]
    · rw [if_neg h2, if_neg fun h' => (hj.1 h').elim (fun h' => hne r₁ h1 h'.1) fun h' => h2 h'.2,
        mul_zero]
  · rw [if_neg h1, zero_mul, zero_add]
    by_cases h2 : ∀ i, r₁.rect.chain (i, G.O i) = (Pi.single c 1 : Fin n → ℤ) i
    · by_cases h3 : ∀ i, r₂.rect.chain (i, G.O i) = (0 : Fin n → ℤ) i
      · rw [if_pos h2, if_pos h3, if_pos (hj.2 (Or.inl ⟨h2, h3⟩)), juxt, chainValue_add,
          Units.val_mul]
      · rw [if_neg h3, if_neg fun h' => (hj.1 h').elim (fun h' => h3 h'.2) fun h' => h1 h'.1,
          mul_zero]
    · rw [if_neg h2, if_neg fun h' => (hj.1 h').elim (fun h' => h2 h'.1) fun h' => h1 h'.1,
        zero_mul]

/-- The weight of the row of an `O`. -/
theorem weightThrough_single_hAnnulus (hn : 2 ≤ n) (c i : Fin n) :
    weightThrough G χ (Pi.single c 1) (hAnnulus i (finRotate n i)) =
      if i = G.O c then ((∏ a, χ (a, i) : ℤˣ) : ℤ) else 0 := by
  have h : (∀ l, hAnnulus i (finRotate n i) (l, G.O l) = (Pi.single c 1 : Fin n → ℤ) l) ↔
      i = G.O c := by
    simp only [hAnnulus_finRotate_apply hn, Pi.single_apply]
    refine ⟨fun h => ?_, fun h l => if_congr ?_ rfl rfl⟩
    · by_contra hne
      have := h c
      rw [if_neg fun e => hne e.symm, if_pos rfl] at this
      exact zero_ne_one this
    · rw [h, G.O.injective.eq_iff]
  rw [weightThrough, if_congr h rfl rfl, chainValue_hAnnulus hn]

/-- The weight of the column of an `O`. -/
theorem weightThrough_single_vAnnulus (hn : 2 ≤ n) (c i : Fin n) :
    weightThrough G χ (Pi.single c 1) (vAnnulus i (finRotate n i)) =
      if i = c then ((∏ l, χ (i, l) : ℤˣ) : ℤ) else 0 := by
  have h : (∀ l, vAnnulus i (finRotate n i) (l, G.O l) = (Pi.single c 1 : Fin n → ℤ) l) ↔
      i = c := by
    simp only [vAnnulus_finRotate_apply hn, Pi.single_apply]
    refine ⟨fun h => ?_, fun h l => by rw [h]⟩
    by_contra hne
    have := h i
    rw [if_pos rfl, if_neg hne] at this
    exact one_ne_zero this
  rw [weightThrough, if_congr h rfl rfl, chainValue_vAnnulus hn]

/-- **The homotopy through an `O`.**  The weighted count of the rectangles that contain the `O` of
the column `c` and no other is a homotopy between the row and the column of this `O`. -/
theorem weightedCount_homotopy (hn : 2 ≤ n) (S : SignAssignment n) (c : Fin n)
    (v : Perm (Fin n) →₀ ℤ) :
    weightedCount S.sign (weightThrough G χ 0)
          (weightedCount S.sign (weightThrough G χ (Pi.single c 1)) v) +
        weightedCount S.sign (weightThrough G χ (Pi.single c 1))
          (weightedCount S.sign (weightThrough G χ 0) v) =
      (((∏ a, χ (a, G.O c) : ℤˣ) : ℤ) - ((∏ l, χ (c, l) : ℤˣ) : ℤ)) • v := by
  rw [add_comm, weightedCount_comp_add S (weightThrough_single_mul G χ c), Finset.sum_sub_distrib]
  simp only [weightThrough_single_hAnnulus G χ hn, weightThrough_single_vAnnulus G χ hn,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The cells with an `O`. -/
def oCells (G : Diagram n) : Set (Fin n × Fin n) :=
  {p | G.O p.1 = p.2}

/-- A rectangle avoids the cells with an `O` when it has multiplicity zero at each of them. -/
theorem avoids_oCells {r : RectB n} : r.Avoids (oCells G) ↔ ∀ i, r.chain (i, G.O i) = 0 :=
  ⟨fun h i => h _ rfl, fun h p hp => by
    obtain ⟨i, l⟩ := p
    obtain rfl : G.O i = l := hp
    exact h i⟩

/-- The count of the rectangles without an `O` as a weighted count. -/
theorem avoidingBoundary_oCells_eq {σ S : EmptyRectB n → ℤˣ}
    (h : ∀ r : EmptyRectB n, (∀ i, r.rect.chain (i, G.O i) = 0) →
      σ r = chainValue χ r.rect.chain * S r) :
    avoidingBoundary ℤ σ (oCells G) = weightedCount S (weightThrough G χ 0) := by
  refine Finsupp.lhom_ext fun x c => ?_
  classical
  rw [weightedCount_single]
  refine (linearCombination_single _ _ _).trans ?_
  refine congrArg (c • ·) (Finset.sum_congr rfl fun r _ => ?_)
  by_cases hr : ∀ i, r.rect.chain (i, G.O i) = 0
  · have e : weightThrough G χ 0 r.rect.chain = (chainValue χ r.rect.chain : ℤ) := if_pos hr
    rw [if_pos ((avoids_oCells G).2 hr), h r hr, e, mul_comm, Units.val_mul]
    rfl
  · have e : weightThrough G χ 0 r.rect.chain = 0 := if_neg hr
    rw [if_neg fun h' => hr ((avoids_oCells G).1 h'), e, mul_zero, single_zero]

/-- **Two kinds of signs.**  Let the squares of the signs `σ` that contain no `O` anticommute.  On
the rectangles without an `O` they are the sign assignment `S` up to gauge, or the homology of these
rectangles is killed by two. -/
theorem exists_gauge_or_two_smul_mem_range (S : SignAssignment n) {σ : EmptyRectB n → ℤˣ}
    (hσ : ∀ r₁ r₂ r₁' r₂' : EmptyRectB n,
      r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
      juxt r₁ r₂ = juxt r₁' r₂' → (∀ i, juxt r₁ r₂ (i, G.O i) = 0) → [r₁, r₂, r₁', r₂'].Nodup →
      σ r₁ * σ r₂ = -(σ r₁' * σ r₂')) :
    (∃ f : Perm (Fin n) → ℤˣ, ∀ r : EmptyRectB n, (∀ i, r.rect.chain (i, G.O i) = 0) →
      σ r = f r.src * f r.tgt * S.sign r) ∨
    ∀ v, avoidingBoundary ℤ σ (oCells G) v = 0 →
      (2 : ℤ) • v ∈ LinearMap.range (avoidingBoundary ℤ σ (oCells G)) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := isEmpty_emptyRect_of_lt_two hn
    exact Or.inl ⟨fun _ => 1, fun r => isEmptyElim r⟩
  have hT : IsFreeFlat G.O fun r => σ r * S.sign r := fun r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 h7 => by
    rw [mul_mul_mul_comm, hσ r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h6 h7,
      S.sq r₁ r₂ r₁' r₂' h1 h2 h3 h4 h5 h7, neg_mul_neg, mul_mul_mul_comm]
  obtain ⟨f, u, hf⟩ := hT.exists_gauge
  set χ := lastColumnSigns u with hχ
  have hfree : ∀ r : EmptyRectB n, (∀ i, r.rect.chain (i, G.O i) = 0) →
      σ r = chainValue χ r.rect.chain * (regauge S f).sign r := fun r hr => by
    rw [regauge, ← mul_assoc, mul_comm (chainValue χ _), ← hf r hr, mul_assoc, Int.units_mul_self,
      mul_one]
  by_cases hu : ∀ l, u (finRotate n l) = u l
  · refine Or.inl ⟨f, fun r hr => ?_⟩
    have h1 : chainValue χ r.rect.chain = 1 := Finset.prod_eq_one fun p _ => by
      rw [hχ, lastColumnSigns, hu, Int.units_mul_self, ite_self, one_zpow]
    rw [hfree r hr, h1, one_mul, regauge]
  push Not at hu
  obtain ⟨l, hl⟩ := hu
  refine Or.inr fun v hv => ?_
  set d := avoidingBoundary ℤ σ (oCells G)
  have hd : d = weightedCount (regauge S f).sign (weightThrough G χ 0) :=
    avoidingBoundary_oCells_eq G χ hfree
  have hrow : ∏ a, χ (a, l) = -1 := by
    rw [Finset.prod_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · rw [hχ, lastColumnSigns, if_pos (by simp; omega)]
      revert hl
      generalize u l = p, u (finRotate n l) = q
      revert p q
      decide
    · intro b _ hb
      rw [hχ, lastColumnSigns, if_neg]
      exact fun h => hb (Fin.ext (by simp at h ⊢; omega))
    · simp
  have hcol : ∀ c, ∏ l, χ (c, l) = 1 := fun c => by
    simp only [hχ, lastColumnSigns]
    split_ifs
    · rw [Finset.prod_mul_distrib, Equiv.prod_comp (finRotate n) u, Int.units_mul_self]
    · exact Finset.prod_const_one
  have h := weightedCount_homotopy G χ hn (regauge S f) (G.O.symm l) v
  rw [← hd, hv, map_zero, add_zero, G.O.apply_symm_apply, hrow, hcol] at h
  refine ⟨-weightedCount (regauge S f).sign
    (weightThrough G χ (Pi.single (G.O.symm l) 1)) v, ?_⟩
  rw [map_neg, h, ← neg_smul]
  rfl

end ComparisonTheorems.HatHomology

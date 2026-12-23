/-
The edge maps of a cube of circle algebras: multiples of Khovanov's merge and split.
-/
import Canon.Lemmas.Dowlin.CircleAlgebra
import Canon.Lemmas.Khovanov.CubeCommutes

/-!
# Edge maps between algebras of circles

Let `f : Pt → A` and `g : Pt → B` send points to the circles of two smoothings that differ by a
merge or a split at the points `p`, `q`.  A map between the quotients of `K[A]` and `K[B]` by the
differences of squares that is linear over `K[Pt]` is multiplication by some `z`.  If `z` has
degree `0` at a merge and `1` at a split, it is a multiple of `Dowlin.edgeFactor`, and on the
square-free monomials without a marked circle it is this multiple of Khovanov's edge map.

## Main results

* `Dowlin.exists_rename_eq_smul_edgeFactor`: the map is a multiple of the standard one.
* `Dowlin.coeff_rename_mul`: its matrix is a multiple of `KhovanovB.CubeCommutes.edgeCoeff`.
-/

open MvPolynomial KhovanovB.CubeCommutes

namespace Dowlin

variable {K : Type*} [Field K] {Pt A B : Type*}

/-- The standard element of an edge: `X_p + X_q` at a split, `1` at a merge. -/
noncomputable def edgeFactor [DecidableEq A] (f : Pt → A) (p q : Pt) : MvPolynomial Pt K :=
  if f p = f q then X p + X q else 1

variable [DecidableEq A] [Fintype B] {f : Pt → A} {g : Pt → B} {p q : Pt}

omit [Fintype B] in
/-- The value of the standard element of an edge at the vector of ones is not zero. -/
theorem eval_one_edgeFactor (f : Pt → A) (p q : Pt) :
    eval (fun _ => (1 : K)) (edgeFactor f p q) = if f p = f q then 2 else 1 := by
  unfold edgeFactor
  split_ifs <;> norm_num

/-- **The edge element is a multiple of the standard one.** -/
theorem exists_rename_eq_smul_edgeFactor [CharZero K] (hms : MergeOrSplit f g p q)
    {z : MvPolynomial Pt K} (hz : (rename g z).IsHomogeneous (if f p = f q then 1 else 0))
    (hwd : ∀ r : MvPolynomial Pt K, rename f r ∈ squareIdeal K A →
      rename g (r * z) ∈ squareIdeal K B) :
    ∃ a : K, rename g z = a • rename g (edgeFactor f p q) := by
  unfold edgeFactor
  split_ifs with he
  · rw [if_pos he] at hz
    rw [map_add, rename_X, rename_X]
    refine exists_eq_smul_add_of_sub_mul_mem hz (hms.split he).1 ?_
    have h := hwd (X p - X q) (by simp [he])
    simpa using h
  · rw [if_neg he] at hz
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hz
    exact ⟨coeff 0 (rename g z), by rw [map_one, smul_eq_C_mul, mul_one, ← hz]⟩

variable [Fintype A] [DecidableEq B] [Fintype Pt]

omit [DecidableEq A] [Fintype B] [Fintype A] [DecidableEq B] [Fintype Pt] in
/-- Away from an edge the circles at its two ends are the same. -/
theorem off_iff (hms : MergeOrSplit f g p q) {z : Pt} (hp : f z ≠ f p) (hq : f z ≠ f q) (u : Pt) :
    g u = g z ↔ f u = f z := by
  rcases hms with h | h
  · rw [h.2.2 u z]
    tauto
  · refine ⟨h.of_fine_eq, fun e => ?_⟩
    rcases (h.2.2 u z).1 e with e' | ⟨-, e'⟩
    · exact e'
    · exact absurd ((h.coarse_eq_iff z).2 e') hp

/-- **Khovanov's structure constants** are the coefficients of the standard element times the
square-free monomial of a label. -/
theorem coeff_rename_prod_mul_edgeFactor (hms : MergeOrSplit f g p q)
    (hg : Function.Surjective g) {e : A → Pt} (he : ∀ a, f (e a) = a)
    (hep : f p = f q → e (f p) = p) (ℓ : A → Bool) (ℓ' : B → Bool) :
    coeff (labelExp ℓ') (rename g ((∏ a, X (e a) ^ (ℓ a).toNat) * edgeFactor f p q)) =
      (edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' : K) := by
  classical
  set m : B →₀ ℕ := ∑ a, Finsupp.single (g (e a)) (ℓ a).toNat with hm
  have hmon : rename g (∏ a, X (e a) ^ (ℓ a).toNat) = (monomial m 1 : MvPolynomial B K) := by
    rw [map_prod, hm, monomial_sum_one]
    exact Finset.prod_congr rfl fun a _ => by rw [map_pow, rename_X, X_pow_eq_monomial]
  have hval : ∀ z : Pt, m (g z) = ∑ a, if g (e a) = g z then (ℓ a).toNat else 0 := fun z => by
    rw [hm, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun a _ => Finsupp.single_apply
  have hoff : ∀ z, f z ≠ f p → f z ≠ f q → m (g z) = (ℓ (f z)).toNat := fun z hp hq => by
    rw [hval, Fintype.sum_eq_single (f z) fun a ha => if_neg fun h => ha
      ((he a).symm.trans ((off_iff hms hp hq _).1 h)), if_pos ((off_iff hms hp hq _).2 (he _))]
  set O : Prop := ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) with hO
  have hnat : ∀ x y : Bool, x.toNat = y.toNat → y = x := by decide
  by_cases hpq : f p = f q
  · have R := hms.split hpq
    have hmp : m (g p) = (ℓ (f p)).toNat := by
      rw [hval, Fintype.sum_eq_single (f p) fun a ha => if_neg fun h => ha
        ((he a).symm.trans (R.of_fine_eq h)), if_pos (by rw [hep hpq])]
    have hmq : m (g q) = 0 := by
      rw [hval]
      refine Finset.sum_eq_zero fun a _ => if_neg fun h => ?_
      have ha : a = f p := (he a).symm.trans ((R.of_fine_eq h).trans hpq.symm)
      rw [ha, hep hpq] at h
      exact R.1 h
    have key : ∀ i j : ℕ, (m + Finsupp.single (g p) i + Finsupp.single (g q) j = labelExp ℓ' ↔
        O ∧ (ℓ (f p)).toNat + i = (ℓ' (g p)).toNat ∧ j = (ℓ' (g q)).toNat) := by
      intro i j
      have hgp : g q ≠ g p := fun h => R.1 h.symm
      constructor
      · intro h
        refine ⟨fun z hp hq => ?_, ?_, ?_⟩
        · have h' := DFunLike.congr_fun h (g z)
          rw [Finsupp.add_apply, Finsupp.add_apply, hoff z hp hq, Finsupp.single_eq_of_ne,
            Finsupp.single_eq_of_ne, add_zero, add_zero, labelExp_apply] at h'
          · exact hnat _ _ h'
          · exact fun h'' => hq (R.of_fine_eq h'')
          · exact fun h'' => hp (R.of_fine_eq h'')
        · have h' := DFunLike.congr_fun h (g p)
          simpa [hmp, R.1] using h'
        · have h' := DFunLike.congr_fun h (g q)
          simpa [hmq, hgp] using h'
      · rintro ⟨h1, h2, h3⟩
        ext b
        obtain ⟨z, rfl⟩ := hg b
        by_cases hp : f z = f p
        · rcases (R.coarse_eq_iff z).1 hp with h | h
          · simp [h, hmp, R.1, h2]
          · simp [h, hmq, hgp, h3]
        · have hq : f z ≠ f q := hpq ▸ hp
          rw [Finsupp.add_apply, Finsupp.add_apply, hoff z hp hq, Finsupp.single_eq_of_ne,
            Finsupp.single_eq_of_ne, add_zero, add_zero, labelExp_apply, h1 z hp hq]
          · exact fun h'' => hq (R.of_fine_eq h'')
          · exact fun h'' => hp (R.of_fine_eq h'')
    have key₁ := key 1 0
    have key₂ := key 0 1
    simp only [Finsupp.single_zero, add_zero] at key₁ key₂
    rw [map_mul, hmon, edgeFactor, if_pos hpq, map_add, rename_X, rename_X, mul_add, coeff_add,
      X, X, monomial_mul, monomial_mul, one_mul, coeff_monomial, coeff_monomial, if_congr key₁
      rfl rfl, if_congr key₂ rfl rfl, edgeCoeff, if_pos hpq]
    by_cases h : O
    · rw [if_pos (show ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) from h)]
      cases ℓ (f p) <;> cases ℓ' (g p) <;> cases ℓ' (g q) <;> simp [h, comulCoeff]
    · rw [if_neg fun h' => h h'.1, if_neg fun h' => h h'.1,
        if_neg (show ¬∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) from h)]
      simp
  · have R := hms.merge hpq
    have hmp : m (g p) = (ℓ (f p)).toNat + (ℓ (f q)).toNat := by
      rw [hval, Fintype.sum_eq_add (f p) (f q) hpq fun a ha => if_neg fun h => by
        rcases (R.coarse_eq_iff (e a)).1 h with h' | h'
        · exact ha.1 ((he a).symm.trans h')
        · exact ha.2 ((he a).symm.trans h')]
      rw [if_pos ((R.coarse_eq_iff _).2 (Or.inl (he _))),
        if_pos ((R.coarse_eq_iff _).2 (Or.inr (he _)))]
    have key : m = labelExp ℓ' ↔
        O ∧ (ℓ (f p)).toNat + (ℓ (f q)).toNat = (ℓ' (g p)).toNat := by
      constructor
      · intro h
        refine ⟨fun z hp hq => hnat _ _ ?_, ?_⟩
        · rw [← hoff z hp hq, h, labelExp_apply]
        · rw [← hmp, h, labelExp_apply]
      · rintro ⟨h1, h2⟩
        ext b
        obtain ⟨z, rfl⟩ := hg b
        by_cases hon : g z = g p
        · rw [hon, hmp, labelExp_apply, h2]
        · rw [R.coarse_eq_iff, not_or] at hon
          rw [hoff z hon.1 hon.2, labelExp_apply, h1 z hon.1 hon.2]
    rw [map_mul, hmon, edgeFactor, if_neg hpq, map_one (rename g), mul_one, coeff_monomial,
      if_congr key rfl rfl, edgeCoeff, if_neg hpq]
    by_cases h : O
    · rw [if_pos (show ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) from h)]
      cases ℓ (f p) <;> cases ℓ (f q) <;> cases ℓ' (g p) <;> simp [h, mulCoeff]
    · rw [if_neg fun h' => h h'.1,
        if_neg (show ¬∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) from h)]
      simp

/-- **The matrix of an edge map** on the square-free monomials without a marked circle. -/
theorem coeff_rename_mul (hms : MergeOrSplit f g p q) (hf : Function.Surjective f)
    (hg : Function.Surjective g) {z : MvPolynomial Pt K} {a : K}
    (hz : rename g z = a • rename g (edgeFactor f p q))
    (hwd : ∀ r : MvPolynomial Pt K, rename f r ∈ squareIdeal K A →
      rename g (r * z) ∈ squareIdeal K B)
    (pt : Pt) (r : MvPolynomial Pt K) {ℓ' : B → Bool} (hℓ' : ℓ' (g pt) = false) :
    coeff (labelExp ℓ') (rename g (r * z)) =
      a * ∑ ℓ : {ℓ : A → Bool // ℓ (f pt) = false}, coeff (labelExp ℓ.1) (rename f r) *
        (edgeCoeff f g p q mulCoeff comulCoeff ℓ.1 ℓ' : K) := by
  obtain ⟨e₀, he₀⟩ := hf.hasRightInverse
  set e := Function.update e₀ (f p) p with hedef
  have he : ∀ c, f (e c) = c := fun c => by
    rcases eq_or_ne c (f p) with rfl | hc
    · simp [hedef]
    · simpa [hedef, Function.update_of_ne hc] using he₀ c
  have hep : f p = f q → e (f p) = p := fun _ => Function.update_self ..
  set L : {ℓ : A → Bool // ℓ (f pt) = false} → MvPolynomial Pt K :=
    fun ℓ => ∏ c, X (e c) ^ (ℓ.1 c).toNat with hL
  set rest := r - ∑ ℓ, coeff (labelExp ℓ.1) (rename f r) • L ℓ with hrest
  have hLf : ∀ ℓ, rename f (L ℓ) = monomial (labelExp ℓ.1) 1 := fun ℓ => by
    rw [monomial_labelExp, hL, map_prod]
    exact Finset.prod_congr rfl fun c _ => by rw [map_pow, rename_X, he]
  -- the rest lies in the ideal of the squares and the marked circle
  have h0 : rename f rest ∈ squareIdeal K A ⊔ Ideal.span {X (f pt)} := by
    rw [mem_sup_span_X_iff]
    intro ℓ hℓ
    simp only [hrest, map_sub, map_sum, map_smul, hLf, coeff_sub, coeff_sum, coeff_smul,
      coeff_monomial, smul_eq_mul]
    rw [Fintype.sum_eq_single ⟨ℓ, hℓ⟩]
    · simp
    · intro ℓ₂ hne
      rw [if_neg fun h => hne (Subtype.ext (labelExp_injective h)), mul_zero]
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 h0
  obtain ⟨w₀, rfl⟩ := Ideal.mem_span_singleton'.1 hj
  obtain ⟨w, rfl⟩ := rename_surjective f hf w₀
  have h1 : rename g ((rest - w * X pt) * z) ∈ squareIdeal K B :=
    hwd _ (by rw [map_sub, map_mul, rename_X, ← hij, add_sub_cancel_right]; exact hi)
  have h2 : rename g (rest * z) ∈ squareIdeal K B ⊔ Ideal.span {X (g pt)} := by
    have h : rename g (rest * z) =
        rename g ((rest - w * X pt) * z) + rename g (w * z) * X (g pt) := by
      rw [← rename_X g pt, ← map_mul, ← map_add]
      congr 1
      ring
    rw [h]
    exact add_mem (Ideal.mem_sup_left h1)
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  have h3 := (mem_sup_span_X_iff (g pt) _).1 h2 ℓ' hℓ'
  have hr : r * z = rest * z + ∑ ℓ, coeff (labelExp ℓ.1) (rename f r) • (L ℓ * z) := by
    simp only [hrest, sub_mul, Finset.sum_mul, smul_mul_assoc, sub_add_cancel]
  rw [hr, map_add, coeff_add, h3, zero_add, map_sum, coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul, map_mul, hz, mul_smul_comm, coeff_smul, smul_eq_mul,
    ← map_mul, coeff_rename_prod_mul_edgeFactor hms hg he hep]
  ring

end Dowlin

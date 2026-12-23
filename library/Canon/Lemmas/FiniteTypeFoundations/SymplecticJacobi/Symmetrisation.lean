import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Associativity

/-!
# The symmetrisation of symplectic Jacobi diagrams

The symmetrisation `χ` sends a diagram with coloured legs to the average of all orders of its legs,
in the space of the diagrams with ordered legs modulo the STU-like relation. It is an isomorphism,
and `SymplecticJacobi.Space.chiInverse` is the formula of its inverse.

## Main result

* `SymplecticJacobi.Space.exists_symmetrisation`: the formula is that of the inverse of `χ`.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SymplecticJacobi

open Jacobi Jacobi.GaussianParts Function

namespace Space

variable {H : Type} [AddCommGroup H] [Module ℚ H] {ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ}
variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]

/-- The formula as a sum over unordered pairs. -/
theorem chiInverse_eq_glueWeighted {r : L → L → Prop} (hr : ∀ a b, r a b → ¬ r b a) (c : L → H)
    (x : Jacobi.Space ℚ L) :
    chiInverse ω r c x = glueWeighted ω (precedingHalf r) c (strutFree x) := by
  rw [chiInverse, LinearMap.comp_apply, contraction_eq_glueWeighted]
  intro a b h
  exact precedingHalf_of_not fun hba => h (precedingHalf_of_not (hr b a hba))

/-- The involution that exchanges two points. -/
abbrev swapPair (a b : L) : LegPairs L := ⟨Equiv.swap a b, fun l => Equiv.swap_apply_self a b l⟩

/-- The only pair of the exchange of two points. -/
theorem movedPairs_swapPair {a b : L} (hab : a ≠ b) : movedPairs (swapPair a b).1 = {s(a, b)} := by
  ext z
  induction z using Sym2.ind with
  | _ u v =>
    rw [mk_mem_movedPairs_iff, Finset.mem_singleton, Sym2.eq_iff]
    constructor
    · rintro ⟨h, huv⟩
      rcases eq_or_ne u a with rfl | hua
      · exact .inl ⟨rfl, by simpa [eq_comm] using h⟩
      rcases eq_or_ne u b with rfl | hub
      · exact .inr ⟨rfl, by simpa [eq_comm] using h⟩
      exact absurd ((Equiv.swap_apply_of_ne_of_ne hua hub).symm.trans h) huv
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨Equiv.swap_apply_left _ _, hab⟩
      · exact ⟨Equiv.swap_apply_right _ _, hab.symm⟩

/-- An alternating form is skew. -/
theorem form_neg (hω : ∀ x, ω x x = 0) (x y : H) : ω x y = - ω y x := by
  have h := hω (x + y)
  simp only [map_add, LinearMap.add_apply, hω] at h
  linarith

/-- Exchanging the points of a pair changes the sum of gluings by the gluings of that pair. -/
theorem glueWeighted_swap (hω : ∀ x, ω x x = 0) {k k' : L → L → ℚ} {a b : L} (hab : a ≠ b)
    (h : ∀ x y, k x y = (if x = a ∧ y = b then 1 / 2 else if x = b ∧ y = a then - 1 / 2
      else 0) + k' x y) (c : L → H) (x : Jacobi.Space ℚ L) :
    glueWeighted ω k c x = glueWeighted ω k' c x + ω (c a) (c b) •
      glueWeighted ω (fun u v : {l : L // (swapPair a b).1 l = l} => k' u.1 v.1) (fun u => c u.1)
        (Jacobi.Space.contract ℚ 0 (swapPair a b).1 (swapPair a b).2 x) := by
  set δ : L → L → ℚ := fun x y => if x = a ∧ y = b then 1 / 2 else if x = b ∧ y = a then - 1 / 2
    else 0 with hδ
  have hk : k = δ + k' := funext fun x => funext fun y => h x y
  rw [hk, ← sum_glueWeighted]
  let i : LegPairs L := ⟨id, fun _ => rfl⟩
  have hi : i ≠ swapPair a b := fun e => hab
    ((congrFun (congrArg Subtype.val e) a).trans (Equiv.swap_apply_left a b))
  have hnot (m : LegPairs L) (hm : ∀ z ∈ movedPairs m.1, z = s(a, b)) :
      m = i ∨ m = swapPair a b := by
    rcases (movedPairs m.1).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
    · refine .inl (legPairs_ext_of_movedPairs (h0.trans ?_))
      simp [movedPairs, i]
    · refine .inr (legPairs_ext_of_movedPairs ?_)
      rw [movedPairs_swapPair hab]
      exact Finset.eq_singleton_iff_unique_mem.2 ⟨hm z hz ▸ hz, hm⟩
  rw [Fintype.sum_eq_add i (swapPair a b) hi fun m hm => ?_]
  · congr 1
    · have h1 : GaussianParts.pairWeight (pairFormWeight ω δ c) i.1 = 1 := by
        simp [GaussianParts.pairWeight, movedPairs, i]
      rw [h1, one_smul]
      change glueWeighted ω _ _ (Jacobi.Space.contract ℚ 0 id (fun _ => rfl) x) = _
      rw [contract_id, glueWeighted_relabelLegs]
      rfl
    · rw [GaussianParts.pairWeight, movedPairs_swapPair hab, Finset.prod_singleton]
      congr 1
      simp [pairFormWeight, hδ, hab, hab.symm, form_neg hω (c b) (c a)]
      ring
  · obtain ⟨z, hz, hne⟩ : ∃ z ∈ movedPairs m.1, z ≠ s(a, b) := by
      by_contra hcon
      push Not at hcon
      exact (hnot m hcon).elim hm.1 hm.2
    have h0 : pairFormWeight ω δ c z = 0 := by
      induction z using Sym2.ind with
      | _ u v =>
        rw [Ne, Sym2.eq_iff, not_or] at hne
        have h1 : ¬ (v = a ∧ u = b) := fun h => hne.2 ⟨h.2, h.1⟩
        have h2 : ¬ (v = b ∧ u = a) := fun h => hne.1 ⟨h.2, h.1⟩
        simp [pairFormWeight, hδ, hne.1, hne.2, h1, h2]
    rw [GaussianParts.pairWeight, Finset.prod_eq_zero hz h0, zero_smul]

/-- Exchanging the two points of a pair in the order changes the sign of the weight. -/
theorem pairWeight_mul_swap (hω : ∀ x, ω x x = 0) (k : L → L → ℚ) (c : L → H) (m : LegPairs L)
    {a : L} (ha : m.1 a ≠ a) (π : Equiv.Perm L) :
    GaussianParts.pairWeight (pairFormWeight ω (fun u v => k ((π * Equiv.swap a (m.1 a)) u)
        ((π * Equiv.swap a (m.1 a)) v)) c) m.1 =
      - GaussianParts.pairWeight (pairFormWeight ω (fun u v => k (π u) (π v)) c) m.1 := by
  have hz := mk_mem_movedPairs ha
  rw [GaussianParts.pairWeight, GaussianParts.pairWeight, ← Finset.mul_prod_erase _ _ hz,
    ← Finset.mul_prod_erase _ _ hz, ← neg_mul]
  congr 1
  · simp [pairFormWeight, form_neg hω (c (m.1 a)) (c a)]
  · refine Finset.prod_congr rfl fun z hz' => ?_
    induction z using Sym2.ind with
    | _ u v =>
      obtain ⟨hne, hm⟩ := Finset.mem_erase.1 hz'
      obtain ⟨rfl, huv⟩ := (mk_mem_movedPairs_iff m u v).1 hm
      have hua : u ≠ a := fun e => hne (by rw [e])
      have hum : u ≠ m.1 a := fun e => hne (by rw [e, m.2, Sym2.eq_swap])
      have hva : m.1 u ≠ a := fun e => hum (by rw [← e, m.2])
      have hvm : m.1 u ≠ m.1 a := fun e => hua (by rw [← m.2 u, e, m.2])
      simp [pairFormWeight, Equiv.swap_apply_of_ne_of_ne hua hum,
        Equiv.swap_apply_of_ne_of_ne hva hvm]

/-- The average of the sums of gluings over all orders of the points is no gluing at all. -/
theorem sum_glueWeighted_perm (hω : ∀ x, ω x x = 0) (k : L → L → ℚ) (c : L → H)
    (x : Jacobi.Space ℚ L) :
    ∑ π : Equiv.Perm L, glueWeighted ω (fun a b => k (π a) (π b)) c x =
      (Fintype.card L).factorial • ofSpace c x := by
  simp only [glueWeighted_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Fintype.sum_eq_single ⟨id, fun _ => rfl⟩ fun m hm => ?_]
  · have h1 (w : Sym2 L → ℚ) : GaussianParts.pairWeight w id = 1 := by
      simp [GaussianParts.pairWeight, movedPairs]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm]
    rw [contract_id, ofSpace_relabelLegs, nsmul_eq_mul, mul_one, Nat.cast_smul_eq_nsmul]
    rfl
  · obtain ⟨a, ha⟩ : ∃ a, m.1 a ≠ a := by
      by_contra hcon
      push Not at hcon
      exact hm (Subtype.ext (funext hcon))
    have h := Fintype.sum_equiv (Equiv.mulRight (Equiv.swap a (m.1 a)))
      (fun π => - GaussianParts.pairWeight (pairFormWeight ω (fun u v => k (π u) (π v)) c) m.1)
      (fun π => GaussianParts.pairWeight (pairFormWeight ω (fun u v => k (π u) (π v)) c) m.1)
      fun π => (pairWeight_mul_swap hω k c m ha π).symm
    rw [Finset.sum_neg_distrib] at h
    rw [self_eq_neg.1 h.symm, zero_smul]

omit [AddCommGroup H] [Module ℚ H] in
/-- A graph with coloured points, modulo `R`, with its points in all orders: the average. -/
def orderAverage (R : Submodule ℚ (Coloured H)) (n : ℕ) (c : L → H) :
    Jacobi.Space ℚ L →ₗ[ℚ] Coloured H ⧸ R :=
  (n.factorial : ℚ)⁻¹ • ∑ e : L ≃ Fin n,
    R.mkQ ∘ₗ coloured (c ∘ e.symm) ∘ₗ Jacobi.Space.relabelLegs ℚ e

omit [AddCommGroup H] [Module ℚ H] in
theorem orderAverage_apply (R : Submodule ℚ (Coloured H)) (n : ℕ) (c : L → H)
    (x : Jacobi.Space ℚ L) :
    orderAverage R n c x = (n.factorial : ℚ)⁻¹ • ∑ e : L ≃ Fin n,
      R.mkQ (coloured (c ∘ e.symm) (Jacobi.Space.relabelLegs ℚ e x)) := by
  simp [orderAverage]

omit [AddCommGroup H] [Module ℚ H] in
/-- The average does not depend on the names of the points. -/
theorem orderAverage_relabelLegs (R : Submodule ℚ (Coloured H)) (n : ℕ) (c : M → H) (e : L ≃ M)
    (x : Jacobi.Space ℚ L) :
    orderAverage R n c (Jacobi.Space.relabelLegs ℚ e x) = orderAverage R n (c ∘ e) x := by
  rw [orderAverage_apply, orderAverage_apply]
  congr 1
  refine (Fintype.sum_equiv (e.equivCongr (Equiv.refl (Fin n))) _ _ fun f => ?_).symm
  have hf : e.trans (e.equivCongr (Equiv.refl (Fin n)) f) = f := Equiv.ext fun l => by simp
  have hc : c ∘ (e.equivCongr (Equiv.refl (Fin n)) f).symm = (c ∘ e) ∘ f.symm := rfl
  rw [Jacobi.Space.relabelLegs_relabelLegs, hf, hc]

/-- The **symmetrisation**: a diagram goes to the average of all orders of its legs. -/
def symmetrisation (R : Submodule ℚ (Coloured H))
    (hstrut : ∀ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H), ¬ D.LegsOnVertices →
      coloured c (Jacobi.Space.of ℚ n D) ∈ R)
    (hlin : ∀ (m : ℕ) (c : Fin m → H) (l : Fin m) (r : ℚ) (a b : H) (y : Jacobi.Space ℚ (Fin m)),
      coloured (update c l (r • a + b)) y - r • coloured (update c l a) y -
        coloured (update c l b) y ∈ R) : Space H →ₗ[ℚ] Coloured H ⧸ R :=
  have hlin' {L : Type} [Fintype L] [DecidableEq L] (c : L → H) (l : L) (r : ℚ) (a b : H)
      (n : ℕ) : orderAverage R n (update c l (r • a + b)) =
        r • orderAverage R n (update c l a) + orderAverage R n (update c l b) := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, orderAverage_apply]
    rw [smul_comm, ← smul_add]
    congr 1
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [update_comp_equiv, Equiv.symm_symm]
    rw [← map_smul, ← map_add, ← sub_eq_zero, ← map_sub, ← sub_sub]
    exact (Submodule.Quotient.mk_eq_zero R).2 (hlin _ _ _ _ _ _ _)
  lift (fun L _ _ c => orderAverage R (Fintype.card L) c)
    (fun L L' _ _ _ _ e c x => by
      rw [orderAverage_relabelLegs, Fintype.card_congr e])
    (fun L _ _ c l a b => by
      have := hlin' c l 1 a b (Fintype.card L)
      rwa [one_smul, one_smul] at this)
    (fun L _ _ c l r a => by
      have h0 := hlin' c l 1 0 0 (Fintype.card L)
      have := hlin' c l r a 0 (Fintype.card L)
      rw [one_smul, one_smul, add_zero, left_eq_add] at h0
      rwa [h0, add_zero, add_zero] at this)
    (fun n m D c hD => by
      rw [orderAverage_apply]
      refine (congrArg _ (Finset.sum_eq_zero fun e _ => ?_)).trans (smul_zero _)
      rw [Jacobi.Space.relabelLegs_of]
      exact (Submodule.Quotient.mk_eq_zero R).2
        (hstrut _ _ _ _ fun h => hD ((legsOnVertices_map_iff D _ _).1 h)))

/-- The symmetrisation of a diagram. -/
theorem symmetrisation_ofFin {R : Submodule ℚ (Coloured H)} (hstrut) (hlin) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) : symmetrisation R hstrut hlin (ofFin D c) =
      (m.factorial : ℚ)⁻¹ • ∑ π : Equiv.Perm (Fin m), R.mkQ (coloured (c ∘ π)
        (Jacobi.Space.relabelLegs ℚ π.symm (Jacobi.Space.of ℚ n D))) := by
  unfold symmetrisation
  rw [lift_ofFin, Fintype.card_fin, orderAverage_apply]
  exact congrArg _ (Fintype.sum_equiv (Equiv.inv _) _ _ fun π => rfl)

/-- Exchanging two neighbours in the order changes the coefficients at this pair alone. -/
theorem precedingHalf_swap {m : ℕ} {a b : Fin m} (hab : a ⋖ b) (x y : Fin m) :
    precedingHalf (· < ·) x y = (if x = a ∧ y = b then 1 / 2 else if x = b ∧ y = a then - 1 / 2
      else 0) + precedingHalf (fun u v => Equiv.swap a b u < Equiv.swap a b v) x y := by
  have h : (a : ℕ) + 1 = b := by
    have := hab.1
    by_contra hne
    exact hab.2 (c := ⟨a + 1, by omega⟩) (by simp [Fin.lt_def]) (by simp only [Fin.lt_def]; omega)
  simp only [precedingHalf, Equiv.swap_apply_def, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | norm_num

/-- The formula respects the STU-like relation. -/
theorem chiInverse_sub_swap (hω : ∀ x, ω x x = 0) {m k : ℕ} (c : Fin m → H) {a b : Fin m}
    (hab : a ⋖ b) (e : {l // Equiv.swap a b l = l} ≃o Fin k) {y : Jacobi.Space ℚ (Fin m)}
    (hy : strutFree y = y) :
    chiInverse ω (· < ·) c y - chiInverse ω (· < ·) (c ∘ Equiv.swap a b)
      (Jacobi.Space.relabelLegs ℚ (Equiv.swap a b) y) =
    ω (c a) (c b) • chiInverse ω (· < ·) (fun i => c (e.symm i)) (Jacobi.Space.relabelLegs ℚ
      e.toEquiv (Jacobi.Space.contract ℚ 0 (Equiv.swap a b) (Equiv.swap_apply_self a b) y)) := by
  have hc : (c ∘ Equiv.swap a b) ∘ Equiv.swap a b = c := funext fun l => by simp
  have hce : (fun i => c (e.symm i)) ∘ e.toEquiv = fun u => c u.1 := funext fun l => by simp
  have hcon := strutFree_contract (swapPair a b) y
  rw [hy] at hcon
  rw [chiInverse_relabelLegs, chiInverse_relabelLegs, hc, hce,
    chiInverse_eq_glueWeighted (fun _ _ h => h.asymm),
    chiInverse_eq_glueWeighted (fun _ _ h => h.asymm),
    chiInverse_eq_glueWeighted (fun _ _ h => h.asymm), hy,
    glueWeighted_swap hω hab.ne (precedingHalf_swap hab), add_sub_cancel_left]
  congr 1
  refine (congrArg _ hcon.symm).trans ?_
  congr 2
  refine funext fun u => funext fun v => ?_
  have h : Equiv.swap a b u.1 < Equiv.swap a b v.1 ↔ e u < e v := by
    rw [show Equiv.swap a b u.1 = u.1 from u.2, show Equiv.swap a b v.1 = v.1 from v.2]
    exact e.lt_iff_lt.symm
  by_cases huv : e u < e v
  · exact (precedingHalf_of (r := fun u v => Equiv.swap a b u < Equiv.swap a b v) (h.2 huv)).trans
      (precedingHalf_of (r := fun u v => e u < e v) huv).symm
  · exact (precedingHalf_of_not (r := fun u v => Equiv.swap a b u < Equiv.swap a b v)
      (mt h.1 huv)).trans (precedingHalf_of_not (r := fun u v => e u < e v) huv).symm

/-- The average of the formula over all orders is the diagram itself. -/
theorem sum_chiInverse_perm (hω : ∀ x, ω x x = 0) {n m : ℕ} (D : Diagram (Fin n) (Fin m))
    (c : Fin m → H) : ∑ π : Equiv.Perm (Fin m),
      chiInverse ω (fun a b => π a < π b) c (Jacobi.Space.of ℚ n D) = m.factorial • ofFin D c := by
  have h (π : Equiv.Perm (Fin m)) := chiInverse_eq_glueWeighted (ω := ω)
    (r := fun a b => π a < π b) (fun _ _ h => h.asymm) c (Jacobi.Space.of ℚ n D)
  rw [Finset.sum_congr rfl fun π _ => h π]
  refine (sum_glueWeighted_perm hω (precedingHalf (· < ·)) c _).trans ?_
  rw [Fintype.card_fin, strutFree_of]
  split_ifs with hD
  · rw [ofSpace_of]
  · rw [ofFin_eq_zero hD, map_zero]

/-- **The formula `chiInverse` is that of the inverse of the symmetrisation.**  Let `R` be spanned
by the relations of the diagrams with ordered and coloured legs `0 < 1 < ⋯ < m - 1`: there is no
strut, a diagram is linear in the colours, and exchanging two neighbours `a < b` of colours `x` and
`y` changes it by `ω x y` times the diagram in which these two legs are glued (the STU-like
relation).  The symmetrisation `χ`, which sends a diagram to the average of all orders of its legs,
is an isomorphism onto the quotient by `R`, and its inverse is given by `chiInverse`. -/
theorem exists_symmetrisation (hω : ∀ x, ω x x = 0) {R : Submodule ℚ (Coloured H)}
    (hR : R = Submodule.span ℚ (
      {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H),
        ¬ D.LegsOnVertices ∧ x = coloured c (Jacobi.Space.of ℚ n D)} ∪
      {x | ∃ (m : ℕ) (c : Fin m → H) (l : Fin m) (r : ℚ) (a b : H) (y : Jacobi.Space ℚ (Fin m)),
        x = coloured (update c l (r • a + b)) y - r • coloured (update c l a) y -
          coloured (update c l b) y} ∪
      {x | ∃ (n m k : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) (a b : Fin m)
        (e : {l // Equiv.swap a b l = l} ≃o Fin k), D.LegsOnVertices ∧ a ⋖ b ∧
        x = coloured c (Jacobi.Space.of ℚ n D) - coloured (c ∘ Equiv.swap a b)
            (Jacobi.Space.relabelLegs ℚ (Equiv.swap a b) (Jacobi.Space.of ℚ n D)) -
          ω (c a) (c b) • coloured (fun i => c (e.symm i)) (Jacobi.Space.relabelLegs ℚ e.toEquiv
            (Jacobi.Space.contract ℚ 0 (Equiv.swap a b) (Equiv.swap_apply_self a b)
              (Jacobi.Space.of ℚ n D)))})) :
    ∃ χ : Space H ≃ₗ[ℚ] Coloured H ⧸ R,
      (∀ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H), χ (ofFin D c) =
        (m.factorial : ℚ)⁻¹ • ∑ π : Equiv.Perm (Fin m), R.mkQ (coloured (c ∘ π)
          (Jacobi.Space.relabelLegs ℚ π.symm (Jacobi.Space.of ℚ n D)))) ∧
      ∀ (m : ℕ) (c : Fin m → H) (y : Jacobi.Space ℚ (Fin m)),
        χ.symm (R.mkQ (coloured c y)) = chiInverse ω (· < ·) c y := by
  classical
  have hstrut (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) (h : ¬ D.LegsOnVertices) :
      coloured c (Jacobi.Space.of ℚ n D) ∈ R :=
    hR ▸ Submodule.subset_span (.inl (.inl ⟨n, m, D, c, h, rfl⟩))
  have hlin (m : ℕ) (c : Fin m → H) (l : Fin m) (r : ℚ) (a b : H) (y : Jacobi.Space ℚ (Fin m)) :
      coloured (update c l (r • a + b)) y - r • coloured (update c l a) y -
        coloured (update c l b) y ∈ R :=
    hR ▸ Submodule.subset_span (.inl (.inr ⟨m, c, l, r, a, b, y, rfl⟩))
  have hstu (n m k : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) (a b : Fin m)
      (e : {l // Equiv.swap a b l = l} ≃o Fin k) (hD : D.LegsOnVertices) (hab : a ⋖ b) :
      coloured c (Jacobi.Space.of ℚ n D) - coloured (c ∘ Equiv.swap a b)
          (Jacobi.Space.relabelLegs ℚ (Equiv.swap a b) (Jacobi.Space.of ℚ n D)) -
        ω (c a) (c b) • coloured (fun i => c (e.symm i)) (Jacobi.Space.relabelLegs ℚ e.toEquiv
          (Jacobi.Space.contract ℚ 0 (Equiv.swap a b) (Equiv.swap_apply_self a b)
            (Jacobi.Space.of ℚ n D))) ∈ R :=
    hR ▸ Submodule.subset_span (.inr ⟨n, m, k, D, c, a, b, e, hD, hab, rfl⟩)
  let σ₀ : Coloured H →ₗ[ℚ] Space H := DirectSum.toModule ℚ _ _ fun p => chiInverse ω (· < ·) p.2
  have hσ₀ {m : ℕ} (c : Fin m → H) (y : Jacobi.Space ℚ (Fin m)) :
      σ₀ (coloured c y) = chiInverse ω (· < ·) c y :=
    DirectSum.toModule_lof (M := fun p : Σ m : ℕ, Fin m → H => Jacobi.Space ℚ (Fin p.1)) ℚ
      (φ := fun p => chiInverse ω (· < ·) p.2) ⟨m, c⟩ y
  have hker : R ≤ LinearMap.ker σ₀ := by
    rw [hR, Submodule.span_le]
    rintro _ ((⟨n, m, D, c, hD, rfl⟩ | ⟨m, c, l, r, a, b, y, rfl⟩) |
      ⟨n, m, k, D, c, a, b, e, hD, hab, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, hσ₀, chiInverse, LinearMap.comp_apply, strutFree_of,
        if_neg hD, map_zero]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sub, map_smul, hσ₀, hσ₀, hσ₀]
      obtain ⟨h1, h2⟩ := exists_linearMap_contraction_update ω (precedingHalf (· < ·)) c l
        (strutFree y)
      simp only [chiInverse, LinearMap.comp_apply, h1, h2, add_sub_cancel_left, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sub, map_smul, hσ₀, hσ₀, hσ₀,
        chiInverse_sub_swap hω c hab e (by rw [strutFree_of, if_pos hD]), sub_self]
  let σ : Coloured H ⧸ R →ₗ[ℚ] Space H := R.liftQ σ₀ hker
  let χ := symmetrisation R hstrut hlin
  have hσχ : σ ∘ₗ χ = LinearMap.id := hom_ext fun n m D c => by
    rw [LinearMap.comp_apply, symmetrisation_ofFin, map_smul, map_sum]
    change _ • ∑ π : Equiv.Perm (Fin m), σ₀ (coloured (c ∘ π) _) = _
    rw [Fintype.sum_equiv (Equiv.inv _) _ (fun π : Equiv.Perm (Fin m) =>
      chiInverse ω (fun a b => π a < π b) c (Jacobi.Space.of ℚ n D)) fun π => ?_,
      sum_chiInverse_perm hω, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]
    · rfl
    · rw [hσ₀, chiInverse_relabelLegs, comp_assoc, Equiv.self_comp_symm, comp_id]
      rfl
  have hsurj (m : ℕ) : ∀ (c : Fin m → H) (y : Jacobi.Space ℚ (Fin m)),
      R.mkQ (coloured c y) ∈ LinearMap.range χ := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have hswap (n : ℕ) (a b : Fin m) (hab : a ⋖ b) (c : Fin m → H)
          (D : Diagram (Fin n) (Fin m)) (hD : D.LegsOnVertices) :
          R.mkQ (coloured c (Jacobi.Space.of ℚ n D)) - R.mkQ (coloured (c ∘ Equiv.swap a b)
            (Jacobi.Space.relabelLegs ℚ (Equiv.swap a b) (Jacobi.Space.of ℚ n D))) ∈
              LinearMap.range χ := by
        let e := (Fintype.orderIsoFinOfCardEq {l // Equiv.swap a b l = l} rfl).symm
        have h := (Submodule.Quotient.mk_eq_zero R).2 (hstu n m _ D c a b e hD hab)
        rw [← Submodule.mkQ_apply, map_sub, map_sub, map_smul, sub_eq_zero] at h
        rw [h]
        refine Submodule.smul_mem _ _ (ih _ ?_ _ _)
        refine (Fintype.card_subtype_lt (x := a) ?_).trans_eq (Fintype.card_fin m)
        rw [Equiv.swap_apply_left]
        exact hab.ne'
      have hperm (n : ℕ) (π : Equiv.Perm (Fin m)) (c : Fin m → H) (D : Diagram (Fin n) (Fin m))
          (hD : D.LegsOnVertices) : R.mkQ (coloured c (Jacobi.Space.of ℚ n D)) -
            R.mkQ (coloured (c ∘ π) (Jacobi.Space.relabelLegs ℚ π.symm (Jacobi.Space.of ℚ n D))) ∈
              LinearMap.range χ := by
        have hπ : π ∈ Submonoid.closure {τ : Equiv.Perm (Fin m) |
            ∃ a b, a ⋖ b ∧ τ = Equiv.swap a b} := by
          cases m with
          | zero => exact Subsingleton.elim 1 π ▸ Submonoid.one_mem _
          | succ m =>
            refine Submonoid.closure_mono ?_ ((Equiv.Perm.mclosure_swap_castSucc_succ m).symm ▸
              Submonoid.mem_top π)
            rintro _ ⟨i, rfl⟩
            exact ⟨_, _, ⟨i.castSucc_lt_succ, fun j h h' => by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h h'; omega⟩, rfl⟩
        induction hπ using Submonoid.closure_induction generalizing c D with
        | mem _ h =>
          obtain ⟨a, b, hab, rfl⟩ := h
          exact hswap n a b hab c D hD
        | one =>
          have h1 : Jacobi.Space.relabelLegs ℚ (Equiv.symm (1 : Equiv.Perm (Fin m)))
              (Jacobi.Space.of ℚ n D) = Jacobi.Space.of ℚ n D := relabelLegs_refl' _
          rw [h1, Equiv.Perm.coe_one, comp_id, sub_self]
          exact Submodule.zero_mem _
        | mul π τ _ _ h1 h2 =>
          have h := Submodule.add_mem _ (h1 c D hD) (h2 (c ∘ π) (D.relabelLegs π.symm)
            ((legsOnVertices_map_iff D _ _).2 hD))
          rw [← Jacobi.Space.relabelLegs_of, Jacobi.Space.relabelLegs_relabelLegs,
            sub_add_sub_cancel] at h
          exact h
      have hof (n : ℕ) (c : Fin m → H) (D : Diagram (Fin n) (Fin m)) :
          R.mkQ (coloured c (Jacobi.Space.of ℚ n D)) ∈ LinearMap.range χ := by
        by_cases hD : D.LegsOnVertices
        · have h1 : (m.factorial : ℚ)⁻¹ • ∑ π : Equiv.Perm (Fin m),
              (R.mkQ (coloured c (Jacobi.Space.of ℚ n D)) - R.mkQ (coloured (c ∘ π)
                (Jacobi.Space.relabelLegs ℚ π.symm (Jacobi.Space.of ℚ n D)))) ∈ LinearMap.range χ :=
            Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ => hperm n π c D hD)
          rw [Finset.sum_sub_distrib, smul_sub, ← symmetrisation_ofFin hstrut hlin,
            Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)] at h1
          exact (Submodule.sub_mem_iff_left _ (LinearMap.mem_range_self χ _)).1 h1
        · rw [show R.mkQ (coloured c (Jacobi.Space.of ℚ n D)) = 0 from
            (Submodule.Quotient.mk_eq_zero R).2 (hstrut n m D c hD)]
          exact Submodule.zero_mem _
      intro c y
      have h : (LinearMap.range χ).mkQ ∘ₗ R.mkQ ∘ₗ coloured c = 0 :=
        Jacobi.Space.hom_ext fun n D => (Submodule.Quotient.mk_eq_zero _).2 (hof n c D)
      exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h y)
  have htop : LinearMap.range χ = ⊤ := by
    have h : (LinearMap.range χ).mkQ ∘ₗ R.mkQ = 0 := DirectSum.linearMap_ext ℚ fun p =>
      LinearMap.ext fun y => (Submodule.Quotient.mk_eq_zero _).2 (hsurj p.1 p.2 y)
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨w, rfl⟩ := R.mkQ_surjective z
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h w)
  have hχσ : χ ∘ₗ σ = LinearMap.id := LinearMap.ext fun z => by
    obtain ⟨w, rfl⟩ := LinearMap.range_eq_top.1 htop z
    exact congrArg χ (LinearMap.congr_fun hσχ w)
  exact ⟨LinearEquiv.ofLinearMap χ σ hχσ hσχ, fun n m D c => symmetrisation_ofFin hstrut hlin D c,
    fun m c y => hσ₀ c y⟩

end Space

end SymplecticJacobi

end FiniteTypeFoundations

end

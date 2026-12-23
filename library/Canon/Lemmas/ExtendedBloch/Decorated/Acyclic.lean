import Canon.Lemmas.ExtendedBloch.Decorated.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The complex of decorated simplices is acyclic

The alternating face sum squares to zero, and every cycle bounds: finitely many vectors leave room
for one more vector independent of all of them, and a cone from it on a decorated simplex needs
one new logarithm for each vertex.

## Main results

* `DecoratedSimplex.boundary_boundary`
* `DecoratedSimplex.exists_boundary_eq`
-/

noncomputable section

open Complex CrossRatioCocycle Finset

namespace DecoratedSimplex

variable {k : ℕ}

/-- The double alternating sum of a function of the omitted pair vanishes. -/
theorem sum_sum_succAbove {A : Type*} [AddCommGroup A] (g : (Fin k → Fin (k + 2)) → A) :
    ∑ i : Fin (k + 2), ∑ j : Fin (k + 1),
      ((-1 : ℤ) ^ (i : ℕ) * (-1) ^ (j : ℕ)) • g (i.succAbove ∘ j.succAbove) = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => if h : x.2.castSucc < x.1 then
      (x.2.castSucc, x.1.pred (Fin.ne_zero_of_lt h))
    else (x.2.succ, x.1.castPred (Fin.ne_last_of_lt (lt_of_le_of_lt (not_lt.1 h)
      (Fin.castSucc_lt_succ (i := x.2))))))
    ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩ -
    dsimp only
    split_ifs with h
    · have hi : (j.val : ℕ) < i.val := h
      have he : i.succAbove ∘ j.succAbove =
          j.castSucc.succAbove ∘ (i.pred (Fin.ne_zero_of_lt h)).succAbove := by
        funext l
        have hj := j.isLt
        have hl := l.isLt
        ext
        simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
          Fin.val_pred]
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
      rw [← he, ← add_smul]
      convert zero_smul ℤ (g (i.succAbove ∘ j.succAbove)) using 2
      simp only [Fin.val_castSucc, Fin.val_pred]
      obtain ⟨d, hd⟩ : ∃ d, i.val = d + 1 := ⟨i.val - 1, by omega⟩
      rw [hd, pow_succ, Nat.add_sub_cancel]
      ring
    · have hi : i.val ≤ j.val := not_lt.1 h
      have hne : i ≠ Fin.last (k + 1) :=
        Fin.ne_last_of_lt (lt_of_le_of_lt (not_lt.1 h) (Fin.castSucc_lt_succ (i := j)))
      have he : i.succAbove ∘ j.succAbove = j.succ.succAbove ∘ (i.castPred hne).succAbove := by
        funext l
        have hj := j.isLt
        have hl := l.isLt
        ext
        simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ,
          Fin.coe_castPred]
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega
      rw [← he, ← add_smul]
      convert zero_smul ℤ (g (i.succAbove ∘ j.succAbove)) using 2
      simp only [Fin.val_succ, Fin.coe_castPred, pow_succ]
      ring
  · rintro ⟨i, j⟩ - -
    dsimp only
    split_ifs with h
    · exact fun e => absurd (congrArg Prod.fst e) h.ne
    · intro e
      have h' : i.val ≤ j.val := not_lt.1 h
      have := congrArg Fin.val (congrArg Prod.fst e)
      simp only [Fin.val_succ] at this
      omega
  · rintro ⟨i, j⟩ -
    by_cases h : j.castSucc < i
    · have h' : j.val < i.val := h
      simp only [dif_pos h]
      rw [dif_neg (by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_pred]
        omega)]
      ext <;> simp
    · have h' : i.val ≤ j.val := not_lt.1 h
      simp only [dif_neg h]
      rw [dif_pos (by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.coe_castPred, Fin.val_succ]
        omega)]
      ext <;> simp

/-- The boundary squares to zero. -/
theorem boundary_boundary (c : Chain (k + 2)) : boundary k (boundary (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single σ a =>
    rw [boundary_single, map_zsmul, map_sum]
    simp only [map_zsmul, boundary_single, Finset.smul_sum, smul_smul]
    have h := sum_sum_succAbove fun f : Fin k → Fin (k + 2) =>
      if hf : Function.Injective f then a • Finsupp.single (σ.comap ⟨f, hf⟩) (1 : ℤ) else 0
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dif_pos (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective), smul_smul,
      mul_comm a, one_mul]
    rfl

/-- Some vector is independent of finitely many given ones. -/
theorem exists_independent (S : Finset SignedVec) : ∃ v : SignedVec, ∀ u ∈ S, areaSq v u ≠ 0 := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (S.image fun u => u.rep.1 / u.rep.2)
  refine ⟨.mk (t, 1) (by simp), fun u hu => ?_⟩
  rw [← u.mk_rep, areaSq_mk, pow_ne_zero_iff two_ne_zero]
  intro h
  simp only [area, one_mul] at h
  have h2 : u.rep.2 ≠ 0 := fun h2 => by
    rw [h2, mul_zero, zero_sub, neg_eq_zero] at h
    exact u.rep_ne_zero (Prod.ext h h2)
  exact ht (Finset.mem_image.2 ⟨u, hu, (eq_div_iff h2).2 (sub_eq_zero.1 h) |>.symm⟩)

namespace Simplex

/-- A simplex all whose vertices are independent of `v`. -/
def Avoids (σ : Simplex k) (v : SignedVec) : Prop :=
  ∀ i, areaSq v (σ.vertex i) ≠ 0

/-- Faces of a simplex avoiding `v` avoid it. -/
theorem Avoids.face {σ : Simplex (k + 1)} {v : SignedVec} (h : σ.Avoids v) (i : Fin (k + 1)) :
    (σ.face i).Avoids v :=
  fun j => h (i.succAbove j)

/-- The cone from `v`, with principal logarithms at `v`. -/
def cone (σ : Simplex k) (v : SignedVec) (h : σ.Avoids v) : Simplex (k + 1) where
  vertex := Fin.cons v σ.vertex
  len := Fin.cons (Fin.cons 0 fun j => log (areaSq v (σ.vertex j)) / 2)
    fun i => Fin.cons (log (areaSq v (σ.vertex i)) / 2) (σ.len i)
  len_comm i j := by
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [σ.len_comm]
  len_self i := by
    cases i using Fin.cases <;> simp [σ.len_self]
  exp_len i j hij := by
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simp [mul_div_cancel₀, exp_log (h j)]
    | succ i => cases j using Fin.cases with
      | zero => simp [mul_div_cancel₀, exp_log (h i), areaSq_comm (σ.vertex i)]
      | succ j => simpa using σ.exp_len i j fun e => hij (congrArg Fin.succ e)

/-- The face of a cone opposite to the new vertex. -/
theorem cone_face_zero (σ : Simplex k) (v : SignedVec) (h : σ.Avoids v) :
    (σ.cone v h).face 0 = σ := by
  ext <;> simp [cone]

/-- The other faces of a cone are cones of faces. -/
theorem cone_face_succ (σ : Simplex (k + 1)) (v : SignedVec) (h : σ.Avoids v) (i : Fin (k + 1)) :
    (σ.cone v h).face i.succ = (σ.face i).cone v (h.face i) := by
  refine Simplex.ext ?_ fun a b _ => ?_
  · funext a
    cases a using Fin.cases <;> simp [cone]
  · cases a using Fin.cases <;> cases b using Fin.cases <;> simp [cone]

end Simplex

open scoped Classical in
/-- The cone from `v` on chains, zero on simplices meeting `v`. -/
def coneChain (v : SignedVec) (k : ℕ) : Chain k →+ Chain (k + 1) :=
  Finsupp.liftAddHom fun σ => zmultiplesHom _
    (if h : σ.Avoids v then Finsupp.single (σ.cone v h) 1 else 0)

/-- The cone on a simplex avoiding `v`. -/
theorem coneChain_single (v : SignedVec) (σ : Simplex k) (a : ℤ) (h : σ.Avoids v) :
    coneChain v k (Finsupp.single σ a) = a • Finsupp.single (σ.cone v h) 1 := by
  rw [coneChain, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, dif_pos h]

/-- The cone is a contracting homotopy on simplices avoiding `v`. -/
theorem boundary_coneChain (v : SignedVec) (c : Chain (k + 1))
    (hc : ∀ σ ∈ c.support, σ.Avoids v) :
    boundary (k + 1) (coneChain v (k + 1) c) + coneChain v k (boundary k c) = c := by
  classical
  conv_rhs => rw [← Finsupp.sum_single c]
  nth_rewrite 1 [← Finsupp.sum_single c]
  nth_rewrite 2 [← Finsupp.sum_single c]
  simp only [Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [coneChain_single v σ _ (hc σ hσ), map_zsmul, boundary_single, one_smul, boundary_single,
    map_zsmul, map_sum, Fin.sum_univ_succ, ← smul_add, Simplex.cone_face_zero, add_assoc,
    ← Finset.sum_add_distrib, Finset.sum_eq_zero fun i _ => ?_]
  · simp [Finsupp.smul_single]
  · rw [map_zsmul, coneChain_single v _ _ ((hc σ hσ).face i), one_smul, Simplex.cone_face_succ _ _
      (hc σ hσ), Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

/-- **Every cycle of decorated simplices bounds.** -/
theorem exists_boundary_eq (c : Chain (k + 1)) (hc : boundary k c = 0) :
    ∃ b : Chain (k + 2), boundary (k + 1) b = c := by
  classical
  obtain ⟨v, hv⟩ := exists_independent (c.support.biUnion fun σ => Finset.univ.image σ.vertex)
  refine ⟨coneChain v (k + 1) c, ?_⟩
  have h := boundary_coneChain v c fun σ hσ i =>
    hv _ (Finset.mem_biUnion.2 ⟨σ, hσ, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  rwa [hc, map_zero, add_zero] at h

/-- The empty simplex. -/
def emptySimplex : Simplex 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- There is exactly one simplex with no vertices. -/
theorem simplex_zero_eq (σ : Simplex 0) : σ = emptySimplex :=
  Simplex.ext (funext fun i => i.elim0) fun i => i.elim0

end DecoratedSimplex

end

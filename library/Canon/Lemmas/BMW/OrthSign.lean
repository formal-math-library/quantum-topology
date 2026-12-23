/-
The symmetry of determinant minus one of an orthogonal vector braiding datum.
-/
import Canon.Lemmas.Hopf.FRT.VectorHalfTurn
import Canon.Lemmas.Hopf.FRT.VectorQuotient

/-!
# A symmetry of determinant `-1` of the orthogonal series

For `N ≥ 2` the matrix `-1` for odd `N`, and for even `N` the exchange of the two middle letters,
is a symmetry of the braiding, the cup and the cap of the orthogonal vector datum. It multiplies
the functions of length `N` that kill the relations by `-1`.

* `BMW.middleSwap`: the exchange of the two middle letters.
* `BMW.IsVector.exists_sign_symmetry`: the symmetry and its value on the top forms.
-/

open Finset Matrix Bialgebra.FRT YangBaxter

universe u

namespace BMW

variable {k : Type u} [Field k] {N : ℕ}

/-- The exchange of the two middle letters; the identity for odd `N`. -/
def middleSwap (a : Fin N) : Fin N :=
  if 2 * (a : ℕ) + 2 = N ∨ 2 * (a : ℕ) = N then a.rev else a

/-- The exchange is an involution. -/
theorem middleSwap_middleSwap (a : Fin N) : middleSwap (middleSwap a) = a := by
  simp only [middleSwap, Fin.ext_iff, apply_ite Fin.val, Fin.val_rev]
  have := a.isLt
  split_ifs <;> omega

/-- The exchange is injective. -/
theorem middleSwap_inj {a b : Fin N} : middleSwap a = middleSwap b ↔ a = b :=
  ⟨fun h => by rw [← middleSwap_middleSwap a, h, middleSwap_middleSwap], fun h => h ▸ rfl⟩

/-- The exchange commutes with the reversal. -/
theorem middleSwap_rev (a : Fin N) : middleSwap a.rev = (middleSwap a).rev := by
  simp only [middleSwap, Fin.ext_iff, apply_ite Fin.val, apply_ite Fin.rev, Fin.val_rev]
  have := a.isLt
  split_ifs <;> omega

/-- The exchange keeps the order of two letters that are not opposite. -/
theorem middleSwap_lt_iff {a b : Fin N} (h : b ≠ a.rev) :
    middleSwap a < middleSwap b ↔ a < b := by
  simp only [Ne, middleSwap, Fin.ext_iff, Fin.lt_def, apply_ite Fin.val, Fin.val_rev] at h ⊢
  have := a.isLt
  have := b.isLt
  split_ifs <;> omega

/-- A middle letter and its opposite have the weight one. -/
theorem vectorWeight_middle (q : k) {a : Fin N} (h : middleSwap a ≠ a) :
    vectorWeight 1 N q a = 1 ∧ vectorWeight 1 N q a.rev = 1 := by
  have ha : 2 * (a : ℕ) + 2 = N ∨ 2 * (a : ℕ) = N := by
    by_contra hc
    exact h (if_neg hc)
  have key : ∀ b : Fin N, (2 * (b : ℕ) + 2 = N ∨ 2 * (b : ℕ) = N) →
      vectorWeight 1 N q b = 1 := fun b hb => by
    rw [vectorWeight]
    split_ifs with h1
    · rfl
    · have h2 : (N : ℤ) - 1 - 2 * (b : ℤ) = -1 := by omega
      simp [vectorRho, h2]
  refine ⟨key a ha, key a.rev ?_⟩
  rw [Fin.val_rev]
  omega

/-- The exchange keeps the weights. -/
theorem vectorWeight_middleSwap (q : k) (a : Fin N) :
    vectorWeight 1 N q (middleSwap a) = vectorWeight 1 N q a := by
  by_cases h : middleSwap a = a
  · rw [h]
  · rw [show middleSwap a = a.rev by
      unfold middleSwap at h ⊢
      split_ifs with hc
      · rfl
      · exact absurd (if_neg hc) h, (vectorWeight_middle q h).1, (vectorWeight_middle q h).2]

/-- The exchange keeps the braiding of the orthogonal series. -/
theorem vectorBraiding_middleSwap (q : k) (c e a b : Fin N) :
    vectorBraiding 1 N q (middleSwap c, middleSwap e) (middleSwap a, middleSwap b) =
      vectorBraiding 1 N q (c, e) (a, b) := by
  simp only [vectorBraiding, ← middleSwap_rev, middleSwap_inj, Prod.mk.injEq,
    vectorWeight_middleSwap, add_sub_assoc]
  congr 1
  by_cases hb : b = a.rev
  swap
  · simp only [hb, false_and, if_false, middleSwap_lt_iff hb]
  subst hb
  by_cases hce : c = e.rev
  swap
  · rw [if_neg, if_neg, if_neg, if_neg] <;> rintro ⟨h1, h2⟩
    all_goals first
      | exact hce h2.1
      | exact hce (by rw [h1.1, h1.2, Fin.rev_rev])
  subst hce
  by_cases he : e = a.rev
  · subst he
    simp only [Fin.rev_rev, true_and]
    by_cases hm : middleSwap a = a
    · rw [middleSwap_rev, hm]
    · rw [(vectorWeight_middle q hm).1, (vectorWeight_middle q hm).2]
      split_ifs <;> ring
  · have h' : ¬(e.rev = a ∧ e = a.rev) := fun h => he h.2
    simp only [middleSwap_lt_iff he, h', false_and, if_false]

variable {d : Datum k k (Fin N)} {q : k}

/-- The exchange keeps the functions that kill the relations. -/
theorem IsVector.killsRelations_middleSwap (h : IsVector 1 N q d) {m : ℕ}
    {g : List (Fin N) → k} (hg : d.KillsRelations m g) :
    d.KillsRelations m fun w => g (w.map middleSwap) := by
  intro x y hxy u v
  have hr : ∀ i j, d.relCoeff (middleSwap u) (middleSwap v) (middleSwap i) (middleSwap j) =
      d.relCoeff u v i j := fun i j => by
    simp only [Datum.relCoeff, h.X_eq, vectorBraiding_middleSwap, middleSwap_inj]
  refine Eq.trans ?_ (hg (x.map middleSwap) (y.map middleSwap) (by simpa using hxy)
    (middleSwap u) (middleSwap v))
  let σ : Equiv.Perm (Fin N) := Function.Involutive.toPerm _ middleSwap_middleSwap
  refine Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => ?_
  change _ = d.relCoeff _ _ (middleSwap i) (middleSwap j) *
    g (_ ++ middleSwap i :: middleSwap j :: _)
  simp [hr]

/-- A function that kills the relations of a renamed datum, read on the old letters. -/
theorem Datum.KillsRelations.of_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {d : Datum k k ι} (e : ι ≃ κ) {m : ℕ} {g : List κ → k}
    (hg : (d.reindex e).KillsRelations m g) : d.KillsRelations m fun w => g (w.map e) := by
  intro x y hxy u v
  refine Eq.trans ?_ (hg (x.map e) (y.map e) (by simpa using hxy) (e u) (e v))
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  simp [Datum.relCoeff, Datum.reindex]

open Ext3 in
/-- The exchange on the middle letters of an extension. -/
theorem middleSwap_equivFin (hN : 0 < N) (v : List (Fin N)) :
    (((lo :: v.map mid ++ [hi]).map (Ext3.equivFin N)).map middleSwap) =
      (lo :: (v.map middleSwap).map mid ++ [hi]).map (Ext3.equivFin N) := by
  have h1 : middleSwap (Ext3.equivFin N lo) = Ext3.equivFin N lo := by
    rw [middleSwap, Ext3.equivFin_lo, if_neg (by simp; omega)]
  have h2 : middleSwap (Ext3.equivFin N hi) = Ext3.equivFin N hi := by
    rw [middleSwap, Ext3.equivFin_hi, if_neg (by simp; omega)]
  have h3 : ∀ i : Fin N, middleSwap (Ext3.equivFin N (mid i)) =
      Ext3.equivFin N (mid (middleSwap i)) := fun i => by
    have := i.isLt
    by_cases hc : 2 * (i : ℕ) + 2 = N ∨ 2 * (i : ℕ) = N
    · rw [middleSwap, middleSwap, if_pos hc, if_pos (by rw [Ext3.equivFin_mid]; simp; omega)]
      simp only [Ext3.equivFin_mid, Fin.ext_iff, Fin.val_rev]
      omega
    · rw [middleSwap, middleSwap, if_neg hc, if_neg (by rw [Ext3.equivFin_mid]; simp; omega)]
  simp [h1, h2, h3, Function.comp_def]

variable (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (hq' : q + q⁻¹ ≠ 0)
include hq hz hq'

/-- For even `N` the exchange multiplies the top forms by `-1`. -/
theorem orthDatum_middleSwap : ∀ N : ℕ, 0 < N → N % 2 = 0 → ∀ g : List (Fin N) → k,
    (orthDatum k q hq hz N).KillsRelations N g →
      ∀ w : List (Fin N), w.length = N → g (w.map middleSwap) + g w = 0
  | 0, h, _, _, _, _, _ => absurd h (lt_irrefl 0)
  | 1, _, h, _, _, _, _ => by omega
  | N + 2, _, hev, g, hg, w, hw => by
    have hs : (orthDatum k q hq hz (N + 2)).KillsRelations (N + 2)
        fun w => g (w.map middleSwap) + g w := by
      intro x y hxy u v
      simp only [mul_add, Finset.sum_add_distrib,
        (orthDatum_isVector k q hq hz (N + 2)).killsRelations_middleSwap hg x y hxy u v,
        hg x y hxy u v, add_zero]
    have hqN : (orthDatum k q hq hz N).q + (orthDatum k q hq hz N).q⁻¹ ≠ 0 := by
      rwa [orthDatum_q]
    have hs' := Datum.KillsRelations.of_reindex (Ext3.equivFin N) hs
    have hw' : w = (w.map (Ext3.equivFin N).symm).map (Ext3.equivFin N) := by
      simp [Function.comp_def]
    rw [hw']
    refine hs'.eq_zero_of_inner (orthDatum_isExteriorBounded k q hq hz hq' N) hqN le_rfl
      (fun v hv => ?_) (by simpa using hw)
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · obtain rfl : v = [] := List.length_eq_zero_iff.1 (by omega)
      have h := ((Datum.KillsRelations.of_reindex (Ext3.equivFin 0) hg).extend_rules hqN [] []
        rfl).1.2.2
      simp only [List.nil_append, List.map_cons, List.map_nil] at h
      simp [middleSwap, Ext3.equivFin_lo, Ext3.equivFin_hi] at h ⊢
      rw [h]
      ring
    · have hin := (Datum.KillsRelations.of_reindex (Ext3.equivFin N) hg).inner hqN N rfl
      have := orthDatum_middleSwap N hN (by omega) _ hin v (by omega)
      simp only [middleSwap_equivFin hN]
      exact this

omit hq hz hq'

/-- The values of the transform by a signed permutation. -/
theorem formValue_signedPerm {ι : Type} [Fintype ι] [DecidableEq ι] (c : k) (σ : ι → ι) :
    ∀ (g : List ι → k) (w : List ι),
      Datum.formValue (Matrix.of fun i j => if i = σ j then c else 0) g w =
        c ^ w.length * g (w.map σ)
  | g, [] => by simp [Datum.formValue]
  | g, j :: w => by
    simp only [Datum.formValue, of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ,
      if_true, formValue_signedPerm c σ _ w, List.map_cons, List.length_cons]
    ring

/-- A signed involution intertwines a matrix on words that it keeps. -/
theorem intertwines_signedPerm {ι : Type} [Fintype ι] [DecidableEq ι] (c : k) {σ : ι → ι}
    (hσ : ∀ a, σ (σ a) = a) {a b : ℕ} {g : Matrix (Fin b → ι) (Fin a → ι) k}
    (hg : ∀ I J, c ^ b * g I J = c ^ a * g (σ ∘ I) (σ ∘ J)) :
    Intertwines (Matrix.of fun i j => if i = σ j then c else 0) g := by
  have hW : ∀ (m : ℕ) (I J : Fin m → ι),
      wordMatrix (Matrix.of fun i j => if i = σ j then c else 0) m I J =
        if I = σ ∘ J then c ^ m else 0 := fun m I J => by
    rw [wordMatrix_apply, List.prod_ofFn]
    by_cases h : I = σ ∘ J
    · simp [h]
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
      rw [if_neg h]
      exact prod_eq_zero (mem_univ p) (if_neg hp)
  have hinv : ∀ {m : ℕ} (I J : Fin m → ι), I = σ ∘ J ↔ σ ∘ I = J := fun I J =>
    ⟨fun h => by rw [h]; exact funext fun p => hσ _,
      fun h => by rw [← h]; exact funext fun p => (hσ _).symm⟩
  ext I J
  simp only [Matrix.mul_apply, Matrix.map_apply, Algebra.algebraMap_self, RingHom.id_apply, hW]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero]
  rw [Finset.sum_eq_single_of_mem (σ ∘ I) (mem_univ _) fun K _ hK =>
      if_neg fun h => hK ((hinv _ _).1 h).symm,
    Finset.sum_eq_single_of_mem (σ ∘ J) (mem_univ _) fun K _ hK => if_neg hK,
    if_pos ((hinv _ _).2 rfl), if_pos rfl, hg (σ ∘ I) J, mul_comm]
  congr 2
  exact funext fun p => hσ _

/-- **The symmetry of determinant `-1`**: it intertwines the braiding, the cup and the cap and
multiplies the functions of length `N` that kill the relations by `-1`. -/
theorem IsVector.exists_sign_symmetry (h : IsVector 1 N q d) (hN : 0 < N) (hq' : q + q⁻¹ ≠ 0) :
    ∃ X₀ : Matrix (Fin N) (Fin N) k, Intertwines X₀ d.braidWord ∧ Intertwines X₀ d.capWord ∧
      Intertwines X₀ d.cupWord ∧ ∀ g : List (Fin N) → k, d.KillsRelations N g →
        ∀ w : List (Fin N), w.length = N → Datum.formValue X₀ g w = -g w := by
  have hq : q ≠ 0 := h.q_eq ▸ d.hq
  have hz : q ^ 2 - 1 ≠ 0 := h.q_eq ▸ d.hz
  rcases Nat.even_or_odd' N with ⟨m, hm | hm⟩
  · refine ⟨Matrix.of fun i j => if i = middleSwap j then 1 else 0,
      intertwines_signedPerm 1 middleSwap_middleSwap fun I J => ?_,
      intertwines_signedPerm 1 middleSwap_middleSwap fun I J => ?_,
      intertwines_signedPerm 1 middleSwap_middleSwap fun I J => ?_, fun g hg w hw => ?_⟩
    · simp [Datum.braidWord, h.X_eq, vectorBraiding_middleSwap]
    · simp [Datum.capWord, h.D_eq, ← middleSwap_rev, middleSwap_inj, vectorWeight_middleSwap]
    · simp [Datum.cupWord, h.C_eq, ← middleSwap_rev, middleSwap_inj, vectorWeight_middleSwap]
    · obtain ⟨e1, e2⟩ := (orthDatum_isVector k q hq hz N).X_q_eq h
      have := orthDatum_middleSwap hq hz hq' N hN (by omega) g
        (hg.congr e1.symm e2.symm) w hw
      rw [formValue_signedPerm, one_pow, one_mul]
      exact eq_neg_of_add_eq_zero_left this
  · refine ⟨Matrix.of fun i j => if i = id j then (-1 : k) else 0,
      intertwines_signedPerm (-1) (fun _ => rfl) fun I J => ?_,
      intertwines_signedPerm (-1) (fun _ => rfl) fun I J => ?_,
      intertwines_signedPerm (-1) (fun _ => rfl) fun I J => ?_, fun g _ w hw => ?_⟩
    · simp
    · simp
    · simp
    · rw [formValue_signedPerm, hw, Odd.neg_one_pow ⟨m, hm⟩, List.map_id, neg_one_mul]

end BMW

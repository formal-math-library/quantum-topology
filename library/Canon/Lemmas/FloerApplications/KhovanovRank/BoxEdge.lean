/-
The states and edges of the cube of smoothings of a grid with boxes.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.BoxCube
import Canon.Lemmas.FloerApplications.KhovanovRank.BoxSlot
import Canon.Lemmas.FloerApplications.KhovanovRank.EdgeGauge

/-!
# States and edges of a cube of smoothings

The tuples of slots of the cube are the choices of a smoothing at every box, and the count never
lowers them.  Its block at one choice is a weighted grid plus a scalar, and the cone of its edge
at a box is killed by the derivative of the potential of the crossing in the weight of the first
mark: the weight of the third mark plus the other marks in the row of the first.

## Main declarations

* `FarFloer.KhovanovRank.BoxGrid.cubeBits`, `FarFloer.KhovanovRank.BoxGrid.cubeBits_le_of_ne_zero`.
* `FarFloer.KhovanovRank.BoxGrid.blockMatrix_fibre`: the block of one choice.
* `FarFloer.KhovanovRank.BoxGrid.killsCone_edge`,
  `FarFloer.KhovanovRank.BoxGrid.killsCone_edge_map`.
-/

open Finset Function Matrix Grid

namespace FarFloer.KhovanovRank

section General

variable {A : Type*} [CommRing A]

/-- A square matrix and its copy in other indices are homotopy equivalent. -/
def homotopyEquivalenceSubmatrix {I J : Type*} [Fintype I] [Fintype J] (M : Matrix J J A)
    (e : I ≃ J) :
    LinearMap.HomotopyEquivalence M.vecMulLinear (M.submatrix e e).vecMulLinear where
  toMap := LinearMap.funLeft A A e
  invMap := LinearMap.funLeft A A e.symm
  homotopy := 0
  homotopy' := 0
  toMap_comm v := funext fun i => by
    simp only [Matrix.vecMulLinear_apply, LinearMap.funLeft_apply, Matrix.vecMul, dotProduct,
      Matrix.submatrix_apply]
    exact e.sum_comp fun j => v j * M j (e i)
  invMap_comm v := funext fun j => by
    simp only [Matrix.vecMulLinear_apply, LinearMap.funLeft_apply, Matrix.vecMul, dotProduct,
      Matrix.submatrix_apply]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  invMap_toMap v := funext fun j => by simp [LinearMap.funLeft_apply]
  toMap_invMap v := funext fun i => by simp [LinearMap.funLeft_apply]

/-- **A null-homotopic scalar kills a cone.**  If a block triangular matrix is equivalent to one on
which `z` is null-homotopic, then `z` kills the homology of the cone of its off-diagonal block. -/
theorem killsCone_of_homotopyEquivalence {T K I J : Type*} [Fintype T] [Fintype K] [Fintype I]
    [Fintype J] [DecidableEq K] (M : Matrix T T A) (e : I ⊕ J ≃ T)
    (hlow : ∀ y x, M (e (Sum.inr y)) (e (Sum.inl x)) = 0) (N : Matrix K K A)
    (E : LinearMap.HomotopyEquivalence M.vecMulLinear N.vecMulLinear) {z : A}
    (H : Matrix K K A) (hH : N * H + H * N = z • 1) :
    KillsCone (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl))
      (M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) (M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) z := by
  intro v w hv hw
  set x : T → A := fun t => Sum.elim v w (e.symm t) with hx
  have hsum : ∀ (y : T → A) (t : T), (y ᵥ* M) t =
      ∑ i, y (e (Sum.inl i)) * M (e (Sum.inl i)) t +
        ∑ j, y (e (Sum.inr j)) * M (e (Sum.inr j)) t := by
    intro y t
    simp only [Matrix.vecMul, dotProduct]
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have hlow' : ∀ (y : T → A) i, (y ᵥ* M) (e (Sum.inl i)) =
      ((fun i => y (e (Sum.inl i))) ᵥ* M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) i := by
    intro y i
    rw [hsum]
    simp [hlow, Matrix.vecMul, dotProduct]
  have hup : ∀ (y : T → A) j, (y ᵥ* M) (e (Sum.inr j)) =
      ((fun i => y (e (Sum.inl i))) ᵥ* M.submatrix (e ∘ Sum.inl) (e ∘ Sum.inr)) j +
        ((fun j => y (e (Sum.inr j))) ᵥ* M.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) j := by
    intro y j
    rw [hsum]
    rfl
  have hcyc : M.vecMulLinear x = 0 := by
    funext t
    obtain ⟨i | j, rfl⟩ := e.surjective t
    · rw [Matrix.vecMulLinear_apply, hlow']
      simp [hx, hv]
    · rw [Matrix.vecMulLinear_apply, hup]
      simpa [hx] using congrFun hw j
  have hN : (E.toMap x) ᵥ* N = 0 := by
    have h := E.toMap_comm x
    rwa [hcyc, map_zero] at h
  have hy : E.toMap x ᵥ* H ᵥ* N = z • E.toMap x := by
    have h := congrArg (fun P => E.toMap x ᵥ* P) hH
    simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hN, Matrix.zero_vecMul, zero_add] at h
    rw [h, Matrix.vecMul_smul, Matrix.vecMul_one]
  set y : T → A := E.invMap (E.toMap x ᵥ* H) - z • E.homotopy x with hydef
  have hD : y ᵥ* M = z • x := by
    have h1 := E.invMap_comm (E.toMap x ᵥ* H)
    rw [Matrix.vecMulLinear_apply N, hy, map_smul, E.invMap_toMap, hcyc, map_zero, add_zero] at h1
    rw [← Matrix.vecMulLinear_apply, hydef, map_sub, h1, map_smul, smul_add, add_sub_cancel_right]
  refine ⟨fun i => y (e (Sum.inl i)), fun j => y (e (Sum.inr j)), funext fun i => ?_,
    funext fun j => ?_⟩
  · rw [← hlow', hD]
    simp [hx]
  · rw [Pi.add_apply, ← hup, hD]
    simp [hx]

end General

namespace BoxGrid

variable {n : ℕ} {R : Type*} [CommRing R] {ι : Type*} (G : BoxGrid n R ι)

/-- The slots of a choice of a smoothing at every box. -/
noncomputable def bitSlot (b : ι → Bool) (c : Fin n) : Fin 3 := by
  classical exact if h : ∃ i, G.mid i = c then cond (b h.choose) 1 0 else 0

/-- The slot of a box. -/
theorem bitSlot_mid (b : ι → Bool) (i : ι) : G.bitSlot b (G.mid i) = cond (b i) 1 0 := by
  have h : ∃ j, G.mid j = G.mid i := ⟨i, rfl⟩
  rw [bitSlot, dif_pos h, G.mid_injective h.choose_spec]

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The slots of a choice are slots of the cube. -/
theorem bitSlot_mem (b : ι → Bool) (c : Fin n) : G.bitSlot b c ∈ G.cubeSlots univ c := by
  by_cases h : ∃ i, G.mid i = c
  · obtain ⟨i, rfl⟩ := h
    rw [bitSlot_mid, cubeSlots, if_pos ⟨i, mem_univ i, rfl⟩]
    cases b i <;> simp
  · rw [bitSlot, dif_neg h, cubeSlots, if_neg fun ⟨i, _, hi⟩ => h ⟨i, hi⟩, if_neg h]
    simp

/-- The tuples of slots of the cube are the choices of a smoothing at every box. -/
noncomputable def cubeBits : SlotTuple (G.cubeSlots univ) ≃ (ι → Bool) where
  toFun σ i := decide (σ.1 (G.mid i) = 1)
  invFun b := ⟨G.bitSlot b, G.bitSlot_mem b⟩
  left_inv σ := by
    refine Subtype.ext (funext fun c => ?_)
    have h := σ.2 c
    by_cases hc : ∃ i, G.mid i = c
    · obtain ⟨i, rfl⟩ := hc
      rw [cubeSlots, if_pos ⟨i, mem_univ i, rfl⟩] at h
      simp only [bitSlot_mid]
      rcases mem_insert.1 h with h | h
      · simp [h]
      · simp [mem_singleton.1 h]
    · rw [cubeSlots, if_neg fun ⟨i, _, hi⟩ => hc ⟨i, hi⟩, if_neg hc, mem_singleton] at h
      simp [bitSlot, hc, h]
  right_inv b := funext fun i => by
    cases hb : b i <;> simp [bitSlot_mid, hb]

omit [DecidableEq ι] in
/-- The slot of a box in a choice. -/
theorem cubeBits_symm_mid (b : ι → Bool) (i : ι) :
    (G.cubeBits.symm b).1 (G.mid i) = cond (b i) 1 0 :=
  G.bitSlot_mid b i

/-- Switching one choice switches the slot of that box. -/
theorem cubeBits_symm_update (b : ι → Bool) (i : ι) :
    (G.cubeBits.symm (update b i true)).1 = update (G.cubeBits.symm b).1 (G.mid i) 1 := by
  funext c
  show G.bitSlot (update b i true) c = _
  by_cases h : ∃ j, G.mid j = c
  · obtain ⟨j, rfl⟩ := h
    rcases eq_or_ne j i with rfl | hj
    · rw [bitSlot_mid, update_self, update_self]
      rfl
    · rw [bitSlot_mid, update_of_ne hj, update_of_ne (G.mid_injective.ne hj), cubeBits_symm_mid]
  · rw [update_of_ne fun e => h ⟨i, e.symm⟩]
    show G.bitSlot _ c = G.bitSlot b c
    rw [bitSlot, bitSlot, dif_neg h, dif_neg h]

variable [CharP R 2]

omit [Fintype ι] [DecidableEq ι] in
/-- **The count never lowers a slot.** -/
theorem slot_le_of_blockMatrix_ne_zero {A : Fin n → Finset (Fin 3)}
    {x y : Equiv.Perm (Fin n) × SlotTuple A} (h : G.blockMatrix 0 A x y ≠ 0) (c : Fin n) :
    x.2.1 c ≤ y.2.1 c :=
  le_of_not_gt fun hlt => h (G.totalMatrix_apply_eq_zero_of_lt 0 (fun _ _ => rfl) hlt)

omit [DecidableEq ι] in
/-- The choices of smoothings are never lowered. -/
theorem cubeBits_le_of_ne_zero {x y : Equiv.Perm (Fin n) × SlotTuple (G.cubeSlots univ)}
    (h : G.blockMatrix 0 (G.cubeSlots univ) x y ≠ 0) : G.cubeBits x.2 ≤ G.cubeBits y.2 := by
  intro i
  have hle := G.slot_le_of_blockMatrix_ne_zero h (G.mid i)
  have hy := y.2.2 (G.mid i)
  rw [cubeSlots, if_pos ⟨i, mem_univ i, rfl⟩] at hy
  show decide _ ≤ decide _
  refine Bool.le_iff_imp.2 fun hx => decide_eq_true ?_
  rw [of_decide_eq_true hx] at hle
  rcases mem_insert.1 hy with hy | hy
  · rw [hy] at hle
    exact absurd hle (by decide)
  · exact mem_singleton.1 hy

omit [Fintype ι] [DecidableEq ι] in
/-- The product of a diagonal step up and the step down is the weight. -/
theorem line_diag_mul (c : Fin n) (j : Fin n) (s : Fin 3) :
    (G.line (0 : ι → R) c).up j s s * (G.line (0 : ι → R) c).down j s s =
      (G.line (0 : ι → R) c).weight j := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) R => M s s)
    ((G.line (0 : ι → R) c).up_mul_down j)
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  rw [← h, Matrix.mul_apply, Fintype.sum_eq_single s fun k hk => ?_]
  obtain ⟨hu, hd⟩ := G.line_mem_upperMonoid c j
  rcases lt_or_gt_of_ne hk with hlt | hlt
  · rw [hu s k hlt, zero_mul]
  · rw [hd k s hlt, mul_zero]

/-- The product of the weights in the row of the first mark of a box, that mark apart. -/
noncomputable def otherProduct (i : ι) : R :=
  ∏ c ∈ univ.erase (G.mid i), (G.line (0 : ι → R) c).weight ((G.marks i).row 0)

omit [Fintype ι] [DecidableEq ι] in
/-- **The derivative of the potential at the first mark of a crossing.** -/
theorem potentialDerivative_slotWeight {σ : Fin n → Fin 3} (i : ι) (hσ : σ (G.mid i) = 2) :
    potentialDerivative (G.slotWeight σ) (G.mid i, (G.marks i).row 0) =
      G.otherProduct i + G.wt i 2 := by
  set c₀ := G.mid i with hc₀
  set j := (G.marks i).row 0 with hj
  have hnext : ∀ k, (G.marks i).next ((G.marks i).row k) = k := fun k => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := (G.marks i).offset_chain
    fin_cases k <;> simp only [FourMarks.next, FourMarks.row] <;>
      rw [FourMarks.arcLength_shift _ (by simp; omega)] <;>
      simp only [FourMarks.nextAt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> split_ifs <;>
      first | rfl | omega
  have hrow : ∀ k k', (G.marks i).row k = (G.marks i).row k' → k = k' := fun k k' h => by
    rw [← hnext k, h, hnext]
  unfold potentialDerivative
  rw [CharTwo.sub_eq_add]
  congr 1
  · rw [← mul_prod_erase univ _ (mem_univ c₀), update_self, one_mul, otherProduct]
    have hw : ∀ c ∈ univ.erase c₀, update (G.slotWeight σ) (c₀, j) 1 (c, j) =
        (G.line (0 : ι → R) c).up j (σ c) (σ c) *
          (G.line (0 : ι → R) (finRotate n c)).down j (σ (finRotate n c)) (σ (finRotate n c)) :=
      fun c hc => by
        rw [update_of_ne fun h => (mem_erase.1 hc).1 (congrArg Prod.fst h)]
        rfl
    rw [prod_congr rfl hw, prod_mul_distrib]
    set D := fun c => (G.line (0 : ι → R) c).down j (σ c) (σ c)
    have h₁ : D c₀ = 1 := by
      show (G.line (0 : ι → R) (G.mid i)).down j (σ (G.mid i)) (σ (G.mid i)) = 1
      rw [line_mid, hσ]
      simp only [boxLine, FourMarks.transport]
      rw [hj, hnext, if_pos rfl]
      simp [boxDown]
    have h₂ : D (finRotate n c₀) = 1 := by
      show (G.line (0 : ι → R) (finRotate n c₀)).down j _ _ = 1
      rw [G.line_of_ne _ fun i' h => G.mid_separated i i' h.symm]
      exact Matrix.one_apply_eq _
    rw [show (∏ c ∈ univ.erase c₀, D (finRotate n c)) = ∏ c ∈ univ.erase c₀, D c from ?_,
      ← prod_mul_distrib]
    · exact prod_congr rfl fun c _ => G.line_diag_mul c j (σ c)
    · rw [← one_mul (∏ c ∈ univ.erase c₀, D c)]
      conv_lhs => rw [← one_mul (∏ c ∈ univ.erase c₀, D (finRotate n c))]
      conv_lhs => enter [1]; rw [← h₂]
      rw [mul_prod_erase univ (fun c => D (finRotate n c)) (mem_univ c₀), Equiv.prod_comp]
      conv_rhs => enter [1]; rw [← h₁]
      rw [mul_prod_erase univ D (mem_univ c₀)]
  · rw [Fintype.prod_eq_single ((G.marks i).row 2) fun r hr => ?_, update_of_ne, slotWeight_mid,
      hnext, if_pos rfl, hσ, if_neg (by decide)]
    · rfl
    · exact fun h => absurd (hrow _ _ (congrArg Prod.snd h)) (by decide)
    · by_cases hr0 : r = j
      · rw [hr0, update_self]
      rw [update_of_ne fun h => hr0 (congrArg Prod.snd h), hc₀, slotWeight_mid, hσ]
      split_ifs with h1 h2
      · rfl
      · exfalso
        revert hr hr0
        rw [← h1, hj]
        revert h2
        generalize (G.marks i).next r = k
        fin_cases k <;> simp [leftMarks]
      · rfl

omit [Fintype ι] [DecidableEq ι] [CharP R 2] in
/-- The tuples with one slot at a box are those with the same slots elsewhere. -/
theorem eq_update_of_mem {σ : Fin n → Fin 3} {S : Finset (Fin 3)} {c₀ : Fin n}
    (ρ : SlotTuple (update (fun c => ({σ c} : Finset (Fin 3))) c₀ S)) :
    ρ.1 = update σ c₀ (ρ.1 c₀) ∧ ρ.1 c₀ ∈ S := by
  refine ⟨funext fun c => ?_, by simpa using ρ.2 c₀⟩
  by_cases hc : c = c₀
  · subst hc; simp
  · simpa [hc] using ρ.2 c

variable {A : Fin n → Finset (Fin 3)} {γ : Type*} (v : SlotTuple A → γ)

/-- The indices over one choice are the grid states. -/
def fibreEquiv (hv : Injective v) (σ : SlotTuple A) :
    {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v σ} ≃ Equiv.Perm (Fin n) where
  toFun x := x.1.1
  invFun p := ⟨(p, σ), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (hv x.2).symm)
  right_inv _ := rfl

omit [DecidableEq ι] in
/-- **The block of one choice** is a weighted grid plus a scalar. -/
theorem blockMatrix_fibre (S : SignAssignment n) (hv : Injective v) (σ : SlotTuple A) :
    (G.blockMatrix 0 A).submatrix Subtype.val Subtype.val =
      (weightedMatrix S (G.slotWeight σ.1) + G.slotScalar σ.1 • 1).submatrix
        (fibreEquiv v hv σ) (fibreEquiv v hv σ) := by
  ext x y
  have hx : x.1.2 = σ := hv x.2
  have hy : y.1.2 = σ := hv y.2
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, blockMatrix, Matrix.submatrix_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [Prod.map, id, hx, hy]
  exact G.totalMatrix_diag S σ.1 _ _

section Edge

variable [DecidableEq γ]
variable (hn : 2 ≤ n) {i : ι} {σ τ : SlotTuple A} (hσ : σ.1 (G.mid i) = 0)
  (hτ : τ.1 = update σ.1 (G.mid i) 1) (hv : Injective v)

include hn hσ hτ hv in
/-- The cone of an edge is killed by every scalar that is null-homotopic on the crossing. -/
theorem killsCone_edge_of_null (hpot : G.potential = 0) {z : R}
    (hz : ∃ H, G.blockMatrix 0 (update (fun c => ({σ.1 c} : Finset (Fin 3))) (G.mid i) {2}) * H +
        H * G.blockMatrix 0 (update (fun c => ({σ.1 c} : Finset (Fin 3))) (G.mid i) {2}) = z • 1) :
    KillsCone
      ((G.blockMatrix 0 A).submatrix
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v σ} → _) Subtype.val)
      ((G.blockMatrix 0 A).submatrix
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v τ} → _) Subtype.val)
      ((G.blockMatrix 0 A).submatrix
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v σ} → _)
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v τ} → _)) z := by
  classical
  set c₀ := G.mid i
  set A₀ := fun c => ({σ.1 c} : Finset (Fin 3)) with hA₀
  obtain ⟨H, hH⟩ := hz
  obtain ⟨E⟩ := G.exists_homotopyEquivalence_box hn hpot i A₀ fun c a b k ha hb h1 h2 => by
    simp only [hA₀, mem_singleton] at ha hb ⊢
    subst ha hb
    exact le_antisymm h2 h1
  have hσm : ∀ c, σ.1 c ∈ update A₀ c₀ ({0, 1} : Finset (Fin 3)) c := fun c => by
    by_cases hc : c = c₀
    · simp [hc, c₀, hσ]
    · simp [hA₀, hc]
  have hτm : ∀ c, τ.1 c ∈ update A₀ c₀ ({0, 1} : Finset (Fin 3)) c := fun c => by
    rw [hτ]
    by_cases hc : c = c₀
    · simp [hc]
    · simp [hA₀, hc]
  let f : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v σ} ⊕
      {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v τ} →
      Equiv.Perm (Fin n) × SlotTuple (update A₀ c₀ ({0, 1} : Finset (Fin 3))) :=
    Sum.elim (fun x => (x.1.1, ⟨σ.1, hσm⟩)) fun x => (x.1.1, ⟨τ.1, hτm⟩)
  have hf : Bijective f := by
    have hne : σ.1 ≠ τ.1 := fun h => by simpa [hτ, hσ] using congrFun h c₀
    refine ⟨?_, fun ⟨p, ρ⟩ => ?_⟩
    · rintro (⟨⟨p, a⟩, ha⟩ | ⟨⟨p, a⟩, ha⟩) (⟨⟨q, b⟩, hb⟩ | ⟨⟨q, b⟩, hb⟩) h <;>
        simp only [f, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Subtype.mk.injEq] at h
      · cases hv ha; cases hv hb; cases h.1; rfl
      · exact absurd h.2 hne
      · exact absurd h.2.symm hne
      · cases hv ha; cases hv hb; cases h.1; rfl
    · obtain ⟨h1, h2⟩ := eq_update_of_mem ρ
      simp only [mem_insert, mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact ⟨Sum.inl ⟨(p, σ), rfl⟩, Prod.ext rfl (Subtype.ext (show σ.1 = ρ.1 from
          ((h1.trans (congrArg _ (h2.trans hσ.symm))).trans (update_eq_self _ _)).symm))⟩
      · exact ⟨Sum.inr ⟨(p, τ), rfl⟩, Prod.ext rfl (Subtype.ext (show τ.1 = ρ.1 from
          hτ.trans (h1.trans (congrArg _ h2)).symm))⟩
  have hlow : ∀ y x, G.blockMatrix 0 (update A₀ c₀ {0, 1}) (Equiv.ofBijective f hf (Sum.inr y))
      (Equiv.ofBijective f hf (Sum.inl x)) = 0 := fun y x =>
    G.totalMatrix_apply_eq_zero_of_lt 0 (c := c₀) (fun _ _ => rfl) (by
      show σ.1 c₀ < τ.1 c₀
      simp [hτ, hσ, c₀])
  have hk := killsCone_of_homotopyEquivalence (z := z) _ _ hlow _ E H hH
  have hsub : ∀ (ρ : SlotTuple A) (x : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v ρ}),
      x.1.2 = ρ := fun ρ x => hv x.2
  convert hk using 1 <;> ext x y <;>
    simp only [blockMatrix, Matrix.submatrix_apply, Prod.map, id, Function.comp_apply,
      Equiv.ofBijective_apply, f, Sum.elim_inl, Sum.elim_inr, hsub _ x, hsub _ y]

omit [DecidableEq ι] in
/-- On the crossing the derivative of the potential is null-homotopic. -/
theorem exists_null_crossing (S : SignAssignment n) (hn : 2 ≤ n) (i : ι) (σ : Fin n → Fin 3) :
    ∃ H, G.blockMatrix 0 (update (fun c => ({σ c} : Finset (Fin 3))) (G.mid i) {2}) * H +
        H * G.blockMatrix 0 (update (fun c => ({σ c} : Finset (Fin 3))) (G.mid i) {2}) =
      (G.otherProduct i + G.wt i 2) • 1 := by
  classical
  set A₂ := update (fun c => ({σ c} : Finset (Fin 3))) (G.mid i) {2}
  set σ₂ := update σ (G.mid i) 2
  let q : Equiv.Perm (Fin n) × SlotTuple A₂ ≃ Equiv.Perm (Fin n) :=
    { toFun := Prod.fst
      invFun := fun p => (p, ⟨σ₂, fun c => by
        by_cases hc : c = G.mid i
        · simp [A₂, σ₂, hc]
        · simp [A₂, σ₂, hc]⟩)
      left_inv := fun x => Prod.ext rfl (Subtype.ext (by
        obtain ⟨h1, h2⟩ := eq_update_of_mem x.2
        show σ₂ = x.2.1
        rw [h1, mem_singleton.1 h2]))
      right_inv := fun _ => rfl }
  have hW : G.blockMatrix 0 A₂ =
      (weightedMatrix S (G.slotWeight σ₂) + G.slotScalar σ₂ • 1).submatrix q q := by
    ext x y
    rw [blockMatrix, Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      show Prod.map id Subtype.val x = (q x, σ₂) from
        congrArg (fun z => Prod.map id Subtype.val z) (q.symm_apply_apply x).symm,
      show Prod.map id Subtype.val y = (q y, σ₂) from
        congrArg (fun z => Prod.map id Subtype.val z) (q.symm_apply_apply y).symm]
    exact G.totalMatrix_diag S σ₂ _ _
  refine ⟨(cellDerivative S (G.slotWeight σ₂) (G.mid i, (G.marks i).row 0)).submatrix q q, ?_⟩
  rw [hW, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← G.potentialDerivative_slotWeight i (σ := σ₂) (update_self ..)]
  rw [show ∀ M N : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) R,
    M.submatrix q q + N.submatrix q q = (M + N).submatrix q q from fun _ _ => rfl]
  have key := weightedMatrix_mul_cellDerivative_add S hn (G.slotWeight σ₂)
    (G.mid i, (G.marks i).row 0)
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, add_add_add_comm, key,
    show ∀ P : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) R, P + P = 0 from
      fun P => Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _, add_zero]
  simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.submatrix_one_equiv]

include hn hσ hτ hv in
/-- **The cone of an edge** is killed by the weight of the third mark plus the other marks in the
row of the first. -/
theorem killsCone_edge (S : SignAssignment n) (hpot : G.potential = 0) :
    KillsCone
      ((G.blockMatrix 0 A).submatrix
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v σ} → _) Subtype.val)
      ((G.blockMatrix 0 A).submatrix
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v τ} → _) Subtype.val)
      ((G.blockMatrix 0 A).submatrix
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v σ} → _)
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v τ} → _))
      (G.otherProduct i + G.wt i 2) :=
  G.killsCone_edge_of_null v hn hσ hτ hv hpot (G.exists_null_crossing S hn i σ.1)

include hn hσ hτ hv in
/-- The cone of an edge in other coefficients is killed by the image of the same element. -/
theorem killsCone_edge_map (S : SignAssignment n) (hpot : G.potential = 0) {R' : Type*}
    [CommRing R'] [CharP R' 2] (φ : R →+* R') :
    KillsCone
      (((G.blockMatrix 0 A).map φ).submatrix
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v σ} → _) Subtype.val)
      (((G.blockMatrix 0 A).map φ).submatrix
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v τ} → _) Subtype.val)
      (((G.blockMatrix 0 A).map φ).submatrix
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v σ} → _)
        (Subtype.val : {x : Equiv.Perm (Fin n) × SlotTuple A // v x.2 = v τ} → _))
      (φ (G.otherProduct i + G.wt i 2)) := by
  have hφ : (φ ∘ (0 : ι → R)) = 0 := funext fun _ => map_zero φ
  rw [G.blockMatrix_map φ, hφ]
  refine (G.map φ).killsCone_edge_of_null v hn hσ hτ hv (by rw [G.potential_map φ hn, hpot,
    map_zero]) ?_
  obtain ⟨H, hH⟩ := G.exists_null_crossing S hn i σ.1
  refine ⟨H.map φ, ?_⟩
  have hmap : ∀ B, (G.map φ).blockMatrix 0 B = φ.mapMatrix (G.blockMatrix 0 B) := fun B => by
    rw [RingHom.mapMatrix_apply, G.blockMatrix_map φ, hφ]
  show (G.map φ).blockMatrix 0 (update (fun c => ({σ.1 c} : Finset (Fin 3))) (G.mid i) {2}) *
      H.map φ + H.map φ *
        (G.map φ).blockMatrix 0 (update (fun c => ({σ.1 c} : Finset (Fin 3))) (G.mid i) {2}) = _
  rw [hmap, ← RingHom.mapMatrix_apply (f := φ) (M := H),
    ← map_mul, ← map_mul, ← map_add, hH, RingHom.mapMatrix_apply, Matrix.smul_one_eq_diagonal,
    Matrix.smul_one_eq_diagonal, Matrix.diagonal_map (map_zero φ)]
  rfl

end Edge

end BoxGrid

end FarFloer.KhovanovRank

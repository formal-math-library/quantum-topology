import Canon.AlgebraicGeometry.Group.Reductive.CompletelyReducible
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Flags and cocharacters

The parabolic subgroup of a cocharacter is the stabilizer of the flag of its weights, and every flag
of `kⁿ` is the flag of a cocharacter of `GL_n`.  So if the parabolic subgroup of a cocharacter is
minimal among those that contain a given subgroup `H`, then the quotients of its flag are simple as
representations of `H`.

## Main results

* `ComplementaryLemmas.mem_parabolic_iff_flag`: the parabolic subgroup is the stabilizer of the flag.
* `ComplementaryLemmas.exists_cocharacter`: every flag with complements is the flag of a cocharacter.
* `ComplementaryLemmas.eq_or_eq_of_minimal`: the quotients for a minimal parabolic subgroup are simple.
-/

open Module

namespace ComplementaryLemmas

/-- A flag `0 = U 0 ⊆ ⋯ ⊆ U r = V` with complements `U (i + 1) = U i ⊕ E i` has a basis adapted to
the flag and to the complements. -/
theorem exists_basis_of_flag {k : Type*} [Field k] (r : ℕ) {V : Type*} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (U E : ℕ → Submodule k V) (h0 : U 0 = ⊥) (hr : U r = ⊤)
    (hd : ∀ i < r, Disjoint (U i) (E i)) (hs : ∀ i < r, U i ⊔ E i = U (i + 1)) :
    ∃ (ι : Type) (_ : Finite ι) (B : Basis ι k V) (p : ι → ℕ), (∀ j, p j < r) ∧
      (∀ i ≤ r, ∀ v, v ∈ U i ↔ ∀ j, i ≤ p j → B.repr v j = 0) ∧
      ∀ i < r, ∀ v, v ∈ E i ↔ ∀ j, p j ≠ i → B.repr v j = 0 := by
  induction r generalizing V with
  | zero =>
    have : Subsingleton V := by
      rw [← Submodule.subsingleton_iff k, ← subsingleton_iff_bot_eq_top, ← h0, hr]
    refine ⟨Empty, inferInstance, .empty V, Empty.elim, Empty.rec, fun i hi v ↦ ?_,
      fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
    rw [Subsingleton.elim v 0]
    simp
  | succ r ih =>
    have hle (i : ℕ) (hi : i ≤ r) : U i ≤ U r := by
      induction hi using Nat.decreasingInduction with
      | self => exact le_rfl
      | of_succ i hi ih => exact (le_sup_left.trans (hs i (by lia)).le).trans ih
    have hEle (i : ℕ) (hi : i < r) : E i ≤ U r :=
      (le_sup_right.trans (hs i (by lia)).le).trans (hle _ hi)
    have hd' (i : ℕ) (hi : i < r) :
        Disjoint ((U i).submoduleOf (U r)) ((E i).submoduleOf (U r)) := by
      rw [Submodule.disjoint_def]
      exact fun x hx hx' ↦ Subtype.ext (Submodule.disjoint_def.1 (hd i (by lia)) x hx hx')
    have hs' (i : ℕ) (hi : i < r) : (U i).submoduleOf (U r) ⊔ (E i).submoduleOf (U r) =
        (U (i + 1)).submoduleOf (U r) := by
      rw [← Submodule.submoduleOf_sup_of_le (hle i hi.le) (hEle i hi), hs i (by lia)]
    obtain ⟨ι, _, B, p, hp, hU, hE⟩ := ih (fun i ↦ (U i).submoduleOf (U r))
      (fun i ↦ (E i).submoduleOf (U r)) (by simp [h0, Submodule.submoduleOf])
      (Submodule.submoduleOf_self _) hd' hs'
    have hc : IsCompl (U r) (E r) := ⟨hd r (by lia), codisjoint_iff.2 ((hs r (by lia)).trans hr)⟩
    let e := Submodule.prodEquivOfIsCompl _ _ hc
    have he (v : V) (hv : v ∈ U r) : e.symm v = (⟨v, hv⟩, 0) :=
      Submodule.prodEquivOfIsCompl_symm_apply_left (h := hc) (x := ⟨v, hv⟩)
    have he' (v : V) (h : ∀ j, (finBasis k (E r)).repr (e.symm v).2 j = 0) : v ∈ U r :=
      (Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero (h := hc)).1
        ((finBasis k (E r)).ext_elem fun j ↦ by rw [h, map_zero, Finsupp.zero_apply])
    refine ⟨ι ⊕ Fin (finrank k (E r)), inferInstance, (B.prod (finBasis k (E r))).map e,
      Sum.elim p fun _ ↦ r, ?_, fun i hi v ↦ ?_, fun i hi v ↦ ?_⟩
    · rintro (j | j)
      · exact (hp j).trans r.lt_succ_self
      · exact r.lt_succ_self
    · simp only [Basis.map_repr, LinearEquiv.trans_apply, Sum.forall, Basis.prod_repr_inl,
        Basis.prod_repr_inr, Sum.elim_inl, Sum.elim_inr]
      obtain rfl | hi := hi.eq_or_lt
      · refine iff_of_true (hr ▸ trivial) ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · exact absurd (hp j) (by lia)
        · exact absurd hj (by lia)
      · have hi' : i ≤ r := by lia
        refine ⟨fun hv ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · rw [he v (hle i hi' hv)]
          exact ⟨(hU i hi' _).1 hv, fun j _ ↦ by simp⟩
        · have hv := he' v fun j ↦ h2 j hi'
          rw [he v hv] at h1
          exact (hU i hi' ⟨v, hv⟩).2 h1
    · simp only [Basis.map_repr, LinearEquiv.trans_apply, Sum.forall, Basis.prod_repr_inl,
        Basis.prod_repr_inr, Sum.elim_inl, Sum.elim_inr]
      obtain rfl | hi := (Nat.lt_succ_iff.1 hi).eq_or_lt
      · have he0 : (e.symm v).1 = 0 ↔ v ∈ E i :=
          Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero (h := hc)
        rw [← he0]
        refine ⟨fun h ↦ ⟨fun j _ ↦ by rw [h, map_zero, Finsupp.zero_apply],
          fun j hj ↦ absurd rfl hj⟩, fun ⟨h, _⟩ ↦ B.ext_elem fun j ↦ ?_⟩
        rw [h j (hp j).ne, map_zero, Finsupp.zero_apply]
      · refine ⟨fun hv ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · rw [he v (hEle i hi hv)]
          exact ⟨(hE i hi _).1 hv, fun j _ ↦ by simp⟩
        · have hv := he' v fun j ↦ h2 j hi.ne'
          rw [he v hv] at h1
          exact (hE i hi ⟨v, hv⟩).2 h1

open Matrix Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {k : Type*} [Field k]

omit [DecidableEq n] in
/-- The ranks `0, …, r - 1` of finitely many integers, the largest first. -/
theorem exists_rank (b : n → ℤ) : ∃ (r : ℕ) (p : n → ℕ), (∀ i j, p i < p j ↔ b j < b i) ∧
    (∀ j, p j < r) ∧ ∀ i < r, ∃ j, p j = i := by
  let e := (Finset.univ.image fun j ↦ -b j).orderIsoOfFin rfl
  refine ⟨_, fun j ↦ e.symm ⟨-b j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩, fun i j ↦ ?_,
    fun j ↦ Fin.is_lt _, fun i hi ↦ ?_⟩
  · rw [Fin.val_fin_lt, e.symm.lt_iff_lt, Subtype.mk_lt_mk, neg_lt_neg_iff]
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (e ⟨i, hi⟩).2
    exact ⟨j, by simp [hj]⟩

/-- Every linear automorphism is given by an invertible matrix. -/
theorem exists_mulVec_eq (e : (n → k) ≃ₗ[k] (n → k)) :
    ∃ g : GL n k, ∀ v, (g : Matrix n n k) *ᵥ v = e v :=
  ⟨⟨LinearMap.toMatrix' e.toLinearMap, LinearMap.toMatrix' e.symm.toLinearMap,
    by rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id],
    by rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]⟩,
    LinearMap.toMatrix'_mulVec e.toLinearMap⟩

/-- The vectors whose coordinates in the basis `g e_j` vanish for `i ≤ p j`. -/
def flag (g : GL n k) (p : n → ℕ) (i : ℕ) : Submodule k (n → k) where
  carrier := {v | ∀ j, i ≤ p j → (((g⁻¹ : GL n k) : Matrix n n k) *ᵥ v) j = 0}
  add_mem' hv hw j hj := by rw [mulVec_add, Pi.add_apply, hv j hj, hw j hj, add_zero]
  zero_mem' j _ := by rw [mulVec_zero, Pi.zero_apply]
  smul_mem' a v hv j hj := by rw [mulVec_smul, Pi.smul_apply, hv j hj, smul_zero]

theorem mem_flag {g : GL n k} {p : n → ℕ} {i : ℕ} {v : n → k} :
    v ∈ flag g p i ↔ ∀ j, i ≤ p j → (((g⁻¹ : GL n k) : Matrix n n k) *ᵥ v) j = 0 := .rfl

theorem flag_mono (g : GL n k) (p : n → ℕ) : Monotone (flag g p) :=
  fun _ _ h _ hv j hj ↦ hv j (h.trans hj)

theorem flag_zero (g : GL n k) (p : n → ℕ) : flag g p 0 = ⊥ := by
  refine eq_bot_iff.2 fun v hv ↦ ?_
  have h : ((g⁻¹ : GL n k) : Matrix n n k) *ᵥ v = 0 := funext fun j ↦ hv j (Nat.zero_le _)
  rw [Submodule.mem_bot, ← one_mulVec v, ← Units.val_one, ← mul_inv_cancel g, Units.val_mul,
    ← mulVec_mulVec, h, mulVec_zero]

theorem flag_eq_top (g : GL n k) {p : n → ℕ} {i : ℕ} (h : ∀ j, p j < i) : flag g p i = ⊤ :=
  eq_top_iff.2 fun _ _ j hj ↦ absurd (h j) hj.not_gt

/-- The coordinates of `x v` in the basis `g e_j`. -/
theorem inv_mulVec_mulVec (g x : GL n k) (v : n → k) :
    ((g⁻¹ : GL n k) : Matrix n n k) *ᵥ ((x : Matrix n n k) *ᵥ v) =
      ((g⁻¹ * x * g : GL n k) : Matrix n n k) *ᵥ (((g⁻¹ : GL n k) : Matrix n n k) *ᵥ v) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, mul_assoc _ g,
    mul_inv_cancel, mul_one]

/-- A matrix is block triangular if it preserves the flag. -/
theorem blockTriangular_iff_flag (g x : GL n k) (p : n → ℕ) :
    ((g⁻¹ * x * g : GL n k) : Matrix n n k).BlockTriangular p ↔
      ∀ i, ∀ v ∈ flag g p i, (x : Matrix n n k) *ᵥ v ∈ flag g p i := by
  constructor
  · intro hx i v hv j hj
    rw [inv_mulVec_mulVec, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    obtain hl | hl := lt_or_ge (p l) i
    · rw [hx (hl.trans_le hj), zero_mul]
    · rw [hv l hl, mul_zero]
  · intro hx j l hjl
    have hl : ((g⁻¹ : GL n k) : Matrix n n k) *ᵥ ((g : Matrix n n k) *ᵥ Pi.single l 1) =
        Pi.single l 1 := by
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    have := hx (p j) ((g : Matrix n n k) *ᵥ Pi.single l 1) (fun j' hj' ↦ ?_) j le_rfl
    · rwa [inv_mulVec_mulVec, hl, mulVec_single_one] at this
    · rw [hl, Pi.single_eq_of_ne]
      rintro rfl
      exact hj'.not_gt hjl

variable [IsAlgClosed k] {G : Subgroup (GL n k)}

/-- The parabolic subgroup of a cocharacter consists of the elements that preserve the flag of its
weights. -/
theorem mem_parabolic_iff_flag (c : Cocharacter G) {p : n → ℕ}
    (hp : ∀ i j, p i < p j ↔ c.weight j < c.weight i) {x : G} : x ∈ c.parabolic ↔
      ∀ i, ∀ v ∈ flag c.conj p i, ((x : GL n k) : Matrix n n k) *ᵥ v ∈ flag c.conj p i := by
  rw [← blockTriangular_iff_flag, Cocharacter.mem_parabolic]
  refine forall₂_congr fun i j ↦ ?_
  rw [hp, Pi.neg_apply, Pi.neg_apply, neg_lt_neg_iff]

/-- Every flag with complements is the flag of a cocharacter of `GL_n`, whose spaces of equal weight
are the complements. -/
theorem exists_cocharacter (r : ℕ) (U E : ℕ → Submodule k (n → k)) (h0 : U 0 = ⊥) (hr : U r = ⊤)
    (hd : ∀ i < r, Disjoint (U i) (E i)) (hs : ∀ i < r, U i ⊔ E i = U (i + 1)) :
    ∃ (c : Cocharacter (⊤ : Subgroup (GL n k))) (p : n → ℕ),
      (∀ i j, p i < p j ↔ c.weight j < c.weight i) ∧ (∀ j, p j < r) ∧
      (∀ i ≤ r, flag c.conj p i = U i) ∧ ∀ i < r, ∀ v, v ∈ E i ↔
        ∀ j, p j ≠ i → (((c.conj⁻¹ : GL n k) : Matrix n n k) *ᵥ v) j = 0 := by
  obtain ⟨ι, _, B, p, hp, hU, hE⟩ := exists_basis_of_flag r U E h0 hr hd hs
  let e := B.indexEquiv (Pi.basisFun k n)
  obtain ⟨g, hg⟩ := exists_mulVec_eq (B.reindex e).equivFun
  have hg' (v : n → k) (j : n) : ((g : Matrix n n k) *ᵥ v) j = B.repr v (e.symm j) := by
    rw [hg]
    simp
  refine ⟨⟨g⁻¹, fun j ↦ -(p (e.symm j) : ℤ), fun _ ↦ trivial⟩, p ∘ e.symm, fun i j ↦ by simp,
    fun j ↦ hp _, fun i hi ↦ ?_, fun i hi v ↦ ?_⟩
  · ext v
    rw [mem_flag, hU i hi, e.forall_congr_left]
    simp only [inv_inv, hg', Function.comp_apply]
  · rw [hE i hi, e.forall_congr_left]
    simp only [inv_inv, hg', Function.comp_apply]

/-- If a subspace lies strictly between two neighbours of the flag of a cocharacter of `GL_n`, then
its parabolic subgroup does not preserve it. -/
theorem exists_mem_parabolic_notMem (c : Cocharacter (⊤ : Subgroup (GL n k))) {p : n → ℕ}
    (hp : ∀ i j, p i < p j ↔ c.weight j < c.weight i) {i : ℕ} {W : Submodule k (n → k)}
    (h1 : flag c.conj p i < W) (h2 : W < flag c.conj p (i + 1)) :
    ∃ x ∈ c.parabolic, ∃ w ∈ W, ((x : GL n k) : Matrix n n k) *ᵥ w ∉ W := by
  obtain ⟨w, hw, hw'⟩ := SetLike.exists_of_lt h1
  obtain ⟨v, hv, hv'⟩ := SetLike.exists_of_lt h2
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_le_ker_of_notMem hw'
  have hfv : f (f w • v - f v • w) = 0 := by
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  obtain ⟨x, hx⟩ := exists_mulVec_eq (LinearEquiv.transvection hfv)
  refine ⟨⟨x, trivial⟩, (mem_parabolic_iff_flag c hp).2 fun j u hu ↦ ?_, w, hw, fun h ↦ hv' ?_⟩
  · change (x : Matrix n n k) *ᵥ u ∈ _
    rw [hx, LinearEquiv.transvection.apply]
    obtain hj | hj := le_or_gt j i
    · rw [hf' (flag_mono _ _ hj hu), zero_smul, add_zero]
      exact hu
    · refine add_mem hu (Submodule.smul_mem _ _ (flag_mono _ _ (Nat.succ_le_of_lt hj) ?_))
      exact sub_mem (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ (h2.le hw))
  · change (x : Matrix n n k) *ᵥ w ∈ _ at h
    rw [hx, LinearEquiv.transvection.apply, W.add_mem_iff_right hw, W.smul_mem_iff hf,
      W.sub_mem_iff_left (W.smul_mem _ hw), W.smul_mem_iff hf] at h
    exact h

/-- If the parabolic subgroup of a cocharacter of `GL_n` is minimal among those that contain `H`,
then no `H`-stable subspace lies strictly between two neighbours of its flag. -/
theorem eq_or_eq_of_minimal {H : Subgroup (⊤ : Subgroup (GL n k))}
    {c : Cocharacter (⊤ : Subgroup (GL n k))} (hH : H ≤ c.parabolic)
    (hmin : ∀ μ : Cocharacter (⊤ : Subgroup (GL n k)), H ≤ μ.parabolic →
      μ.parabolic ≤ c.parabolic → μ.parabolic = c.parabolic) {p : n → ℕ}
    (hp : ∀ i j, p i < p j ↔ c.weight j < c.weight i) {i : ℕ} {W : Submodule k (n → k)}
    (hW : ∀ h ∈ H, ∀ v ∈ W, ((h : GL n k) : Matrix n n k) *ᵥ v ∈ W)
    (h1 : flag c.conj p i ≤ W) (h2 : W ≤ flag c.conj p (i + 1)) :
    W = flag c.conj p i ∨ W = flag c.conj p (i + 1) := by
  by_contra! h
  obtain ⟨x, hx, w, hw, hxw⟩ := exists_mem_parabolic_notMem c hp (h1.lt_of_ne' h.1)
    (h2.lt_of_ne h.2)
  let N := Finset.univ.sup p + i + 1
  have hN (j : ℕ) (hj : N ≤ j) : flag c.conj p j = ⊤ := by
    refine flag_eq_top _ fun l ↦ ?_
    have := Finset.le_sup (f := p) (Finset.mem_univ l)
    lia
  let U (j : ℕ) : Submodule k (n → k) :=
    if j ≤ i then flag c.conj p j else if j = i + 1 then W else flag c.conj p (j - 1)
  have hU1 (j : ℕ) (hj : j ≤ i) : U j = flag c.conj p j := if_pos hj
  have hU2 : U (i + 1) = W := by simp [U]
  have hU3 (j : ℕ) (hj : i < j) : U (j + 1) = flag c.conj p j := by
    simp only [U]
    rw [if_neg (by lia), if_neg (by lia), Nat.add_sub_cancel]
  have hU (P : Submodule k (n → k) → Prop) (h1 : ∀ j, P (flag c.conj p j)) (h2 : P W) (j : ℕ) :
      P (U j) := by
    simp only [U]
    split_ifs <;> simp [h1, h2]
  have hle (j : ℕ) : U j ≤ U (j + 1) := by
    obtain hj | rfl | hj := lt_trichotomy j i
    · rw [hU1 j hj.le, hU1 (j + 1) hj]
      exact flag_mono _ _ j.le_succ
    · rwa [hU1 j le_rfl, hU2]
    · rw [hU3 j hj]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
      obtain rfl | hj := (Nat.lt_succ_iff.1 hj).eq_or_lt
      · exact hU2.trans_le h2
      · rw [hU3 j hj]
        exact flag_mono _ _ j.le_succ
  choose E hd hs using fun j ↦ IsModularLattice.exists_disjoint_and_sup_eq (hle j)
  obtain ⟨μ, q, hq, hqN, hqU, -⟩ := exists_cocharacter (N + 1) U E
    ((hU1 0 i.zero_le).trans (flag_zero _ _)) ((hU3 N (by lia)).trans (hN N le_rfl))
    (fun j _ ↦ hd j) fun j _ ↦ hs j
  replace hqU (j : ℕ) : flag μ.conj q j = U j := by
    obtain hj | hj := le_or_gt j (N + 1)
    · exact hqU j hj
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
      rw [hU3 j (by lia), hN j (by lia), flag_eq_top _ fun l ↦ (hqN l).trans hj]
  have hμ (y : (⊤ : Subgroup (GL n k))) : y ∈ μ.parabolic ↔
      ∀ j, ∀ v ∈ U j, ((y : GL n k) : Matrix n n k) *ᵥ v ∈ U j := by
    simp_rw [mem_parabolic_iff_flag μ hq, hqU]
  have h' : μ.parabolic = c.parabolic := by
    refine hmin μ (fun y hy ↦ (hμ y).2 ?_) fun y hy ↦ (mem_parabolic_iff_flag c hp).2 fun j ↦ ?_
    · exact hU (fun V ↦ ∀ v ∈ V, ((y : GL n k) : Matrix n n k) *ᵥ v ∈ V)
        ((mem_parabolic_iff_flag c hp).1 (hH hy)) (hW y hy)
    · obtain hj | hj := le_or_gt j i
      · rw [← hU1 j hj]
        exact (hμ y).1 hy j
      · rw [← hU3 j hj]
        exact (hμ y).1 hy _
  rw [← h', hμ] at hx
  have := hx (i + 1)
  rw [hU2] at this
  exact hxw (this w hw)

end ComplementaryLemmas

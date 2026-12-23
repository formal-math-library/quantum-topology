/-
The symmetry type over all orthogonal groups that a stabilization determines.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift
import Canon.Lemmas.SymmetryType.StableGroup
import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift.Witnesses.OrthogonalRep
import Canon.Other.Proofs.StableHomotopy.StableSpan
import Canon.Other.Proofs.StableHomotopy.SymmetryType.TimeReversal

/-!
# The symmetry type over all orthogonal groups of a stabilization

A stabilization gives groups over `O(n + k)` and adds new coordinates in front.  The comparison
theorems are proved for groups over all `O(l)` that add new coordinates at the back.  The group
over `O(l)` is here the subgroup of `H_{n+l+3}` of the elements that move only the coordinates
`coordinate n l c`, `c < l`: the original `n` coordinates and the three auxiliary ones stay last,
and the others are numbered backwards from them.  The coordinates do not move under stabilization.

## Main definitions

* `SymmetryType.Stabilization.coordinate n l c`: the place of the `c`-th coordinate.
* `SymmetryType.Stabilization.toStableSymmetryType T`: the symmetry type over all `O(l)`.
* `SymmetryType.Stabilization.ofBase T h`: the homomorphism `H_{n+3} → G_l` for `n + 3 ≤ l`.
* `SymmetryType.Stabilization.ReflectionLift.toSplitting L`: the splitting at the last of the
  original coordinates given by the lift `[e a₁ a₂ a₃]`.

## Main statements

* `SymmetryType.Stabilization.hasTimeReversal_toStableSymmetryType`: time reversal is present when
  the given homomorphism to `O(n)` is onto.
-/

noncomputable section

open Matrix
open Canon.StableHomotopy (SupportedOn StableSymmetryType)

namespace SymmetryType.Stabilization

/-! ### Supports -/

section Support

variable {N l : ℕ}

/-- The transpose of a matrix supported on a set of coordinates is supported on it. -/
theorem supportedOn_transpose {P : Set ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : SupportedOn P A) :
    SupportedOn P Aᵀ := fun i j h => by
  rw [transpose_apply, hA j i h.symm]
  exact if_congr eq_comm rfl rfl

/-- The block on a set of coordinates of a product of matrices supported there. -/
theorem submatrix_mul_of_supportedOn {P : Set ℕ} (e : Fin l ↪ Fin N)
    (he : ∀ a : Fin N, (a : ℕ) ∈ P → a ∈ Set.range e) {A B : Matrix (Fin N) (Fin N) ℝ}
    (hA : SupportedOn P A) : (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext i j
  rw [submatrix_apply, mul_apply, mul_apply]
  refine (Fintype.sum_of_injective e e.injective _ _ (fun k hk => ?_) fun _ => rfl).symm
  rw [hA _ _ (Or.inr fun hkP => hk (he k hkP)), if_neg (fun hik => hk ⟨i, hik⟩), zero_mul]

/-- An orthogonal matrix on chosen coordinates extends by the identity, with the same
determinant. -/
theorem exists_orthogonalGroup_extension (P : Set ℕ) (e : Fin l ↪ Fin N)
    (he : ∀ i, (e i : ℕ) ∈ P) (A : orthogonalGroup (Fin l) ℝ) :
    ∃ B : orthogonalGroup (Fin N) ℝ, SupportedOn P (B : Matrix (Fin N) (Fin N) ℝ) ∧
      (B : Matrix (Fin N) (Fin N) ℝ).submatrix e e = (A : Matrix (Fin l) (Fin l) ℝ) ∧
      (B : Matrix (Fin N) (Fin N) ℝ).det = (A : Matrix (Fin l) (Fin l) ℝ).det := by
  classical
  let σ : Fin l ⊕ ↥(Set.range e)ᶜ ≃ Fin N :=
    (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range e))
  let M : Matrix (Fin l ⊕ ↥(Set.range e)ᶜ) (Fin l ⊕ ↥(Set.range e)ᶜ) ℝ :=
    fromBlocks (A : Matrix (Fin l) (Fin l) ℝ) 0 0 1
  have hM : M * Mᵀ = 1 := by
    simp only [M, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, transpose_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
      (mem_orthogonalGroup_iff (Fin l) ℝ).1 A.2, fromBlocks_one]
  have hσ : ∀ i, σ (Sum.inl i) = e i := fun _ => rfl
  have hσ' : ∀ i, σ.symm (e i) = Sum.inl i := fun i => σ.symm_apply_eq.2 (hσ i).symm
  refine ⟨⟨reindex σ σ M, ?_⟩, fun a b hab => ?_, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, transpose_reindex, reindex_apply, reindex_apply,
      submatrix_mul_equiv, hM, submatrix_one_equiv]
  · obtain ⟨a, rfl⟩ := σ.surjective a
    obtain ⟨b, rfl⟩ := σ.surjective b
    rcases a with a | a <;> rcases b with b | b
    · exact absurd (he a) (hab.resolve_right (not_not_intro (he b)))
    all_goals simp [M, Matrix.one_apply, σ.injective.eq_iff]
  · ext i j
    simp [hσ', M]
  · change (reindex σ σ M).det = _
    rw [det_reindex_self]
    simp only [M, det_fromBlocks_zero₂₁, det_one, mul_one]

end Support

/-! ### The coordinates -/

/-- The coordinate of `ℝ^{n+l+3}` that stands for the `c`-th coordinate of `ℝ^l`: the first
`n + 3` go to the last `n + 3` in order and the later ones backwards from them. -/
def coordinate (n l c : ℕ) : ℕ :=
  if c < n + 3 then l + c else l + (n + 3) - 1 - c

variable {n : ℕ}

theorem coordinate_lt {l c : ℕ} (hc : c < l) : coordinate n l c < n + (l + 3) := by
  unfold coordinate; split_ifs <;> omega

theorem coordinate_add {m l c : ℕ} (h : m ≤ l) (hc : c < m) :
    coordinate n l c = coordinate n m c + (l - m) := by
  unfold coordinate; split_ifs <;> omega

theorem coordinate_inj {l c d : ℕ} (hc : c < l) (hd : d < l)
    (h : coordinate n l c = coordinate n l d) : c = d := by
  unfold coordinate at h; split_ifs at h <;> omega

variable (n)

/-- The coordinates standing for those of `ℝ^m` inside `ℝ^{n+l+3}`. -/
def coordinateSet (m l : ℕ) : Set ℕ :=
  {a | ∃ c < m, coordinate n l c = a}

/-- The embedding of the coordinates of `ℝ^l` in those of `ℝ^{n+l+3}`. -/
def coordinateEmb (l : ℕ) : Fin l ↪ Fin (n + (l + 3)) where
  toFun c := ⟨coordinate n l c, coordinate_lt c.2⟩
  inj' c d h := Fin.ext (coordinate_inj c.2 d.2 (congrArg Fin.val h))

variable {n}

theorem coordinateEmb_mem (l : ℕ) (c : Fin l) :
    (coordinateEmb n l c : ℕ) ∈ coordinateSet n l l :=
  ⟨c, c.2, rfl⟩

theorem mem_range_coordinateEmb {l : ℕ} {a : Fin (n + (l + 3))}
    (h : (a : ℕ) ∈ coordinateSet n l l) : a ∈ Set.range (coordinateEmb n l) := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨⟨c, hc⟩, Fin.ext he⟩

/-! ### The groups -/

variable {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H} (T : S.Stabilization)

/-- The entries of the matrix of the image of an element in a later group: those of `diag(1, A)`,
the new coordinates in front. -/
theorem ρ_inclLE_apply {i j : ℕ} (h : i ≤ j) (x : T.group i) : ∀ a b : Fin (n + j),
    (T.ρ j (T.inclLE i j h x) : Matrix (Fin (n + j)) (Fin (n + j)) ℝ) a b =
      if hab : j - i ≤ a ∧ j - i ≤ b then
        (T.ρ i x : Matrix (Fin (n + i)) (Fin (n + i)) ℝ)
          ⟨(a : ℕ) - (j - i), by omega⟩ ⟨(b : ℕ) - (j - i), by omega⟩
      else if a = b then 1 else 0 := by
  induction j, h using Nat.le_induction with
  | base =>
    intro a b
    rw [inclLE_self, MonoidHom.id_apply, dif_pos (by omega)]
    simp
  | succ j h ih =>
    intro a b
    rw [T.inclLE_succ h, MonoidHom.comp_apply, T.coe_ρ_incl]
    change succDiag _ (a : Fin (n + j + 1)) (b : Fin (n + j + 1)) = _
    induction (a : Fin (n + j + 1)) using Fin.cases with
    | zero =>
      rw [dif_neg (by simp; omega)]
      induction (b : Fin (n + j + 1)) using Fin.cases with
      | zero => simp
      | succ b => simp [Fin.ext_iff]
    | succ a =>
      induction (b : Fin (n + j + 1)) using Fin.cases with
      | zero =>
        rw [dif_neg (by simp; omega)]
        simp [Fin.ext_iff]
      | succ b =>
        rw [succDiag_succ_succ, ih a b]
        have he : j + 1 - i = j - i + 1 := by omega
        by_cases hab : j - i ≤ (a : ℕ) ∧ j - i ≤ (b : ℕ)
        · rw [dif_pos hab, dif_pos (by simp [he]; omega)]
          exact congrArg₂ (T.ρ i x : Matrix (Fin (n + i)) (Fin (n + i)) ℝ)
            (Fin.ext (by simp [he])) (Fin.ext (by simp [he]))
        · rw [dif_neg hab, dif_neg (by simp [he]; omega)]
          simp [Fin.ext_iff]

/-- An element is the image of one of an earlier group if its matrix moves only the last
coordinates. -/
theorem exists_inclLE_eq_of_supportedFrom {i j : ℕ} (h : i ≤ j) (g : T.group j)
    (hg : SupportedFrom (j - i) (T.ρ j g : Matrix (Fin (n + j)) (Fin (n + j)) ℝ)) :
    ∃ x, T.inclLE i j h x = g := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨g, by rw [inclLE_self]; rfl⟩
  | succ j h ih =>
    obtain ⟨A, hA⟩ := orthogonalGroup.mem_range_succEmbedding_iff.2
      (show (T.ρ (j + 1) g : Matrix (Fin (n + j + 1)) (Fin (n + j + 1)) ℝ) 0 0 = 1 from
        (hg (0 : Fin (n + j + 1)) (0 : Fin (n + j + 1))
          (Or.inl (by simp; omega))).trans (if_pos rfl))
    obtain ⟨y, ⟨hy, hyA⟩, -⟩ := T.existsUnique_incl_eq j g A hA.symm
    obtain ⟨x, hx⟩ := ih y fun a b hab => by
      have h2 := hg (Fin.succ a) (Fin.succ b) (by simp only [Fin.val_succ]; omega)
      rw [← hA, orthogonalGroup.coe_succEmbedding] at h2
      rw [hyA]
      simpa using (succDiag_succ_succ _ a b).symm.trans h2
    exact ⟨x, by rw [T.inclLE_succ h, MonoidHom.comp_apply, hx, hy]⟩

/-- The elements of `H_{n+k}` that move only the coordinates in a set. -/
def supportedSubgroup (P : Set ℕ) (k : ℕ) : Subgroup (T.group k) where
  carrier := {g | SupportedOn P (T.ρ k g : Matrix (Fin (n + k)) (Fin (n + k)) ℝ)}
  mul_mem' {a b} ha hb := by
    simpa using StableSymmetryType.supportedOn_mul ha hb
  one_mem' i j _ := by simp [Matrix.one_apply]
  inv_mem' {a} ha := by
    change SupportedOn P _
    rw [map_inv]
    exact supportedOn_transpose ha

theorem isClosed_supportedSubgroup (P : Set ℕ) (k : ℕ) :
    IsClosed (T.supportedSubgroup P k : Set (T.group k)) := by
  have hρ : Continuous fun g => (T.ρ k g : Matrix (Fin (n + k)) (Fin (n + k)) ℝ) :=
    continuous_subtype_val.comp (T.continuous_ρ k)
  change IsClosed {g | ∀ i j : Fin (n + k), _}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (hρ.matrix_elem i j) continuous_const

/-- The group over `O(l)`: the elements of `H_{n+l+3}` that move only the coordinates standing
for those of `ℝ^l`. -/
abbrev coordinateGroup (l : ℕ) : Type :=
  T.supportedSubgroup (coordinateSet n l l) (l + 3)

/-- The block of a matrix on the coordinates standing for those of `ℝ^l`. -/
def coordinateRep (l : ℕ) : T.coordinateGroup l →* orthogonalGroup (Fin l) ℝ where
  toFun g := ⟨(T.ρ (l + 3) g.1 :
      Matrix (Fin (n + (l + 3))) (Fin (n + (l + 3))) ℝ).submatrix (coordinateEmb n l)
        (coordinateEmb n l), by
    rw [mem_orthogonalGroup_iff, transpose_submatrix,
      ← submatrix_mul_of_supportedOn _ (fun _ => mem_range_coordinateEmb) g.2,
      (mem_orthogonalGroup_iff _ ℝ).1 (T.ρ (l + 3) g.1).2,
      submatrix_one _ (coordinateEmb n l).injective]⟩
  map_one' := Subtype.ext (by simp [submatrix_one _ (coordinateEmb n l).injective])
  map_mul' g h := Subtype.ext (by
    simp only [Subgroup.coe_mul, map_mul, Submonoid.coe_mul]
    exact submatrix_mul_of_supportedOn _ (fun _ => mem_range_coordinateEmb) g.2)

theorem coordinateRep_apply {l : ℕ} (g : T.coordinateGroup l) (i j : Fin l) :
    (T.coordinateRep l g : Matrix (Fin l) (Fin l) ℝ) i j =
      (T.ρ (l + 3) g.1 : Matrix (Fin (n + (l + 3))) (Fin (n + (l + 3))) ℝ)
        (coordinateEmb n l i) (coordinateEmb n l j) :=
  rfl

/-- An element with trivial block has trivial matrix. -/
theorem ρ_eq_one_of_coordinateRep_eq_one {l : ℕ} {g : T.coordinateGroup l}
    (h : T.coordinateRep l g = 1) : T.ρ (l + 3) g.1 = 1 := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  by_cases hab : (a : ℕ) ∈ coordinateSet n l l ∧ (b : ℕ) ∈ coordinateSet n l l
  · obtain ⟨i, rfl⟩ := mem_range_coordinateEmb hab.1
    obtain ⟨j, rfl⟩ := mem_range_coordinateEmb hab.2
    rw [← T.coordinateRep_apply, h]
    simp [Matrix.one_apply, (coordinateEmb n l).injective.eq_iff]
  · rw [g.2 a b (not_and_or.1 hab)]
    simp [Matrix.one_apply]

theorem inclLE_mem_coordinateGroup {m l : ℕ} (h : m ≤ l) (g : T.coordinateGroup m) :
    SupportedOn (coordinateSet n m l)
      (T.ρ (l + 3) (T.inclLE (m + 3) (l + 3) (by omega) g.1) :
        Matrix (Fin (n + (l + 3))) (Fin (n + (l + 3))) ℝ) := by
  intro a b hab
  rw [T.ρ_inclLE_apply]
  by_cases hd : l + 3 - (m + 3) ≤ (a : ℕ) ∧ l + 3 - (m + 3) ≤ (b : ℕ)
  · rw [dif_pos hd]
    have hmem : ∀ a : Fin (n + (l + 3)), l + 3 - (m + 3) ≤ (a : ℕ) →
        (a : ℕ) ∉ coordinateSet n m l →
        (a : ℕ) - (l + 3 - (m + 3)) ∉ coordinateSet n m m := by
      rintro a ha hn ⟨c, hc, he⟩
      exact hn ⟨c, hc, by rw [coordinate_add h hc, he]; omega⟩
    rw [g.2 _ _ (hab.imp (hmem a hd.1) (hmem b hd.2))]
    simp only [Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  · rw [dif_neg hd]

/-- The inclusion of the group over `O(m)` in that over `O(l)`, for `m ≤ l`. -/
def coordinateIncl {m l : ℕ} (h : m ≤ l) : T.coordinateGroup m →* T.coordinateGroup l where
  toFun g := ⟨T.inclLE (m + 3) (l + 3) (by omega) g.1, fun a b hab =>
    T.inclLE_mem_coordinateGroup h g a b
      (hab.imp (fun ha ⟨c, hc, he⟩ => ha ⟨c, hc.trans_le h, he⟩)
        fun hb ⟨c, hc, he⟩ => hb ⟨c, hc.trans_le h, he⟩)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The block of an included element is the extension of its block by the identity. -/
theorem coordinateRep_coordinateIncl {m l : ℕ} (h : m ≤ l) (g : T.coordinateGroup m) :
    (T.coordinateRep l (T.coordinateIncl h g) : Matrix (Fin l) (Fin l) ℝ) =
      Canon.StableHomotopy.extendMatrix (T.coordinateRep m g : Matrix (Fin m) (Fin m) ℝ) := by
  ext i j
  rw [coordinateRep_apply]
  change (T.ρ (l + 3) (T.inclLE (m + 3) (l + 3) _ g.1) :
    Matrix (Fin (n + (l + 3))) (Fin (n + (l + 3))) ℝ) _ _ = _
  unfold Canon.StableHomotopy.extendMatrix
  split_ifs with hm he
  · rw [T.ρ_inclLE_apply, coordinateRep_apply,
      dif_pos ⟨by
        change l + 3 - (m + 3) ≤ coordinate n l i
        rw [coordinate_add h hm.1]; omega, by
        change l + 3 - (m + 3) ≤ coordinate n l j
        rw [coordinate_add h hm.2]; omega⟩]
    refine congrArg₂ (T.ρ (m + 3) g.1 : Matrix (Fin (n + (m + 3))) (Fin (n + (m + 3))) ℝ)
      (Fin.ext ?_) (Fin.ext ?_)
    · change coordinate n l i - (l + 3 - (m + 3)) = coordinate n m i
      rw [coordinate_add h hm.1]; omega
    · change coordinate n l j - (l + 3 - (m + 3)) = coordinate n m j
      rw [coordinate_add h hm.2]; omega
  all_goals
    have hout : ∀ i : Fin l, ¬(i : ℕ) < m → (coordinateEmb n l i : ℕ) ∉ coordinateSet n m l :=
      fun i hi ⟨c, hc, he⟩ => hi (coordinate_inj (hc.trans_le h) i.2 he ▸ hc)
    rw [T.inclLE_mem_coordinateGroup h g _ _ ((not_and_or.1 hm).imp (hout i) (hout j))]
  · rw [he, if_pos rfl]
  · rw [if_neg fun e => he ((coordinateEmb n l).injective e)]

/-- The symmetry type over all orthogonal groups, adding coordinates at the back, that a
stabilization determines: over `O(l)` the elements of `H_{n+l+3}` that move only the coordinates
`coordinate n l c`, `c < l`. -/
def toStableSymmetryType : StableSymmetryType where
  G l := T.coordinateGroup l
  isCompactLie l := by
    have : CompactSpace (T.coordinateGroup l) :=
      isCompact_iff_compactSpace.mp (T.isClosed_supportedSubgroup _ _).isCompact
    obtain ⟨N, f, hf, hfi⟩ := T.exists_faithful (l + 3)
    exact ⟨inferInstance, inferInstance, inferInstance,
      MonoidHom.exists_faithful_orthogonalGroup (f.comp (Subgroup.subtype _))
        (hf.comp continuous_subtype_val) (hfi.comp Subtype.val_injective)⟩
  ρ := T.coordinateRep
  continuous_ρ l := Continuous.subtype_mk (Continuous.matrix_submatrix
    (continuous_subtype_val.comp ((T.continuous_ρ (l + 3)).comp continuous_subtype_val)) _ _) _
  specialOrthogonal_le_range l A hA := by
    obtain ⟨B, hB, hBA, hdet⟩ :=
      exists_orthogonalGroup_extension _ (coordinateEmb n l) (coordinateEmb_mem l) A
    obtain ⟨g, hg⟩ := T.exists_ρ_eq_of_det_eq_one (l + 3) B (hdet.trans hA)
    refine ⟨⟨g, ?_⟩, Subtype.ext ?_⟩
    · change SupportedOn _ _
      rw [hg]; exact hB
    · change (T.ρ (l + 3) g : Matrix (Fin (n + (l + 3))) (Fin (n + (l + 3))) ℝ).submatrix _ _ = _
      rw [hg]; exact hBA
  incl h := T.coordinateIncl h
  continuous_incl {m l} h := by
    refine Continuous.subtype_mk ?_ _
    have hc : ∀ i j (hij : i ≤ j), Continuous (T.inclLE i j hij) := by
      intro i j hij
      induction j, hij using Nat.le_induction with
      | base => rw [inclLE_self]; exact continuous_id
      | succ j hij ih => rw [T.inclLE_succ hij]; exact (T.continuous_incl j).comp ih
    exact (hc _ _ _).comp continuous_subtype_val
  incl_refl m g := Subtype.ext (by
    change T.inclLE (m + 3) (m + 3) _ g.1 = g.1
    rw [inclLE_self]; rfl)
  incl_trans h h' g := Subtype.ext (DirectedSystem.map_map (f := fun _ _ h => T.inclLE _ _ h)
    (by omega) (by omega) g.1)
  ρ_incl h g := T.coordinateRep_coordinateIncl h g
  incl_injective h a b hab := Subtype.ext (T.inclLE_injective (by omega) (congrArg Subtype.val hab))
  exists_incl_eq {m l} h x hx := by
    have hS : SupportedOn (coordinateSet n m l)
        (T.ρ (l + 3) x.1 : Matrix (Fin (n + (l + 3))) (Fin (n + (l + 3))) ℝ) := by
      intro a b hab
      by_cases h' : (a : ℕ) ∈ coordinateSet n l l ∧ (b : ℕ) ∈ coordinateSet n l l
      · obtain ⟨i, rfl⟩ := mem_range_coordinateEmb h'.1
        obtain ⟨j, rfl⟩ := mem_range_coordinateEmb h'.2
        rw [← T.coordinateRep_apply, hx i j (hab.imp (fun ha hi => ha ⟨i, hi, rfl⟩)
          fun hb hj => hb ⟨j, hj, rfl⟩)]
        simp [(coordinateEmb n l).injective.eq_iff]
      · exact x.2 a b (not_and_or.1 h')
    have hlow : ∀ a : Fin (n + (l + 3)), (a : ℕ) < l + 3 - (m + 3) →
        (a : ℕ) ∉ coordinateSet n m l := by
      rintro a ha ⟨c, hc, he⟩
      rw [coordinate_add h hc] at he
      omega
    obtain ⟨y, hy⟩ := T.exists_inclLE_eq_of_supportedFrom (i := m + 3) (by omega) x.1
      fun a b hab => hS a b (hab.imp (hlow a) (hlow b))
    refine ⟨⟨y, fun a b hab => ?_⟩, Subtype.ext hy⟩
    have hd : l + 3 - (m + 3) = l - m := by omega
    have key := T.ρ_inclLE_apply (show m + 3 ≤ l + 3 by omega) y
      ⟨(a : ℕ) + (l - m), by omega⟩ ⟨(b : ℕ) + (l - m), by omega⟩
    rw [hy, dif_pos ⟨by simp [hd], by simp [hd]⟩] at key
    simp only [hd, Nat.add_sub_cancel, Fin.eta] at key
    rw [← key, hS _ _ (hab.imp (fun ha ⟨c, hc, he⟩ => ha ⟨c, hc, by
      rw [coordinate_add h hc] at he; simpa using he⟩) fun hb ⟨c, hc, he⟩ => hb ⟨c, hc, by
      rw [coordinate_add h hc] at he; simpa using he⟩)]
    simp only [Fin.ext_iff, Nat.add_right_cancel_iff]

/-! ### Time reversal -/

/-- If the given homomorphism to `O(n)` is onto, so are all `ρ_{n+k}`. -/
theorem surjective_ρ_of_surjective [NeZero n] (hS : Function.Surjective S.ρ) (k : ℕ) :
    Function.Surjective (T.ρ k) := by
  intro A
  have hsq := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin (n + k)) ℝ).1 A.2)
  rw [det_mul, det_transpose, det_one] at hsq
  rcases mul_self_eq_one_iff.1 hsq with hA | hA
  · exact T.exists_ρ_eq_of_det_eq_one k A hA
  · obtain ⟨h₀, hh₀⟩ := hS ⟨diagonal fun i => if i = 0 then -1 else 1, by
      rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; split_ifs <;> norm_num⟩
    set g₀ := T.inclLE 0 k (Nat.zero_le k) (T.equiv h₀)
    have hg₀ : (T.ρ k g₀ : Matrix (Fin (n + k)) (Fin (n + k)) ℝ).det = -1 := by
      rw [T.ρ_inclLE, orthogonalGroup.det_succEmbeddingLE, T.ρ_equiv, hh₀]
      change (diagonal fun i : Fin n => if i = 0 then (-1 : ℝ) else 1).det = -1
      simp [det_diagonal]
    obtain ⟨g, hg⟩ := T.exists_ρ_eq_of_det_eq_one k (A * T.ρ k g₀) (by
      rw [Submonoid.coe_mul, det_mul, hA, hg₀]; norm_num)
    exact ⟨g * g₀⁻¹, by rw [map_mul, hg, map_inv, mul_inv_cancel_right]⟩

/-- The symmetry type has time reversal when the given homomorphism to `O(n)` is onto. -/
theorem hasTimeReversal_toStableSymmetryType [NeZero n] (hS : Function.Surjective S.ρ) :
    T.toStableSymmetryType.HasTimeReversal := by
  intro A
  obtain ⟨B, hB, hBA, -⟩ :=
    exists_orthogonalGroup_extension _ (coordinateEmb n 1) (coordinateEmb_mem 1) A
  obtain ⟨g, hg⟩ := T.surjective_ρ_of_surjective hS (1 + 3) B
  refine ⟨⟨g, ?_⟩, Subtype.ext ?_⟩
  · change SupportedOn _ _
    rw [hg]; exact hB
  · change (T.ρ (1 + 3) g : Matrix (Fin (n + (1 + 3))) (Fin (n + (1 + 3))) ℝ).submatrix _ _ = _
    rw [hg]; exact hBA

/-! ### The group in dimension `n + 3` -/

/-- The homomorphism `H_{n+3} → G_l`, for `n + 3 ≤ l`: the original coordinates and the auxiliary
ones are the first `n + 3`. -/
def ofBase {l : ℕ} (hl : n + 3 ≤ l) : T.group 3 →* T.toStableSymmetryType.G l where
  toFun x := ⟨T.inclLE 3 (l + 3) (by omega) x, fun a b hab => by
    rw [T.ρ_inclLE_apply, dif_neg]
    rintro ⟨ha, hb⟩
    have hmem : ∀ p : Fin (n + (l + 3)), l + 3 - 3 ≤ (p : ℕ) → (p : ℕ) ∈ coordinateSet n l l :=
      fun p hp => ⟨(p : ℕ) - l, by omega, by
        unfold coordinate; split_ifs <;> omega⟩
    exact hab.elim (fun h => h (hmem a ha)) fun h => h (hmem b hb)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The matrix of the image of an element of `H_{n+3}` is its matrix extended by the identity. -/
theorem matrix_ofBase {l : ℕ} (hl : n + 3 ≤ l) (x : T.group 3) :
    T.toStableSymmetryType.matrix l (T.ofBase hl x) =
      Canon.StableHomotopy.extendMatrix (T.ρ 3 x : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) := by
  ext i j
  change (T.ρ (l + 3) (T.inclLE 3 (l + 3) _ x) : Matrix (Fin (n + (l + 3))) (Fin (n + (l + 3))) ℝ)
    (coordinateEmb n l i) (coordinateEmb n l j) = _
  rw [T.ρ_inclLE_apply]
  have hpos : ∀ c : Fin l, l + 3 - 3 ≤ (coordinateEmb n l c : ℕ) ↔ (c : ℕ) < n + 3 := fun c => by
    show l + 3 - 3 ≤ coordinate n l c ↔ _
    unfold coordinate; split_ifs <;> omega
  unfold Canon.StableHomotopy.extendMatrix
  by_cases h : (i : ℕ) < n + 3 ∧ (j : ℕ) < n + 3
  · rw [dif_pos h, dif_pos ⟨(hpos i).2 h.1, (hpos j).2 h.2⟩]
    refine congrArg₂ (T.ρ 3 x : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) (Fin.ext ?_) (Fin.ext ?_)
    · show coordinate n l i - (l + 3 - 3) = (i : ℕ)
      rw [coordinate, if_pos h.1]; omega
    · show coordinate n l j - (l + 3 - 3) = (j : ℕ)
      rw [coordinate, if_pos h.2]; omega
  · rw [dif_neg h, dif_neg fun h' => h ⟨(hpos i).1 h'.1, (hpos j).1 h'.2⟩]
    simp only [(coordinateEmb n l).injective.eq_iff]

/-- A lift that commutes with the internal symmetries of `H_{n+3}` gives one that commutes with
those of `G_l`. -/
theorem isCentralLift_ofBase {l : ℕ} (hl : n + 3 ≤ l) {x : T.group 3}
    (hx : (T.ρ 3).CentralisesKer x) {A : Matrix (Fin l) (Fin l) ℝ}
    (hA : Canon.StableHomotopy.extendMatrix
      (T.ρ 3 x : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) = A) :
    T.toStableSymmetryType.IsCentralLift (T.ofBase hl x) A := by
  refine ⟨(T.matrix_ofBase hl x).trans hA, fun z hz => ?_⟩
  obtain ⟨h, hh, he⟩ := T.exists_inclLE_eq_of_ρ_eq_one (l + 3)
    (T.ρ_eq_one_of_coordinateRep_eq_one hz)
  have h3 : T.ρ 3 (T.inclLE 0 3 (by omega) h) = 1 := by
    rw [T.ρ_inclLE, hh, map_one]
  refine Subtype.ext ?_
  change T.inclLE 3 (l + 3) _ x * z.1 = z.1 * T.inclLE 3 (l + 3) _ x
  rw [← he, ← DirectedSystem.map_map (f := fun _ _ h => T.inclLE _ _ h)
    (show 0 ≤ 3 by omega) (show 3 ≤ l + 3 by omega) h, ← map_mul, ← map_mul]
  exact congrArg _ (hx _ h3).eq

/-! ### The splitting -/

end SymmetryType.Stabilization

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- The image `[e a₁ a₂ a₃]` of the lift of the reflection in `H_{n+3}`. -/
def liftFst (L : T.ReflectionLift) : T.group 3 :=
  T.extendedFst 0 L.lift

/-- The matrix of `[e a₁ a₂ a₃]` negates these four coordinates. -/
theorem ρ_liftFst_eq_diagonal (L : T.ReflectionLift) :
    (T.ρ 3 L.liftFst : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) =
      diagonal fun j : Fin (m + 1 + 3) => if m ≤ (j : ℕ) then -1 else 1 := by
  obtain ⟨x, y, p, ⟨hx, hy, hp⟩, -, he⟩ := L.exists_extendedFst_lift
  rw [liftFst, he, map_mul, Submonoid.coe_mul, ρ_commutator hx hy, ρ_conj_commutator hx hy hp,
    signedPerm_mul, mul_one, signedPerm_one]
  congr 1
  funext j
  simp only [Equiv.Perm.coe_one, id_eq]
  have := j.2
  by_cases h1 : (j : ℕ) = m ∨ (j : ℕ) = m + 1 <;>
    by_cases h2 : (j : ℕ) = m + 2 ∨ (j : ℕ) = m + 3 <;>
      by_cases h3 : m ≤ (j : ℕ) <;> simp [h1, h2, h3] <;> omega

end SymmetryType.Stabilization.ReflectionLift

namespace SymmetryType.Stabilization

open Canon.StableHomotopy (extendMatrix)

/-- A quarter turn in coordinates below `N` extended by the identity. -/
theorem extendMatrix_quarterTurn {N l p q : ℕ} (hp : p < N) (hq : q < N) :
    extendMatrix (StableSymmetryType.quarterTurn p q : Matrix (Fin N) (Fin N) ℝ) =
      (StableSymmetryType.quarterTurn p q : Matrix (Fin l) (Fin l) ℝ) := by
  ext r c
  simp only [extendMatrix, StableSymmetryType.quarterTurn, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

/-- A half turn in coordinates below `N` extended by the identity. -/
theorem extendMatrix_doubleFlip {N l p q : ℕ} (hp : p < N) (hq : q < N) :
    extendMatrix (StableSymmetryType.doubleFlip p q : Matrix (Fin N) (Fin N) ℝ) =
      (StableSymmetryType.doubleFlip p q : Matrix (Fin l) (Fin l) ℝ) := by
  ext r c
  simp only [extendMatrix, StableSymmetryType.doubleFlip, diagonal_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

theorem signedPerm_swap_eq {N : ℕ} {p q : Fin N} (hpq : p ≠ q) :
    signedPerm (Equiv.swap p q) (fun c => if c = q then -1 else 1) =
      StableSymmetryType.quarterTurn p q := by
  ext r c
  rw [signedPerm_apply]
  unfold StableSymmetryType.quarterTurn
  by_cases h₁ : c = p
  · subst h₁
    simp [hpq, Fin.val_inj]
  · by_cases h₂ : c = q
    · subst h₂
      simp [hpq.symm, Fin.val_inj]
    · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      simp [h₁, h₂, Fin.val_inj]

theorem quarterTurn_eq (m : ℕ) :
    quarterTurn m = StableSymmetryType.quarterTurn m (m + 1) := by
  refine Eq.trans ?_ ((signedPerm_swap_eq (p := splittingCoord m 0) (q := splittingCoord m 1)
    (by simp [splittingCoord])).trans (by simp [splittingCoord]))
  rw [quarterTurn]
  congr 1
  funext c
  simp [splittingCoord, Fin.ext_iff]

theorem halfTurn_eq (m : ℕ) :
    halfTurn m = StableSymmetryType.doubleFlip (m + 1) (m + 2) := by
  rw [halfTurn, signedPerm_one]
  rfl

/-- The double transposition as a permutation moves `e` to `a₂` and `a₁` to `a₃`. -/
theorem planeSwapPerm_apply (m : ℕ) :
    let π := Equiv.swap (splittingCoord m 0) (splittingCoord m 2) *
      Equiv.swap (splittingCoord m 1) (splittingCoord m 3)
    π (splittingCoord m 0) = splittingCoord m 2 ∧ π (splittingCoord m 1) = splittingCoord m 3 := by
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def, splittingCoord, Fin.ext_iff]

theorem planeSwap_quarterTurn (m : ℕ) :
    planeSwap m * quarterTurn m * (planeSwap m)ᵀ =
      StableSymmetryType.quarterTurn (m + 2) (m + 3) := by
  refine Eq.trans ?_ ((signedPerm_swap_eq (p := splittingCoord m 2) (q := splittingCoord m 3)
    (by simp [splittingCoord])).trans (by simp [splittingCoord]))
  obtain ⟨h0, h1⟩ := planeSwapPerm_apply m
  rw [planeSwap, quarterTurn, transpose_signedPerm, signedPerm_mul, signedPerm_mul]
  congr 1
  · refine (Equiv.swap_apply_apply _ (splittingCoord m 0) (splittingCoord m 1)).symm.trans ?_
    rw [h0, h1]
  · funext c
    simp only [Pi.one_apply, one_mul, mul_one]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · exact (Equiv.Perm.inv_eq_iff_eq.1 (Fin.ext h : _ = splittingCoord m 1)).trans h1
    · exact congrArg Fin.val (Equiv.Perm.inv_eq_iff_eq.2 (h.trans h1.symm))

theorem planeSwap_halfTurn (m : ℕ) :
    planeSwap m * halfTurn m * (planeSwap m)ᵀ =
      StableSymmetryType.doubleFlip (m + 3) m := by
  rw [planeSwap, halfTurn, transpose_signedPerm, signedPerm_mul, signedPerm_mul, mul_one,
    mul_inv_cancel, signedPerm_one]
  change diagonal _ = diagonal _
  congr 1
  funext c
  simp only [Pi.one_apply, one_mul, mul_one]
  refine if_congr ?_ rfl rfl
  simp only [_root_.mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
  rcases c with ⟨c, hc⟩
  simp only [Equiv.swap_apply_def, splittingCoord, Fin.ext_iff]
  split_ifs <;> simp_all

end SymmetryType.Stabilization

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- The splitting at the last of the original coordinates: the image of the lift
`[e a₁ a₂ a₃]`, with sign `-1`. -/
def toSplitting (L : T.ReflectionLift) :
    T.toStableSymmetryType.Splitting (m + 1 - 1) (m + 1)
      (StableSymmetryType.disjoint_last_auxiliary (Nat.succ_pos m)) :=
  have hl : m + 1 + 3 ≤
      StableSymmetryType.bound ({m + 1 - 1} ∪ StableSymmetryType.auxiliary (m + 1)) :=
    StableSymmetryType.lt_bound (i := m + 3)
      (by simp [StableSymmetryType.auxiliary])
  { element := ⟨(-1, T.ofBase hl L.liftFst), by
      refine ⟨fun i j hij => ?_, fun k hk j => ?_⟩
      · rw [T.matrix_ofBase]
        unfold Canon.StableHomotopy.extendMatrix
        split_ifs with h he
        · subst he
          rw [L.ρ_liftFst_eq_diagonal, diagonal_apply_eq]
          refine if_neg fun hm => ?_
          have hh := hij.elim id id
          simp [StableSymmetryType.auxiliary] at hh
          change m ≤ (i : ℕ) at hm
          omega
        · rw [L.ρ_liftFst_eq_diagonal, diagonal_apply_ne _
            (by intro e; exact he (Fin.ext (Fin.mk.inj e)))]
        all_goals rfl
      · rw [T.matrix_ofBase]
        unfold Canon.StableHomotopy.extendMatrix
        have hk' : m + 1 ≤ (k : ℕ) ∧ (k : ℕ) ≤ m + 3 := by
          simp [StableSymmetryType.auxiliary] at hk
          omega
        split_ifs with h he
        · subst he
          rw [L.ρ_liftFst_eq_diagonal, diagonal_apply_eq, if_pos (show m ≤ (k : ℕ) by omega)]
          simp
        · rw [L.ρ_liftFst_eq_diagonal, diagonal_apply_ne _
            (by intro e; exact he (Fin.ext (Fin.mk.inj e)))]
        · rename_i he; subst he; omega
        · rfl⟩
    sign_element := rfl
    rho_element := by
      ext i j
      have hi : (i : ℕ) = m := (Finset.mem_singleton.1 i.2).trans (Nat.add_sub_cancel m 1)
      have hj : (j : ℕ) = m := (Finset.mem_singleton.1 j.2).trans (Nat.add_sub_cancel m 1)
      obtain rfl : i = j := Subtype.ext (hi.trans hj.symm)
      change T.toStableSymmetryType.matrix _ (T.ofBase hl L.liftFst) ⟨i, _⟩ ⟨i, _⟩ = _
      rw [T.matrix_ofBase]
      unfold Canon.StableHomotopy.extendMatrix
      rw [dif_pos ⟨show (i : ℕ) < m + 1 + 3 by omega, show (i : ℕ) < m + 1 + 3 by omega⟩,
        L.ρ_liftFst_eq_diagonal, diagonal_apply_eq, if_pos (show m ≤ (i : ℕ) by omega)]
      simp
    spinLift := by
      obtain ⟨x, y, p, ⟨hx, hy, hp⟩, ⟨cx, cy, -⟩, he⟩ := L.exists_extendedFst_lift
      refine ⟨T.ofBase hl x, T.ofBase hl y,
        T.ofBase hl (p * x * p⁻¹), T.ofBase hl (p * y * p⁻¹),
        T.isCentralLift_ofBase hl cx ?_, T.isCentralLift_ofBase hl cy ?_,
        T.isCentralLift_ofBase hl (cx.conj _) ?_,
        T.isCentralLift_ofBase hl (cy.conj _) ?_, ?_⟩
      · rw [hx, quarterTurn_eq, extendMatrix_quarterTurn (by omega) (by omega)]
        rfl
      · rw [hy, halfTurn_eq, extendMatrix_doubleFlip (by omega) (by omega)]
      · simp only [map_mul, Submonoid.coe_mul, coe_ρ_inv, hx, hp]
        rw [planeSwap_quarterTurn, extendMatrix_quarterTurn (by omega) (by omega)]
      · simp only [map_mul, Submonoid.coe_mul, coe_ρ_inv, hy, hp]
        rw [planeSwap_halfTurn, extendMatrix_doubleFlip (by omega) (by omega)]
        rfl
      · change T.ofBase hl L.liftFst = _
        simp only [← map_inv, ← map_mul]
        refine congrArg (T.ofBase hl) ?_
        refine he.trans ?_
        group }

end SymmetryType.Stabilization.ReflectionLift

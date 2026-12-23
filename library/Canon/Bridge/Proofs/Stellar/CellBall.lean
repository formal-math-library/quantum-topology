import Canon.Bridge.Proofs.Stellar.Linked
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Cells

/-!
# The refinement of one cell is a ball

A family `H` linear on a closed cell `c` of a piecewise-linear family `F` cuts it into the cells of
`Sum.elim F H` below `c`. They are the lower faces of the cone over `c` in one dimension more
bounded below by the graph of `∑ j, |H j|`, so the complex of their chains is the part visible from
a point far below, a ball, and its boundary is the complex of chains of those in the boundary of
`c`.

## Main definitions

* `Canon.Stellar.CellComparable`: one of two cells is a face of the other.
* `Canon.Stellar.cellProj`: the cell of the coarser family containing a cell of the finer one.
* `Canon.Stellar.refinedCells`: the cells of the finer family in a closed cell of the coarser one.

## Main results

* `Canon.Stellar.ball_chains_refinedCells`: their chains form a ball.
-/

open Set

namespace Canon.Stellar

variable {U V κ κ' : Type*} {K : Set (Finset V)} {F : κ → (V → ℝ) → ℝ} {H : κ' → (V → ℝ) → ℝ}
  {x : V → ℝ}

/-- Two sign vectors are comparable when one is a face of the other. -/
def CellComparable {ι : Type*} (c d : ι → SignType) : Prop := IsFace c d ∨ IsFace d c

/-- The cell of the first family which contains a cell of two families. -/
def cellProj (d : V ⊕ κ ⊕ κ' → SignType) : V ⊕ κ → SignType := d ∘ Sum.map id Sum.inl

/-- The cells of two families lying in a closed cell of the first. -/
def refinedCells (K : Set (Finset V)) (F : κ → (V → ℝ) → ℝ) (H : κ' → (V → ℝ) → ℝ)
    (c : V ⊕ κ → SignType) : Set (V ⊕ κ ⊕ κ' → SignType) :=
  {d ∈ cells K (Sum.elim F H) | IsFace (cellProj d) c}

/-- The projected cell of a point is its cell for the first family. -/
theorem cellProj_signs : cellProj (signs (Sum.elim F H) x) = signs F x :=
  funext fun i => by cases i <;> rfl

/-- Projection keeps faces. -/
theorem IsFace.cellProj {c d : V ⊕ κ ⊕ κ' → SignType} (h : IsFace c d) :
    IsFace (Stellar.cellProj c) (Stellar.cellProj d) := fun _ => h _

/-- A projected cell is a cell of the first family. -/
theorem cellProj_mem {d : V ⊕ κ ⊕ κ' → SignType} (hd : d ∈ cells K (Sum.elim F H)) :
    cellProj d ∈ cells K F := by
  obtain ⟨x, hx, rfl⟩ := hd
  exact ⟨x, hx, cellProj_signs.symm⟩

section Zeros

variable [Fintype V] [Fintype κ] [Fintype κ'] [DecidableEq κ'] {c : V ⊕ κ → SignType}

/-- A choice of signs as numbers. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- The subspace cut out by the equations of a cell. -/
def zeroSpace (c : V ⊕ κ → SignType) (A : V ⊕ κ → (V → ℝ) →ₗ[ℝ] ℝ) : Submodule ℝ (V → ℝ) :=
  ⨅ i : {i // c i = 0}, LinearMap.ker (A i.1)

/-- The conditions on a point of the subspace of a cell and a height: the inequalities of the cell
and, for each choice of signs, to be above that signed sum of the further functionals. -/
noncomputable def liftedConditions (c : V ⊕ κ → SignType) (A : V ⊕ κ → (V → ℝ) →ₗ[ℝ] ℝ)
    (L : κ' → (V → ℝ) →ₗ[ℝ] ℝ) :
    {i // c i ≠ 0} ⊕ (κ' → Bool) → (zeroSpace c A × ℝ) →ₗ[ℝ] ℝ :=
  Sum.elim
    (fun i => ((c i.1 : ℝ) • A i.1) ∘ₗ (zeroSpace c A).subtype ∘ₗ
      LinearMap.fst ℝ (zeroSpace c A) ℝ)
    (fun s => LinearMap.snd ℝ (zeroSpace c A) ℝ -
      (∑ j, boolSign (s j) • L j) ∘ₗ (zeroSpace c A).subtype ∘ₗ
        LinearMap.fst ℝ (zeroSpace c A) ℝ)

open scoped Classical in
/-- The linear conditions defining the lifted cone that vanish on the lift of a cell. -/
noncomputable def zeroConditions (c : V ⊕ κ → SignType) (d : V ⊕ κ ⊕ κ' → SignType) :
    Finset ({i // c i ≠ 0} ⊕ (κ' → Bool)) :=
  Finset.univ.filter <| Sum.elim (fun i => cellProj d i.1 = 0) fun s =>
    ∀ j, d (Sum.inr (Sum.inr j)) ≠ 0 → (s j = true ↔ d (Sum.inr (Sum.inr j)) = 1)

/-- When a condition of the first kind vanishes on a lift. -/
theorem inl_mem_zeroConditions {d : V ⊕ κ ⊕ κ' → SignType} {i : {i // c i ≠ 0}} :
    Sum.inl i ∈ zeroConditions c d ↔ cellProj d i.1 = 0 := by simp [zeroConditions]

/-- When a condition of a choice of signs vanishes on a lift. -/
theorem inr_mem_zeroConditions {d : V ⊕ κ ⊕ κ' → SignType} {s : κ' → Bool} :
    Sum.inr s ∈ zeroConditions c d ↔
      ∀ j, d (Sum.inr (Sum.inr j)) ≠ 0 → (s j = true ↔ d (Sum.inr (Sum.inr j)) = 1) := by
  simp [zeroConditions]

/-- The order of the cells is the reverse inclusion of their conditions. -/
theorem zeroConditions_subset_iff {d d' : V ⊕ κ ⊕ κ' → SignType} (hd : IsFace (cellProj d) c)
    (hd' : IsFace (cellProj d') c) :
    zeroConditions c d' ⊆ zeroConditions c d ↔ IsFace d d' := by
  constructor
  · intro h
    have hold : ∀ i, SignLE (cellProj d i) (cellProj d' i) := fun i => by
      by_cases hc : c i = 0
      · exact Or.inl (signLE_zero.1 (hc ▸ hd i))
      rcases hd i with h₁ | h₁
      · exact Or.inl h₁
      rcases hd' i with h₂ | h₂
      · exact Or.inl (inl_mem_zeroConditions.1 (h (x := Sum.inl ⟨i, hc⟩)
          (inl_mem_zeroConditions.2 h₂)))
      · exact Or.inr (h₁.trans h₂.symm)
    rintro (v | i | j)
    · exact hold (Sum.inl v)
    · exact hold (Sum.inr i)
    let s₀ : κ' → Bool := fun k => decide (d' (Sum.inr (Sum.inr k)) = 1)
    have hs₀ := inr_mem_zeroConditions.1 (h (x := Sum.inr s₀)
      (inr_mem_zeroConditions.2 fun k _ => decide_eq_true_iff)) j
    simp only [s₀, decide_eq_true_iff] at hs₀
    rcases eq_or_ne (d (Sum.inr (Sum.inr j))) 0 with h0 | h0
    · exact Or.inl h0
    rcases eq_or_ne (d' (Sum.inr (Sum.inr j))) 0 with h0' | h0'
    · have hs₁ := inr_mem_zeroConditions.1 (h (x := Sum.inr (Function.update s₀ j true))
        (inr_mem_zeroConditions.2 fun k hk => by
          have : k ≠ j := fun e => hk (e ▸ h0')
          simp [s₀, this])) j h0
      rw [Function.update_self] at hs₁
      have := (hs₀ h0).2 (hs₁.1 rfl)
      rw [h0'] at this
      exact absurd this (by decide)
    · refine Or.inr ?_
      have := hs₀ h0
      revert this h0 h0'
      cases d (Sum.inr (Sum.inr j)) <;> cases d' (Sum.inr (Sum.inr j)) <;> simp
  · intro h i hi
    rcases i with i | s
    · rw [inl_mem_zeroConditions] at hi ⊢
      have h' := h.cellProj i.1
      rw [hi] at h'
      exact signLE_zero.1 h'
    · rw [inr_mem_zeroConditions] at hi ⊢
      intro j hj
      rcases h (Sum.inr (Sum.inr j)) with h' | h'
      · exact absurd h' hj
      · rw [h']
        exact hi j (h' ▸ hj)

/-- A signed number is at most the absolute value. -/
theorem boolSign_mul_le (b : Bool) (u : ℝ) : boolSign b * u ≤ |u| := by
  cases b
  · simpa [boolSign] using neg_le_abs u
  · simpa [boolSign] using le_abs_self u

/-- It equals the absolute value exactly when the sign is right or the number zero. -/
theorem boolSign_mul_eq_iff (b : Bool) (u : ℝ) :
    boolSign b * u = |u| ↔ (SignType.sign u ≠ 0 → (b = true ↔ SignType.sign u = 1)) := by
  rcases lt_trichotomy u 0 with h | h | h
  · rw [sign_neg h, abs_of_neg h]
    cases b <;> simp [boolSign]
    linarith
  · simp [h]
  · rw [sign_pos h, abs_of_pos h]
    cases b <;> simp [boolSign]
    linarith

omit [Fintype V] [Fintype κ] in
/-- Membership in the subspace of a cell. -/
theorem mem_zeroSpace {A : V ⊕ κ → (V → ℝ) →ₗ[ℝ] ℝ} {y : V → ℝ} :
    y ∈ zeroSpace c A ↔ ∀ i, c i = 0 → A i y = 0 := by
  simp [zeroSpace]

variable {A : V ⊕ κ → (V → ℝ) →ₗ[ℝ] ℝ} {L : κ' → (V → ℝ) →ₗ[ℝ] ℝ}

omit [Fintype V] [Fintype κ] [DecidableEq κ'] in
/-- The conditions of the first kind on the lifted cone. -/
theorem liftedConditions_inl (i : {i // c i ≠ 0}) (y : zeroSpace c A × ℝ) :
    liftedConditions c A L (Sum.inl i) y = (c i.1 : ℝ) * A i.1 y.1 := by
  simp [liftedConditions]

omit [Fintype V] [Fintype κ] [DecidableEq κ'] in
/-- The conditions of the choices of signs on the lifted cone. -/
theorem liftedConditions_inr (s : κ' → Bool) (y : zeroSpace c A × ℝ) :
    liftedConditions c A L (Sum.inr s) y = y.2 - ∑ j, boolSign (s j) * L j y.1 := by
  simp [liftedConditions]

variable (hA : ∀ x, ((x ∈ coneOn K ∧ IsFace (signs F x) c) ↔
    ∀ i, SignLE (SignType.sign (A i x)) (c i)) ∧
      (x ∈ coneOn K → IsFace (signs F x) c → ∀ i, A i x = withCoords F i x))
  (hL : ∀ x ∈ coneOn K, IsFace (signs F x) c → ∀ j, L j x = H j x)

include hA

omit [Fintype V] [Fintype κ] in
/-- A point of a closed cell lies in the subspace of the cell. -/
theorem mem_zeroSpace_of_isFace (hx : x ∈ coneOn K) (hxc : IsFace (signs F x) c) :
    x ∈ zeroSpace c A :=
  mem_zeroSpace.2 fun i hi => (signLE_sign_iff.1 ((hA _).1.1 ⟨hx, hxc⟩ i)).1 hi

include hL

/-- The lift of a point of the closed cell to the graph satisfies the conditions, with equality
exactly at those attached to its cell. -/
theorem liftedConditions_lift (hx : x ∈ coneOn K) (hxc : IsFace (signs F x) c)
    (hxE : x ∈ zeroSpace c A) (i : {i // c i ≠ 0} ⊕ (κ' → Bool)) :
    0 ≤ liftedConditions c A L i (⟨x, hxE⟩, ∑ j, |L j x|) ∧
      (liftedConditions c A L i (⟨x, hxE⟩, ∑ j, |L j x|) = 0 ↔
        i ∈ zeroConditions c (signs (Sum.elim F H) x)) := by
  rcases i with i | s
  · rw [liftedConditions_inl, inl_mem_zeroConditions, cellProj_signs]
    refine ⟨(signLE_sign_iff.1 ((hA x).1.1 ⟨hx, hxc⟩ i.1)).2, ?_⟩
    rw [(hA x).2 hx hxc i.1, signs, sign_eq_zero_iff, mul_eq_zero]
    refine or_iff_right fun h => i.2 ?_
    revert h
    cases c i.1 <;> norm_num
  · rw [liftedConditions_inr, inr_mem_zeroConditions, sub_nonneg, sub_eq_zero]
    refine ⟨Finset.sum_le_sum fun j _ => boolSign_mul_le _ _, ?_⟩
    rw [eq_comm, Finset.sum_eq_sum_iff_of_le fun j _ => boolSign_mul_le _ _]
    simp only [Finset.mem_univ, true_implies, boolSign_mul_eq_iff, hL x hx hxc]
    rfl

/-- A cell refining the closed cell gives a face of the lifted cone, on the graph, and vertical
exactly when it lies in the boundary. -/
theorem zeroConditions_mem_faces {d : V ⊕ κ ⊕ κ' → SignType} (hd : d ∈ refinedCells K F H c) :
    zeroConditions c d ∈ faces (liftedConditions c A L) ∧
      (∃ s, Sum.inr s ∈ zeroConditions c d) ∧
        ((∃ i, Sum.inl i ∈ zeroConditions c d) ↔ cellProj d ≠ c) := by
  obtain ⟨⟨x, ⟨hx, hxne⟩, rfl⟩, hxc⟩ := hd
  rw [cellProj_signs] at hxc
  have hxE := mem_zeroSpace_of_isFace hA hx hxc
  have hs : Sum.inr (fun j => decide (signs (Sum.elim F H) x (Sum.inr (Sum.inr j)) = 1)) ∈
      zeroConditions c (signs (Sum.elim F H) x) :=
    inr_mem_zeroConditions.2 fun j _ => decide_eq_true_iff
  refine ⟨⟨⟨_, hs⟩, fun h => ?_, (⟨x, hxE⟩, ∑ j, |L j x|),
    fun i => (liftedConditions_lift hA hL hx hxc hxE i).1,
    fun i => (liftedConditions_lift hA hL hx hxc hxE i).2.symm⟩, ⟨_, hs⟩, ?_⟩
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 (show x ≠ 0 from hxne)
    have hxv : signs F x (Sum.inl v) ≠ 0 := fun h => hv (sign_eq_zero_iff.1 h)
    have hcv : c (Sum.inl v) ≠ 0 := fun h => hxv (signLE_zero.1 (h ▸ hxc (Sum.inl v)))
    have hm : (Sum.inl ⟨Sum.inl v, hcv⟩ : {i // c i ≠ 0} ⊕ (κ' → Bool)) ∈
        zeroConditions c (signs (Sum.elim F H) x) := h ▸ Finset.mem_univ _
    have := inl_mem_zeroConditions.1 hm
    rw [cellProj_signs] at this
    exact hxv this
  · simp only [inl_mem_zeroConditions, cellProj_signs]
    constructor
    · rintro ⟨i, hi⟩ h
      exact i.2 (h ▸ hi)
    · intro hne
      by_contra h
      rw [not_exists] at h
      refine hne (funext fun i => ?_)
      by_cases hi : c i = 0
      · exact (signLE_zero.1 (hi ▸ hxc i)).trans hi.symm
      · exact (hxc i).resolve_left (h ⟨i, hi⟩)

/-- A face of the lifted cone on the graph comes from a cell refining the closed cell. -/
theorem exists_zeroConditions_eq {Z : Finset ({i // c i ≠ 0} ⊕ (κ' → Bool))}
    (hZ : Z ∈ faces (liftedConditions c A L)) {s : κ' → Bool} (hs : Sum.inr s ∈ Z) :
    ∃ d ∈ refinedCells K F H c, zeroConditions c d = Z := by
  obtain ⟨-, hne, ⟨y, t⟩, hnn, hZy⟩ := hZ
  obtain ⟨hy, hyc⟩ : (y : V → ℝ) ∈ coneOn K ∧ IsFace (signs F y) c :=
    (hA y).1.2 fun i => signLE_sign_iff.2 ⟨fun h => mem_zeroSpace.1 y.2 i h, by
      by_cases h : c i = 0
      · simp [h]
      · simpa [liftedConditions_inl] using hnn (Sum.inl ⟨i, h⟩)⟩
  have ht : t = ∑ j, |L j (y : V → ℝ)| := by
    have h₁ := (hZy _).1 hs
    have h₂ := hnn (Sum.inr fun j => decide (0 ≤ L j (y : V → ℝ)))
    have h₃ : ∑ j, boolSign (s j) * L j (y : V → ℝ) ≤ ∑ j, |L j (y : V → ℝ)| :=
      Finset.sum_le_sum fun j _ => boolSign_mul_le _ _
    have h₄ : ∑ j, boolSign (decide (0 ≤ L j (y : V → ℝ))) * L j (y : V → ℝ)
        = ∑ j, |L j (y : V → ℝ)| := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : 0 ≤ L j (y : V → ℝ)
      · simp [boolSign, h, abs_of_nonneg h]
      · simp [boolSign, h, abs_of_neg (not_le.1 h)]
    rw [liftedConditions_inr] at h₁ h₂
    change 0 ≤ t - _ at h₂
    change t - _ = 0 at h₁
    simp only [h₄] at h₂
    linarith
  subst ht
  have hy0 : (y : V → ℝ) ≠ 0 := fun h => hne <| Finset.eq_univ_of_forall fun i => (hZy i).2 <| by
    obtain rfl : y = 0 := Subtype.ext h
    rw [show ((0 : zeroSpace c A), ∑ j, |L j ((0 : zeroSpace c A) : V → ℝ)|)
      = (0 : zeroSpace c A × ℝ) from Prod.ext rfl (by simp), map_zero]
  refine ⟨signs (Sum.elim F H) y, ⟨⟨y, ⟨hy, hy0⟩, rfl⟩, by rwa [cellProj_signs]⟩, ?_⟩
  ext i
  rw [hZy i]
  exact (liftedConditions_lift hA hL hy hyc y.2 i).2.symm

omit hA hL

variable [DecidableEq U]

open Classical in
/-- The chains of the cells refining one closed cell form a ball, bounded by the chains of those in
its boundary. -/
theorem ball_chains_refinedCells [Infinite U] (hF : IsPiecewiseLinearFamily K F)
    (hc : c ∈ cells K F) {L : κ' → (V → ℝ) →ₗ[ℝ] ℝ}
    (hL : ∀ x ∈ coneOn K, IsFace (signs F x) c → ∀ j, L j x = H j x)
    {f : (V ⊕ κ ⊕ κ' → SignType) → U} (hf : InjOn f (refinedCells K F H c)) :
    Ball (chains CellComparable f (refinedCells K F H c))
      (chains CellComparable f {d ∈ refinedCells K F H c | cellProj d ≠ c}) := by
  obtain ⟨A, hA⟩ := hF c hc
  obtain ⟨x₀, ⟨hx₀, hx₀ne⟩, hx₀c⟩ := hc
  have hx₀f : IsFace (signs F x₀) c := hx₀c ▸ IsFace.refl _
  have hx₀E := mem_zeroSpace_of_isFace hA hx₀ hx₀f
  let g := liftedConditions c A L
  set T : ℝ := ∑ j, |L j x₀| + 1 with hT
  let p : zeroSpace c A × ℝ := (⟨x₀, hx₀E⟩, T)
  let z : zeroSpace c A × ℝ := (⟨x₀, hx₀E⟩, -T)
  have hbound : ∀ s : κ' → Bool, |∑ j, boolSign (s j) * L j x₀| < T := fun s => by
    refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (lt_add_one _)
    refine Finset.sum_congr rfl fun j _ => ?_
    cases s j <;> simp [boolSign]
  have hinl : ∀ (i : {i // c i ≠ 0}) (t : ℝ), 0 < g (Sum.inl i) (⟨x₀, hx₀E⟩, t) := fun i t => by
    rw [liftedConditions_inl, (hA x₀).2 hx₀ hx₀f i.1]
    exact (sign_eq_iff_mul_pos i.2).1 (congrFun hx₀c i.1)
  have hinr : ∀ s, 0 < g (Sum.inr s) p ∧ g (Sum.inr s) z < 0 := fun s => by
    have := abs_lt.1 (hbound s)
    rw [liftedConditions_inr, liftedConditions_inr]
    change 0 < T - _ ∧ -T - _ < 0
    constructor <;> linarith
  have hz : ∀ i, g i z < 0 ↔ i.isRight = true := by
    rintro (i | s)
    · simpa using (hinl i (-T)).le
    · simpa using (hinr s).2
  have hz' : ∀ i, 0 < g i z ↔ i.isLeft = true := by
    rintro (i | s)
    · simpa using hinl i (-T)
    · simpa using (hinr s).2.le
  obtain ⟨v₀, hv₀⟩ : ∃ v, c (Sum.inl v) ≠ 0 := by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 (show x₀ ≠ 0 from hx₀ne)
    refine ⟨v, ?_⟩
    rw [← hx₀c, signs_inl]
    exact fun h => hv (sign_eq_zero_iff.1 h)
  have inj : InjOn (zeroConditions c) (refinedCells K F H c) := fun d hd d' hd' e =>
    ((zeroConditions_subset_iff hd.2 hd'.2).1 e.ge).antisymm
      ((zeroConditions_subset_iff hd'.2 hd.2).1 e.le)
  have hvis : visible g z = zeroConditions c '' refinedCells K F H c := by
    ext Z
    simp only [visible, mem_ofPred_eq, hz, mem_image]
    constructor
    · rintro ⟨hZ, i | s, hi, h⟩
      · simp at h
      · exact exists_zeroConditions_eq hA hL hZ hi
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨h₁, ⟨s, h₂⟩, -⟩ := zeroConditions_mem_faces hA hL hd
      exact ⟨h₁, _, h₂, rfl⟩
  have hhor : horizon g z
      = zeroConditions c '' {d ∈ refinedCells K F H c | cellProj d ≠ c} := by
    ext Z
    simp only [horizon, mem_ofPred_eq, hz, hz', mem_image]
    constructor
    · rintro ⟨hZ, ⟨i | s, hi, h⟩, ⟨i' | s', hi', h'⟩⟩ <;> simp at h h'
      obtain ⟨d, hd, rfl⟩ := exists_zeroConditions_eq hA hL hZ hi
      exact ⟨d, ⟨hd, (zeroConditions_mem_faces hA hL hd).2.2.1 ⟨i', hi'⟩⟩, rfl⟩
    · rintro ⟨d, ⟨hd, hne⟩, rfl⟩
      obtain ⟨h₁, ⟨s, h₂⟩, h₃⟩ := zeroConditions_mem_faces hA hL hd
      obtain ⟨i, hi⟩ := h₃.2 hne
      exact ⟨h₁, ⟨_, h₂, rfl⟩, ⟨_, hi, rfl⟩⟩
  -- names of all the faces
  obtain ⟨e, he, hef⟩ : ∃ e : Finset ({i // c i ≠ 0} ⊕ (κ' → Bool)) → U, InjOn e (faces g) ∧
      ∀ d ∈ refinedCells K F H c, e (zeroConditions c d) = f d := by
    let em := ((Set.toFinite (f '' refinedCells K F H c)).infinite_compl).natEmbedding
    refine ⟨fun Z => if h : ∃ d ∈ refinedCells K F H c, zeroConditions c d = Z then f h.choose
      else (em (Fintype.equivFin _ Z)).1, fun Z _ Z' _ hZ => ?_, fun d hd => ?_⟩
    · by_cases h : ∃ d ∈ refinedCells K F H c, zeroConditions c d = Z <;>
        by_cases h' : ∃ d ∈ refinedCells K F H c, zeroConditions c d = Z'
      · simp only [dif_pos h, dif_pos h'] at hZ
        rw [← h.choose_spec.2, hf h.choose_spec.1 h'.choose_spec.1 hZ, h'.choose_spec.2]
      · simp only [dif_pos h, dif_neg h'] at hZ
        exact absurd (hZ ▸ mem_image_of_mem f h.choose_spec.1) (em _).2
      · simp only [dif_neg h, dif_pos h'] at hZ
        exact absurd (hZ ▸ mem_image_of_mem f h'.choose_spec.1) (em _).2
      · simp only [dif_neg h, dif_neg h'] at hZ
        exact (Fintype.equivFin _).injective (Fin.ext (em.injective (Subtype.ext hZ)))
    · have h : ∃ d' ∈ refinedCells K F H c, zeroConditions c d' = zeroConditions c d := ⟨d, hd, rfl⟩
      simp only [dif_pos h]
      rw [inj h.choose_spec.1 hd h.choose_spec.2]
  have key : ∀ S ⊆ refinedCells K F H c,
      chains Comparable e (zeroConditions c '' S) = chains CellComparable f S := fun S hS => by
    rw [chains_image (inj.mono hS) fun d hd d' hd' => ?_]
    · ext s
      constructor <;> rintro ⟨C, hC, hR, rfl⟩ <;>
        refine ⟨C, hC, hR, Finset.image_congr fun d hd => ?_⟩
      exacts [(hef d (hS (hC hd))).symm, hef d (hS (hC hd))]
    · rw [Comparable, CellComparable, zeroConditions_subset_iff (hS hd').2 (hS hd).2,
        zeroConditions_subset_iff (hS hd).2 (hS hd').2]
      exact or_comm
  have := ball_chains_visible (g := g) (z := z) (p := p)
    (Sum.rec (fun i => hinl i T) fun s => (hinr s).1)
    (Sum.rec (fun i => (hinl i (-T)).ne') fun s => (hinr s).2.ne)
    ⟨Sum.inr (fun _ => true), (hinr _).2⟩ ⟨Sum.inl ⟨Sum.inl v₀, hv₀⟩, hinl _ (-T)⟩ he
  rwa [hvis, hhor, key _ subset_rfl, key _ fun d hd => hd.1] at this

end Zeros

end Canon.Stellar

/-
Two components of a class in the filled group.
-/
import Canon.Lemmas.CubeComplex.Filling.ComponentTree
import Canon.Lemmas.CubeComplex.Filling.Rotation
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Stabiliser

/-!
# Pairs of components in the filled group

Two components of a class have finite common stabiliser, as they fellow-travel boundedly. This
persists modulo the kernel of a deep family, with a depth that does not depend on the pair. Let a
pair of vertices realise the distance between the orbits of the two components and correct an
element fixing both orbits by the kernel, so that it moves the first vertex within its component,
as little as possible. If it carries the second vertex off its component, a rotation is seen. A
rotation absorbed by one component shortens a move, and one absorbed by neither shortens the
pair, unless its core is seen along the pair twice, which leaves finitely many elements.

## Main results

* `CubeComplex.Filling.Setting.IsPrepared.finite_inf_stabilizer_orbitNode_component`: components
  in different orbits of the kernel have finite common stabiliser in the filled group.
-/

open MulAction

universe u

namespace CubeComplex.Filling.Setting

open HalfspaceSystem

variable {G V P ι : Type u} [Group G] [MulAction G V] [MulAction G P] [MulAction G ι]
  {S : Setting V P ι} {δ B R L n : ℕ} {N : ι → Subgroup G}

omit [Group G] [MulAction G V] [MulAction G P] [MulAction G ι] in
/-- Every component has a vertex. -/
theorem componentSet_nonempty (κ : S.ClassComponent n) : (componentSet κ).Nonempty := by
  obtain ⟨p, hp⟩ := exists_inComponent κ
  obtain ⟨v, w, hs⟩ := hp.1.2
  exact ⟨v, Or.inl ⟨p, w, hp, hs⟩⟩

variable (hS : S.IsPrepared G δ B R)
include hS

/-- Finitely many elements carry one given vertex near another. -/
theorem IsPrepared.finite_setOf_dist_smul_le (v w : V) (m : ℕ) :
    {g : G | S.X.graph.dist v (g • w) ≤ m}.Finite := by
  have := hS.nonempty
  refine ((finite_setOf_dist_le hS.finite_next v m).biUnion fun u _ =>
    (?_ : {g : G | g • w = u}.Finite)).subset fun g hg => Set.mem_iUnion₂.2 ⟨g • w, hg, rfl⟩
  refine Set.Subsingleton.finite fun g hg g' hg' => ?_
  exact inv_mul_eq_one.1 (hS.free (g⁻¹ * g') w (by rw [mul_smul, hg', ← hg, inv_smul_smul]))

/-- **Pairs of components.** For a deep family, components in different orbits of the kernel have
finite common stabiliser in the filled group. -/
theorem IsPrepared.finite_inf_stabilizer_orbitNode_component (hR : IsRadius δ B R)
    (hN : S.IsDeep G N L) (hL : 1000 * (δ + B + 1) ≤ L) {K : Subgroup G} [K.Normal]
    (hK : K = ⨆ i, N i) {κ κ' : S.ClassComponent n}
    (hne : letI := hS.classAction n
      orbitNode K (Sum.inr κ : S.ClassNode n) ≠ orbitNode K (Sum.inr κ' : S.ClassNode n)) :
    letI := hS.classAction n
    ((stabilizer (G ⧸ K) (orbitNode K (Sum.inr κ : S.ClassNode n)) ⊓
      stabilizer (G ⧸ K) (orbitNode K (Sum.inr κ' : S.ClassNode n)) :
        Subgroup (G ⧸ K)) : Set (G ⧸ K)).Finite := by
  classical
  let _ := hS.classAction n
  have := hS.nonempty
  let _ := S.X.graphMetric
  have := isIsometricSMul_graphMetric (X := S.X) hS.smul_step
  obtain ⟨π, hπ, hF⟩ := hS.exists_isRotationFamily hN
  set C : ℕ := δ + B + 1 with hC
  have hL4 : 400 * C ≤ L := (Nat.mul_le_mul_right _ (by norm_num)).trans hL
  have hLR : (1000 : ℝ) * C ≤ L := by exact_mod_cast hL
  have hC1 : (1 : ℝ) ≤ C := hF.one_le
  -- a shortest pair, in the first component and in a translate of the second
  obtain ⟨a₀, ha₀⟩ := componentSet_nonempty κ
  obtain ⟨a₁, ha₁⟩ := componentSet_nonempty κ'
  have hex : ∃ m, ∃ x ∈ componentSet κ, ∃ x' ∈ componentSet κ', ∃ k ∈ K,
      S.X.graph.dist x (k • x') = m := ⟨_, a₀, ha₀, a₁, ha₁, 1, K.one_mem, rfl⟩
  obtain ⟨a, ha, a₂, ha₂, k, hk, hd⟩ := Nat.find_spec hex
  obtain ⟨q, hq⟩ := exists_inComponent κ'
  obtain ⟨κ₂, -, hκ₂⟩ := hS.smul_inComponent k hq
  set a' := k • a₂
  have ha' : a' ∈ componentSet κ₂ := hS.smul_mem_componentSet k hκ₂ ha₂
  have hpair : ∀ x ∈ componentSet κ, ∀ x' ∈ componentSet κ₂, ∀ k' ∈ K,
      dist a a' ≤ dist x (k' • x') := by
    intro x hx x' hx' k' hk'
    refine Nat.cast_le.2 (hd.trans_le ?_)
    refine Nat.find_min' hex ⟨x, hx, k⁻¹ • x', hS.smul_mem_componentSet k⁻¹
      (inv_smul_eq_iff.2 hκ₂.symm) hx', k' * k, mul_mem hk' hk, ?_⟩
    rw [mul_smul, smul_inv_smul]
  have hne₂ : κ ≠ κ₂ := fun h => hne (by
    rw [h]
    exact SimpleGraph.orbit_mk_eq_iff.2 ⟨k, hk, hκ₂⟩)
  have horbit : orbitNode K (Sum.inr κ' : S.ClassNode n) =
      orbitNode K (Sum.inr κ₂ : S.ClassNode n) :=
    (SimpleGraph.orbit_mk_eq_iff.2 ⟨k, hk, hκ₂⟩).symm
  -- the finitely many exceptions
  obtain ⟨D, hD⟩ := hS.exists_bound_of_ne hR hne₂ (S.X.graph.dist a a')
  let W : Set ι := {T | 3 * (C : ℝ) < dist (π T a) (π T a')}
  have hW : W.Finite := by
    refine ((finite_setOf_dist_le hS.finite_next a (S.X.graph.dist a a' + C)).biUnion fun v _ =>
      hS.finite_setOf_mem_core v).subset fun T hT => ?_
    refine Set.mem_iUnion₂.2 ⟨π T a, Nat.cast_le.1 (?_ :
      (S.X.graph.dist a (π T a) : ℝ) ≤ _), (hπ T a).1⟩
    have hT' : 3 * (C : ℝ) < dist (π T a) (π T a') := hT
    have h1 := (hF.contracting T a a').resolve_left (by linarith)
    have h2 := dist_nonneg (x := π T a') (y := a')
    have h3 := dist_nonneg (x := π T a) (y := π T a')
    change dist a (π T a) ≤ _
    push_cast
    change dist a (π T a) ≤ dist a a' + _
    linarith
  have hE : ({g : G | S.X.graph.dist a (g • a) ≤ D} ∪ ⋃ T ∈ W, ⋃ T₀ ∈ W,
      {g : G | S.X.graph.dist (π T a) (g • π T₀ a) ≤ 41 * C}).Finite :=
    (hS.finite_setOf_dist_smul_le _ _ _).union
      (hW.biUnion fun _ _ => hW.biUnion fun _ _ => hS.finite_setOf_dist_smul_le _ _ _)
  refine (hE.image (QuotientGroup.mk : G → G ⧸ K)).subset fun z hz => ?_
  rw [horbit, stabilizer_orbitNode, stabilizer_orbitNode] at hz
  obtain ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩ := hz
  have hxa : x • a ∈ componentSet κ := hS.smul_mem_componentSet x (mem_stabilizer_iff.1 hx) ha
  have hya : y • a' ∈ componentSet κ₂ := hS.smul_mem_componentSet y (mem_stabilizer_iff.1 hy) ha'
  -- correct the element by the kernel
  obtain ⟨⟨k₀, hk₀⟩, -, hmin₀⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : K => True)
    (fun k => S.X.graph.dist a ((k : G) • x • a)) ⟨1, trivial⟩
  obtain ⟨⟨k₁, hk₁⟩, -, hmin₁⟩ := exists_minimalFor_of_wellFoundedLT (fun _ : K => True)
    (fun k => S.X.graph.dist a' ((k : G) • y • a')) ⟨1, trivial⟩
  set g := k₀ * x with hg
  set b := g • a with hb
  set b' := g • a' with hb'
  set y' := (k₁ * y) • a' with hy'
  have hnearb : ∀ k' ∈ K, dist a b ≤ dist a (k' • b) := fun k' hk' => by
    refine Nat.cast_le.2 ?_
    have := hmin₀ (j := ⟨k' * k₀, mul_mem hk' hk₀⟩) trivial
    simp only [hb, hg, mul_smul] at this ⊢
    omega
  have hneary : ∀ k' ∈ K, dist a' y' ≤ dist a' (k' • y') := fun k' hk' => by
    refine Nat.cast_le.2 ?_
    have := hmin₁ (j := ⟨k' * k₁, mul_mem hk' hk₁⟩) trivial
    simp only [hy', mul_smul] at this ⊢
    omega
  have hbU : b ∈ componentSet κ := by
    rw [hb, hg, mul_smul]
    refine hS.mem_componentSet_of_forall_dist_le hN hL4 hR ha hxa (hK ▸ hk₀) fun k' hk' => ?_
    have := Nat.cast_le.1 (hnearb k' (hK ▸ hk'))
    simpa only [hb, hg, mul_smul] using this
  have hyU : y' ∈ componentSet κ₂ := by
    rw [hy', mul_smul]
    refine hS.mem_componentSet_of_forall_dist_le hN hL4 hR ha' hya (hK ▸ hk₁) fun k' hk' => ?_
    have := Nat.cast_le.1 (hneary k' (hK ▸ hk'))
    simpa only [hy', mul_smul] using this
  have hKn : K.Normal := inferInstance
  set j := k₁ * y * g⁻¹ with hj
  have hjK : j ∈ K := by
    have h1 : y * x⁻¹ ∈ K := by
      have h2 : y⁻¹ * x ∈ K := QuotientGroup.eq.1 hxy
      have h3 := hKn.conj_mem _ h2 y
      simpa using inv_mem h3
    have : j = k₁ * (y * x⁻¹) * k₀⁻¹ := by rw [hj, hg]; group
    exact this ▸ mul_mem (mul_mem hk₁ h1) (inv_mem hk₀)
  have hjb : j • b' = y' := by rw [hj, hb', hy', ← mul_smul, inv_mul_cancel_right]
  have hgm : (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk x := by
    rw [QuotientGroup.eq, hg]
    simpa [mul_assoc] using hKn.conj_mem _ (inv_mem hk₀) x⁻¹
  refine ⟨g, ?_, hgm⟩
  by_cases hj1 : j = 1
  · left
    rw [hj1, one_smul] at hjb
    refine hD a ha b hbU a' ha' b' (hjb ▸ hyU) le_rfl (le_of_eq ?_)
    rw [hb, hb', HalfspaceSystem.dist_smul hS.smul_step]
  obtain ⟨T, h, hh, -, hrot, hlong⟩ :=
    hF.exists_dist_proj_smul_le (by exact_mod_cast hL4) b' (hK ▸ hjK) hj1
  rw [hjb] at hrot hlong
  set pa := π T a
  set pa' := π T a'
  set pb := π T b
  set pb' := π T b'
  set py := π T y'
  have hhK : h ∈ K := hK ▸ Subgroup.mem_iSup_of_mem T hh
  have hpairb : ∀ k' ∈ K, dist b b' ≤ dist b (k' • b') := fun k' hk' => by
    have h1 : dist b b' = dist a a' := _root_.dist_smul g a a'
    have h2 := hpair b hbU y' hyU (k' * j⁻¹) (mul_mem hk' (inv_mem hjK))
    rwa [mul_smul, ← hjb, inv_smul_smul, ← h1] at h2
  have hnot : ¬(Absorbs κ T ∧ Absorbs κ₂ T) := fun h' => hne₂ (h'.1.unique h'.2)
  have hC2 : ¬Absorbs κ T → dist pa pb ≤ 40 * (C : ℝ) := fun hT =>
    (Nat.cast_le.2 (hS.dist_gate_le_of_not_absorbs hR hT ha hbU (hπ T a) (hπ T b)) :
      dist pa pb ≤ ((40 * C : ℕ) : ℝ)).trans_eq (by push_cast; ring)
  have hC2' : ¬Absorbs κ₂ T → dist pa' py ≤ 40 * (C : ℝ) := fun hT =>
    (Nat.cast_le.2 (hS.dist_gate_le_of_not_absorbs hR hT ha' hyU (hπ T a') (hπ T y')) :
      dist pa' py ≤ ((40 * C : ℕ) : ℝ)).trans_eq (by push_cast; ring)
  have hrot' : dist pb' (h⁻¹ • py) ≤ 43 * (C : ℝ) := by
    rwa [← _root_.dist_smul h, smul_inv_smul, dist_comm]
  by_cases hT : Absorbs κ T
  · -- the rotation shortens the first move
    exfalso
    have hT' : ¬Absorbs κ₂ T := fun h' => hnot ⟨hT, h'⟩
    have hshort : ∀ {u u' : V}, dist u u' = dist a a' → (∃ k' ∈ K, ∃ z ∈ componentSet κ₂,
        k' • z = u') → dist (π T u) (π T u') ≤ (C : ℝ) := by
      rintro u u' hu ⟨k', hk', z, hz, rfl⟩
      have h1 := hpair (π T (k' • z)) (Or.inr ⟨T, hT, (hπ T _).1⟩) z hz k' hk'
      rcases hF.contracting T u (k' • z) with h2 | h2
      · exact h2
      · linarith [dist_nonneg (x := u) (y := π T u)]
    have e1 := hshort (u := a) rfl ⟨1, K.one_mem, a', ha', one_smul G a'⟩
    have e2 := hshort (u := b) (_root_.dist_smul g a a') ⟨j⁻¹, inv_mem hjK, y', hyU, by
      rw [← hjb, inv_smul_smul]⟩
    have e3 := hC2' hT'
    have e4 := hF.dist_proj_le_dist_smul_add (i := T) (h := h) le_rfl
      ((hnearb h hhK).trans_eq (add_zero _).symm)
    have t1 := dist_triangle4 pa pa' py (h • pb')
    have t2 := dist_triangle pa (h • pb') (h • pb)
    rw [_root_.dist_smul, dist_comm pb' pb] at t2
    have t3 := dist_triangle4 pb' pb pa pa'
    have t4 := dist_triangle pb' pa' py
    rw [dist_comm pb' pb, dist_comm pb pa] at t3
    linarith
  by_cases hT₂ : Absorbs κ₂ T
  · -- the rotation shortens the second move
    exfalso
    have hshort : ∀ {u u' : V}, dist u u' = dist a a' → u ∈ componentSet κ →
        dist (π T u) (π T u') ≤ (C : ℝ) := by
      intro u u' hu hu₁
      have h1 := hpair u hu₁ (π T u) (Or.inr ⟨T, hT₂, (hπ T u).1⟩) 1 K.one_mem
      rw [one_smul] at h1
      rcases hF.contracting T u u' with h2 | h2
      · exact h2
      · linarith [dist_nonneg (x := π T u') (y := u')]
    have e1 := hshort (u' := a') rfl ha
    have e2 := hshort (u' := b') (_root_.dist_smul g a a') hbU
    have e3 := hC2 hT
    have e4 := hF.dist_proj_le_dist_smul_add (i := T) (h := h⁻¹) le_rfl
      ((hneary h⁻¹ (inv_mem hhK)).trans_eq (add_zero _).symm)
    have t1 := dist_triangle4 pa' pa pb pb'
    have t2 := dist_triangle pa' pb' (h⁻¹ • py)
    have t3 := dist_triangle pb' pa' py
    rw [dist_comm pa' pa] at t1
    rw [dist_comm pb' pa'] at t3
    linarith
  -- the core is seen along the pair twice
  right
  have e1 := hC2 hT
  have e2 := hC2' hT₂
  have e3 := hF.dist_proj_le_dist_smul_add (i := T) (h := h) le_rfl
    ((hpairb h hhK).trans_eq (add_zero _).symm)
  have e4 := hF.dist_proj_le_dist_smul_add (i := T) (h := h⁻¹) le_rfl
    ((hpair a ha a' ha' h⁻¹ (inv_mem hhK)).trans_eq (add_zero _).symm)
  have e5 := abs_le.1 (hF.abs_dist_proj_smul_sub_le g (g⁻¹ • T) a a')
  rw [smul_inv_smul] at e5
  have t1 := dist_triangle4 pb pa pa' py
  have t2 := dist_triangle pb py (h • pb')
  have t3 := dist_triangle pb' pb py
  have t4 := dist_triangle4 pa pb pb' (h⁻¹ • py)
  have t5 := dist_triangle pa (h⁻¹ • py) (h⁻¹ • pa')
  rw [_root_.dist_smul, dist_comm py pa'] at t5
  rw [dist_comm pb pa] at t1
  rw [dist_comm pb' pb] at t3
  have hTW : T ∈ W := by
    change 3 * (C : ℝ) < dist pa pa'
    by_contra hle
    linarith
  have hT₀W : g⁻¹ • T ∈ W := by
    change 3 * (C : ℝ) < dist (π (g⁻¹ • T) a) (π (g⁻¹ • T) a')
    by_contra hle
    linarith [e5.2]
  refine Set.mem_iUnion₂.2 ⟨T, hTW, Set.mem_iUnion₂.2 ⟨_, hT₀W, ?_⟩⟩
  have e6 := hF.dist_proj_smul_le g (g⁻¹ • T) a
  rw [smul_inv_smul] at e6
  refine Nat.cast_le.1 (show (S.X.graph.dist pa (g • π (g⁻¹ • T) a) : ℝ) ≤ _ from ?_)
  push_cast
  change dist pa (g • π (g⁻¹ • T) a) ≤ _
  linarith [dist_triangle pa pb (g • π (g⁻¹ • T) a)]

end CubeComplex.Filling.Setting

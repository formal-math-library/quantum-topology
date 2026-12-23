/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Star
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.StarCone

/-!
# A linear star is joined to the cone over its boundary

Linear Pachner moves lead from the star of a simplex to the cone over its boundary from a point near
the simplex.  They are deformations and exchanges of the barycentric coordinates, and a further
deformation moves the vertex of the cone to the origin.

## Main result

* `DefectTQFT.Linear.areLinked_of_isStar`: a linear star is joined to the cone over its boundary.
-/

open Set Filter Topology Module Manifold

noncomputable section

/-- A function that is injective on a part of a finite type agrees there with an injective function,
which has some given values. -/
theorem Set.InjOn.exists_injective {ι E : Type*} [Fintype ι] [Infinite E] {s : Finset ι} {f : ι → E}
    (hf : InjOn f s) {W : Finset E} (hW : s.card + W.card ≤ Fintype.card ι) :
    ∃ g : ι → E, Function.Injective g ∧ (∀ i ∈ s, g i = f i) ∧ (W : Set E) ⊆ range g := by
  classical
  obtain ⟨t, ht, htc⟩ := Infinite.exists_superset_card_eq (s.image f ∪ W) (Fintype.card ι)
    ((Finset.card_union_le ..).trans ((Nat.add_le_add_right Finset.card_image_le _).trans hW))
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq htc.symm
    (Finset.subset_union_left.trans ht) hf
  exact ⟨fun i => g i, Subtype.val_injective.comp g.injective, hg, fun w hw =>
    ⟨g.symm ⟨w, ht (Finset.mem_union_right _ hw)⟩, by simp⟩⟩

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {p : Fin N → E}
  {a : Fin N → ℝ} {b : E → Fin N → ℝ} {ρ : E → ℝ}

namespace IsStar

open Classical in
/-- The numbers of the vertices of the star. -/
def vertices (a : Fin N → ℝ) (b : E → Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i => a i ≠ 0 ∨ ∃ z, b z i ≠ 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem notMem_vertices {i : Fin N} : i ∉ vertices a b ↔ a i = 0 ∧ ∀ z, b z i = 0 := by
  simp [vertices]

/-- The points `p i` that are not vertices of the star do not matter. -/
theorem congr (h : IsStar p a b ρ) {p' : Fin N → E} (hp : ∀ i ∈ vertices a b, p' i = p i) :
    IsStar p' a b ρ := by
  have h₁ : ∀ e : Fin N → ℝ, (∀ i ∉ vertices a b, e i = 0) →
      ∑ i, e i • p' i = ∑ i, e i • p i := fun e he => Finset.sum_congr rfl fun i _ => by
    by_cases hi : i ∈ vertices a b
    · rw [hp i hi]
    · rw [he i hi, zero_smul, zero_smul]
  refine { h with
    sum_smul := (h₁ a fun i hi => (notMem_vertices.1 hi).1).trans h.sum_smul
    sum_apply_smul := fun z =>
      (h₁ (b z) fun i hi => (notMem_vertices.1 hi).2 z).trans (h.sum_apply_smul z)
    apply_add := fun z e he hez => ?_ }
  rw [h₁ e fun i hi => by_contra fun hei => ?_]
  · exact h.apply_add z e he hez
  · obtain ⟨h₂, h₃⟩ := notMem_vertices.1 hi
    rcases hez i hei with h' | h'
    · exact h'.ne' h₂
    · exact h'.ne' (h₃ z)

/-- The coordinates of a vertex of the star. -/
theorem apply_vertex (h : IsStar p a b ρ) {i : Fin N} (hi : i ∈ vertices a b) :
    b (p i) = Pi.single i 1 - a := by
  set c : Fin N → ℝ := Pi.single i 1 - a with hc
  have hci : ∀ k ≠ i, c k = -a k := fun k hk => by
    rw [hc, Pi.sub_apply, Pi.single_eq_of_ne hk, zero_sub]
  have h₁ : ∑ k, c k = 0 := by
    simp [hc, Finset.sum_sub_distrib, h.sum_eq_one]
  have h₂ : ∑ k, c k • p k = p i := by
    simp [hc, sub_smul, Finset.sum_sub_distrib, h.sum_smul, Pi.single_apply, ite_smul]
  have h₃ : ∃ z, 0 < a i ∨ 0 < b z i := by
    rcases (h.nonneg i).eq_or_lt' with h' | h'
    · obtain ⟨z, hz⟩ : ∃ z, b z i ≠ 0 := by
        by_contra! h''
        exact notMem_vertices.2 ⟨h', h''⟩ hi
      exact ⟨z, .inr ((h.apply_nonneg z h').lt_of_ne' hz)⟩
    · exact ⟨0, .inl h'⟩
  obtain ⟨z, hz⟩ := h₃
  rw [← h.apply_sum_smul_of_pos z h₁ (fun k hk => ?_) fun k hk => ?_, h₂]
  · by_cases hki : k = i
    · exact hki ▸ hz
    · rw [hci k hki, neg_ne_zero] at hk
      exact .inl ((h.nonneg k).lt_of_ne' hk)
  · by_cases hki : k = i
    · rw [hc, Pi.sub_apply, hk, sub_zero, hki, Pi.single_eq_same]
      exact zero_le_one
    · rw [hci k hki, hk, neg_zero]

theorem injOn_vertices (h : IsStar p a b ρ) : InjOn p (vertices a b) := fun i hi k hk hik => by
  have h₁ := h.apply_vertex hi
  rw [hik, h.apply_vertex hk, sub_left_inj] at h₁
  by_contra h'
  have h₂ := congrFun h₁ i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne h'] at h₂
  exact zero_ne_one h₂

variable [DecidableEq E]

/-- The coordinates of the cone from the point `p j` over the boundary of the star. -/
theorem eq_cone (h : IsStar p a b ρ) (hp : Function.Injective p) {j : Fin N} (hj : a j = 0)
    (hbj : ∀ z, b z j = 0) {L : Chain E}
    (hL : ∀ s ∈ L.support, Disjoint ((core a).image p) s)
    (hρ : ∀ y ∈ weights (join (simplex ((core a).image p)) L), ρ (point y) ≤ 1)
    (hT : IsCoordinates p (fun z => b z + max 1 (ρ z) • a) (join (simplex ((core a).image p)) L))
    {F : E → Fin N → ℝ} (hF : IsCoordinates p F
      (join (simplex {p j}) (join (bd (simplex ((core a).image p))) L))) {y : E →₀ ℝ}
    (hy : y ∈ weights (join (simplex {p j}) (join (bd (simplex ((core a).image p))) L)))
    {z : E} (hz : z = point y - F (point y) j • p j) :
    F (point y) = b z + ρ z • a + max 0 (1 - ρ z) • Pi.single j 1 := by
  have hFy := hF.eq y hy
  obtain ⟨hy₀, hy₁, S, hS, hyS⟩ := hy
  obtain ⟨u, hu, rfl⟩ := exists_of_mem_support_cone hS
  obtain ⟨t, ht, s, hs, rfl⟩ := exists_of_mem_support_join hu
  obtain ⟨A, hA, q, hq, rfl⟩ := exists_of_mem_support_bd ht
  rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hA
  subst hA
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
  set Q := (core a).image p ∪ s with hQ
  have hQT : Q ∈ (join (simplex ((core a).image p)) L).support := by
    refine union_mem_support_join (· ∈ (core a).image p) ?_ ?_ ?_ hs
    · intro t ht v hv
      rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at ht
      exact ht ▸ hv
    · exact fun t ht v hv hv' => Finset.disjoint_left.1 (hL t ht) hv' hv
    · rw [Finsupp.support_single _ one_ne_zero]
      exact Finset.mem_singleton_self _
  have hjQ : p j ∉ Q := fun hjQ => by
    have h₁ : weigh Q (Pi.single (p j) 1) ∈ weights (join (simplex ((core a).image p)) L) :=
      weigh_mem_weights hQT (fun v _ => by rw [Pi.single_apply]; split_ifs <;> norm_num) (by
        rw [Finset.sum_pi_single', if_pos hjQ])
    have h₂ := hT.eq _ h₁ j
    rw [weigh_apply_of_mem _ hjQ] at h₂
    simp [hj, hbj] at h₂
  have hyQ : y.support ⊆ insert (p j) Q := hyS.trans (Finset.insert_subset_insert _
    (Finset.union_subset_union_left (Finset.erase_subset _ _)))
  set α := Function.extend p a 0 with hα
  have hαp : ∀ i, α (p i) = a i := hp.extend_apply _ _
  have hα₀ : ∀ v ∉ (core a).image p, α v = 0 := fun v hv => by
    by_cases hv' : ∃ i, p i = v
    · obtain ⟨i, rfl⟩ := hv'
      rw [hαp]
      by_contra h'
      exact hv (Finset.mem_image_of_mem p (mem_core.2 ((h.nonneg i).lt_of_ne' h')))
    · rw [hα, Function.extend_apply' _ _ _ hv', Pi.zero_apply]
  have hα₁ : ∀ v, 0 ≤ α v := fun v => by
    by_cases hv' : ∃ i, p i = v
    · obtain ⟨i, rfl⟩ := hv'
      exact (hαp i).symm ▸ h.nonneg i
    · rw [hα, Function.extend_apply' _ _ _ hv', Pi.zero_apply]
  have hrange : (((core a).image p : Finset E) : Set E) ⊆ range p := by
    rw [Finset.coe_image]
    exact image_subset_range ..
  have hsum : ∑ v ∈ Q, α v = 1 := by
    rw [← Finset.sum_subset Finset.subset_union_left fun v _ hv => hα₀ v hv,
      ← sum_comp_eq_sum hp hrange hα₀, ← h.sum_eq_one]
    exact Finset.sum_congr rfl fun i _ => hαp i
  have hsmul : ∑ v ∈ Q, α v • v = 0 := by
    rw [← Finset.sum_subset Finset.subset_union_left fun v _ hv => by rw [hα₀ v hv, zero_smul],
      ← sum_comp_eq_sum (f := fun v => α v • v) hp hrange fun v hv => by rw [hα₀ v hv, zero_smul],
      ← h.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hαp i]
  have hmass := hy₁
  rw [mass_eq_sum hyQ, Finset.sum_insert hjQ] at hmass
  have hpoint := point_eq_sum hyQ
  rw [Finset.sum_insert hjQ] at hpoint
  rw [hFy j, hpoint, add_sub_cancel_left] at hz
  have hw : weigh Q (fun v => y v + y (p j) * α v) ∈
      weights (join (simplex ((core a).image p)) L) :=
    weigh_mem_weights hQT (fun v _ => _root_.add_nonneg (hy₀ v) (mul_nonneg (hy₀ _) (hα₁ v))) (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one, add_comm, hmass])
  have hwz : point (weigh Q fun v => y v + y (p j) * α v) = z := by
    rw [point_weigh, hz]
    simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hsmul, smul_zero,
      add_zero]
  have hb : ∀ i ≠ j, b z i + a i = y (p i) + y (p j) * a i := fun i hij => by
    have h₁ := hT.eq _ hw i
    have h₂ := hρ _ hw
    rw [hwz] at h₁ h₂
    rw [max_eq_left h₂, one_smul, Pi.add_apply] at h₁
    rw [h₁, ← hαp]
    by_cases hi : p i ∈ Q
    · exact weigh_apply_of_mem _ hi
    · rw [weigh_apply_of_notMem _ hi, hα₀ _ fun h => hi (Finset.mem_union_left _ h), mul_zero,
        add_zero]
      exact (Finsupp.notMem_support_iff.1 fun h => hi ((Finset.mem_insert.1 (hyQ h)).resolve_left
        fun e => hij (hp e))).symm
  have hbj' : ∀ i ≠ j, b z i + (1 - y (p j)) * a i = y (p i) := fun i hij => by
    linear_combination hb i hij
  have hjk : k ≠ j := fun e => (mem_core.1 (by
    obtain ⟨i, hi, hik⟩ := Finset.mem_image.1 hq
    exact hp hik ▸ hi) : 0 < a k).ne' (e ▸ hj)
  have hρz : ρ z = 1 - y (p j) := by
    refine h.size_eq (fun i => ?_) ⟨k, ?_, ?_⟩
    · by_cases hij : i = j
      · rw [hij, hj, hbj, mul_zero, add_zero]
      · rw [hbj' i hij]
        exact hy₀ _
    · obtain ⟨i, hi, hik⟩ := Finset.mem_image.1 hq
      exact mem_core.1 (hp hik ▸ hi)
    · rw [hbj' k hjk]
      refine Finsupp.notMem_support_iff.1 fun h' => ?_
      rcases Finset.mem_insert.1 (hyS h') with h' | h'
      · exact hjk (hp h')
      · rcases Finset.mem_union.1 h' with h' | h'
        · exact Finset.notMem_erase _ _ h'
        · exact Finset.disjoint_left.1 (hL s hs) hq h'
  ext i
  rw [hFy, hρz, sub_sub_cancel, max_eq_right (hy₀ _)]
  by_cases hij : i = j
  · simp [hij, hj, hbj]
  · simp [Pi.single_eq_of_ne hij, ← hbj' i hij]

end IsStar

/-- Linear Pachner moves do not change the union of the simplices. -/
theorem Moves.carrier_eq [DecidableEq E] {T T' : Chain E} {Y : Set (Finset E)} (h : Moves Y T T') :
    point '' weights T' = point '' weights T := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact h.carrier_eq.trans ih

/-- **The star of a simplex**, or of a vertex at the origin, is joined to the cone over its boundary
from the origin, which has the number `j`. -/
theorem areLinked_of_isStar [FiniteDimensional ℝ E] (h : IsStar p a b ρ) {j : Fin N} (hj : a j = 0)
    (hbj : ∀ z, b z j = 0) {U : Set E} (hU : {z | ρ z ≤ 1} ⊆ U) :
    AreLinked 𝓘(ℝ, E) U (fun z => b z + max 1 (ρ z) • a) fun z =>
      b z + ρ z • a + max 0 (1 - ρ z) • Pi.single j 1 := by
  classical
  have hinj : ∀ k, Function.Injective (Fin.castAdd k : Fin N → Fin (N + k)) :=
    Fin.castAdd_injective N
  have hne : ∀ (k : ℕ) (i : Fin k) (v : Fin N), Fin.natAdd N i ≠ Fin.castAdd k v :=
      fun k i v e => by
    have h₁ := congrArg Fin.val e
    rw [Fin.val_natAdd, Fin.val_castAdd] at h₁
    omega
  have hext : ∀ (k : ℕ) (f : Fin N → ℝ) (i : Fin k),
      Function.extend (Fin.castAdd k) f 0 (Fin.natAdd N i) = 0 := fun k f i =>
    Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hne k i v hv.symm
  have hF : ∀ k z, Fin.append (b z + max 1 (ρ z) • a) (0 : Fin k → ℝ) =
      Function.extend (Fin.castAdd k) (b z) 0 +
        max 1 (ρ z) • Function.extend (Fin.castAdd k) a 0 := fun k z => by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [(hinj k).extend_apply]
    · simp [hext]
  have hG : ∀ k z, Fin.append (b z + ρ z • a + max 0 (1 - ρ z) • Pi.single j 1)
      (0 : Fin k → ℝ) = Function.extend (Fin.castAdd k) (b z) 0 +
        ρ z • Function.extend (Fin.castAdd k) a 0 +
          max 0 (1 - ρ z) • Pi.single (Fin.castAdd k j) 1 := fun k z => by
    ext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [(hinj k).extend_apply, Pi.single_apply]
    · simp [hext, hne]
  cases subsingleton_or_nontrivial E
  · refine .of_forall fun k => ?_
    simp only [hF, hG]
    exact (h.extend (hinj k)).areJoined_of_subsingleton (by rw [(hinj k).extend_apply, hj]) hU
  have := Module.Free.infinite ℝ E
  obtain ⟨p₀, hp₀, hpp₀, -⟩ := h.injOn_vertices.exists_injective (W := ∅) (by
    simpa using Finset.card_le_univ (IsStar.vertices a b))
  replace h := h.congr hpp₀
  clear hpp₀
  obtain ⟨L, hbd, hL, hside, hcar, hemb, hco⟩ := h.exists_link hp₀
  set A := (IsStar.core a).image p₀ with hA
  obtain ⟨C₁, h₁⟩ := h.lipschitz
  obtain ⟨C₂, h₂⟩ := h.exists_lipschitzWith
  obtain ⟨C, hC⟩ : ∃ C, LipschitzWith C fun z =>
      b z + ρ z • a + max 0 (1 - ρ z) • (Pi.single j 1 : Fin N → ℝ) :=
    ⟨_, (h₁.add ((ContinuousLinearMap.toSpanSingleton ℝ a).lipschitz.comp h₂)).add
      ((ContinuousLinearMap.toSpanSingleton ℝ (Pi.single j 1 : Fin N → ℝ)).lipschitz.comp
        (((LipschitzWith.const (1 : ℝ)).sub h₂).const_max 0))⟩
  have hw : ∀ᶠ w in 𝓝 0 ⊓ residual E, Moves ∅ (join (simplex A) L)
      (join (simplex {w}) (join (bd (simplex A)) L)) ∧ (∀ i, p₀ i ≠ w) ∧ C * ‖w‖ * N < 1 := by
    refine (eventually_moves_star (h.isInner hp₀) hbd hL hside finite_empty (fun _ _ => id)
      fun _ h => h.elim).and (.and (eventually_all.2 fun i => ?_) ?_)
    · filter_upwards [mem_inf_of_right (residual_of_dense_open isOpen_compl_singleton
        (dense_compl_singleton (p₀ i)))] with w hw h' using hw h'.symm
    · have h₃ : Continuous fun w : E => C * ‖w‖ * N := by fun_prop
      exact mem_inf_of_left ((h₃.tendsto 0).eventually_lt_const (by simp))
  obtain ⟨w, hmoves, hwp, hwC⟩ := hw.exists
  obtain ⟨W, hW⟩ := areJoined_of_moves hemb hmoves
  filter_upwards [eventually_ge_atTop W.card] with k hk
  set e : Fin N → Fin (N + k) := Fin.castAdd k with he
  have hei : Function.Injective e := hinj k
  have hup : Function.Injective (Function.update p₀ j w) := fun u v huv => by
    by_cases hu : u = j <;> by_cases hv : v = j
    · rw [hu, hv]
    · rw [hu, Function.update_self, Function.update_of_ne hv] at huv
      exact (hwp v huv.symm).elim
    · rw [hv, Function.update_self, Function.update_of_ne hu] at huv
      exact (hwp u huv).elim
    · rw [Function.update_of_ne hu, Function.update_of_ne hv] at huv
      exact hp₀ huv
  have hcard : (Finset.univ.image e).card = N := by
    rw [Finset.card_image_of_injective _ hei, Finset.card_univ, Fintype.card_fin]
  have hinjOn : InjOn (Function.extend e (Function.update p₀ j w) 0)
      (Finset.univ.image e : Finset (Fin (N + k))) := by
    rintro _ hu _ hv huv
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hu)
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
    rw [hei.extend_apply, hei.extend_apply] at huv
    rw [hup huv]
  obtain ⟨p', hp', hpp', hWp'⟩ := hinjOn.exists_injective (W := W) (by
    rw [hcard, Fintype.card_fin]
    omega)
  have hpj : p' (e j) = w := by
    rw [hpp' _ (Finset.mem_image_of_mem e (Finset.mem_univ j)), hei.extend_apply,
      Function.update_self]
  have hpi : ∀ i ≠ j, p' (e i) = p₀ i := fun i hi => by
    rw [hpp' _ (Finset.mem_image_of_mem e (Finset.mem_univ i)), hei.extend_apply,
      Function.update_of_ne hi]
  have hcases : ∀ i, (∃ v ≠ j, e v = i) ∨ Function.extend e a 0 i = 0 ∧
      ∀ z, Function.extend e (b z) 0 i = 0 := fun i => by
    by_cases hi : ∃ v, e v = i
    · obtain ⟨v, rfl⟩ := hi
      by_cases hv : v = j
      · refine .inr ⟨?_, fun z => ?_⟩
        · rw [hv, hei.extend_apply, hj]
        · rw [hv, hei.extend_apply, hbj]
      · exact .inl ⟨v, hv, rfl⟩
    · exact .inr ⟨Function.extend_apply' _ _ _ hi, fun z => Function.extend_apply' _ _ _ hi⟩
  have h' : IsStar p' (Function.extend e a 0) (fun z => Function.extend e (b z) 0) ρ := by
    refine (h.extend hei).congr fun i hi => ?_
    rcases hcases i with ⟨v, hv, rfl⟩ | h'
    · rw [hpi v hv, hei.extend_apply]
    · exact (IsStar.notMem_vertices.2 h' hi).elim
  have hcore : (IsStar.core (Function.extend e a 0)).image p' = A := by
    ext q
    simp only [hA, Finset.mem_image, IsStar.mem_core]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hcases i with ⟨v, hv, rfl⟩ | h'
      · exact ⟨v, by rwa [hei.extend_apply] at hi, (hpi v hv).symm⟩
      · exact (hi.ne' h'.1).elim
    · rintro ⟨v, hv, rfl⟩
      exact ⟨e v, by rwa [hei.extend_apply], hpi v fun h => hv.ne' (h ▸ hj)⟩
  have hρ : ∀ y ∈ weights (join (simplex A) L), ρ (point y) ≤ 1 := fun y hy =>
    hcar.subset ⟨y, hy, rfl⟩
  have hvert : ∀ y ∈ weights (join (simplex A) L), ∀ q, (∀ v ≠ j, p₀ v ≠ q) → y q = 0 := by
    intro y hy q hq
    by_cases hqj : p₀ j = q
    · rw [← hqj, ← hco.eq y hy j]
      simp [hj, hbj]
    have hsum : ∑ v ∈ Finset.univ.image p₀, y v = 1 := by
      rw [Finset.sum_image hp₀.injOn]
      simp only [← hco.eq y hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        h.sum_eq_zero, ← Finset.mul_sum, h.sum_eq_one, max_eq_left (hρ y hy), zero_add, mul_one]
    have hqi : q ∉ Finset.univ.image p₀ := fun h₆ => by
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h₆
      exact hq v (fun e => hqj (e ▸ hv)) hv
    have h₆ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_union_left (s₁ := insert q (Finset.univ.image p₀)) (s₂ := y.support))
      fun v _ _ => hy.1 v
    rw [← mass_eq_sum Finset.subset_union_right, hy.2.1, Finset.sum_insert hqi, hsum] at h₆
    exact le_antisymm (by linarith) (hy.1 q)
  have hco' : IsCoordinates p' (fun z => Function.extend e (b z) 0 +
      max 1 (ρ z) • Function.extend e a 0) (join (simplex A) L) := by
    refine ⟨fun y hy i => ?_, fun y hy => h'.hasVerticesAt (hρ y hy), fun y _ =>
      h'.isLipschitzAt _⟩
    by_cases hi : ∃ v ≠ j, e v = i
    · obtain ⟨v, hv, rfl⟩ := hi
      rw [hpi v hv, ← hco.eq y hy]
      simp [hei.extend_apply]
    · obtain ⟨h₆, h₇⟩ := (hcases i).resolve_left hi
      rw [hvert y hy (p' i) fun v hv h₈ => hi ⟨v, hv, hp' ((hpi v hv).trans h₈)⟩]
      simp [h₆, h₇]
  obtain ⟨F, h₃, h₄, h₅⟩ := hW hp' hWp' hco' (hcar.trans_subset hU)
  simp only [hF, hG]
  refine .trans _ _ _ h₄ (.rel _ _ (.inl (h'.isDeformation_cone (by rw [hei.extend_apply, hj])
    (fun z => by rw [hei.extend_apply, hbj]) (Finset.mem_image_of_mem e (Finset.mem_univ j))
    (fun i hi => ?_) rfl (C := C) ?_ ?_ (fun z hz => ?_) (fun z hz => ?_) hU)))
  · refine (hcases i).resolve_left ?_
    rintro ⟨v, -, rfl⟩
    exact hi (Finset.mem_image_of_mem e (Finset.mem_univ v))
  · rw [he, ← funext (hG k)]
    refine LipschitzWith.of_dist_le_mul fun x y => (dist_pi_le_iff (by positivity)).2 fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact (dist_le_pi_dist _ _ i).trans (hC.dist_le_mul x y)
    · simp only [Fin.append_right, dist_self]
      positivity
  · rwa [hpj, hcard]
  · obtain ⟨y, hy, rfl⟩ := (hcar.symm.trans hmoves.carrier_eq.symm).subset hz
    refine ⟨h₃.hasVerticesAt y hy, h₃.isLipschitzAt y hy, ?_⟩
    rw [← hcore, ← hpj] at hy h₃
    rw [← hcore] at hco' hL hρ
    exact h'.eq_cone hp' (by rw [hei.extend_apply, hj]) (fun z => by rw [hei.extend_apply, hbj])
      (fun s hs => (hL s hs).1) hρ hco' h₃ hy rfl
  · rw [h₅ z fun hz' => hz.not_ge (hcar.subset hz'), max_eq_right hz.le]

end DefectTQFT.Linear

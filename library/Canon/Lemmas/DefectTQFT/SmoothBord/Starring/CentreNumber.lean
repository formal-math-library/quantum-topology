/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.StarVertex
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.ConeOfStar
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.MergedDeformation

/-!
# The number of the vertex of a linear star

The vertex of a linear star gets another number, which may be that of a neighbour.

## Main result

* `DefectTQFT.Linear.IsStar.areLinked_number`: the barycentric coordinates are linked.
-/

open Set Filter Topology Module Manifold

noncomputable section

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {p : Fin N → E}

/-- A vertex gets the number of another one, which is not near. -/
theorem HasVerticesAt.add_smul_single {F : E → Fin N → ℝ} {z : E} (h : HasVerticesAt p F z)
    {i j : Fin N} (hij : i ≠ j) (hj : F z j = 0) : HasVerticesAt (p ∘ Equiv.swap i j)
      (fun z => F z + F z i • (Pi.single j 1 - Pi.single i 1)) z := by
  intro e he hez
  have hei : e i = 0 := by
    by_contra hei
    have := hez i hei
    simp [hij] at this
  have h₁ := h (e ∘ Equiv.swap i j) ((Equiv.sum_comp _ e).trans he) fun l hl => ?_
  · have h₂ : ∑ l, (e ∘ Equiv.swap i j) l • p l = ∑ l, e l • (p ∘ Equiv.swap i j) l := by
      rw [← Equiv.sum_comp (Equiv.swap i j)]
      simp
    rw [h₂] at h₁
    filter_upwards [h₁] with q hq
    rw [hq]
    ext l
    by_cases hl : l = i
    · simp [hl, hij, hei]
    by_cases hl' : l = j
    · simp [hl', hij.symm, hei]
      ring
    · simp [hl, hl', Equiv.swap_apply_of_ne_of_ne hl hl']
  · by_cases hl₁ : l = i
    · have := hez j (by simpa [hl₁] using hl)
      simpa [hl₁, hij.symm, hj] using this
    have hl₂ : l ≠ j := by
      rintro rfl
      simp [hei] at hl
    have := hez l (by simpa [Equiv.swap_apply_of_ne_of_ne hl₁ hl₂] using hl)
    simpa [hl₁, hl₂] using this

/-- An edge is starred at the origin and the new vertex gets the number `j` of one of its ends. -/
theorem IsCoordinates.add_min_smul_single [DecidableEq E] {S : Chain E} {H : E → Fin N → ℝ}
    (hH : IsCoordinates p H S) (hp : Function.Injective p) (hS : ∀ F ∈ S.support, 0 ∉ F)
    {i j k : Fin N} (hij : i ≠ j) (hkj : k ≠ j) (hki : k ≠ i) (hpi : p i = 0) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hαβ : α + β = 1) (hjk : α • p j + β • p k = 0) {y : E →₀ ℝ}
    (hy : y ∈ weights (starAt {p j, p k} 0 S)) : H (point y) +
      (β * min (H (point y) j / α) (H (point y) k / β)) • (Pi.single j 1 - Pi.single k 1) =
        (fun l => y (p l)) + y 0 • (Pi.single j 1 - Pi.single i 1) := by
  set A := Finsupp.single (p j) α + Finsupp.single (p k) β with hA
  have hs (v : Fin N) (c : ℝ) (l : Fin N) :
      Finsupp.single (p v) c (p l) = c * (Pi.single v 1 : Fin N → ℝ) l := by
    by_cases hl : l = v
    · simp [hl]
    · simp [hl, Finsupp.single_eq_of_ne (hp.ne hl)]
  have hAs : A.support = {p j, p k} :=
    Finsupp.support_single_add_single (hp.ne hkj.symm) hα.ne' hβ.ne'
  have h₁ := add_smul_mem_weights (a := A) hS
    (fun v => add_nonneg (Finsupp.single_nonneg.2 hα.le v) (Finsupp.single_nonneg.2 hβ.le v))
    (by simpa [hA, mass] using hαβ) (by rwa [hAs])
  have h₂ (l : Fin N) : H (point y) l = y (p l) + y 0 * (α * (Pi.single j 1 : Fin N → ℝ) l +
      β * (Pi.single k 1 : Fin N → ℝ) l - (Pi.single i 1 : Fin N → ℝ) l) := by
    have hA₀ : point A = 0 := by simpa [hA, point] using hjk
    have h₂ : point (y + y 0 • (A - Finsupp.single 0 1)) = point y := by
      rw [map_add, map_smul, map_sub, hA₀]
      simp [point]
    rw [← h₂, hH.eq _ h₁, ← hs, ← hs, ← one_mul ((Pi.single i 1 : Fin N → ℝ) l), ← hs, hpi]
    rfl
  have h₃ : y (p j) = 0 ∨ y (p k) = 0 := by
    obtain ⟨-, -, u, hu, hyu⟩ := hy
    by_contra! h
    have hu' : {p j, p k} ⊆ u := Finset.insert_subset_iff.2
      ⟨hyu (Finsupp.mem_support_iff.2 h.1),
        Finset.singleton_subset_iff.2 (hyu (Finsupp.mem_support_iff.2 h.2))⟩
    rcases mem_support_starAt hS hu with ⟨-, h⟩ | ⟨r, hr, hAr, v, hv, rfl⟩
    · exact h hu'
    · exact Finset.notMem_erase v r ((Finset.mem_insert.1 (hu' hv)).resolve_left fun h =>
        hS r hr (h ▸ hAr hv))
  have h₄ : min (H (point y) j / α) (H (point y) k / β) = y 0 := by
    have h₄ : H (point y) j / α = y (p j) / α + y 0 := by
      rw [h₂, Pi.single_eq_same, Pi.single_eq_of_ne hkj.symm, Pi.single_eq_of_ne hij.symm]
      field_simp
      ring
    have h₅ : H (point y) k / β = y (p k) / β + y 0 := by
      rw [h₂, Pi.single_eq_same, Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hki]
      field_simp
      ring
    have h₆ := div_nonneg (hy.1 (p j)) hα.le
    have h₇ := div_nonneg (hy.1 (p k)) hβ.le
    rw [h₄, h₅, min_add_add_right]
    rcases h₃ with h | h
    · rw [h, zero_div, min_eq_left h₇, zero_add]
    · rw [h, zero_div, min_eq_right h₆, zero_add]
  ext l
  rw [h₄, Pi.add_apply, h₂]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linear_combination (y 0 * (Pi.single j 1 : Fin N → ℝ) l) * hαβ

/-- **The vertex of a star at the origin gets the number of another vertex** `a`, when all points of
a finite set have numbers. -/
theorem IsEmbedded.exists_areJoined [FiniteDimensional ℝ E] [DecidableEq E] {T : Chain E}
    (hT : IsEmbedded T) (h₀ : ∀ S ∈ T.support, 0 ∈ S) (hbd : ∀ s ∈ (bd T).support, 0 ∉ s)
    {μ : E → ℝ} {C : NNReal} (hμ : LipschitzWith C μ) (hμT : ∀ y ∈ weights T, μ (point y) = y 0)
    (hμ₀ : ∀ z ∉ point '' weights T, μ z = 0) {a : E} (ha₀ : a ≠ 0) (ha : ∃ S ∈ T.support, a ∈ S) :
    ∃ W : Finset E, ∀ {N : ℕ} {p : Fin N → E} {F : E → Fin N → ℝ} {U : Set E} {i j : Fin N},
      Function.Injective p → (W : Set E) ⊆ range p → IsCoordinates p F T →
      point '' weights T ⊆ U → p i = 0 → p j = a →
      (∀ z ∉ point '' weights T, 0 ≤ F z ∧ ∀ l, F z l ≠ 0 → ∃ s ∈ (bd T).support, p l ∈ s) →
      AreJoined 𝓘(ℝ, E) U F fun z => F z + F z i • (Pi.single j 1 - Pi.single i 1) := by
  obtain ⟨w, α, β, S, S', hα, hβ, hαβ, hw, hwT, hTS, hS₀, rfl, hP, hmoves⟩ :=
    hT.exists_starred_edge h₀ hbd hμ hμT hμ₀ ha₀ ha
  obtain ⟨W₁, hW₁⟩ := areJoined_of_moves hT hTS
  obtain ⟨W₂, hW₂⟩ := areJoined_of_moves (hT.filter fun F => a ∉ F) hmoves
  refine ⟨insert w (S.support.biUnion id ∪ (W₁ ∪ W₂)), ?_⟩
  intro N p F U i j hp hW hF hU hpi hpj hF₀
  simp only [Finset.coe_insert, Finset.coe_union, insert_subset_iff, union_subset_iff] at hW
  obtain ⟨⟨k, rfl⟩, hWS, hW₁', hW₂'⟩ := hW
  subst hpj
  obtain ⟨H, hH, hFH, hHF⟩ := hW₁ hp hW₁' hF hU
  have hij : i ≠ j := fun h => ha₀ (h ▸ hpi)
  obtain ⟨S₀, hS₀T, hjS₀⟩ := ha
  have hkj : k ≠ j := fun h => hwT S₀ hS₀T (h ▸ hjS₀)
  have hki : k ≠ i := fun h => hwT S₀ hS₀T (h ▸ hpi ▸ h₀ S₀ hS₀T)
  set S' := starAt {p j, p k} 0 S with hS'
  have hsub {T : Chain E} {y : E →₀ ℝ} (hy : y ∈ weights (T.filter fun F => p j ∉ F)) :
      y ∈ weights T ∧ y (p j) = 0 := by
    obtain ⟨h₀, h₁, F, hF, hyF⟩ := hy
    rw [Finsupp.support_filter, Finset.mem_filter] at hF
    exact ⟨⟨h₀, h₁, F, hF.1, hyF⟩, Finsupp.notMem_support_iff.1 fun h => hF.2 (hyF h)⟩
  -- the weights of the vertices with their new numbers
  let m (y : E →₀ ℝ) : Fin N → ℝ := (fun l => y (p l)) + y 0 • (Pi.single j 1 - Pi.single i 1)
  have hm {y : E →₀ ℝ} (hy : y (p j) = 0) (l : Fin N) : m y l = y (p (Equiv.swap i j l)) := by
    by_cases hl : l = i
    · simp [m, hl, hij, hpi, hy]
    by_cases hl' : l = j
    · simp [m, hl', hij.symm, hpi, hy]
    · simp [m, hl, hl', Equiv.swap_apply_of_ne_of_ne hl hl']
  have hFm {y : E →₀ ℝ} (hy : y ∈ weights T) :
      F (point y) + F (point y) i • (Pi.single j 1 - Pi.single i 1) = m y := by
    rw [hF.eq y hy i, funext (hF.eq y hy), hpi]
  have hHm {y : E →₀ ℝ} (hy : y ∈ weights S') : H (point y) +
      (β * min (H (point y) j / α) (H (point y) k / β)) • (Pi.single j 1 - Pi.single k 1) = m y :=
    hH.add_min_smul_single hp hS₀ hij hkj hki hpi hα hβ hαβ hw hy
  have hout {z : E} (hz : z ∉ point '' weights T) :
      F z i = 0 ∧ min (F z j / α) (F z k / β) = 0 := by
    obtain ⟨h₁, h₂⟩ := hF₀ z hz
    have h₃ : F z k = 0 := by
      by_contra h
      obtain ⟨s, hs, hks⟩ := h₂ k h
      obtain ⟨u, hu, q, -, rfl⟩ := exists_of_mem_support_bd hs
      exact hwT u hu (Finset.mem_of_mem_erase hks)
    refine ⟨by_contra fun h => ?_, ?_⟩
    · obtain ⟨s, hs, his⟩ := h₂ i h
      exact hbd s hs (hpi ▸ his)
    · rw [h₃, zero_div]
      exact min_eq_right (div_nonneg (h₁ j) hα.le)
  let M : (Fin N → ℝ) →L[ℝ] Fin N → ℝ :=
    .id ℝ _ + (ContinuousLinearMap.proj i).smulRight (Pi.single j 1 - Pi.single i 1)
  obtain ⟨G, hG, hFG, hGF⟩ := hW₂ (p := p ∘ Equiv.swap i j) (F := fun z => M (F z)) (U := U)
    (hp.comp (Equiv.injective _)) (by rwa [EquivLike.range_comp])
    ⟨fun y hy l => (congrFun (hFm (hsub hy).1) l).trans (hm (hsub hy).2 l),
      fun y hy => (hF.hasVerticesAt y (hsub hy).1).add_smul_single hij
        ((hF.eq y (hsub hy).1 j).trans (hsub hy).2),
      fun y hy => let ⟨_, s, hs, hC⟩ := hF.isLipschitzAt y (hsub hy).1
        ⟨_, s, hs, M.lipschitz.comp_lipschitzOnWith hC⟩⟩
    fun z ⟨y, hy, hyz⟩ => hU ⟨y, (hsub hy).1, hyz⟩
  have hHG : G = fun z => H z + (β * min (H z j / α) (H z k / β)) •
      (Pi.single j 1 - Pi.single k 1) := by
    funext z
    by_cases hz : z ∈ point '' weights (T.filter fun F => p j ∉ F)
    · obtain ⟨y, hy, rfl⟩ := Moves.carrier_eq hmoves ▸ hz
      rw [hHm (hsub hy).1]
      exact funext fun l => (hG.eq y hy l).trans (hm (hsub hy).2 l).symm
    rw [hGF z hz]
    by_cases hz' : z ∈ point '' weights T
    · obtain ⟨y, hy, rfl⟩ := hz'
      obtain ⟨h₁, h₂, u, hu, hyu⟩ := id hy
      have hju : p j ∈ u := by
        by_contra h
        refine hz ⟨y, ⟨h₁, h₂, u, ?_, hyu⟩, rfl⟩
        rw [Finsupp.support_filter]
        exact Finset.mem_filter.2 ⟨hu, h⟩
      exact (hFm hy).trans (hHm ⟨h₁, h₂, u, (hP u hju).1 hu, hyu⟩).symm
    · rw [hHF z hz', (hout hz').2]
      simp [M, (hout hz').1]
  refine .trans _ _ _ hFH (.trans _ _ _ (.rel _ _ (.inl ?_)) (.symm _ _ hFG))
  rw [hHG]
  refine isDeformation_merge (p := p) (isCompact_image_weights T) hU (fun z hz => ?_) hkj.symm hα hβ
    fun z hz => by rw [hHF z hz, (hout hz).2]
  obtain ⟨y, hy, rfl⟩ := Moves.carrier_eq hTS ▸ hz
  refine ⟨?_, hH.hasVerticesAt y hy, hH.isLipschitzAt y hy⟩
  obtain ⟨h₁, h₂, u, hu, hyu⟩ := id hy
  obtain ⟨v, hv, hyv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((mass_eq_sum hyu).symm.trans h₂ |>.trans_ne one_ne_zero)
  obtain ⟨l, rfl⟩ := hWS (Finset.mem_biUnion.2 ⟨u, hu, hv⟩)
  refine Pi.lt_def.2 ⟨fun l => ?_, l, ?_⟩ <;> rw [hH.eq y hy]
  exacts [h₁ _, (h₁ _).lt_of_ne' hyv]

/-- Coordinates of a complex with further vertices, which it does not contain. -/
theorem IsCoordinates.append {T : Chain E} {F : E → Fin N → ℝ} (h : IsCoordinates p F T)
    (hT : ∀ S ∈ T.support, (S : Set E) ⊆ range p) {k : ℕ} {p' : Fin (N + k) → E}
    (hp' : Function.Injective p') (hpp' : ∀ l, p' (Fin.castAdd k l) = p l) :
    IsCoordinates p' (fun z => Fin.append (F z) (0 : Fin k → ℝ)) T := by
  refine ⟨fun y hy l => ?_, fun y hy e he hez => ?_, fun y hy => ?_⟩
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left, hpp', h.eq y hy]
    · rw [Fin.append_right, Pi.zero_apply]
      by_contra hl
      obtain ⟨-, -, S, hS, hyS⟩ := hy
      obtain ⟨v, hv⟩ := hT S hS (hyS (Finsupp.mem_support_iff.2 (Ne.symm hl)))
      have := congrArg Fin.val (hp' ((hpp' v).trans hv))
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  · have h₀ (l : Fin k) : e (Fin.natAdd N l) = 0 := by_contra fun hl => by simpa using hez _ hl
    have h₁ : ∑ l, e l • p' l = ∑ l, e (Fin.castAdd k l) • p l := by
      simp [Fin.sum_univ_add, hpp', h₀]
    rw [h₁]
    filter_upwards [h.hasVerticesAt y hy (fun l => e (Fin.castAdd k l))
      (by simpa [Fin.sum_univ_add, h₀] using he) fun l hl => by simpa using hez _ hl] with q hq
    rw [hq]
    refine funext (Fin.addCases (fun l => ?_) fun l => ?_)
    · simp
    · simp [h₀]
  · obtain ⟨C, s, hs, hC⟩ := h.isLipschitzAt y hy
    refine ⟨C, s, hs, LipschitzOnWith.of_dist_le_mul fun x hx x' hx' =>
      (dist_pi_le_iff (by positivity)).2 (Fin.addCases (fun l => ?_) fun l => ?_)⟩
    · simpa using (dist_le_pi_dist _ _ l).trans (hC.dist_le_mul x hx x' hx')
    · simp only [Function.comp_apply, Fin.append_right, dist_self]
      positivity

/-- **The vertex of a linear star gets another number** `j`, which may be that of a neighbour. -/
theorem IsStar.areLinked_number [FiniteDimensional ℝ E] {b : E → Fin N → ℝ} {ρ : E → ℝ} {i : Fin N}
    (h : IsStar p (Pi.single i 1) b ρ) {j : Fin N} (hj : j ≠ i) {U : Set E}
    (hU : {z | ρ z ≤ 1} ⊆ U) : AreLinked 𝓘(ℝ, E) U (fun z => b z + max 1 (ρ z) • Pi.single i 1)
      fun z => b z + ρ z • Pi.single i 1 + max 0 (1 - ρ z) • Pi.single j 1 := by
  classical
  by_cases hbj : ∀ z, b z j = 0
  · exact areLinked_of_isStar h (Pi.single_eq_of_ne hj 1) hbj hU
  have : Nontrivial E := by
    by_contra h'
    have := not_nontrivial_iff_subsingleton.1 h'
    exact hbj fun z => by
      rw [Subsingleton.elim z ((0 : ℝ) • z), h.smul z 0 le_rfl, zero_smul, Pi.zero_apply]
  have := Module.Free.infinite ℝ E
  obtain ⟨p₀, hp₀, hpp₀, -⟩ := h.injOn_vertices.exists_injective (W := ∅) (by
    simpa using Finset.card_le_univ (IsStar.vertices (Pi.single i 1) b))
  replace h := h.congr hpp₀
  clear hpp₀
  have hpi : p₀ i = 0 := by simpa [Pi.single_apply] using h.sum_smul
  have hcore : (core (Pi.single i 1 : Fin N → ℝ)).image p₀ = {0} := by
    have : core (Pi.single i 1 : Fin N → ℝ) = {i} := by
      ext l
      by_cases hl : l = i <;> simp [mem_core, hl]
    rw [this, Finset.image_singleton, hpi]
  obtain ⟨L, hbd, hL, -, hcar, hT, hco⟩ := h.exists_link hp₀
  rw [hcore] at hL hcar hT hco
  set T := join (simplex {0}) L with hTL
  have hbi (z : E) : b z i = -ρ z := by
    obtain ⟨l, hl, hl'⟩ := h.exists_eq_zero z
    obtain rfl : l = i := by_contra fun h' => by simp [h'] at hl
    simpa [add_eq_zero_iff_eq_neg] using hl'
  have hbdT : bd T = L := by rw [bd_cone, hbd, map_zero, add_zero]
  -- the vertices
  have hvert {l : Fin N} (hl : l ≠ i) (hb : ∃ z, b z l ≠ 0) : ∃ S ∈ T.support, p₀ l ∈ S := by
    obtain ⟨z, hz⟩ := hb
    have h₁ := h.apply_vertex (i := l) (by_contra fun h' => hz ((notMem_vertices.1 h').2 z))
    have h₂ : ρ (p₀ l) = 1 := by
      have := hbi (p₀ l)
      rw [h₁] at this
      simpa [hl] using this.symm
    obtain ⟨y, hy, hyl⟩ := hcar.superset h₂.le
    have h₃ := hco.eq y hy l
    rw [hyl] at h₃
    obtain ⟨-, -, S, hS, hyS⟩ := hy
    refine ⟨S, hS, hyS (Finsupp.mem_support_iff.2 ?_)⟩
    rw [← h₃]
    simp [h₁, hl]
  have hrange : ∀ S ∈ T.support, (S : Set E) ⊆ range p₀ := by
    intro S hS v hv
    by_contra hv'
    have h₁ := hco.eq _ (single_mem_weights hS hv)
    have h₂ : point (Finsupp.single v (1 : ℝ)) = v := by simp [point]
    rw [h₂] at h₁
    have h₃ : ∑ l, (b v + max 1 (ρ v) • (Pi.single i 1 : Fin N → ℝ)) l = 0 :=
      Finset.sum_eq_zero fun l _ => (h₁ l).trans (Finsupp.single_eq_of_ne fun h => hv' ⟨l, h⟩)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, h.sum_eq_zero,
      ← Finset.mul_sum, h.sum_eq_one] at h₃
    linarith [le_max_left 1 (ρ v)]
  have hμ {z : E} : (b z + max 1 (ρ z) • (Pi.single i 1 : Fin N → ℝ)) i = max 0 (1 - ρ z) := by
    rw [Pi.add_apply, hbi, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, max_comm,
      neg_add_eq_sub, ← max_sub_sub_right, sub_self]
  obtain ⟨C, hC⟩ := h.exists_lipschitzWith
  have hzero : ∀ S ∈ T.support, 0 ∈ S := fun S hS => by
    obtain ⟨u, -, rfl⟩ := exists_of_mem_support_cone hS
    exact Finset.mem_insert_self _ _
  obtain ⟨W, hW⟩ := hT.exists_areJoined (μ := fun z => max 0 (1 - ρ z)) (a := p₀ j) hzero
    (fun s hs => Finset.disjoint_singleton_left.1 (hL s (hbdT ▸ hs)).1)
    (((LipschitzWith.const (1 : ℝ)).sub hC).const_max 0)
    (fun y hy => by rw [← hμ, hco.eq y hy, hpi])
    (fun z hz => max_eq_left (sub_nonpos.2 (not_le.1 fun h => hz (hcar.superset h)).le))
    (fun h => hj (hp₀ (h.trans hpi.symm))) (hvert hj (by simpa using hbj))
  filter_upwards [eventually_ge_atTop W.card] with k hk
  obtain ⟨P, hP, hPp, hWP⟩ := Set.InjOn.exists_injective (f := Fin.append p₀ (0 : Fin k → E))
    (s := Finset.univ.map (Fin.castAddEmb k)) (W := W) (fun u hu v hv huv => by
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hu)
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hv)
      exact congrArg _ (hp₀ (by simpa using huv))) (by simp; omega)
  have hPp' (l : Fin N) : P (Fin.castAdd k l) = p₀ l := by
    rw [← Fin.append_left p₀ (0 : Fin k → E)]
    exact hPp _ (Finset.mem_map_of_mem (Fin.castAddEmb k) (Finset.mem_univ l))
  have hout : ∀ z ∉ point '' weights T,
      0 ≤ Fin.append (b z + max 1 (ρ z) • Pi.single i 1) (0 : Fin k → ℝ) ∧
        ∀ l, Fin.append (b z + max 1 (ρ z) • Pi.single i 1) (0 : Fin k → ℝ) l ≠ 0 →
          ∃ s ∈ (bd T).support, P l ∈ s := by
    intro z hz
    have hρ : 1 < ρ z := not_le.1 fun h => hz (hcar.superset h)
    rw [max_eq_right hρ.le]
    refine ⟨Fin.addCases (fun l => ?_) fun l => ?_, Fin.addCases (fun l hl => ?_) fun l hl => ?_⟩
    · rw [Fin.append_left]
      exact h.add_nonneg z l
    · exact (Fin.append_right (m := N) _ (0 : Fin k → ℝ) l).ge
    · rw [Fin.append_left] at hl
      have hli : l ≠ i := by
        rintro rfl
        simp [hbi] at hl
      obtain ⟨S, hS, hlS⟩ := hvert hli ⟨z, by simpa [hli] using hl⟩
      obtain ⟨s, hs, rfl⟩ := exists_of_mem_support_cone hS
      exact ⟨s, hbdT.symm ▸ hs, hPp' l ▸ (Finset.mem_insert.1 hlS).resolve_left fun h =>
        hli (hp₀ (h.trans hpi.symm))⟩
    · exact (hl (Fin.append_right ..)).elim
  convert hW hP hWP (hco.append hrange hP hPp') (hcar.trans_subset hU) ((hPp' i).trans hpi)
    (hPp' j) hout using 2 with z
  refine funext (Fin.addCases (fun l => ?_) fun l => ?_)
  · have h₁ : max 1 (ρ z) = ρ z + max 0 (1 - ρ z) := by
      rcases le_total 1 (ρ z) with h | h <;> simp [h]
    rw [Pi.add_apply, Pi.smul_apply, Fin.append_left, Fin.append_left, Fin.append_left, hμ, h₁]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply,
      Fin.castAdd_inj]
    ring
  · have hne (v : Fin N) : Fin.natAdd N l ≠ Fin.castAdd k v := fun h => by
      have := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    simp [hne]

end DefectTQFT.Linear

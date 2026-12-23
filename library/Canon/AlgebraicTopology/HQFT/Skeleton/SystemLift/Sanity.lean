import Canon.AlgebraicTopology.HQFT.Skeleton.SystemLift

noncomputable section

universe u

open Set Topology Topology.CWComplex

namespace SystemLiftSanity

open HQFT HQFT.Cobordism.Skeleton

variable {π : Type*} [Group π] {W : Cobordism.{u} 1} {Γ Γ' : W.Skeleton}

/-- The traversal of an oriented edge through the characteristic map of its edge. -/
theorem path_eq (ε : OrientedEdge Γ.carrier) (t : unitInterval) :
    (ε.path t : W.W) = map 1 ε.1 (fun _ => 2 * (bif ε.2 then (t : ℝ) else 1 - t) - 1) := by
  obtain ⟨e, b⟩ := ε
  cases b <;> rfl

/-- At an inner time an oriented edge is in its open edge. -/
theorem path_mem_openCell (ε : OrientedEdge Γ.carrier) {t : unitInterval} (h0 : 0 < t)
    (h1 : t < 1) : (ε.path t : W.W) ∈ openCell 1 ε.1 := by
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  refine ⟨_, mem_ball_zero_iff.2 ((pi_norm_lt_iff one_pos).2 fun _ => ?_), (path_eq ε t).symm⟩
  rw [Real.norm_eq_abs, abs_lt]
  cases ε.2 <;> simp only [cond_true, cond_false] <;> constructor <;> linarith

/-- An oriented edge that is in an open edge at some time is there at an inner time. -/
theorem inner_of_mem_openCell (ε : OrientedEdge Γ.carrier) {t : unitInterval}
    {e : cell Γ.carrier 1} (h : (ε.path t : W.W) ∈ openCell 1 e) : 0 < t ∧ t < 1 := by
  have hv : ∀ v : vertices Γ.carrier, (v : W.W) ∉ openCell 1 e := by
    rintro ⟨_, hv⟩ he
    obtain ⟨u, hu⟩ := mem_iUnion.1 hv
    rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff] at hu
    have hu' : (map 0 u ![] : W.W) ∈ openCell 0 u := ⟨![], by simp, rfl⟩
    exact (RelCWComplex.disjoint_openCell_of_ne (C := Γ.carrier) (D := ∅) (n := 1) (m := 0)
      (i := e) (j := u) (by simp)).ne_of_mem he hu' hu
  constructor
  · refine lt_of_le_of_ne unitInterval.nonneg' fun h0 => hv ε.src ?_
    rw [← ε.path.source, h0]
    exact h
  · refine lt_of_le_of_ne unitInterval.le_one' fun h1 => hv ε.tgt ?_
    rw [← ε.path.target, ← h1]
    exact h

/-- Two oriented edges that traverse a common arc in the same direction are equal. -/
theorem eq_of_common_arc {ε ε' : OrientedEdge Γ.carrier} {σ σ' : C(unitInterval, unitInterval)}
    (hσ : Monotone σ) (hσ' : Monotone σ') (h01 : σ 0 < σ 1)
    (h : ∀ t, (ε.path (σ t) : W.W) = ε'.path (σ' t)) : ε = ε' := by
  have h01' : (σ 0 : ℝ) < σ 1 := h01
  have key : ∀ r : ℝ, (σ 0 : ℝ) < r → r < σ 1 → ∃ t : unitInterval, (σ t : ℝ) = r ∧ ε.1 = ε'.1 ∧
      (bif ε.2 then r else 1 - r) = bif ε'.2 then (σ' t : ℝ) else 1 - σ' t := by
    intro r hr0 hr1
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1
      (continuous_subtype_val.comp σ.continuous) ⟨hr0.le, hr1.le⟩
    simp only [Function.comp_apply] at ht
    have h0 : 0 < σ t := lt_of_le_of_lt unitInterval.nonneg' (Subtype.coe_lt_coe.1 (ht ▸ hr0))
    have h1 : σ t < 1 := lt_of_lt_of_le (Subtype.coe_lt_coe.1 (ht ▸ hr1)) unitInterval.le_one'
    have hc : (ε'.path (σ' t) : W.W) ∈ openCell 1 ε.1 := h t ▸ path_mem_openCell ε h0 h1
    obtain ⟨h0', h1'⟩ := inner_of_mem_openCell ε' hc
    have he : ε.1 = ε'.1 := by
      have := RelCWComplex.eq_of_not_disjoint_openCell (C := Γ.carrier) (n := 1) (j := ε.1)
        (m := 1) (i := ε'.1) (Set.not_disjoint_iff.2 ⟨_, hc, path_mem_openCell ε' h0' h1'⟩)
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using this
    have hb : ∀ (b : Bool) (s : unitInterval), 0 < s → s < 1 →
        (fun _ : Fin 1 => 2 * (bif b then (s : ℝ) else 1 - s) - 1) ∈
          (map (C := Γ.carrier) 1 ε.1).source := by
      intro b s hs0 hs1
      have hs0' : (0 : ℝ) < s := hs0
      have hs1' : (s : ℝ) < 1 := hs1
      rw [RelCWComplex.source_eq, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
      intro _
      rw [Real.norm_eq_abs, abs_lt]
      cases b <;> simp only [cond_true, cond_false] <;> constructor <;> linarith
    have hp := h t
    rw [path_eq, path_eq, ← he] at hp
    have := congrFun ((map 1 ε.1).injOn (hb ε.2 _ h0 h1) (hb ε'.2 _ h0' h1') hp) 0
    rw [ht] at this
    exact ⟨t, ht, he, by linarith⟩
  obtain ⟨t₁, ht₁, he, h₁⟩ := key ((2 * σ 0 + σ 1) / 3) (by linarith) (by linarith)
  obtain ⟨t₂, ht₂, -, h₂⟩ := key ((σ 0 + 2 * σ 1) / 3) (by linarith) (by linarith)
  have hlt : t₁ ≤ t₂ := by
    by_contra hle
    have : (σ t₂ : ℝ) ≤ σ t₁ := hσ (not_le.1 hle).le
    linarith
  have hle : (σ' t₁ : ℝ) ≤ σ' t₂ := hσ' hlt
  refine Prod.ext he ?_
  cases hb : ε.2 <;> cases hb' : ε'.2 <;> simp only [hb, hb', cond_true, cond_false] at h₁ h₂
  · rfl
  · linarith
  · linarith
  · rfl

/-- Characterisation: the identity lifts every π-system on `Γ` to itself (edges traversed in the
same direction only, so `g` is not confused with `g⁻¹`). -/
theorem isSystemLift_id (g : Γ.PiSystem π) :
    IsSystemLift (Γ := Γ) (Γ' := Γ) (ContinuousMap.id _) g g := by
  rintro ε ε' ⟨σ, σ', hσ, hσ', h01, -, h⟩
  rw [eq_of_common_arc hσ hσ' h01 h]

/-- Characterisation: a lift of `g` along the identity of `W` onto the same skeleton is `g`. -/
theorem eq_of_isSystemLift_id {g g' : Γ.PiSystem π}
    (h : IsSystemLift (Γ := Γ) (Γ' := Γ) (ContinuousMap.id _) g g') (ε : OrientedEdge Γ.carrier) :
    g.toFun ε = g'.toFun ε :=
  h ε ε ⟨ContinuousMap.id _, ContinuousMap.id _, monotone_id, monotone_id, zero_lt_one,
    zero_lt_one, fun _ => rfl⟩

/-- Characterisation (the inverse biangular move): the lifts along the identity of `W` from `Γ` to
`Γ'` are those from `Γ'` to `Γ`, read backwards. -/
theorem IsSystemLift.symm {g : Γ.PiSystem π} {g' : Γ'.PiSystem π}
    (h : IsSystemLift (ContinuousMap.id _) g g') : IsSystemLift (ContinuousMap.id _) g' g := by
  rintro ε' ε ⟨σ', σ, hσ', hσ, h01', h01, hp⟩
  exact (h ε ε' ⟨σ, σ', hσ, hσ', h01, h01', fun t => (hp t).symm⟩).symm

/-- Characterisation (the new labels form a π-system): around an interior vertex of `Γ'` where
exactly three edges end, the labels of a lift multiply to `1` in one of the two cyclic orders. -/
theorem mul_mul_eq_one_of_trivalent {f : C(W.W, W.W)} {g : Γ.PiSystem π} {g'}
    (_ : IsSystemLift (Γ' := Γ') f g g') (u : cell Γ'.carrier 0) (hu : map 0 u ![] ∉ W.boundary)
    (a b c : OrientedEdge Γ'.carrier) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ ε : OrientedEdge Γ'.carrier, (ε.tgt : W.W) = map 0 u ![] ↔ ε = a ∨ ε = b ∨ ε = c) :
    g'.toFun a * g'.toFun b * g'.toFun c = 1 ∨ g'.toFun a * g'.toFun c * g'.toFun b = 1 := by
  obtain ⟨w, ⟨hnd, hmem, -⟩, hprod⟩ := g'.prod_vertex u hu
  have hp : w.Perm [a, b, c] := (List.perm_ext_iff_of_nodup hnd (by simp [hab, hac, hbc])).2
    fun ε => by rw [hmem, h]; simp
  have hrot : ∀ {x y z : π}, x * y * z = 1 → y * z * x = 1 := fun h => by
    rw [mul_assoc] at h
    exact mul_eq_one_comm.1 h
  match w, hp.length_eq with
  | [x, y, z], _ =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      ← mul_assoc] at hprod
    have hx : x = a ∨ x = b ∨ x = c := by simpa using hp.mem_iff.1 (List.mem_cons_self)
    have hy : y = a ∨ y = b ∨ y = c := by
      simpa using hp.mem_iff.1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have hz : z = a ∨ z = b ∨ z = c := by
      simpa using hp.mem_iff.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;> simp at hnd <;>
      first
        | exact .inl hprod | exact .inr hprod | exact .inl (hrot hprod) | exact .inr (hrot hprod)
        | exact .inl (hrot (hrot hprod)) | exact .inr (hrot (hrot hprod))

/-- Characterisation (the new labels form a π-system): for an abelian group, the labels of a lift on
the edges that end at an interior vertex of `Γ'` multiply to `1`. After a biangular move of a part
of the edge `e`, the labels of the two new arcs thus multiply to the label of `e`. -/
theorem prod_eq_one_of_comm {A : Type*} [CommGroup A] {f : C(W.W, W.W)} {g} {g'}
    (_ : IsSystemLift (π := A) (Γ := Γ) (Γ' := Γ') f g g') (u : cell Γ'.carrier 0)
    (hu : map 0 u ![] ∉ W.boundary) (s : Finset (OrientedEdge Γ'.carrier))
    (hs : ∀ ε : OrientedEdge Γ'.carrier, ε ∈ s ↔ (ε.tgt : W.W) = map 0 u ![]) :
    ∏ ε ∈ s, g'.toFun ε = 1 := by
  classical
  obtain ⟨w, ⟨hnd, hmem, -⟩, hprod⟩ := g'.prod_vertex u hu
  rw [← hprod, ← List.prod_toFinset _ hnd]
  exact Finset.prod_congr (Finset.ext fun ε => by rw [hs, List.mem_toFinset, hmem]) fun _ _ => rfl

end SystemLiftSanity

end

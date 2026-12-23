/-
Climbing a stack of slabs with equivalences of fundamental groupoids.
-/
import Canon.Lemmas.FloerApplications.FibredDetection.GroupoidEquiv

/-!
# The stack of slabs

Let `t` be a real function on a space, and `A` an open set that is to be filled from an open set
`T ∪ U` upwards.  If in each slab `k < t < k + 1` the part of `A` below `k + a` or in `U` is an
equivalence into all of it, and about each level a tube in `A` is one from its part below the
level or in `U`, then `T ∪ U` is an equivalence into `A ∪ T ∪ U`.  An equivalence also restricts to
any set that the paths of the larger set cannot leave.

## Main results

* `FarFloer.FibredDetection.IsGroupoidEquiv.inter_saturated`
* `FarFloer.FibredDetection.isGroupoidEquiv_stack`
-/

open Set Topology unitInterval VanKampen

namespace FarFloer.FibredDetection

variable {X : Type*} [TopologicalSpace X] {U T A B W : Set X}

/-- **Saturated parts.**  An equivalence restricts to a set that no path of the larger set
leaves. -/
theorem IsGroupoidEquiv.inter_saturated (h : IsGroupoidEquiv A B)
    (hW : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ B) → a ∈ W → ∀ t, p t ∈ W) :
    IsGroupoidEquiv (A ∩ W) (B ∩ W) where
  subset := inter_subset_inter_left W h.subset
  joined b hb := by
    obtain ⟨a, ha, η, hη⟩ := h.joined b hb.1
    exact ⟨a, ⟨ha, by simpa using hW η hη hb.2 1⟩, η, fun t => ⟨hη t, hW η hη hb.2 t⟩⟩
  onto {a a'} ha ha' p hp := by
    obtain ⟨q, hq, hpq⟩ := h.onto ha.1 ha'.1 p fun t => (hp t).1
    obtain ⟨F, hF⟩ := Path.HomotopicIn.exists_homotopy hpq
    have hFW : ∀ x, F x ∈ W := fun x => by
      have h0 : p x.2 ∈ W := (hp x.2).2
      exact hW (F.evalAt x.2) (fun u => hF (u, x.2)) h0 x.1
    exact ⟨q, fun t => ⟨hq t, by simpa using hFW (1, t)⟩,
      Path.HomotopicIn.of_homotopy F (S := B ∩ W) fun x => ⟨hF x, hFW x⟩⟩
  extends' {H} _ Φ hΦ := by
    classical
    let Φ' : ∀ a b : X, Path a b → H := fun x _ p => if x ∈ W then Φ _ _ p else 1
    have hin : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ A) → x ∈ W → ∀ t, p t ∈ A ∩ W :=
      fun p hp hx t => ⟨hp t, hW p (fun s => h.subset (hp s)) hx t⟩
    have hback : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ A) → y ∈ W → x ∈ W := fun p hp hy => by
      simpa using (hin p.symm (Path.symm_mem hp) hy 1).2
    have hΦ' : IsCocycleOn A Φ' := by
      refine ⟨fun {x y z} p q hp hq => ?_, fun {x y} p q hp hq hpq => ?_⟩
      · by_cases hx : x ∈ W
        · have hy : y ∈ W := by simpa using (hin p hp hx 1).2
          simp only [Φ', if_pos hx, if_pos hy]
          exact hΦ.1 p q (hin p hp hx) (hin q hq hy)
        · have hy : y ∉ W := fun hy => hx (hback p hp hy)
          simp [Φ', hx, hy]
      · by_cases hx : x ∈ W
        · simp only [Φ', if_pos hx]
          obtain ⟨F, hF⟩ := Path.HomotopicIn.exists_homotopy (⟨hp, hq, hpq⟩ : p.HomotopicIn A q)
          have hFW : ∀ z, F z ∈ W := fun z =>
            hW (F.evalAt z.2) (fun u => h.subset (hF (u, z.2))) (hin p hp hx z.2).2 z.1
          exact (Path.HomotopicIn.of_homotopy F (S := A ∩ W) fun z => ⟨hF z, hFW z⟩).cocycle_eq hΦ
        · simp [Φ', hx]
    obtain ⟨Ψ, hΨ, hΨe⟩ := h.extends' hΦ'
    refine ⟨Ψ, hΨ.mono inter_subset_left, fun {x y} p hp => ?_⟩
    rw [hΨe p fun t => (hp t).1]
    simp only [Φ']
    exact if_pos (by simpa using (hp 0).2)

/-- **The stack.**  Equivalences over each slab and about each level climb to one over all of
`A`. -/
theorem isGroupoidEquiv_stack {t : X → ℝ} (ht : Continuous t) {a : ℝ} (ha : 0 < a) (hU : IsOpen U)
    (hT : IsOpen T) (hA : IsOpen A) (ha1 : a ≤ 1) {V : ℤ → Set X} (hV : ∀ k, IsOpen (V k))
    (hVA : ∀ k, V k ⊆ A ∩ {x | t x < k + a})
    (hslab : ∀ k : ℤ, IsGroupoidEquiv (A ∩ {x | (k : ℝ) < t x ∧ t x < k + 1} ∩
      ({x | t x < k + a} ∪ U)) (A ∩ {x | (k : ℝ) < t x ∧ t x < k + 1}))
    (hTslab : ∀ k : ℤ, T ∩ A ∩ {x | (k : ℝ) < t x ∧ t x < k + 1} ⊆ {x | t x < k + a})
    (htube : ∀ k : ℤ, IsGroupoidEquiv (V k ∩ ({x | t x < k} ∪ U)) (V k))
    (hTtube : ∀ k : ℤ, T ∩ V k ⊆ {x | t x < k} ∪ U)
    (hcov : ∀ k : ℤ, A ∩ {x | (k : ℝ) ≤ t x ∧ t x < k + a} ⊆ V k ∪ T)
    {n : ℤ} (hbelow : A ∩ {x | t x < n + a} ⊆ T ∪ U) :
    IsGroupoidEquiv (T ∪ U) (A ∪ (T ∪ U)) := by
  let below : ℝ → Set X := fun c => A ∩ {x | t x < c} ∪ (T ∪ U)
  have hopen : ∀ c, IsOpen (below c) := fun c =>
    (hA.inter (isOpen_lt ht continuous_const)).union (hT.union hU)
  let Y : ℕ → Set X := fun j => below ((n + j : ℤ) + a)
  have hY : Monotone Y := fun i j hij x hx => Or.imp_left (fun h => ⟨h.1, show t x < _ by
    have h2 : t x < ((n + i : ℤ) : ℝ) + a := h.2
    have : (i : ℝ) ≤ j := Nat.cast_le.2 hij
    push_cast at h2 ⊢
    linarith⟩) hx
  have hunion : A ∪ (T ∪ U) = ⋃ j, Y j := by
    refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun j => union_subset_union_left _
      inter_subset_left)
    obtain ⟨j, hj⟩ := exists_nat_gt (t x - n - a)
    exact mem_iUnion.2 ⟨j, hx.imp_left fun h => ⟨h, show t x < _ by push_cast; linarith⟩⟩
  rw [hunion]
  refine IsGroupoidEquiv.iUnion hY (fun j => hopen _) ?_ fun j => ?_
  · have h0 : Y 0 = T ∪ U := union_eq_right.2 (by simpa using hbelow)
    rw [h0]
    exact .refl _
  set k : ℤ := n + j
  set M : Set X := A ∩ {x | (k : ℝ) < t x ∧ t x < k + 1}
  have hMopen : IsOpen M :=
    hA.inter ((isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const))
  -- the slab over `k`
  have hinter : Y j ∩ M = M ∩ ({x | t x < (k : ℝ) + a} ∪ U) := by
    ext x
    refine ⟨fun hx => ⟨hx.2, ?_⟩, fun hx => ⟨?_, hx.1⟩⟩
    · rcases hx.1 with h | h | h
      exacts [.inl h.2, .inl (hTslab k ⟨⟨h, hx.2.1⟩, hx.2.2⟩), .inr h]
    · rcases hx.2 with h | h
      exacts [.inl ⟨hx.1.1, h⟩, .inr (.inr h)]
  have hstep : IsGroupoidEquiv (Y j) (Y j ∪ M) :=
    IsGroupoidEquiv.union (hopen _) hMopen (by rw [hinter]; exact hslab k)
  -- the tube about `k + 1`
  have hk : (((k + 1 : ℤ)) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
  have hmid : Y j ∪ M = below ((k : ℝ) + 1) := by
    ext x
    simp only [Y, below, M, mem_union, mem_inter_iff, mem_ofPred_eq, k]
    constructor
    · rintro ((h | h) | h)
      exacts [.inl ⟨h.1, by linarith [h.2]⟩, .inr h, .inl ⟨h.1, h.2.2⟩]
    · rintro (h | h)
      · rcases lt_or_ge (t x) (((n + j : ℤ) : ℝ) + a) with h' | h'
        exacts [.inl (.inl ⟨h.1, h'⟩), .inr ⟨h.1, by linarith, h.2⟩]
      · exact .inl (.inr h)
  have hcast : ((n + (j + 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) + 1 := by simp [k]; ring
  have hnext : Y (j + 1) = Y j ∪ M ∪ V (k + 1) := by
    rw [hmid]
    ext x
    simp only [Y, below, hcast, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (h | h)
      · rcases lt_or_ge (t x) ((k : ℝ) + 1) with h' | h'
        · exact .inl (.inl ⟨h.1, h'⟩)
        · rcases hcov (k + 1) ⟨h.1, hk.le.trans h', hk ▸ h.2⟩ with hV | hT'
          exacts [.inr hV, .inl (.inr (.inl hT'))]
      · exact .inl (.inr h)
    · rintro ((h | h) | h)
      · exact .inl ⟨h.1, by linarith [h.2]⟩
      · exact .inr h
      · exact .inl ⟨(hVA _ h).1, by simpa [hk] using (hVA _ h).2⟩
  rw [hnext]
  refine hstep.trans (IsGroupoidEquiv.union ((hopen _).union hMopen) (hV _) ?_)
  have htube' : (Y j ∪ M) ∩ V (k + 1) =
      V (k + 1) ∩ ({x | t x < ((k + 1 : ℤ) : ℝ)} ∪ U) := by
    ext x
    rw [hmid, hk]
    simp only [below, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h | h | h, hx⟩
      · exact ⟨hx, .inl h.2⟩
      · exact ⟨hx, by simpa [hk] using hTtube _ ⟨h, hx⟩⟩
      · exact ⟨hx, .inr h⟩
    · rintro ⟨hx, h | h⟩
      exacts [⟨.inl ⟨(hVA _ hx).1, h⟩, hx⟩, ⟨.inr (.inr h), hx⟩]
  rw [htube']
  exact htube _

end FarFloer.FibredDetection

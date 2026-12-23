/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Embedded
import Canon.Lemmas.DefectTQFT.Pachner.Linear.Rename

/-!
# Linear starrings

* `DefectTQFT.Linear.link`, `DefectTQFT.Linear.starAt`: the link of a set of vertices, and the
  complex in which it is starred.
* `DefectTQFT.Linear.IsStarring`: an inner simplex is starred at one of its inner points.
* `DefectTQFT.Linear.Stellar`: complexes joined by such starrings and their inverses.
* `DefectTQFT.Linear.IsStarring.injOn_iff`, `DefectTQFT.Linear.IsStarring.image_eq`: a starring
  keeps embedded complexes and the set that they cover.
-/

open Finset Module

namespace DefectTQFT.Linear

noncomputable section

section

variable {V : Type*} [DecidableEq V]

/-- The simplices that complete `A` to a simplex. -/
def link (A : Finset V) : Chain V →ₗ[ZMod 2] Chain V :=
  Finsupp.linearCombination (ZMod 2) fun s => if A ⊆ s then simplex (s \ A) else 0

/-- The complex in which the simplices that contain `A` are starred at `x`. -/
def starAt (A : Finset V) (x : V) : Chain V →ₗ[ZMod 2] Chain V :=
  LinearMap.id + (join (simplex A) + join (simplex {x}) ∘ₗ join (bd (simplex A))) ∘ₗ link A

theorem link_simplex (A s : Finset V) :
    link A (simplex s) = if A ⊆ s then simplex (s \ A) else 0 := by
  simp [link]

/-- The boundary of a link. -/
theorem bd_link (A : Finset V) (T : Chain V) : bd (link A T) = link A (bd T) := by
  have : bd ∘ₗ link A = link A ∘ₗ bd := by
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, bd_simplex, map_sum, link_simplex]
    split_ifs with h
    · rw [bd_simplex, ← sum_subset sdiff_subset fun v hv hvA => if_neg fun h' =>
        notMem_erase v s (h' (of_not_not fun h'' => hvA (mem_sdiff.2 ⟨hv, h''⟩)))]
      refine sum_congr rfl fun v hv => ?_
      rw [if_pos (subset_erase.2 ⟨h, (mem_sdiff.1 hv).2⟩), erase_sdiff_comm]
    · rw [map_zero]
      exact (sum_eq_zero fun v _ => if_neg fun h' => h (h'.trans (erase_subset v s))).symm
  exact congrArg (fun f => f T) this

/-- Starring commutes with the boundary. -/
theorem bd_starAt (A : Finset V) (x : V) (T : Chain V) :
    bd (starAt A x T) = starAt A x (bd T) := by
  simp only [starAt, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add,
    bd_join (simplex A), bd_cone, bd_join (bd (simplex A)), bd_bd, bd_link, map_zero,
    LinearMap.zero_apply, zero_add]
  rw [add_comm (join (bd (simplex A)) _), add_assoc, ← add_assoc (join (bd (simplex A)) _),
    ZModModule.add_self, zero_add]

variable {A : Finset V} {x : V} {T : Chain V}

/-- A simplex with the face `A` is starred at `x`. -/
theorem starAt_simplex {s : Finset V} (hx : x ∉ s) : starAt A x (simplex s) =
    if A ⊆ s then ∑ v ∈ A, simplex (insert x (s.erase v)) else simplex s := by
  simp only [starAt, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, link_simplex]
  split_ifs with h
  · rw [join_simplex, if_pos disjoint_sdiff, union_sdiff_of_subset h, ← add_assoc,
      ZModModule.add_self, zero_add, bd_simplex, map_sum, LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun v hv => ?_
    have h₁ : A.erase v ∪ s \ A = s.erase v := by
      ext y
      by_cases hy : y ∈ A
      · simp [hy, h hy]
      · simp [hy, ne_of_mem_of_not_mem hv hy |>.symm]
    rw [join_simplex, if_pos (disjoint_sdiff.mono_left (erase_subset v A)), h₁, join_simplex,
      if_pos (disjoint_singleton_left.2 fun h => hx (mem_of_mem_erase h)), insert_eq]
  · simp

/-- The simplices after a starring are those that do not contain `A` and the joins of `x` with faces
that do not contain `A`. -/
theorem mem_support_starAt (hx : ∀ s ∈ T.support, x ∉ s) {s : Finset V}
    (hs : s ∈ (starAt A x T).support) : (s ∈ T.support ∧ ¬A ⊆ s) ∨
      ∃ u ∈ T.support, A ⊆ u ∧ ∃ v ∈ A, s = insert x (u.erase v) := by
  by_contra! h
  refine Finsupp.mem_support_iff.1 hs ?_
  rw [← sum_support T, map_sum, Finsupp.finsetSum_apply]
  refine sum_eq_zero fun u hu => ?_
  rw [starAt_simplex (hx u hu)]
  split_ifs with hu'
  · rw [Finsupp.finsetSum_apply]
    exact sum_eq_zero fun v hv => Finsupp.single_eq_of_ne (h.2 u hu hu' v hv)
  · refine Finsupp.single_eq_of_ne ?_
    rintro rfl
    exact hu' (h.1 hu)

/-- Simplices that do not contain `A` are kept. -/
theorem mem_support_starAt_of_not_subset (hx : ∀ s ∈ T.support, x ∉ s) {s : Finset V}
    (hs : s ∈ T.support) (hA : ¬A ⊆ s) : s ∈ (starAt A x T).support := by
  have h : starAt A x T s = 1 := by
    rw [← sum_support T, map_sum, Finsupp.finsetSum_apply,
      sum_eq_single_of_mem s hs fun u hu hus => ?_, starAt_simplex (hx s hs), if_neg hA,
      Finsupp.single_eq_same]
    rw [starAt_simplex (hx u hu)]
    split_ifs with hu'
    · rw [Finsupp.finsetSum_apply]
      exact sum_eq_zero fun v _ => Finsupp.single_eq_of_ne fun h =>
        hx s hs (h.symm ▸ mem_insert_self x _)
    · exact Finsupp.single_eq_of_ne hus.symm
  exact Finsupp.mem_support_iff.2 (h ▸ one_ne_zero)

/-- The joins of `x` with the faces opposite to the vertices of `A` are new simplices. -/
theorem insert_mem_support_starAt (hx : ∀ s ∈ T.support, x ∉ s) {s : Finset V}
    (hs : s ∈ T.support) (hA : A ⊆ s) {v : V} (hv : v ∈ A) :
    insert x (s.erase v) ∈ (starAt A x T).support := by
  have key : ∀ u ∈ T.support, A ⊆ u → ∀ w ∈ A, insert x (s.erase v) = insert x (u.erase w) →
      u = s ∧ w = v := fun u hu hu' w hw h => by
    have h₁ : s.erase v = u.erase w := by
      have := congrArg (fun r => r.erase x) h
      simpa only [erase_insert fun h' => hx s hs (mem_of_mem_erase h'),
        erase_insert fun h' => hx u hu (mem_of_mem_erase h')] using this
    have h₂ : w = v := by
      by_contra h'
      exact notMem_erase v s (h₁ ▸ mem_erase.2 ⟨Ne.symm h', hu' hv⟩)
    exact ⟨by rw [← insert_erase (hu' hw), ← h₁, h₂, insert_erase (hA hv)], h₂⟩
  have h : starAt A x T (insert x (s.erase v)) = 1 := by
    rw [← sum_support T, map_sum, Finsupp.finsetSum_apply,
      sum_eq_single_of_mem s hs fun u hu hus => ?_, starAt_simplex (hx s hs), if_pos hA,
      Finsupp.finsetSum_apply, sum_eq_single_of_mem v hv fun w hw hwv =>
        Finsupp.single_eq_of_ne fun h => hwv (key s hs hA w hw h).2, Finsupp.single_eq_same]
    rw [starAt_simplex (hx u hu)]
    split_ifs with hu'
    · rw [Finsupp.finsetSum_apply]
      exact sum_eq_zero fun w hw => Finsupp.single_eq_of_ne fun h => hus (key u hu hu' w hw h).1
    · exact Finsupp.single_eq_of_ne fun h => hx u hu (h ▸ mem_insert_self x _)
  exact Finsupp.mem_support_iff.2 (h ▸ one_ne_zero)

end

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The point `x` lies inside the simplex `A`. -/
def IsInner (A : Finset E) (x : E) : Prop :=
  ∃ a : E → ℝ, (∀ v ∈ A, 0 < a v) ∧ ∑ v ∈ A, a v = 1 ∧ ∑ v ∈ A, a v • v = x

/-- The complex `T'` is `T` with the simplex `A`, which is not in the boundary, starred at a new
vertex `x` inside it.  No new vertex lies in the set `Z`. -/
def IsStarring (Z : Set E) (T T' : Chain E) : Prop :=
  ∃ A x, IsInner A x ∧ x ∉ Z ∧ (∃ F ∈ T.support, A ⊆ F) ∧ (∀ F ∈ T.support, x ∉ F) ∧
    link A (bd T) = 0 ∧ T' = starAt A x T

/-- Complexes joined by starrings of inner simplices outside `Z` and their inverses. -/
abbrev Stellar (Z : Set E) : Chain E → Chain E → Prop := Relation.EqvGen (IsStarring Z)

variable {Z : Set E} {T T' : Chain E}

/-- Weights on the simplices of a starred complex are weights on those of the complex, when the
weight of the new vertex is spread over the starred simplex. -/
theorem IsStarring.exists_bijOn (h : IsStarring Z T T') : ∃ f : (E →₀ ℝ) → (E →₀ ℝ),
    Set.BijOn f (weights T') (weights T) ∧ ∀ y, point (f y) = point y := by
  obtain ⟨A, x, ⟨a, ha, ha₁, hax⟩, -, ⟨F₀, hF₀, hAF₀⟩, hx, -, rfl⟩ := h
  have hxA : x ∉ A := fun h => hx F₀ hF₀ (hAF₀ h)
  set u := weigh A a - Finsupp.single x 1 with hu
  let f : (E →₀ ℝ) → (E →₀ ℝ) := fun y => y + y x • u
  have hux : u x = -1 := by
    rw [hu, Finsupp.sub_apply, weigh_apply_of_notMem a hxA, Finsupp.single_eq_same, zero_sub]
  have huA : ∀ v ∈ A, u v = a v := fun v hv => by
    rw [hu, Finsupp.sub_apply, weigh_apply_of_mem a hv,
      Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hv hxA), sub_zero]
  have hu₀ : ∀ v ∉ A, v ≠ x → u v = 0 := fun v hv hvx => by
    rw [hu, Finsupp.sub_apply, weigh_apply_of_notMem a hv, Finsupp.single_eq_of_ne hvx, sub_zero]
  have hpoint : ∀ y, point (f y) = point y := fun y => by
    have : point u = 0 := by
      rw [hu, map_sub, point_weigh, hax, point, Finsupp.linearCombination_single, one_smul, id_eq,
        sub_self]
    rw [map_add, map_smul, this, smul_zero, add_zero]
  have hmass : ∀ y, mass (f y) = mass y := fun y => by
    have : mass u = 0 := by
      rw [hu, map_sub, mass_weigh, ha₁, mass, Finsupp.linearCombination_single, one_smul, sub_self]
    rw [map_add, map_smul, this, smul_zero, add_zero]
  have hf : ∀ y, y x = 0 → f y = y := fun y h => by
    change y + y x • u = y
    rw [h, zero_smul, add_zero]
  have hfA : ∀ y, ∀ v ∈ A, f y v = y v + y x * a v := fun y v hv => by
    change (y + y x • u) v = _
    rw [Finsupp.add_apply, Finsupp.smul_apply, huA v hv, smul_eq_mul]
  have hfx : ∀ y, f y x = 0 := fun y => by
    change (y + y x • u) x = _
    rw [Finsupp.add_apply, Finsupp.smul_apply, hux, smul_eq_mul, mul_neg_one, add_neg_cancel]
  have hf₀ : ∀ y, ∀ v ∉ A, v ≠ x → f y v = y v := fun y v hv hvx => by
    change (y + y x • u) v = _
    rw [Finsupp.add_apply, Finsupp.smul_apply, hu₀ v hv hvx, smul_zero, add_zero]
  have hF : ∀ y : E →₀ ℝ, ∀ F ∈ T.support, y.support ⊆ F → y x = 0 := fun y F hF h =>
    Finsupp.notMem_support_iff.1 fun h' => hx F hF (h h')
  refine ⟨f, ⟨fun y hy => ?_, fun y hy z hz hyz => ?_, fun w hw => ?_⟩, hpoint⟩
  · obtain ⟨h₀, h₁, F', hF', hyF⟩ := hy
    rcases mem_support_starAt hx hF' with ⟨hF'T, -⟩ | ⟨F, hFT, hAF, v, hv, rfl⟩
    · rw [hf y (hF y F' hF'T hyF)]
      exact ⟨h₀, h₁, F', hF'T, hyF⟩
    · refine ⟨fun w => ?_, (hmass y).trans h₁, F, hFT, fun w hw => ?_⟩
      · by_cases hw : w ∈ A
        · rw [hfA y w hw]
          exact add_nonneg (h₀ w) (mul_nonneg (h₀ x) (ha w hw).le)
        · by_cases hwx : w = x
          · rw [hwx, hfx]
          · rw [hf₀ y w hw hwx]
            exact h₀ w
      · by_cases hwA : w ∈ A
        · exact hAF hwA
        · have hwx : w ≠ x := fun h => Finsupp.mem_support_iff.1 hw (h ▸ hfx y)
          have h := hyF (Finsupp.mem_support_iff.2 (hf₀ y w hwA hwx ▸ Finsupp.mem_support_iff.1 hw))
          exact mem_of_mem_erase ((mem_insert.1 h).resolve_left hwx)
  · have key : ∀ y ∈ weights (starAt A x T), ∀ z ∈ weights (starAt A x T), f y = f z →
        z x ≤ y x := fun y hy z hz hyz => by
      by_contra! hlt
      obtain ⟨-, -, F', hF', hyF⟩ := hy
      have hAF' : A ⊆ F' := fun v hv => hyF <| Finsupp.mem_support_iff.2 <| ne_of_gt <| by
        have h := congrArg (fun g => g v) hyz
        simp only [hfA _ v hv] at h
        have h₁ : y v = z v + (z x - y x) * a v := by linarith
        rw [h₁]
        exact add_pos_of_nonneg_of_pos (hz.1 v) (mul_pos (sub_pos.2 hlt) (ha v hv))
      rcases mem_support_starAt hx hF' with ⟨-, h⟩ | ⟨F, -, -, v, hv, rfl⟩
      · exact h hAF'
      · exact notMem_erase v F
          ((mem_insert.1 (hAF' hv)).resolve_left (ne_of_mem_of_not_mem hv hxA))
    have h : y x = z x := (key z hz y hy hyz.symm).antisymm (key y hy z hz hyz)
    change y + y x • u = z + z x • u at hyz
    rwa [h, add_left_inj] at hyz
  · obtain ⟨h₀, h₁, F, hFT, hwF⟩ := hw
    have hwx := hF w F hFT hwF
    by_cases hAF : A ⊆ F
    · have hA : A.Nonempty := nonempty_iff_ne_empty.2 fun h => by simp [h] at ha₁
      obtain ⟨v₀, hv₀, hmin⟩ := exists_min_image A (fun v => w v / a v) hA
      set t := w v₀ / a v₀ with ht
      have ht₀ : 0 ≤ t := div_nonneg (h₀ v₀) (ha v₀ hv₀).le
      have hyx : (w - t • u) x = t := by
        rw [Finsupp.sub_apply, Finsupp.smul_apply, hux, hwx, smul_eq_mul, mul_neg_one, zero_sub,
          neg_neg]
      have hfw : f (w - t • u) = w := by
        change w - t • u + (w - t • u) x • u = w
        rw [hyx, sub_add_cancel]
      have hyA : ∀ v ∈ A, (w - t • u) v = w v - t * a v := fun v hv => by
        rw [Finsupp.sub_apply, Finsupp.smul_apply, huA v hv, smul_eq_mul]
      have hy₀ : ∀ v ∉ A, v ≠ x → (w - t • u) v = w v := fun v hv hvx => by
        rw [Finsupp.sub_apply, Finsupp.smul_apply, hu₀ v hv hvx, smul_zero, sub_zero]
      refine ⟨w - t • u, ⟨fun v => ?_, by rw [← hmass, hfw, h₁], insert x (F.erase v₀),
        insert_mem_support_starAt hx hFT hAF hv₀, fun v hv => ?_⟩, hfw⟩
      · by_cases hv : v ∈ A
        · rw [hyA v hv, sub_nonneg, ← le_div_iff₀ (ha v hv)]
          exact hmin v hv
        · by_cases hvx : v = x
          · rw [hvx, hyx]
            exact ht₀
          · rw [hy₀ v hv hvx]
            exact h₀ v
      · by_cases hvx : v = x
        · exact hvx ▸ mem_insert_self _ _
        refine mem_insert_of_mem (mem_erase.2 ?_)
        by_cases hvA : v ∈ A
        · refine ⟨fun h => Finsupp.mem_support_iff.1 hv ?_, hAF hvA⟩
          rw [h, hyA v₀ hv₀, ht, div_mul_cancel₀ _ (ha v₀ hv₀).ne', sub_self]
        · exact ⟨(ne_of_mem_of_not_mem hv₀ hvA).symm, hwF (Finsupp.mem_support_iff.2
            (hy₀ v hvA hvx ▸ Finsupp.mem_support_iff.1 hv))⟩
    · exact ⟨w, ⟨h₀, h₁, F, mem_support_starAt_of_not_subset hx hFT hAF, hwF⟩, hf w hwx⟩

/-- A starred complex is embedded exactly if the complex is. -/
theorem IsStarring.injOn_iff (h : IsStarring Z T T') :
    Set.InjOn point (weights T') ↔ Set.InjOn point (weights T) := by
  obtain ⟨f, hf, hp⟩ := h.exists_bijOn
  refine ⟨fun h y hy z hz hyz => ?_, fun h y hy z hz hyz => hf.injOn hy hz
    (h (hf.mapsTo hy) (hf.mapsTo hz) (by rw [hp, hp, hyz]))⟩
  obtain ⟨y, hy', rfl⟩ := hf.surjOn hy
  obtain ⟨z, hz', rfl⟩ := hf.surjOn hz
  rw [hp, hp] at hyz
  exact congrArg f (h hy' hz' hyz)

/-- A starred complex covers the same set. -/
theorem IsStarring.image_eq (h : IsStarring Z T T') :
    point '' weights T' = point '' weights T := by
  obtain ⟨f, hf, hp⟩ := h.exists_bijOn
  rw [← hf.image_eq, Set.image_image]
  simp only [hp]

theorem IsStarring.bd_eq (h : IsStarring Z T T') : bd T' = bd T := by
  obtain ⟨A, x, -, -, -, -, h, rfl⟩ := h
  rw [bd_starAt, starAt, LinearMap.add_apply, LinearMap.comp_apply, h, map_zero, add_zero,
    LinearMap.id_apply]

theorem Stellar.bd_eq {T T' : Chain E} (h : Stellar Z T T') : bd T' = bd T := by
  induction h with
  | rel _ _ h => exact h.bd_eq
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h'.trans h

theorem Stellar.injOn_iff {T T' : Chain E} (h : Stellar Z T T') :
    Set.InjOn point (weights T') ↔ Set.InjOn point (weights T) := by
  induction h with
  | rel _ _ h => exact h.injOn_iff
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h'.trans h

end

end DefectTQFT.Linear

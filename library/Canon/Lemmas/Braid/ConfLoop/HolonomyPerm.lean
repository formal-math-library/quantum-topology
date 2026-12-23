/-
The permutation of the holonomy of a path of configurations.
-/
import Canon.Lemmas.Braid.ConfLoop.Conjugacy
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.Geometric

/-!
# The permutation of the holonomy of a path of configurations

The holonomy of a path of configurations permutes the slots: its permutation carries the slot of
a point at the end of the path to the slot of the same point at the beginning
(`Braid.Holonomy.toPerm_eq`).

Two loops of configurations on the same points are slot conjugate (`Braid.SlotConj`) if their
holonomies are conjugate by a braid whose permutation matches the slots of the points at the
angle `0`.  If a loop of configurations is deformed, its holonomy is conjugated by a braid that
follows the points of the first configuration through the deformation: the holonomies of the two
ends of a homotopy are slot conjugate (`Braid.Holonomy.slotConj_of_family`); in particular the
holonomy stays in its conjugacy class (`Braid.Holonomy.isConj_of_family`).  The square of the
homotopy is cut into small squares on which all configurations have the same pattern, and the
composition rule on each small square shows that the holonomies of neighbouring rows are
conjugate by the braid between their first configurations; the proof does not analyse how the
word changes during the homotopy.
-/

namespace Braid

open Garside.Perm

variable {m : ℕ}

/-- The permutation of the quotient of the sorting braids before and after a permutation `v` of
the places, if the heights order strictly every pair of strands whose order is reversed by `v`:
it is the inverse of `v`. -/
theorem toPerm_sortBraid_mul_inv {α : Type*} [LinearOrder α] (ζ : Fin (m + 1) → α)
    (v : Equiv.Perm (Fin (m + 1))) (h : ∀ j k, j < k → v k < v j → ζ j ≠ ζ k) :
    BraidGroup.toPerm (m + 1) (sortBraid ζ * (sortBraid (ζ ∘ ⇑v⁻¹))⁻¹) = v⁻¹ := by
  induction hn : invCount v using Nat.strong_induction_on generalizing ζ v with
  | _ n ih =>
    by_cases hv : v = 1
    · subst hv
      simp
    · obtain ⟨i, hi⟩ := exists_descent_of_ne_one hv
      have hcount := invCount_mul_adjSwap_of_gt hi
      have hcomp : (ζ ∘ adjSwap i) ∘ ⇑(v * adjSwap i)⁻¹ = ζ ∘ ⇑v⁻¹ := by
        funext k
        simp [mul_inv_rev]
      have hrec := ih (invCount (v * adjSwap i)) (by omega) (ζ ∘ adjSwap i) (v * adjSwap i)
        (fun j k hjk hvjk => by
          have hne : ¬(j = i.castSucc ∧ k = i.succ) := by
            rintro ⟨rfl, rfl⟩
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, adjSwap_succ,
              adjSwap_castSucc] at hvjk
            exact lt_asymm hi hvjk
          exact h _ _ (adjSwap_lt_adjSwap hjk hne) hvjk) rfl
      rw [hcomp] at hrec
      have hσ : BraidGroup.toPerm (m + 1) (BraidGroup.σ (n := m + 1) i) = adjSwap i :=
        BraidGroup.toPerm_σ (n := m + 1) i
      rcases lt_or_gt_of_ne (h _ _ (Fin.castSucc_lt_succ (i := i)) hi) with h1 | h1
      · rw [sortBraid_eq_σ_mul ζ i h1, mul_assoc, map_mul, hrec, hσ, mul_inv_rev, adjSwap_inv,
          ← mul_assoc, adjSwap_mul_self, one_mul]
      · rw [sortBraid_eq_σ_inv_mul ζ i h1, mul_assoc, map_mul, hrec, map_inv, hσ, mul_inv_rev,
          adjSwap_inv, ← mul_assoc, adjSwap_mul_self, one_mul]

/-- **The permutation of the braid between two configurations.** For two configurations with
the same pattern, the permutation of the braid between them carries a slot of the second
configuration to the slot of the first configuration with the same point. -/
theorem toPerm_transport {r z r' z' : Fin (m + 1) → ℝ} (h : SamePattern r z r' z') :
    BraidGroup.toPerm (m + 1) (transport r z r' z') = (slotPerm r z)⁻¹ * slotPerm r' z' := by
  have hp : SamePattern r z r z := fun a b hab => by
    rcases h a b hab with h | h
    · exact Or.inl (mul_self_pos.2 fun h0 => by rw [h0] at h; simp at h)
    · exact Or.inr (mul_self_pos.2 fun h0 => by rw [h0] at h; simp at h)
  have hp' : SamePattern r' z' r' z' := fun a b hab => by
    rcases h a b hab with h | h
    · exact Or.inl (mul_self_pos.2 fun h0 => by rw [h0] at h; simp at h)
    · exact Or.inr (mul_self_pos.2 fun h0 => by rw [h0] at h; simp at h)
  have hz : z ∘ ⇑(slotPerm r' z') =
      (z ∘ ⇑(slotPerm r z)) ∘ ⇑((slotPerm r' z')⁻¹ * slotPerm r z)⁻¹ := by
    funext k
    simp [mul_inv_rev]
  rw [transport, hz, toPerm_sortBraid_mul_inv, mul_inv_rev, inv_inv]
  intro j k hjk hvjk h0
  have h1 : (slotPerm r z)⁻¹ (slotPerm r z j) < (slotPerm r z)⁻¹ (slotPerm r z k) := by
    simpa using hjk
  have h2 : (slotPerm r' z')⁻¹ (slotPerm r z k) < (slotPerm r' z')⁻¹ (slotPerm r z j) := by
    simpa using hvjk
  have h3 := h.height_of_inverted hp hp' h1 h2
  simp only [Function.comp_apply] at h0
  rw [h0, sub_self, zero_mul] at h3
  exact lt_irrefl _ h3

/-- **The permutation of a holonomy.** The permutation of the holonomy of a path of
configurations carries a slot of the last configuration to the slot of the first configuration
with the same point. -/
theorem Holonomy.toPerm_eq {r z : Fin (m + 1) → ℝ → ℝ} {α β : ℝ} {g : BraidGroup (m + 1)}
    (h : Holonomy r z α β g) :
    BraidGroup.toPerm (m + 1) g = (slotPerm (fun a => r a α) fun a => z a α)⁻¹ *
      slotPerm (fun a => r a β) fun a => z a β := by
  induction h with
  | @piece α β hαβ hp =>
    exact toPerm_transport (hp α ⟨le_rfl, hαβ⟩ β ⟨hαβ, le_rfl⟩)
  | trans _ _ ih ih' =>
    rw [map_mul, ih, ih', mul_assoc, mul_inv_cancel_left]

/-! ### Slot conjugacy -/

/-- The holonomies `g`, `g₁` of two loops of configurations on the same points are slot
conjugate: `g₁` is the conjugate of `g` by a braid whose permutation sends the slot of every
point in the second loop, at the angle `0`, to its slot in the first loop. -/
def SlotConj (r z r₁ z₁ : Fin (m + 1) → ℝ → ℝ) (g g₁ : BraidGroup (m + 1)) : Prop :=
  ∃ c : BraidGroup (m + 1), g₁ = c⁻¹ * g * c ∧
    BraidGroup.toPerm (m + 1) c =
      (slotPerm (fun a => r a 0) (fun a => z a 0))⁻¹ *
        slotPerm (fun a => r₁ a 0) (fun a => z₁ a 0)

namespace SlotConj

variable {r z r₁ z₁ r₂ z₂ : Fin (m + 1) → ℝ → ℝ} {g g₁ g₂ : BraidGroup (m + 1)}

/-- Slot conjugate braids are conjugate. -/
theorem isConj (h : SlotConj r z r₁ z₁ g g₁) : IsConj g g₁ := by
  obtain ⟨c, hc, -⟩ := h
  rw [isConj_iff]
  exact ⟨c⁻¹, by rw [hc, inv_inv]⟩

/-- Two loops with the same configuration at the angle `0` and the same holonomy are slot
conjugate. -/
theorem of_eq (hr : ∀ a, r₁ a 0 = r a 0) (hz : ∀ a, z₁ a 0 = z a 0) (g : BraidGroup (m + 1)) :
    SlotConj r z r₁ z₁ g g := by
  refine ⟨1, by simp, ?_⟩
  rw [map_one, funext hr, funext hz, inv_mul_cancel]

/-- A holonomy is slot conjugate to itself. -/
theorem refl (r z : Fin (m + 1) → ℝ → ℝ) (g : BraidGroup (m + 1)) : SlotConj r z r z g g :=
  of_eq (fun _ => rfl) (fun _ => rfl) g

/-- Slot conjugacy is symmetric. -/
theorem symm (h : SlotConj r z r₁ z₁ g g₁) : SlotConj r₁ z₁ r z g₁ g := by
  obtain ⟨c, hc, hperm⟩ := h
  refine ⟨c⁻¹, ?_, ?_⟩
  · rw [hc]
    group
  · rw [map_inv, hperm, mul_inv_rev, inv_inv]

/-- Slot conjugacy is transitive. -/
theorem trans (h : SlotConj r z r₁ z₁ g g₁) (h' : SlotConj r₁ z₁ r₂ z₂ g₁ g₂) :
    SlotConj r z r₂ z₂ g g₂ := by
  obtain ⟨c, hc, hperm⟩ := h
  obtain ⟨c', hc', hperm'⟩ := h'
  refine ⟨c * c', ?_, ?_⟩
  · rw [hc', hc]
    group
  · rw [map_mul, hperm, hperm', mul_assoc, mul_inv_cancel_left]

end SlotConj

/-- **The holonomies of the two ends of a homotopy are slot conjugate.** Let `R`, `Z` be a
continuous family of paths of configurations of distinct points, parametrised by the unit
interval, each of which ends at the configuration at which it starts, renumbered by a fixed
permutation `π`. Then the holonomy over a full turn of the last path is the conjugate
`c⁻¹ * g * c` of the holonomy `g` of the first path by a braid `c` whose permutation carries the
slot of a point in the first configuration of the last path to the slot of the same point in the
first configuration of the first path. -/
theorem Holonomy.slotConj_of_family {R Z : ℝ → Fin (m + 1) → ℝ → ℝ}
    {π : Equiv.Perm (Fin (m + 1))}
    (hR : ∀ a, Continuous fun p : ℝ × ℝ => R p.1 a p.2)
    (hZ : ∀ a, Continuous fun p : ℝ × ℝ => Z p.1 a p.2)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ a b, a ≠ b →
      R u a θ ≠ R u b θ ∨ Z u a θ ≠ Z u b θ)
    (hπR : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ a, R u a (2 * Real.pi) = R u (π a) 0)
    (hπZ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ a, Z u a (2 * Real.pi) = Z u (π a) 0)
    {g g' : BraidGroup (m + 1)} (hg : Holonomy (R 0) (Z 0) 0 (2 * Real.pi) g)
    (hg' : Holonomy (R 1) (Z 1) 0 (2 * Real.pi) g') : SlotConj (R 0) (Z 0) (R 1) (Z 1) g g' := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨δ, hδ, hpat⟩ := exists_pos_samePattern hR hZ hinj
  -- the mesh of the grid
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * Real.pi + 1) / δ)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hnδ : (2 * Real.pi + 1) / n < δ := by
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hstep1 : (1 : ℝ) / n < δ := by
    refine lt_of_le_of_lt ?_ hnδ
    gcongr
    linarith
  have hstep2 : 2 * Real.pi / n < δ := by
    refine lt_of_le_of_lt ?_ hnδ
    gcongr
    linarith
  -- the points of the grid
  set U : ℕ → ℝ := fun j => (j : ℝ) / n with hU
  set Θ : ℕ → ℝ := fun i => 2 * Real.pi * i / n with hΘ
  have hUmem : ∀ j, j ≤ n → U j ∈ Set.Icc (0 : ℝ) 1 := fun j hj => by
    have : (j : ℝ) ≤ n := Nat.cast_le.2 hj
    exact ⟨by positivity, by rw [hU]; simp only; rw [div_le_one hn0]; exact this⟩
  have hΘmem : ∀ i, i ≤ n → Θ i ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := fun i hi => by
    have : (i : ℝ) ≤ n := Nat.cast_le.2 hi
    refine ⟨by positivity, ?_⟩
    rw [hΘ]
    simp only
    rw [div_le_iff₀ hn0]
    nlinarith
  have hUsucc : ∀ j, U (j + 1) - U j = 1 / n := fun j => by
    rw [hU]
    simp only
    push_cast
    ring
  have hΘsucc : ∀ i, Θ (i + 1) - Θ i = 2 * Real.pi / n := fun i => by
    rw [hΘ]
    simp only
    push_cast
    ring
  have hΘ0 : Θ 0 = 0 := by simp [hΘ]
  have hΘn : Θ n = 2 * Real.pi := by
    rw [hΘ]
    simp only
    field_simp
  have hU0 : U 0 = 0 := by simp [hU]
  have hUn : U n = 1 := by
    rw [hU]
    simp only
    exact div_self hn0.ne'
  -- the configurations of the grid and their patterns
  have hcell : ∀ j j' i i', j ≤ n → j' ≤ n → i ≤ n → i' ≤ n → |U j - U j'| < δ →
      |Θ i - Θ i'| < δ →
      SamePattern (fun a => R (U j) a (Θ i)) (fun a => Z (U j) a (Θ i))
        (fun a => R (U j') a (Θ i')) (fun a => Z (U j') a (Θ i')) :=
    fun j j' i i' hj hj' hi hi' h1 h2 =>
      hpat _ (hUmem j hj) _ (hUmem j' hj') _ (hΘmem i hi) _ (hΘmem i' hi') h1 h2
  have hself : ∀ j i, j ≤ n → i ≤ n →
      SamePattern (fun a => R (U j) a (Θ i)) (fun a => Z (U j) a (Θ i))
        (fun a => R (U j) a (Θ i)) (fun a => Z (U j) a (Θ i)) :=
    fun j i hj hi => hcell j j i i hj hj hi hi (by simpa using hδ) (by simpa using hδ)
  have hrowpat : ∀ j i, j ≤ n → i < n → PatternOn (R (U j)) (Z (U j)) (Θ i) (Θ (i + 1)) := by
    intro j i hj hi θ hθ θ' hθ'
    have h1 := (hΘmem i hi.le).1
    have h2 := (hΘmem (i + 1) hi).2
    refine hpat _ (hUmem j hj) _ (hUmem j hj) θ ⟨h1.trans hθ.1, hθ.2.trans h2⟩ θ'
      ⟨h1.trans hθ'.1, hθ'.2.trans h2⟩ (by simpa using hδ) ?_
    have h3 := hΘsucc i
    rw [abs_lt]
    constructor <;> linarith [hθ.1, hθ.2, hθ'.1, hθ'.2]
  -- neighbouring rows have conjugate holonomies
  set W : ℕ → BraidGroup (m + 1) := fun j =>
    transport (fun a => R (U j) a 0) (fun a => Z (U j) a 0)
      (fun a => R (U (j + 1)) a 0) (fun a => Z (U (j + 1)) a 0) with hW
  have hrow : ∀ j, j < n → ∃ a b, Holonomy (R (U j)) (Z (U j)) 0 (2 * Real.pi) a ∧
      Holonomy (R (U (j + 1))) (Z (U (j + 1))) 0 (2 * Real.pi) b ∧ b = (W j)⁻¹ * a * W j := by
    intro j hj
    set V : ℕ → BraidGroup (m + 1) := fun i =>
      transport (fun a => R (U j) a (Θ i)) (fun a => Z (U j) a (Θ i))
        (fun a => R (U (j + 1)) a (Θ i)) (fun a => Z (U (j + 1)) a (Θ i)) with hV
    have hUd : |U j - U (j + 1)| < δ := by
      rw [abs_sub_comm, hUsucc, abs_of_pos (by positivity)]
      exact hstep1
    have hΘd : ∀ i, |Θ i - Θ (i + 1)| < δ := fun i => by
      rw [abs_sub_comm, hΘsucc, abs_of_pos (by positivity)]
      exact hstep2
    have h0 : ∀ x : ℝ, |x - x| < δ := fun x => by simpa using hδ
    have key : ∀ i, i ≤ n → ∃ a b, Holonomy (R (U j)) (Z (U j)) 0 (Θ i) a ∧
        Holonomy (R (U (j + 1))) (Z (U (j + 1))) 0 (Θ i) b ∧ a * V i = V 0 * b := by
      intro i
      induction i with
      | zero =>
        intro _
        have hpt : ∀ k, k ≤ n → PatternOn (R (U k)) (Z (U k)) 0 0 := fun k hk θ hθ θ' hθ' => by
          have e1 : θ = Θ 0 := by rw [hΘ0]; exact le_antisymm hθ.2 hθ.1
          have e2 : θ' = Θ 0 := by rw [hΘ0]; exact le_antisymm hθ'.2 hθ'.1
          rw [e1, e2]
          exact hself k 0 hk (Nat.zero_le n)
        rw [hΘ0]
        refine ⟨transportAt (R (U j)) (Z (U j)) 0 0,
          transportAt (R (U (j + 1))) (Z (U (j + 1))) 0 0,
          Holonomy.piece le_rfl (hpt j hj.le), Holonomy.piece le_rfl (hpt (j + 1) hj), ?_⟩
        simp [transportAt]
      | succ i ih =>
        intro hi
        have hi' : i < n := hi
        obtain ⟨a, b, ha, hb, hab⟩ := ih hi'.le
        have hle : Θ i ≤ Θ (i + 1) := by
          have := hΘsucc i
          have h3 : (0 : ℝ) < 2 * Real.pi / n := by positivity
          linarith
        refine ⟨_, _, ha.trans (Holonomy.piece hle (hrowpat j i hj.le hi')),
          hb.trans (Holonomy.piece hle (hrowpat (j + 1) i hj hi')), ?_⟩
        -- the two ways around a small square
        have c1 : transportAt (R (U j)) (Z (U j)) (Θ i) (Θ (i + 1)) * V (i + 1) =
            transport (fun a => R (U j) a (Θ i)) (fun a => Z (U j) a (Θ i))
              (fun a => R (U (j + 1)) a (Θ (i + 1))) (fun a => Z (U (j + 1)) a (Θ (i + 1))) :=
          transport_mul_transport (hcell j j i (i + 1) hj.le hj.le hi'.le hi (h0 _) (hΘd i))
            (hcell j (j + 1) (i + 1) (i + 1) hj.le hj hi hi hUd (h0 _))
            (hcell j (j + 1) i (i + 1) hj.le hj hi'.le hi hUd (hΘd i))
        have c2 : V i * transportAt (R (U (j + 1))) (Z (U (j + 1))) (Θ i) (Θ (i + 1)) =
            transport (fun a => R (U j) a (Θ i)) (fun a => Z (U j) a (Θ i))
              (fun a => R (U (j + 1)) a (Θ (i + 1))) (fun a => Z (U (j + 1)) a (Θ (i + 1))) :=
          transport_mul_transport (hcell j (j + 1) i i hj.le hj hi'.le hi'.le hUd (h0 _))
            (hcell (j + 1) (j + 1) i (i + 1) hj hj hi'.le hi (h0 _) (hΘd i))
            (hcell j (j + 1) i (i + 1) hj.le hj hi'.le hi hUd (hΘd i))
        rw [mul_assoc, c1, ← c2, ← mul_assoc, hab, mul_assoc]
    obtain ⟨a, b, ha, hb, hab⟩ := key n le_rfl
    rw [hΘn] at ha hb
    refine ⟨a, b, ha, hb, ?_⟩
    -- after a full turn the configurations are renumbered by `π`
    have hVn : V n = V 0 := by
      have e1 : ∀ k, k ≤ n → (fun a => R (U k) a (Θ n)) = (fun a => R (U k) a (Θ 0)) ∘ π :=
        fun k hk => by
          funext a
          rw [hΘn, hΘ0]
          exact hπR _ (hUmem k hk) a
      have e2 : ∀ k, k ≤ n → (fun a => Z (U k) a (Θ n)) = (fun a => Z (U k) a (Θ 0)) ∘ π :=
        fun k hk => by
          funext a
          rw [hΘn, hΘ0]
          exact hπZ _ (hUmem k hk) a
      rw [hV]
      simp only
      rw [e1 j hj.le, e2 j hj.le, e1 (j + 1) hj, e2 (j + 1) hj]
      exact transport_relabel (hself j 0 hj.le (Nat.zero_le n)) (hself (j + 1) 0 hj (Nat.zero_le n))
        π
    rw [hVn] at hab
    have hV0 : V 0 = W j := by
      rw [hV, hW]
      simp only
      rw [hΘ0]
    rw [hV0] at hab
    rw [mul_assoc, hab, inv_mul_cancel_left]
  -- the permutations of the braids between the first configurations of neighbouring rows
  have hWperm : ∀ j, j < n → BraidGroup.toPerm (m + 1) (W j) =
      (slotPerm (fun a => R (U j) a 0) fun a => Z (U j) a 0)⁻¹ *
        slotPerm (fun a => R (U (j + 1)) a 0) fun a => Z (U (j + 1)) a 0 := by
    intro j hj
    have h1 := hcell j (j + 1) 0 0 hj.le hj (Nat.zero_le n) (Nat.zero_le n)
      (by rw [abs_sub_comm, hUsucc, abs_of_pos (by positivity)]; exact hstep1)
      (by simpa using hδ)
    rw [hΘ0] at h1
    exact toPerm_transport h1
  -- chain the rows
  have hchain : ∀ j, j ≤ n → ∀ c', Holonomy (R (U j)) (Z (U j)) 0 (2 * Real.pi) c' →
      ∃ c : BraidGroup (m + 1), c' = c⁻¹ * g * c ∧
        BraidGroup.toPerm (m + 1) c = (slotPerm (fun a => R 0 a 0) fun a => Z 0 a 0)⁻¹ *
          slotPerm (fun a => R (U j) a 0) fun a => Z (U j) a 0 := by
    intro j
    induction j with
    | zero =>
      intro _ c' hc'
      rw [hU0] at hc' ⊢
      refine ⟨1, ?_, ?_⟩
      · rw [hg.unique hc']
        simp
      · rw [map_one, inv_mul_cancel]
    | succ j ih =>
      intro hj c' hc'
      obtain ⟨a, b, ha, hb, hab⟩ := hrow j hj
      obtain ⟨c, hc, hcperm⟩ := ih (Nat.le_of_lt hj) a ha
      refine ⟨c * W j, ?_, ?_⟩
      · rw [hc'.unique hb, hab, hc]
        group
      · rw [map_mul, hcperm, hWperm j hj, mul_assoc, mul_inv_cancel_left]
  have hfinal := hchain n le_rfl g' (by rw [hUn]; exact hg')
  rw [hUn] at hfinal
  exact hfinal

/-- **The holonomies of the two ends of a homotopy are conjugate.** Let `R`, `Z` be a continuous
family of paths of configurations of distinct points, parametrised by the unit interval, each of
which ends at the configuration at which it starts, renumbered by a fixed permutation `π`. Then
the holonomies over a full turn of the first and of the last path are conjugate. -/
theorem Holonomy.isConj_of_family {R Z : ℝ → Fin (m + 1) → ℝ → ℝ}
    {π : Equiv.Perm (Fin (m + 1))}
    (hR : ∀ a, Continuous fun p : ℝ × ℝ => R p.1 a p.2)
    (hZ : ∀ a, Continuous fun p : ℝ × ℝ => Z p.1 a p.2)
    (hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), ∀ a b, a ≠ b →
      R u a θ ≠ R u b θ ∨ Z u a θ ≠ Z u b θ)
    (hπR : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ a, R u a (2 * Real.pi) = R u (π a) 0)
    (hπZ : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ a, Z u a (2 * Real.pi) = Z u (π a) 0)
    {g g' : BraidGroup (m + 1)} (hg : Holonomy (R 0) (Z 0) 0 (2 * Real.pi) g)
    (hg' : Holonomy (R 1) (Z 1) 0 (2 * Real.pi) g') : IsConj g g' :=
  (Holonomy.slotConj_of_family hR hZ hinj hπR hπZ hg hg').isConj

end Braid

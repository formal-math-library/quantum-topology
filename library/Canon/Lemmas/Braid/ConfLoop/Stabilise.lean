import Canon.Lemmas.Braid.ConfLoop.CarrierHolonomy
import Mathlib.Tactic.Group

/-!
# Innermost strands and the exchange normal form of a stabilisation

The holonomy of a path of configurations of `m + 2` points of the half-plane in which one point
stays nearer to the axis than all the others is the image, under the inclusion of the braid group
on `m + 1` strands, of the holonomy of the path of the other points. If the innermost point
changes once, from a point `B` to a point `A`, the holonomy contains the last generator or its
inverse once, and the braid is a stabilisation of the braid of the path in which the two points
are merged into one. These are the statements about braids behind the geometric proof of
Markov's theorem.

* `Braid.extLast v` is the permutation of `m + 2` places that acts by `v` on the first `m + 1`
  places and fixes the last one; its permutation braid is the image of the permutation braid of
  `v` (`Braid.permBraid_extLast`), and so the sorting braid of heights whose last entry is the
  lowest comes from one strand less (`Braid.sortBraid_eq_inclSucc`).
* If the last point is in the last slot of two configurations with the same pattern, the braid
  between them is the image of the braid between the configurations without the last point
  (`Braid.transport_eq_inclSucc_of_last`); along a path this gives
  `Braid.Holonomy.exists_inclSucc_of_last` and, for any numbering of the points,
  `Braid.Holonomy.exists_inclSucc_of_innermost`.
* `Braid.Holonomy.exists_of_samePattern` and `Braid.Holonomy.exists_of_patternOn` compare the
  holonomies of two paths whose configurations have the same pattern at neighbouring angles:
  they differ by the braids between the two paths at the two ends. In particular a strictly
  innermost strand can be moved freely (`Braid.Holonomy.congr_of_innermost`).
* `Braid.transport_of_exchange` computes the braid of the exchange of the two innermost points,
  and `Braid.Holonomy.exists_of_pair` the holonomy of a path along which the two innermost
  points exchange their places.
* `Braid.Holonomy.exists_eq_of_exchange` is the exchange normal form: the braid of the path with
  the two strands is a product of two braids on one strand less with the last generator or its
  inverse between them, and the braid of the path with the merged strand is the product of these
  two braids.
* `Braid.Holonomy.comp_const_sub` is time reversal: a path read backwards has the inverse
  holonomy.
-/

namespace Braid

open Garside.Perm Set

variable {m : ℕ}

/-! ### Permutations that fix the last place -/

/-- The permutation of `m + 2` places that permutes the first `m + 1` places by `v` and fixes
the last place. -/
def extLast (v : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin (m + 2)) where
  toFun := Fin.lastCases (Fin.last (m + 1)) fun j => (v j).castSucc
  invFun := Fin.lastCases (Fin.last (m + 1)) fun j => (v.symm j).castSucc
  left_inv a := by
    induction a using Fin.lastCases with
    | last => simp
    | cast j => simp
  right_inv a := by
    induction a using Fin.lastCases with
    | last => simp
    | cast j => simp

@[simp]
theorem extLast_last (v : Equiv.Perm (Fin (m + 1))) :
    extLast v (Fin.last (m + 1)) = Fin.last (m + 1) := by
  simp [extLast]

@[simp]
theorem extLast_castSucc (v : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1)) :
    extLast v j.castSucc = (v j).castSucc := by
  simp [extLast]

theorem extLast_mul (u v : Equiv.Perm (Fin (m + 1))) :
    extLast (u * v) = extLast u * extLast v := by
  ext a
  induction a using Fin.lastCases with
  | last => simp
  | cast j => simp

@[simp]
theorem extLast_one : extLast (1 : Equiv.Perm (Fin (m + 1))) = 1 := by
  ext a
  induction a using Fin.lastCases with
  | last => simp
  | cast j => simp

theorem extLast_inv (v : Equiv.Perm (Fin (m + 1))) : extLast v⁻¹ = (extLast v)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← extLast_mul, inv_mul_cancel, extLast_one]

theorem extLast_adjSwap (i : Fin m) : extLast (adjSwap i) = adjSwap i.castSucc := by
  ext a
  induction a using Fin.lastCases with
  | last =>
    rw [extLast_last, adjSwap_val]
    have := i.isLt
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [if_neg (by omega), if_neg (by omega)]
  | cast j =>
    rw [extLast_castSucc, Fin.val_castSucc, adjSwap_val, adjSwap_val]
    simp

/-- The permutation braid of a permutation that fixes the last place comes from the braid group
on one strand less. -/
theorem permBraid_extLast (v : Equiv.Perm (Fin (m + 1))) :
    permBraid (fun i : Fin (m + 1) => BraidGroup.σ (n := m + 2) i) (extLast v) =
      BraidGroup.inclSucc (m + 1) (permBraid (fun i : Fin m => BraidGroup.σ (n := m + 1) i) v) := by
  induction hn : invCount v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hv : v = 1
    · subst hv
      rw [extLast_one, permBraid_one (braidRel_σ _), permBraid_one (braidRel_σ _), map_one]
    · obtain ⟨i, hi⟩ := exists_descent_of_ne_one hv
      have hcount := invCount_mul_adjSwap_of_gt hi
      have hrec := ih (invCount (v * adjSwap i)) (by omega) (v * adjSwap i) rfl
      have h1 : v * adjSwap i * adjSwap i = v := by rw [mul_assoc, adjSwap_mul_self, mul_one]
      have h2 : permBraid (fun i : Fin m => BraidGroup.σ (n := m + 1) i) v =
          permBraid (fun i : Fin m => BraidGroup.σ (n := m + 1) i) (v * adjSwap i) *
            BraidGroup.σ (n := m + 1) i := by
        conv_lhs => rw [← h1]
        rw [permBraid_mul (braidRel_σ m) (by rw [h1, invCount_adjSwap]; omega),
          permBraid_adjSwap (braidRel_σ m)]
      have hi' : extLast v i.castSucc.succ < extLast v i.castSucc.castSucc := by
        rw [← Fin.castSucc_succ, extLast_castSucc, extLast_castSucc, Fin.castSucc_lt_castSucc_iff]
        exact hi
      have hcount' := invCount_mul_adjSwap_of_gt hi'
      have h3 : extLast v * adjSwap i.castSucc * adjSwap i.castSucc = extLast v := by
        rw [mul_assoc, adjSwap_mul_self, mul_one]
      have h4 : permBraid (fun i : Fin (m + 1) => BraidGroup.σ (n := m + 2) i) (extLast v) =
          permBraid (fun i : Fin (m + 1) => BraidGroup.σ (n := m + 2) i)
              (extLast v * adjSwap i.castSucc) *
            BraidGroup.σ (n := m + 2) i.castSucc := by
        conv_lhs => rw [← h3]
        rw [permBraid_mul (braidRel_σ (m + 1)) (by rw [h3, invCount_adjSwap]; omega),
          permBraid_adjSwap (braidRel_σ (m + 1))]
      rw [h4, h2, map_mul, BraidGroup.inclSucc_σ_castSucc, ← hrec, extLast_mul, extLast_adjSwap]

/-- The permutation that sorts a tuple whose last entry is strictly the greatest fixes the last
place and sorts the other entries. -/
theorem sort_eq_extLast {α : Type*} [LinearOrder α] (f : Fin (m + 2) → α)
    (h : ∀ j : Fin (m + 1), f j.castSucc < f (Fin.last (m + 1))) :
    Tuple.sort f = extLast (Tuple.sort (f ∘ Fin.castSucc)) := by
  symm
  rw [Tuple.eq_sort_iff]
  refine ⟨fun a b hab => ?_, fun a b hab hf => ?_⟩
  · induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact le_rfl
      | cast j =>
        simp only [Function.comp_apply, extLast_castSucc, extLast_last]
        exact (h _).le
    | cast k =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last k))
      | cast j =>
        simp only [Function.comp_apply, extLast_castSucc]
        exact Tuple.monotone_sort (f ∘ Fin.castSucc) (Fin.castSucc_le_castSucc_iff.1 hab)
  · induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast j =>
        rw [extLast_castSucc, extLast_last] at hf
        exact absurd hf (h _).ne
    | cast k =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt.2 (Fin.le_last _))
      | cast j =>
        rw [extLast_castSucc, extLast_castSucc] at hf ⊢
        rw [Fin.castSucc_lt_castSucc_iff]
        exact (Tuple.eq_sort_iff.1 (rfl : Tuple.sort (f ∘ Fin.castSucc) = _)).2 j k
          (Fin.castSucc_lt_castSucc_iff.1 hab) hf

/-- The sorting braid of heights whose last entry is strictly the lowest comes from the braid
group on one strand less: it is the sorting braid of the other heights. -/
theorem sortBraid_eq_inclSucc {α : Type*} [LinearOrder α] (ζ : Fin (m + 2) → α)
    (h : ∀ j : Fin (m + 1), ζ (Fin.last (m + 1)) < ζ j.castSucc) :
    sortBraid ζ = BraidGroup.inclSucc (m + 1) (sortBraid (ζ ∘ Fin.castSucc)) := by
  unfold sortBraid
  rw [sort_eq_extLast (fun k => OrderDual.toDual (ζ k)) (fun j => by simpa using h j),
    permBraid_extLast]
  rfl

/-! ### Configurations with a point in the last slot -/

/-- A configuration that has the same pattern as another one consists of distinct points. -/
theorem SamePattern.left {r z r' z' : Fin (m + 1) → ℝ} (h : SamePattern r z r' z') :
    SamePattern r z r z := fun a b hab => by
  rcases h a b hab with h1 | h1
  · exact Or.inl (mul_self_pos.2 fun h0 => by rw [h0] at h1; simp at h1)
  · exact Or.inr (mul_self_pos.2 fun h0 => by rw [h0] at h1; simp at h1)

/-- A configuration that has the same pattern as another one consists of distinct points. -/
theorem SamePattern.right {r z r' z' : Fin (m + 1) → ℝ} (h : SamePattern r z r' z') :
    SamePattern r' z' r' z' :=
  h.symm.left

/-- If the last point of a configuration is in the last slot, the slots of the configuration are
those of the configuration without its last point, followed by the last point. -/
theorem slotPerm_eq_extLast {r z : Fin (m + 2) → ℝ}
    (h : ∀ j : Fin (m + 1), radialKey r z j.castSucc < radialKey r z (Fin.last (m + 1))) :
    slotPerm r z = extLast (slotPerm (r ∘ Fin.castSucc) (z ∘ Fin.castSucc)) :=
  sort_eq_extLast (radialKey r z) h

/-- **Removing a point in the last slot.** If the last point is in the last slot of two
configurations with the same pattern, the braid between them comes from the braid group on one
strand less: it is the braid between the two configurations without their last points. -/
theorem transport_eq_inclSucc_of_last {r z r' z' : Fin (m + 2) → ℝ}
    (h : SamePattern r z r' z')
    (hB : ∀ j : Fin (m + 1), radialKey r z j.castSucc < radialKey r z (Fin.last (m + 1)))
    (hB' : ∀ j : Fin (m + 1), radialKey r' z' j.castSucc < radialKey r' z' (Fin.last (m + 1))) :
    transport r z r' z' = BraidGroup.inclSucc (m + 1)
      (transport (r ∘ Fin.castSucc) (z ∘ Fin.castSucc) (r' ∘ Fin.castSucc)
        (z' ∘ Fin.castSucc)) := by
  have hp := h.left
  have hp' := h.right
  have hs := slotPerm_eq_extLast hB
  have hs' := slotPerm_eq_extLast hB'
  set s := slotPerm (r ∘ Fin.castSucc) (z ∘ Fin.castSucc) with hsdef
  set s' := slotPerm (r' ∘ Fin.castSucc) (z' ∘ Fin.castSucc) with hs'def
  obtain ⟨low, hlow⟩ : ∃ low : ℝ, ∀ a, low < z a := by
    obtain ⟨c, hc⟩ := (Set.finite_range z).bddBelow
    exact ⟨c - 1, fun a => lt_of_lt_of_le (sub_one_lt c) (hc (Set.mem_range_self a))⟩
  set v : Equiv.Perm (Fin (m + 2)) := extLast (s'⁻¹ * s) with hv
  have hvinv : v⁻¹ = extLast (s⁻¹ * s') := by
    rw [hv, ← extLast_inv, mul_inv_rev, inv_inv]
  set ζ₂ : Fin (m + 2) → ℝ := Function.update (z ∘ ⇑(extLast s)) (Fin.last (m + 1)) low with hζ₂
  have hζ₂c : ∀ j : Fin (m + 1), ζ₂ j.castSucc = z (s j).castSucc := by
    intro j
    rw [hζ₂, Function.update_of_ne (Fin.castSucc_lt_last j).ne, Function.comp_apply,
      extLast_castSucc]
  have hζ₂l : ζ₂ (Fin.last (m + 1)) = low := by rw [hζ₂, Function.update_self]
  have hcomp : (z ∘ ⇑(extLast s)) ∘ ⇑v⁻¹ = z ∘ ⇑(extLast s') := by
    funext k
    rw [hvinv]
    induction k using Fin.lastCases with
    | last => simp
    | cast j => simp
  have key := sortBraid_mul_inv_congr (z ∘ ⇑(extLast s)) ζ₂ v (fun j k hjk hvjk => by
    induction k using Fin.lastCases with
    | last =>
      rw [hv, extLast_last] at hvjk
      exact absurd hvjk (not_lt.2 (Fin.le_last _))
    | cast k =>
      induction j using Fin.lastCases with
      | last => exact absurd hjk (not_lt.2 (Fin.le_last _))
      | cast j =>
        have hjk' : j < k := Fin.castSucc_lt_castSucc_iff.1 hjk
        have hvjk' : s'⁻¹ (s k) < s'⁻¹ (s j) := by
          rw [hv, extLast_castSucc, extLast_castSucc, Fin.castSucc_lt_castSucc_iff] at hvjk
          simpa using hvjk
        have hab : (slotPerm r z)⁻¹ (s j).castSucc < (slotPerm r z)⁻¹ (s k).castSucc := by
          rw [hs, ← extLast_inv, extLast_castSucc, extLast_castSucc,
            Fin.castSucc_lt_castSucc_iff]
          simpa using hjk'
        have hba : (slotPerm r' z')⁻¹ (s k).castSucc < (slotPerm r' z')⁻¹ (s j).castSucc := by
          rw [hs', ← extLast_inv, extLast_castSucc, extLast_castSucc,
            Fin.castSucc_lt_castSucc_iff]
          exact hvjk'
        have h1 := h.height_of_inverted hp hp' hab hba
        rw [hζ₂c, hζ₂c]
        simp only [Function.comp_apply, extLast_castSucc]
        rcases lt_trichotomy (z (s j).castSucc) (z (s k).castSucc) with h2 | h2 | h2
        · exact Or.inl ⟨h2, h2⟩
        · rw [h2] at h1
          simp at h1
        · exact Or.inr ⟨h2, h2⟩)
  rw [hcomp] at key
  have hA : sortBraid ζ₂ = BraidGroup.inclSucc (m + 1) (sortBraid (ζ₂ ∘ Fin.castSucc)) :=
    sortBraid_eq_inclSucc ζ₂ (fun j => by rw [hζ₂l, hζ₂c]; exact hlow _)
  have hB2 : sortBraid (ζ₂ ∘ ⇑v⁻¹) =
      BraidGroup.inclSucc (m + 1) (sortBraid ((ζ₂ ∘ ⇑v⁻¹) ∘ Fin.castSucc)) :=
    sortBraid_eq_inclSucc _ (fun j => by
      rw [hvinv]
      simp only [Function.comp_apply, extLast_last, extLast_castSucc]
      rw [hζ₂l, hζ₂c]
      exact hlow _)
  have hC : ζ₂ ∘ Fin.castSucc = (z ∘ Fin.castSucc) ∘ ⇑s := by
    funext j
    simp only [Function.comp_apply]
    exact hζ₂c j
  have hD : (ζ₂ ∘ ⇑v⁻¹) ∘ Fin.castSucc = (z ∘ Fin.castSucc) ∘ ⇑s' := by
    funext j
    rw [hvinv]
    simp only [Function.comp_apply, extLast_castSucc]
    rw [hζ₂c]
    simp
  unfold transport
  rw [hs, hs', key, hA, hB2, hC, hD, map_mul, map_inv]

/-! ### Paths with a point in the last slot -/

/-- **Removing an innermost strand from a path.** If the last point of a path of configurations
is in the last slot over an interval of angles, the holonomy of the path over this interval comes
from the braid group on one strand less: it is the holonomy of the path without its last
point. -/
theorem Holonomy.exists_inclSucc_of_last {r z : Fin (m + 2) → ℝ → ℝ} {α β : ℝ}
    {g : BraidGroup (m + 2)} (h : Holonomy r z α β g)
    (hB : ∀ θ ∈ Icc α β, ∀ j : Fin (m + 1),
      radialKey (fun a => r a θ) (fun a => z a θ) j.castSucc <
        radialKey (fun a => r a θ) (fun a => z a θ) (Fin.last (m + 1))) :
    ∃ g₀ : BraidGroup (m + 1),
      Holonomy (fun j => r j.castSucc) (fun j => z j.castSucc) α β g₀ ∧
        g = BraidGroup.inclSucc (m + 1) g₀ := by
  induction h with
  | @piece α β hαβ hp =>
    have hp' : PatternOn (fun j : Fin (m + 1) => r j.castSucc) (fun j => z j.castSucc) α β :=
      fun θ hθ θ' hθ' a b hab =>
        hp θ hθ θ' hθ' a.castSucc b.castSucc (fun h0 => hab (Fin.castSucc_injective _ h0))
    exact ⟨_, Holonomy.piece hαβ hp',
      transport_eq_inclSucc_of_last (hp α ⟨le_rfl, hαβ⟩ β ⟨hαβ, le_rfl⟩)
        (hB α ⟨le_rfl, hαβ⟩) (hB β ⟨hαβ, le_rfl⟩)⟩
  | @trans α β γ g g' h h' ih ih' =>
    obtain ⟨g₁, h1, rfl⟩ := ih (fun θ hθ => hB θ ⟨hθ.1, hθ.2.trans h'.le⟩)
    obtain ⟨g₂, h2, rfl⟩ := ih' (fun θ hθ => hB θ ⟨h.le.trans hθ.1, hθ.2⟩)
    exact ⟨g₁ * g₂, h1.trans h2, (map_mul _ _ _).symm⟩

/-- An injective map from `m + 1` labels to `m + 2` labels that misses the label `B` extends to
a permutation of the `m + 2` labels that sends the last label to `B`. -/
theorem exists_perm_castSucc_last {B : Fin (m + 2)} {e : Fin (m + 1) → Fin (m + 2)}
    (he : Function.Injective e) (heB : ∀ j, e j ≠ B) :
    ∃ π : Equiv.Perm (Fin (m + 2)), (∀ j : Fin (m + 1), π j.castSucc = e j) ∧
      π (Fin.last (m + 1)) = B := by
  have hinj : Function.Injective (Fin.lastCases B e : Fin (m + 2) → Fin (m + 2)) := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast k =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact absurd hab.symm (heB k)
    | cast j =>
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact absurd hab (heB j)
      | cast k =>
        simp only [Fin.lastCases_castSucc] at hab
        rw [he hab]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), fun j => ?_, ?_⟩
  · simp
  · simp

/-- **Removing an innermost strand from a path**, for any numbering. If the point `B` of a path
of configurations is strictly nearer to the axis than all the other points over an interval of
angles, the holonomy of the path over this interval comes from the braid group on one strand
less: it is the holonomy of the path of the other points, numbered in any way `e`. -/
theorem Holonomy.exists_inclSucc_of_innermost {r z : Fin (m + 2) → ℝ → ℝ} {α β : ℝ}
    {g : BraidGroup (m + 2)} (h : Holonomy r z α β g) {B : Fin (m + 2)}
    {e : Fin (m + 1) → Fin (m + 2)} (he : Function.Injective e) (heB : ∀ j, e j ≠ B)
    (hB : ∀ θ ∈ Icc α β, ∀ a, a ≠ B → r B θ < r a θ) :
    ∃ g₀ : BraidGroup (m + 1),
      Holonomy (fun j => r (e j)) (fun j => z (e j)) α β g₀ ∧
        g = BraidGroup.inclSucc (m + 1) g₀ := by
  obtain ⟨π, hπ, hπB⟩ := exists_perm_castSucc_last he heB
  obtain ⟨g₀, h1, h2⟩ := (h.relabel π).exists_inclSucc_of_last (fun θ hθ j => by
    rw [radialKey_lt_iff]
    left
    rw [hπ, hπB]
    exact hB θ hθ (e j) (heB j))
  refine ⟨g₀, ?_, h2⟩
  simpa only [hπ] using h1

/-! ### Comparing two paths -/

/-- **Comparing the holonomies of two paths.** Let two paths of configurations be such that,
whenever two configurations of the first path have the same pattern, the first of them has the
same pattern as the configuration of the second path at the second angle, and the two
corresponding configurations of the second path have the same pattern. Then the second path has
a holonomy, and the holonomy of the first path is obtained from it by multiplying with the braids
between the two paths at the two ends. -/
theorem Holonomy.exists_of_samePattern {r z r₁ z₁ : Fin (m + 1) → ℝ → ℝ} {α β : ℝ}
    {g : BraidGroup (m + 1)} (h : Holonomy r z α β g)
    (hpat : ∀ θ ∈ Icc α β, ∀ θ' ∈ Icc α β,
      SamePattern (fun a => r a θ) (fun a => z a θ) (fun a => r a θ') (fun a => z a θ') →
        SamePattern (fun a => r a θ) (fun a => z a θ) (fun a => r₁ a θ') (fun a => z₁ a θ') ∧
        SamePattern (fun a => r₁ a θ) (fun a => z₁ a θ) (fun a => r₁ a θ')
          (fun a => z₁ a θ')) :
    ∃ g₁ : BraidGroup (m + 1), Holonomy r₁ z₁ α β g₁ ∧
      g = transport (fun a => r a α) (fun a => z a α) (fun a => r₁ a α) (fun a => z₁ a α) * g₁ *
        transport (fun a => r₁ a β) (fun a => z₁ a β) (fun a => r a β) (fun a => z a β) := by
  induction h with
  | @piece α β hαβ hp =>
    have hα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
    have hβ : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
    have hp₁ : PatternOn r₁ z₁ α β := fun θ hθ θ' hθ' => (hpat θ hθ θ' hθ' (hp θ hθ θ' hθ')).2
    refine ⟨_, Holonomy.piece hαβ hp₁, ?_⟩
    have c1 := transport_mul_transport (hpat α hα α hα (hp α hα α hα)).1 (hp₁ α hα β hβ)
      (hpat α hα β hβ (hp α hα β hβ)).1
    have c2 := transport_mul_transport (hpat α hα β hβ (hp α hα β hβ)).1
      (hpat β hβ β hβ (hp β hβ β hβ)).1.symm (hp α hα β hβ)
    unfold transportAt at c1 ⊢
    rw [c1, c2]
  | @trans α β γ g g' h h' ih ih' =>
    obtain ⟨g₁, h1, rfl⟩ := ih (fun θ hθ θ' hθ' =>
      hpat θ ⟨hθ.1, hθ.2.trans h'.le⟩ θ' ⟨hθ'.1, hθ'.2.trans h'.le⟩)
    obtain ⟨g₂, h2, rfl⟩ := ih' (fun θ hθ θ' hθ' =>
      hpat θ ⟨h.le.trans hθ.1, hθ.2⟩ θ' ⟨h.le.trans hθ'.1, hθ'.2⟩)
    refine ⟨g₁ * g₂, h1.trans h2, ?_⟩
    have hβ : β ∈ Icc α γ := ⟨h.le, h'.le⟩
    have hpβ : SamePattern (fun a => r a β) (fun a => z a β) (fun a => r a β)
        (fun a => z a β) := fun a b hab => by
      rcases h.ne_or_ne ⟨h.le, le_rfl⟩ hab with h0 | h0
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h0))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h0))
    have h3 := hpat β hβ β hβ hpβ
    have c := transport_mul_transport h3.1.symm h3.1 h3.2
    rw [transport_self] at c
    have key : ∀ a x b y w d : BraidGroup (m + 1), b * y = 1 →
        a * x * b * (y * w * d) = a * (x * w) * d := by
      intro a x b y w d hby
      calc a * x * b * (y * w * d) = a * x * (b * y) * w * d := by group
        _ = a * (x * w) * d := by rw [hby]; group
    exact key _ _ _ _ _ _ c

/-! ### Configurations that differ in one point -/

/-- Two configurations of distinct points in which the points are ordered in the same way by
their keys have the same slots. -/
theorem slotPerm_eq_of_radialKey_lt_iff {r z r' z' : Fin (m + 1) → ℝ} (hp : SamePattern r z r z)
    (hp' : SamePattern r' z' r' z')
    (h : ∀ a b, radialKey r z a < radialKey r z b ↔ radialKey r' z' a < radialKey r' z' b) :
    slotPerm r z = slotPerm r' z' := by
  have hmono : ∀ i : Fin m, ((slotPerm r' z')⁻¹ * slotPerm r z) i.castSucc <
      ((slotPerm r' z')⁻¹ * slotPerm r z) i.succ := by
    intro i
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [slotPerm_inv_lt_iff hp', ← radialKey_lt_iff, ← h, radialKey_lt_iff,
      ← slotPerm_inv_lt_iff hp]
    simp
  exact (inv_mul_eq_one.1 (eq_one_of_forall_lt hmono)).symm

/-- Two configurations of distinct points that agree except in one point, which in both is in
the same strict radial order with every other point, have the same slots. -/
theorem slotPerm_eq_of_agree {r z r' z' : Fin (m + 1) → ℝ} {S : Fin (m + 1)}
    (hp : SamePattern r z r z) (hp' : SamePattern r' z' r' z')
    (hoff : ∀ x, x ≠ S → r' x = r x ∧ z' x = z x)
    (hS : ∀ x, x ≠ S → 0 < (r S - r x) * (r' S - r' x)) : slotPerm r z = slotPerm r' z' := by
  refine slotPerm_eq_of_radialKey_lt_iff hp hp' fun a b => ?_
  rw [radialKey_lt_iff, radialKey_lt_iff]
  by_cases ha : a = S
  · subst ha
    by_cases hb : b = a
    · subst hb
      simp
    · have h1 := hS b hb
      constructor
      · rintro (h3 | ⟨h3, -⟩)
        · left
          nlinarith
        · rw [h3] at h1
          simp at h1
      · rintro (h3 | ⟨h3, -⟩)
        · left
          nlinarith
        · rw [h3] at h1
          simp at h1
  · by_cases hb : b = S
    · subst hb
      have h1 := hS a ha
      constructor
      · rintro (h3 | ⟨h3, -⟩)
        · left
          nlinarith
        · rw [h3] at h1
          simp at h1
      · rintro (h3 | ⟨h3, -⟩)
        · left
          nlinarith
        · rw [h3] at h1
          simp at h1
    · rw [(hoff a ha).1, (hoff a ha).2, (hoff b hb).1, (hoff b hb).2]

/-- If in two configurations with the same pattern one point is replaced by a point that is
strictly nearer to the axis than all the others, the new configurations have the same
pattern. -/
theorem SamePattern.of_agree_innermost {r z r' z' ρ ζ ρ' ζ' : Fin (m + 1) → ℝ} {S : Fin (m + 1)}
    (h : SamePattern r z r' z') (hoff : ∀ x, x ≠ S → ρ x = r x ∧ ζ x = z x)
    (hoff' : ∀ x, x ≠ S → ρ' x = r' x ∧ ζ' x = z' x) (hS : ∀ x, x ≠ S → ρ S < ρ x)
    (hS' : ∀ x, x ≠ S → ρ' S < ρ' x) : SamePattern ρ ζ ρ' ζ' := by
  intro a b hab
  by_cases ha : a = S
  · subst ha
    exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 (hS b (Ne.symm hab)))
      (sub_neg.2 (hS' b (Ne.symm hab))))
  · by_cases hb : b = S
    · subst hb
      exact Or.inl (mul_pos (sub_pos.2 (hS a ha)) (sub_pos.2 (hS' a ha)))
    · rw [(hoff a ha).1, (hoff a ha).2, (hoff b hb).1, (hoff b hb).2, (hoff' a ha).1,
        (hoff' a ha).2, (hoff' b hb).1, (hoff' b hb).2]
      exact h a b hab

/-- If in two configurations with the same pattern the point `B` is replaced by a point that is
strictly nearer to the axis than all the points other than `A`, and whose height is in the same
strict order with the height of `A` in both, the new configurations have the same pattern. -/
theorem SamePattern.of_agree_pair {r z r' z' ρ ζ ρ' ζ' : Fin (m + 1) → ℝ} {A B : Fin (m + 1)}
    (h : SamePattern r z r' z') (hoff : ∀ x, x ≠ B → ρ x = r x ∧ ζ x = z x)
    (hoff' : ∀ x, x ≠ B → ρ' x = r' x ∧ ζ' x = z' x) (hB : ∀ x, x ≠ A → x ≠ B → ρ B < ρ x)
    (hB' : ∀ x, x ≠ A → x ≠ B → ρ' B < ρ' x)
    (hAB : 0 < (ρ A - ρ B) * (ρ' A - ρ' B) ∨ 0 < (ζ A - ζ B) * (ζ' A - ζ' B)) :
    SamePattern ρ ζ ρ' ζ' := by
  intro a b hab
  by_cases ha : a = B
  · subst ha
    by_cases hb : b = A
    · subst hb
      rcases hAB with h1 | h1
      · left
        nlinarith
      · right
        nlinarith
    · exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 (hB b hb (Ne.symm hab)))
        (sub_neg.2 (hB' b hb (Ne.symm hab))))
  · by_cases hb : b = B
    · subst hb
      by_cases ha' : a = A
      · subst ha'
        exact hAB
      · exact Or.inl (mul_pos (sub_pos.2 (hB a ha' ha)) (sub_pos.2 (hB' a ha' ha)))
    · rw [(hoff a ha).1, (hoff a ha).2, (hoff b hb).1, (hoff b hb).2, (hoff' a ha).1,
        (hoff' a ha).2, (hoff' b hb).1, (hoff' b hb).2]
      exact h a b hab

/-! ### Comparing two paths on the pieces of the first -/

/-- **Comparing the holonomies of two paths.** Let two paths of configurations be such that on
every interval on which the first path has a constant pattern, every configuration of the first
path has the same pattern as every configuration of the second path, and the second path has a
constant pattern. Then the second path has a holonomy, and the holonomy of the first path is
obtained from it by multiplying with the braids between the two paths at the two ends. -/
theorem Holonomy.exists_of_patternOn {r z r₁ z₁ : Fin (m + 1) → ℝ → ℝ} {α β : ℝ}
    {g : BraidGroup (m + 1)} (h : Holonomy r z α β g)
    (hpat : ∀ a b, α ≤ a → a ≤ b → b ≤ β → PatternOn r z a b →
      ∀ θ ∈ Icc a b, ∀ θ' ∈ Icc a b,
        SamePattern (fun x => r x θ) (fun x => z x θ) (fun x => r₁ x θ') (fun x => z₁ x θ') ∧
        SamePattern (fun x => r₁ x θ) (fun x => z₁ x θ) (fun x => r₁ x θ')
          (fun x => z₁ x θ')) :
    ∃ g₁ : BraidGroup (m + 1), Holonomy r₁ z₁ α β g₁ ∧
      g = transport (fun a => r a α) (fun a => z a α) (fun a => r₁ a α) (fun a => z₁ a α) * g₁ *
        transport (fun a => r₁ a β) (fun a => z₁ a β) (fun a => r a β) (fun a => z a β) := by
  induction h with
  | @piece α β hαβ hp =>
    have hα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
    have hβ : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
    have H := hpat α β le_rfl hαβ le_rfl hp
    have hp₁ : PatternOn r₁ z₁ α β := fun θ hθ θ' hθ' => (H θ hθ θ' hθ').2
    refine ⟨_, Holonomy.piece hαβ hp₁, ?_⟩
    have c1 := transport_mul_transport (H α hα α hα).1 (hp₁ α hα β hβ) (H α hα β hβ).1
    have c2 := transport_mul_transport (H α hα β hβ).1 (H β hβ β hβ).1.symm (hp α hα β hβ)
    unfold transportAt at c1 ⊢
    rw [c1, c2]
  | @trans α β γ g g' h h' ih ih' =>
    obtain ⟨g₁, h1, rfl⟩ := ih (fun a b ha hab hb => hpat a b ha hab (hb.trans h'.le))
    obtain ⟨g₂, h2, rfl⟩ := ih' (fun a b ha hab hb => hpat a b (h.le.trans ha) hab hb)
    refine ⟨g₁ * g₂, h1.trans h2, ?_⟩
    have hpβ : PatternOn r z β β := fun θ hθ θ' hθ' a b hab => by
      have e1 : θ = β := le_antisymm hθ.2 hθ.1
      have e2 : θ' = β := le_antisymm hθ'.2 hθ'.1
      subst e1
      subst e2
      rcases h.ne_or_ne ⟨h.le, le_rfl⟩ hab with h0 | h0
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h0))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h0))
    have h3 := hpat β β h.le le_rfl h'.le hpβ β ⟨le_rfl, le_rfl⟩ β ⟨le_rfl, le_rfl⟩
    have c := transport_mul_transport h3.1.symm h3.1 h3.2
    rw [transport_self] at c
    have key : ∀ a x b y w d : BraidGroup (m + 1), b * y = 1 →
        a * x * b * (y * w * d) = a * (x * w) * d := by
      intro a x b y w d hby
      calc a * x * b * (y * w * d) = a * x * (b * y) * w * d := by group
        _ = a * (x * w) * d := by rw [hby]; group
    exact key _ _ _ _ _ _ c

/-- **A strictly innermost strand does not matter.** Two paths of configurations that agree
except in one point, which in both paths is strictly nearer to the axis than all the other
points, have the same holonomy. -/
theorem Holonomy.congr_of_innermost {r z r₁ z₁ : Fin (m + 1) → ℝ → ℝ} {α β : ℝ}
    {g : BraidGroup (m + 1)} (h : Holonomy r z α β g) {S : Fin (m + 1)}
    (hoff : ∀ x, x ≠ S → ∀ θ ∈ Icc α β, r₁ x θ = r x θ ∧ z₁ x θ = z x θ)
    (hS : ∀ θ ∈ Icc α β, ∀ x, x ≠ S → r S θ < r x θ)
    (hS₁ : ∀ θ ∈ Icc α β, ∀ x, x ≠ S → r₁ S θ < r₁ x θ) : Holonomy r₁ z₁ α β g := by
  have hαβ := h.le
  have hcross : ∀ θ ∈ Icc α β, ∀ θ' ∈ Icc α β,
      SamePattern (fun x => r x θ) (fun x => z x θ) (fun x => r x θ') (fun x => z x θ') →
      SamePattern (fun x => r x θ) (fun x => z x θ) (fun x => r₁ x θ') (fun x => z₁ x θ') ∧
        SamePattern (fun x => r₁ x θ) (fun x => z₁ x θ) (fun x => r₁ x θ')
          (fun x => z₁ x θ') := fun θ hθ θ' hθ' hpat =>
    ⟨hpat.of_agree_innermost (fun x _ => ⟨rfl, rfl⟩) (fun x hx => hoff x hx θ' hθ') (hS θ hθ)
      (hS₁ θ' hθ'),
    hpat.of_agree_innermost (fun x hx => hoff x hx θ hθ) (fun x hx => hoff x hx θ' hθ')
      (hS₁ θ hθ) (hS₁ θ' hθ')⟩
  obtain ⟨g₁, h1, h2⟩ := h.exists_of_patternOn (r₁ := r₁) (z₁ := z₁)
    (fun a b ha hab hb hp θ hθ θ' hθ' =>
      hcross θ ⟨ha.trans hθ.1, hθ.2.trans hb⟩ θ' ⟨ha.trans hθ'.1, hθ'.2.trans hb⟩
        (hp θ hθ θ' hθ'))
  have hself : ∀ θ ∈ Icc α β,
      SamePattern (fun x => r x θ) (fun x => z x θ) (fun x => r x θ) (fun x => z x θ) :=
    fun θ hθ a b hab => by
      rcases h.ne_or_ne hθ hab with h0 | h0
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h0))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h0))
  have hone : ∀ θ ∈ Icc α β, slotPerm (fun x => r x θ) (fun x => z x θ) =
      slotPerm (fun x => r₁ x θ) (fun x => z₁ x θ) := fun θ hθ =>
    slotPerm_eq_of_agree (hself θ hθ) (hcross θ hθ θ hθ (hself θ hθ)).2
      (fun x hx => hoff x hx θ hθ)
      (fun x hx => mul_pos_of_neg_of_neg (sub_neg.2 (hS θ hθ x hx)) (sub_neg.2 (hS₁ θ hθ x hx)))
  rw [transport_eq_one_of_slotPerm_eq (hone α ⟨le_rfl, hαβ⟩),
    transport_eq_one_of_slotPerm_eq (hone β ⟨hαβ, le_rfl⟩).symm, one_mul, mul_one] at h2
  rw [h2]
  exact h1

/-! ### The exchange of the two innermost points -/

/-- The point that is strictly nearer to the axis than all the others is in the last slot. -/
theorem slotPerm_last_of_innermost {r z : Fin (m + 1) → ℝ} (hp : SamePattern r z r z)
    {S : Fin (m + 1)} (hS : ∀ x, x ≠ S → r S < r x) : slotPerm r z (Fin.last m) = S := by
  by_contra hne
  have h1 : (slotPerm r z)⁻¹ (slotPerm r z (Fin.last m)) < (slotPerm r z)⁻¹ S :=
    (slotPerm_inv_lt_iff hp).2 (Or.inl (hS _ hne))
  rw [show (slotPerm r z)⁻¹ (slotPerm r z (Fin.last m)) = Fin.last m from
    Equiv.symm_apply_apply _ _] at h1
  exact absurd h1 (not_lt.2 (Fin.le_last _))

/-- If the point `B` is in the last slot and the point `A` is strictly nearer to the axis than
all the points other than `B`, then `A` is in the slot before the last. -/
theorem slotPerm_castSucc_last_of_second {r z : Fin (m + 2) → ℝ} (hp : SamePattern r z r z)
    {A B : Fin (m + 2)} (hAB : A ≠ B) (hlast : slotPerm r z (Fin.last (m + 1)) = B)
    (hA : ∀ x, x ≠ A → x ≠ B → r A < r x) : slotPerm r z (Fin.last m).castSucc = A := by
  by_contra hne
  have hB : slotPerm r z (Fin.last m).castSucc ≠ B := by
    rw [← hlast]
    exact fun h0 => (Fin.castSucc_lt_last _).ne ((slotPerm r z).injective h0)
  have h1 : (slotPerm r z)⁻¹ (slotPerm r z (Fin.last m).castSucc) < (slotPerm r z)⁻¹ A :=
    (slotPerm_inv_lt_iff hp).2 (Or.inl (hA _ hne hB))
  rw [show (slotPerm r z)⁻¹ (slotPerm r z (Fin.last m).castSucc) = (Fin.last m).castSucc from
    Equiv.symm_apply_apply _ _] at h1
  have h2 : (slotPerm r z)⁻¹ A = Fin.last (m + 1) := by
    apply Fin.ext
    have h3 := Fin.lt_def.1 h1
    have h4 := ((slotPerm r z)⁻¹ A).isLt
    simp only [Fin.val_castSucc, Fin.val_last] at h3 ⊢
    omega
  apply hAB
  rw [← hlast, ← h2]
  exact (Equiv.apply_symm_apply (slotPerm r z) A).symm

/-- **The braid of an exchange.** Let `A` be strictly the innermost point of a configuration and
`B` the next one, and let a second configuration differ from the first only in that `B` has been
pushed strictly inside `A`. The braid from the second configuration to the first is the last
generator if `A` is lower than `B`, and its inverse if `A` is higher than `B`. -/
theorem transport_of_exchange {r z r₁ : Fin (m + 2) → ℝ} {A B : Fin (m + 2)} (hAB : A ≠ B)
    (hp : SamePattern r z r z) (hp₁ : SamePattern r₁ z r₁ z) (hoff : ∀ x, x ≠ B → r₁ x = r x)
    (hA : r A < r B) (hB : ∀ x, x ≠ A → x ≠ B → r B < r x) (hB₁ : r₁ B < r A) :
    (z A < z B → transport r₁ z r z = BraidGroup.σ (n := m + 2) (Fin.last m)) ∧
      (z B < z A → transport r₁ z r z = (BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹) := by
  set τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap A B with hτ
  have hτA : τ A = B := Equiv.swap_apply_left A B
  have hτB : τ B = A := Equiv.swap_apply_right A B
  have hτx : ∀ x, x ≠ A → x ≠ B → τ x = x := fun x h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  -- the first configuration with the labels `A` and `B` exchanged
  have hpD : SamePattern (r ∘ τ) (z ∘ τ) (r ∘ τ) (z ∘ τ) := fun a b hab =>
    hp (τ a) (τ b) (τ.injective.ne hab)
  -- the same with the data of the second configuration at the label `B`
  set ρ' : Fin (m + 2) → ℝ := Function.update (r ∘ τ) B (r₁ B) with hρ'
  set ζ' : Fin (m + 2) → ℝ := Function.update (z ∘ τ) B (z B) with hζ'
  have hoffD : ∀ x, x ≠ B → ρ' x = (r ∘ τ) x ∧ ζ' x = (z ∘ τ) x := fun x hx =>
    ⟨Function.update_of_ne hx _ _, Function.update_of_ne hx _ _⟩
  have hSD : ∀ x, x ≠ B → (r ∘ τ) B < (r ∘ τ) x := by
    intro x hx
    simp only [Function.comp_apply, hτB]
    by_cases hxA : x = A
    · rw [hxA, hτA]
      exact hA
    · rw [hτx x hxA hx]
      exact hA.trans (hB x hxA hx)
  have hSD' : ∀ x, x ≠ B → ρ' B < ρ' x := by
    intro x hx
    rw [hρ', Function.update_self, Function.update_of_ne hx]
    have := hSD x hx
    simp only [Function.comp_apply, hτB] at this
    exact hB₁.trans this
  have hpD' : SamePattern ρ' ζ' ρ' ζ' := hpD.of_agree_innermost hoffD hoffD hSD' hSD'
  have e1 : slotPerm (r ∘ τ) (z ∘ τ) = slotPerm ρ' ζ' :=
    slotPerm_eq_of_agree hpD hpD' hoffD
      (fun x hx => mul_pos_of_neg_of_neg (sub_neg.2 (hSD x hx)) (sub_neg.2 (hSD' x hx)))
  have e2 : slotPerm ρ' ζ' = slotPerm r₁ z := by
    refine slotPerm_eq_of_agree (S := A) hpD' hp₁ (fun x hx => ?_) (fun x hx => ?_)
    · by_cases hxB : x = B
      · rw [hxB, hρ', hζ', Function.update_self, Function.update_self]
        exact ⟨rfl, rfl⟩
      · rw [hρ', hζ', Function.update_of_ne hxB, Function.update_of_ne hxB, Function.comp_apply,
          Function.comp_apply, hτx x hx hxB]
        exact ⟨hoff x hxB, rfl⟩
    · have hρA : ρ' A = r B := by
        rw [hρ', Function.update_of_ne hAB]
        simp only [Function.comp_apply, hτA]
      rw [hρA, hoff A hAB]
      by_cases hxB : x = B
      · rw [hxB, hρ', Function.update_self]
        exact mul_pos (sub_pos.2 (hB₁.trans hA)) (sub_pos.2 hB₁)
      · rw [hρ', Function.update_of_ne hxB, hoff x hxB]
        simp only [Function.comp_apply, hτx x hx hxB]
        exact mul_pos_of_neg_of_neg (sub_neg.2 (hB x hx hxB)) (sub_neg.2 (hA.trans (hB x hx hxB)))
  have hs : slotPerm r z = τ * slotPerm r₁ z := by
    have h1 := slotPerm_relabel hp τ
    rw [e1, e2] at h1
    rw [h1, mul_inv_cancel_left]
  have hS₁ : ∀ x, x ≠ B → r₁ B < r₁ x := by
    intro x hx
    rw [hoff x hx]
    by_cases hxA : x = A
    · rw [hxA]
      exact hB₁
    · exact hB₁.trans (hA.trans (hB x hxA hx))
  have hlast : slotPerm r₁ z (Fin.last (m + 1)) = B := slotPerm_last_of_innermost hp₁ hS₁
  have hsnd : slotPerm r₁ z (Fin.last m).castSucc = A :=
    slotPerm_castSucc_last_of_second hp₁ hAB hlast (fun x hxA hxB => by
      rw [hoff A hAB, hoff x hxB]
      exact hA.trans (hB x hxA hxB))
  have hcomp : z ∘ ⇑(τ * slotPerm r₁ z) = (z ∘ ⇑(slotPerm r₁ z)) ∘ ⇑(adjSwap (Fin.last m)) := by
    funext k
    simp only [Function.comp_apply, Equiv.Perm.coe_mul]
    rw [adjSwap_apply]
    by_cases hk : k = (Fin.last m).castSucc
    · rw [if_pos hk, hk, hsnd, hτA, Fin.succ_last, hlast]
    · rw [if_neg hk]
      by_cases hk' : k = (Fin.last m).succ
      · rw [if_pos hk', hk', Fin.succ_last, hlast, hτB, hsnd]
      · rw [if_neg hk']
        rw [hτx]
        · rw [← hsnd]
          exact fun h0 => hk ((slotPerm r₁ z).injective h0)
        · rw [← hlast, ← Fin.succ_last]
          exact fun h0 => hk' ((slotPerm r₁ z).injective h0)
  have hζA : (z ∘ ⇑(slotPerm r₁ z)) (Fin.last m).castSucc = z A := by
    simp only [Function.comp_apply, hsnd]
  have hζB : (z ∘ ⇑(slotPerm r₁ z)) (Fin.last m).succ = z B := by
    simp only [Function.comp_apply, Fin.succ_last, hlast]
  unfold transport
  rw [hs, hcomp]
  constructor
  · intro hz
    rw [sortBraid_eq_σ_mul (z ∘ ⇑(slotPerm r₁ z)) (Fin.last m) (by rw [hζA, hζB]; exact hz),
      mul_inv_cancel_right]
  · intro hz
    rw [sortBraid_eq_σ_inv_mul (z ∘ ⇑(slotPerm r₁ z)) (Fin.last m) (by rw [hζA, hζB]; exact hz),
      mul_inv_cancel_right]

/-- A function that is continuous on an interval and whose values at the two ends have a product
that is not positive vanishes somewhere on the interval. -/
theorem exists_eq_zero_of_mul_nonpos {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (uIcc a b))
    (h : f a * f b ≤ 0) : ∃ c ∈ uIcc a b, f c = 0 := by
  by_cases hfa : f a = 0
  · exact ⟨a, left_mem_uIcc, hfa⟩
  have h0 : (0 : ℝ) ∈ uIcc (f a) (f b) := by
    rw [mem_uIcc]
    rcases lt_or_gt_of_ne hfa with h1 | h1
    · left
      refine ⟨h1.le, ?_⟩
      by_contra h2
      rw [not_le] at h2
      nlinarith
    · right
      refine ⟨?_, h1.le⟩
      by_contra h2
      rw [not_le] at h2
      nlinarith
  obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc hf h0
  exact ⟨c, hc, hfc⟩

/-- The exchange of the two innermost points of a path, when the heights of the two points are
in a constant strict order: the holonomy is that of the path without the point `B`, followed by
the last generator or its inverse
The last generator itself appears when `A` is the lower one. -/
theorem Holonomy.exists_of_pair_of_heights {r z : Fin (m + 2) → ℝ → ℝ} {a b : ℝ}
    {g : BraidGroup (m + 2)} (h : Holonomy r z a b g) {A B : Fin (m + 2)} (hAB : A ≠ B)
    {e : Fin (m + 1) → Fin (m + 2)} (he : Function.Injective e) (heB : ∀ j, e j ≠ B)
    (hpair : ∀ θ ∈ Icc a b, ∀ x, x ≠ A → x ≠ B → r A θ < r x θ ∧ r B θ < r x θ)
    (hz : ∀ θ ∈ Icc a b, ∀ θ' ∈ Icc a b, 0 < (z A θ - z B θ) * (z A θ' - z B θ'))
    (ha : r B a < r A a) (hb : r A b < r B b) :
    ∃ (g₀ : BraidGroup (m + 1)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Holonomy (fun j => r (e j)) (fun j => z (e j)) a b g₀ ∧
      g = BraidGroup.inclSucc (m + 1) g₀ * BraidGroup.σ (n := m + 2) (Fin.last m) ^ ε ∧
      (z A b < z B b → ε = 1) ∧ (z B b < z A b → ε = -1) := by
  have hab := h.le
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  set r₁ : Fin (m + 2) → ℝ → ℝ := Function.update r B (fun θ => min (r A θ) (r B θ) - 1)
    with hr₁
  have hr₁B : ∀ θ, r₁ B θ = min (r A θ) (r B θ) - 1 := fun θ => by
    rw [hr₁, Function.update_self]
  have hr₁x : ∀ x, x ≠ B → ∀ θ, r₁ x θ = r x θ := fun x hx θ => by
    rw [hr₁, Function.update_of_ne hx]
  have hB₁ : ∀ θ ∈ Icc a b, ∀ x, x ≠ B → r₁ B θ < r₁ x θ := by
    intro θ hθ x hx
    rw [hr₁B, hr₁x x hx]
    by_cases hxA : x = A
    · rw [hxA]
      linarith [min_le_left (r A θ) (r B θ)]
    · linarith [min_le_right (r A θ) (r B θ), (hpair θ hθ x hxA hx).2]
  have hcross : ∀ θ ∈ Icc a b, ∀ θ' ∈ Icc a b,
      SamePattern (fun x => r x θ) (fun x => z x θ) (fun x => r x θ') (fun x => z x θ') →
      SamePattern (fun x => r x θ) (fun x => z x θ) (fun x => r₁ x θ') (fun x => z x θ') ∧
        SamePattern (fun x => r₁ x θ) (fun x => z x θ) (fun x => r₁ x θ')
          (fun x => z x θ') := by
    intro θ hθ θ' hθ' hpat
    exact ⟨hpat.of_agree_pair (A := A) (B := B) (fun x _ => ⟨rfl, rfl⟩)
        (fun x hx => ⟨hr₁x x hx θ', rfl⟩) (fun x hxA hxB => (hpair θ hθ x hxA hxB).2)
        (fun x _ hxB => hB₁ θ' hθ' x hxB) (Or.inr (hz θ hθ θ' hθ')),
      hpat.of_agree_pair (A := A) (B := B) (fun x hx => ⟨hr₁x x hx θ, rfl⟩)
        (fun x hx => ⟨hr₁x x hx θ', rfl⟩) (fun x _ hxB => hB₁ θ hθ x hxB)
        (fun x _ hxB => hB₁ θ' hθ' x hxB) (Or.inr (hz θ hθ θ' hθ'))⟩
  obtain ⟨g₁, h1, h2⟩ := h.exists_of_samePattern (r₁ := r₁) (z₁ := z) hcross
  have hself : ∀ θ ∈ Icc a b,
      SamePattern (fun x => r x θ) (fun x => z x θ) (fun x => r x θ) (fun x => z x θ) :=
    fun θ hθ x y hxy => by
      rcases h.ne_or_ne hθ hxy with h0 | h0
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h0))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h0))
  -- at the start the two paths have the same slots
  have hWa : transport (fun x => r x a) (fun x => z x a) (fun x => r₁ x a) (fun x => z x a) = 1 :=
    transport_eq_one_of_slotPerm_eq (slotPerm_eq_of_agree (S := B) (hself a haI)
      (hcross a haI a haI (hself a haI)).2 (fun x hx => ⟨hr₁x x hx a, rfl⟩) (fun x hx => by
        refine mul_pos_of_neg_of_neg (sub_neg.2 ?_) (sub_neg.2 (hB₁ a haI x hx))
        by_cases hxA : x = A
        · rw [hxA]
          exact ha
        · exact (hpair a haI x hxA hx).2))
  -- at the end they differ by the exchange of `A` and `B`
  have hWb := transport_of_exchange (r := fun x => r x b) (z := fun x => z x b)
    (r₁ := fun x => r₁ x b) hAB (hself b hbI) (hcross b hbI b hbI (hself b hbI)).2
    (fun x hx => hr₁x x hx b) hb (fun x hxA hxB => (hpair b hbI x hxA hxB).2) (by
      show r₁ B b < r A b
      rw [hr₁B]
      linarith [min_le_left (r A b) (r B b)])
  obtain ⟨g₀, h3, rfl⟩ := h1.exists_inclSucc_of_innermost he heB hB₁
  have hfun : (fun j => r₁ (e j)) = fun j => r (e j) := funext fun j => by
    rw [hr₁, Function.update_of_ne (heB j)]
  rw [hfun] at h3
  have hne : z A b ≠ z B b := fun h0 => by
    have := hz b hbI b hbI
    rw [h0] at this
    simp at this
  rw [hWa, one_mul] at h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨g₀, 1, Or.inl rfl, h3, ?_, fun _ => rfl, fun hgt => absurd hgt hlt.not_gt⟩
    rw [h2, hWb.1 hlt, zpow_one]
  · refine ⟨g₀, -1, Or.inr rfl, h3, ?_, fun hlt => absurd hlt hgt.not_gt, fun _ => rfl⟩
    rw [h2, hWb.2 hgt, zpow_neg_one]

/-- The exchange of the two innermost points of a path, when the height of `B` can be replaced
by a height `zB` that is in a constant strict order with the height of `A`, and in the same
order as the height of `B` whenever the two points are at the same distance from the axis. -/
theorem Holonomy.exists_of_pair_aux {r z : Fin (m + 2) → ℝ → ℝ} {a b : ℝ}
    {g : BraidGroup (m + 2)} (h : Holonomy r z a b g) {A B : Fin (m + 2)} (hAB : A ≠ B)
    {e : Fin (m + 1) → Fin (m + 2)} (he : Function.Injective e) (heB : ∀ j, e j ≠ B)
    (hpair : ∀ θ ∈ Icc a b, ∀ x, x ≠ A → x ≠ B → r A θ < r x θ ∧ r B θ < r x θ)
    (hcA : ContinuousOn (r A) (Icc a b)) (hcB : ContinuousOn (r B) (Icc a b)) (zB : ℝ → ℝ)
    (hP1 : ∀ θ ∈ Icc a b, ∀ θ' ∈ Icc a b, 0 < (z A θ - zB θ) * (z A θ' - zB θ'))
    (hP2 : ∀ θ ∈ Icc a b, ∀ θ' ∈ Icc a b, r A θ = r B θ →
      0 < (z A θ - z B θ) * (z A θ' - zB θ'))
    (ha : r B a < r A a) (hb : r A b < r B b) :
    ∃ (g₀ : BraidGroup (m + 1)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Holonomy (fun j => r (e j)) (fun j => z (e j)) a b g₀ ∧
      g = BraidGroup.inclSucc (m + 1) g₀ * BraidGroup.σ (n := m + 2) (Fin.last m) ^ ε ∧
      (z A b < zB b → ε = 1) ∧ (zB b < z A b → ε = -1) := by
  have hab := h.le
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  set z₁ : Fin (m + 2) → ℝ → ℝ := Function.update z B zB with hz₁
  have hz₁B : ∀ θ, z₁ B θ = zB θ := fun θ => by rw [hz₁, Function.update_self]
  have hz₁x : ∀ x, x ≠ B → ∀ θ, z₁ x θ = z x θ := fun x hx θ => by
    rw [hz₁, Function.update_of_ne hx]
  have hBx : ∀ θ ∈ Icc a b, ∀ x, x ≠ A → x ≠ B → r B θ < r x θ := fun θ hθ x hxA hxB =>
    (hpair θ hθ x hxA hxB).2
  obtain ⟨g₁, h1, h2⟩ := h.exists_of_patternOn (r₁ := r) (z₁ := z₁) (by
    intro a' b' ha' _ hb' hp θ hθ θ' hθ'
    have hθI : θ ∈ Icc a b := ⟨ha'.trans hθ.1, hθ.2.trans hb'⟩
    have hθ'I : θ' ∈ Icc a b := ⟨ha'.trans hθ'.1, hθ'.2.trans hb'⟩
    have hdich : 0 < (r A θ - r B θ) * (r A θ' - r B θ') ∨
        0 < (z A θ - z B θ) * (z A θ' - zB θ') := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      obtain ⟨hc1, hc2⟩ := hcon
      have hsub : uIcc θ θ' ⊆ Icc a' b' := uIcc_subset_Icc hθ hθ'
      have hcont : ContinuousOn (fun t => r A t - r B t) (uIcc θ θ') :=
        (hcA.sub hcB).mono fun t ht =>
          ⟨ha'.trans (hsub ht).1, (hsub ht).2.trans hb'⟩
      obtain ⟨θ'', hθ'', h0⟩ := exists_eq_zero_of_mul_nonpos hcont hc1
      have hθ''p : θ'' ∈ Icc a' b' := hsub hθ''
      have hθ''I : θ'' ∈ Icc a b := ⟨ha'.trans hθ''p.1, hθ''p.2.trans hb'⟩
      have htie : r A θ'' = r B θ'' := sub_eq_zero.1 h0
      have h6 := hP2 θ'' hθ''I θ' hθ'I htie
      rcases hp θ hθ θ'' hθ''p A B hAB with h5 | h5
      · simp only [htie, sub_self, mul_zero, lt_self_iff_false] at h5
      · have h5' : 0 < (z A θ - z B θ) * (z A θ'' - z B θ'') := h5
        have e1 : (z A θ - z B θ) * (z A θ'' - z B θ'') * ((z A θ'' - z B θ'') * (z A θ' - zB θ')) =
            (z A θ - z B θ) * (z A θ' - zB θ') * (z A θ'' - z B θ'') ^ 2 := by ring
        have h8 := mul_pos h5' h6
        rw [e1] at h8
        have h9 := mul_nonneg (neg_nonneg.2 hc2) (sq_nonneg (z A θ'' - z B θ''))
        linarith [neg_mul ((z A θ - z B θ) * (z A θ' - zB θ')) ((z A θ'' - z B θ'') ^ 2)]
    have hgoal1 : 0 < (r A θ - r B θ) * (r A θ' - r B θ') ∨
        0 < (z A θ - z B θ) * (z₁ A θ' - z₁ B θ') := by
      rw [hz₁x A hAB, hz₁B]
      exact hdich
    have hgoal2 : 0 < (z₁ A θ - z₁ B θ) * (z₁ A θ' - z₁ B θ') := by
      rw [hz₁x A hAB, hz₁B, hz₁x A hAB, hz₁B]
      exact hP1 θ hθI θ' hθ'I
    exact ⟨(hp θ hθ θ' hθ').of_agree_pair (A := A) (B := B) (fun x _ => ⟨rfl, rfl⟩)
        (fun x hx => ⟨rfl, hz₁x x hx θ'⟩) (hBx θ hθI) (hBx θ' hθ'I) hgoal1,
      (hp θ hθ θ' hθ').of_agree_pair (A := A) (B := B) (fun x hx => ⟨rfl, hz₁x x hx θ⟩)
        (fun x hx => ⟨rfl, hz₁x x hx θ'⟩) (hBx θ hθI) (hBx θ' hθ'I) (Or.inr hgoal2)⟩)
  have hself : ∀ θ ∈ Icc a b,
      SamePattern (fun x => r x θ) (fun x => z x θ) (fun x => r x θ) (fun x => z x θ) :=
    fun θ hθ x y hxy => by
      rcases h.ne_or_ne hθ hxy with h0 | h0
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h0))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h0))
  have hself₁ : ∀ θ ∈ Icc a b,
      SamePattern (fun x => r x θ) (fun x => z₁ x θ) (fun x => r x θ) (fun x => z₁ x θ) :=
    fun θ hθ x y hxy => by
      rcases h1.ne_or_ne hθ hxy with h0 | h0
      · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h0))
      · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h0))
  -- at both ends the two paths have the same slots
  have hslot : ∀ θ ∈ Icc a b, r A θ ≠ r B θ →
      slotPerm (fun x => r x θ) (fun x => z x θ) = slotPerm (fun x => r x θ) (fun x => z₁ x θ) :=
    fun θ hθ hne => slotPerm_eq_of_agree (S := B) (hself θ hθ) (hself₁ θ hθ)
      (fun x hx => ⟨rfl, hz₁x x hx θ⟩) (fun x hx => by
        refine mul_self_pos.2 (sub_ne_zero.2 ?_)
        by_cases hxA : x = A
        · rw [hxA]
          exact hne.symm
        · exact (hBx θ hθ x hxA hx).ne)
  rw [transport_eq_one_of_slotPerm_eq (hslot a haI ha.ne'),
    transport_eq_one_of_slotPerm_eq (hslot b hbI hb.ne).symm, one_mul, mul_one] at h2
  obtain ⟨g₀, ε, hε, h3, h4, h5⟩ := h1.exists_of_pair_of_heights hAB he heB hpair (by
    intro θ hθ θ' hθ'
    rw [hz₁x A hAB, hz₁B, hz₁x A hAB, hz₁B]
    exact hP1 θ hθ θ' hθ') ha hb
  have hfun : (fun j => z₁ (e j)) = fun j => z (e j) := funext fun j => by
    rw [hz₁, Function.update_of_ne (heB j)]
  rw [hfun] at h3
  rw [hz₁x A hAB, hz₁B] at h5
  exact ⟨g₀, ε, hε, h3, h2.trans h4, h5⟩

/-- **The exchange of the two innermost points of a path.** Over an interval of angles let `A`
and `B` be strictly nearer to the axis than all the other points, `B` the nearer one at the
start and `A` at the end, and suppose that whenever the two are at the same distance from the
axis, `A` is the lower one (or that then `A` is always the higher one). Then the holonomy of the
path is the holonomy of the path without the point `B`, followed by the last generator or its
inverse
It is the generator itself when `A` is always the lower one at equal distances, and its inverse
when `A` is always the higher one. -/
theorem Holonomy.exists_of_pair {r z : Fin (m + 2) → ℝ → ℝ} {a b : ℝ}
    {g : BraidGroup (m + 2)} (h : Holonomy r z a b g) {A B : Fin (m + 2)} (hAB : A ≠ B)
    {e : Fin (m + 1) → Fin (m + 2)} (he : Function.Injective e) (heB : ∀ j, e j ≠ B)
    (hpair : ∀ θ ∈ Icc a b, ∀ x, x ≠ A → x ≠ B → r A θ < r x θ ∧ r B θ < r x θ)
    (hcA : ContinuousOn (r A) (Icc a b)) (hcB : ContinuousOn (r B) (Icc a b))
    (hz : (∀ θ ∈ Icc a b, r A θ = r B θ → z A θ < z B θ) ∨
      (∀ θ ∈ Icc a b, r A θ = r B θ → z B θ < z A θ))
    (ha : r B a < r A a) (hb : r A b < r B b) :
    ∃ (g₀ : BraidGroup (m + 1)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      Holonomy (fun j => r (e j)) (fun j => z (e j)) a b g₀ ∧
      g = BraidGroup.inclSucc (m + 1) g₀ * BraidGroup.σ (n := m + 2) (Fin.last m) ^ ε ∧
      ((∀ θ ∈ Icc a b, r A θ = r B θ → z A θ < z B θ) → ε = 1) ∧
      ((∀ θ ∈ Icc a b, r A θ = r B θ → z B θ < z A θ) → ε = -1) := by
  -- somewhere the two points are at the same distance from the axis
  obtain ⟨c, hc, htc⟩ : ∃ c ∈ Icc a b, r A c = r B c := by
    obtain ⟨c, hc, h0⟩ := exists_eq_zero_of_mul_nonpos (f := fun θ => r A θ - r B θ)
      ((hcA.sub hcB).mono (uIcc_of_le h.le).le)
      (mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 ha).le (sub_neg.2 hb).le)
    exact ⟨c, (uIcc_of_le h.le).le hc, sub_eq_zero.1 h0⟩
  by_cases hlow : ∀ θ ∈ Icc a b, r A θ = r B θ → z A θ < z B θ
  · obtain ⟨g₀, ε, hε, h3, h4, h5⟩ := h.exists_of_pair_aux hAB he heB hpair hcA hcB
      (fun θ => max (z B θ) (z A θ + 1))
      (fun θ _ θ' _ => mul_pos_of_neg_of_neg (by linarith [le_max_right (z B θ) (z A θ + 1)])
        (by linarith [le_max_right (z B θ') (z A θ' + 1)]))
      (fun θ hθ θ' _ htie => mul_pos_of_neg_of_neg (sub_neg.2 (hlow θ hθ htie))
        (by linarith [le_max_right (z B θ') (z A θ' + 1)])) ha hb
    exact ⟨g₀, ε, hε, h3, h4, fun _ => h5.1 ((lt_add_one _).trans_le (le_max_right _ _)),
      fun h6 => absurd (hlow c hc htc) (h6 c hc htc).not_gt⟩
  · replace hz := hz.resolve_left hlow
    obtain ⟨g₀, ε, hε, h3, h4, h5⟩ := h.exists_of_pair_aux hAB he heB hpair hcA hcB
      (fun θ => min (z B θ) (z A θ - 1))
      (fun θ _ θ' _ => mul_pos (by linarith [min_le_right (z B θ) (z A θ - 1)])
        (by linarith [min_le_right (z B θ') (z A θ' - 1)]))
      (fun θ hθ θ' _ htie => mul_pos (sub_pos.2 (hz θ hθ htie))
        (by linarith [min_le_right (z B θ') (z A θ' - 1)])) ha hb
    exact ⟨g₀, ε, hε, h3, h4, fun h6 => absurd h6 hlow,
      fun _ => h5.2 ((min_le_right _ _).trans_lt (sub_one_lt _))⟩

/-! ### The exchange normal form of a stabilisation -/

/-- **The exchange normal form.** Let a path of configurations of `m + 2` points be such that
the point `B` is strictly the innermost one up to the angle `t₁`, the point `A` is strictly the
innermost one from the angle `t₂` on, and in between `A` and `B` are strictly nearer to the axis
than all the other points, with `A` the lower one whenever the two are at the same distance
from the axis (or `A` the higher one whenever this happens). Let a second path of `m + 1` points
consist of the other points, numbered by `e`, and of one more point `k₀`, which is `A` up to
`t₁`, is `B` from `t₂` on and is strictly the innermost point in between. Then the holonomy of
the second path is a product `γ₁ * γ₂`, and the holonomy of the first path is `γ₁`, the last
generator or its inverse, and `γ₂`; it is the generator itself if `A` is the
lower one, and its inverse if `A` is the higher one. -/
theorem Holonomy.exists_eq_of_exchange {r z : Fin (m + 2) → ℝ → ℝ} {r' z' : Fin (m + 1) → ℝ → ℝ}
    {α t₁ t₂ β : ℝ} {g : BraidGroup (m + 2)} {g' : BraidGroup (m + 1)}
    (hg : Holonomy r z α β g) (hg' : Holonomy r' z' α β g') (h₁ : α ≤ t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂ : t₂ ≤ β) {A B : Fin (m + 2)} {e : Fin (m + 1) → Fin (m + 2)}
    (he : Function.Injective e) (heB : ∀ j, e j ≠ B) {k₀ : Fin (m + 1)} (hk₀ : e k₀ = A)
    (hB : ∀ θ ∈ Icc α t₁, ∀ x, x ≠ B → r B θ < r x θ)
    (hA : ∀ θ ∈ Icc t₂ β, ∀ x, x ≠ A → r A θ < r x θ)
    (hpair : ∀ θ ∈ Icc t₁ t₂, ∀ x, x ≠ A → x ≠ B → r A θ < r x θ ∧ r B θ < r x θ)
    (hcA : ContinuousOn (r A) (Icc t₁ t₂)) (hcB : ContinuousOn (r B) (Icc t₁ t₂))
    (hz : (∀ θ ∈ Icc t₁ t₂, r A θ = r B θ → z A θ < z B θ) ∨
      (∀ θ ∈ Icc t₁ t₂, r A θ = r B θ → z B θ < z A θ))
    (hoth : ∀ j, j ≠ k₀ → ∀ θ ∈ Icc α β, r' j θ = r (e j) θ ∧ z' j θ = z (e j) θ)
    (hk₁ : ∀ θ ∈ Icc α t₁, r' k₀ θ = r A θ ∧ z' k₀ θ = z A θ)
    (hk₂ : ∀ θ ∈ Icc t₂ β, r' k₀ θ = r B θ ∧ z' k₀ θ = z B θ)
    (hk : ∀ θ ∈ Icc t₁ t₂, ∀ j, j ≠ k₀ → r' k₀ θ < r' j θ) :
    ∃ (γ₁ γ₂ : BraidGroup (m + 1)) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ g' = γ₁ * γ₂ ∧
      g = BraidGroup.inclSucc (m + 1) γ₁ * BraidGroup.σ (n := m + 2) (Fin.last m) ^ ε *
        BraidGroup.inclSucc (m + 1) γ₂ ∧
      ((∀ θ ∈ Icc t₁ t₂, r A θ = r B θ → z A θ < z B θ) → ε = 1) ∧
      ((∀ θ ∈ Icc t₁ t₂, r A θ = r B θ → z B θ < z A θ) → ε = -1) := by
  have hAB : A ≠ B := hk₀ ▸ heB k₀
  obtain ⟨g₁, g₂₃, hg₁, hg₂₃, rfl⟩ := hg.split ⟨h₁, h₁₂.trans h₂⟩
  obtain ⟨g₂, g₃, hg₂, hg₃, rfl⟩ := hg₂₃.split ⟨h₁₂, h₂⟩
  obtain ⟨g₁', g₂₃', hg₁', hg₂₃', rfl⟩ := hg'.split ⟨h₁, h₁₂.trans h₂⟩
  obtain ⟨g₂', g₃', hg₂', hg₃', rfl⟩ := hg₂₃'.split ⟨h₁₂, h₂⟩
  -- up to `t₁` the point `B` is the innermost one
  obtain ⟨x₁, hx₁, rfl⟩ := hg₁.exists_inclSucc_of_innermost he heB hB
  have e1 : x₁ = g₁' := by
    refine (hx₁.congr (r' := r') (z' := z') (fun j θ hθ => ?_) (fun j θ hθ => ?_)).unique hg₁'
    · by_cases hj : j = k₀
      · rw [hj, hk₀]
        exact (hk₁ θ hθ).1
      · exact (hoth j hj θ ⟨hθ.1, hθ.2.trans (h₁₂.trans h₂)⟩).1
    · by_cases hj : j = k₀
      · rw [hj, hk₀]
        exact (hk₁ θ hθ).2
      · exact (hoth j hj θ ⟨hθ.1, hθ.2.trans (h₁₂.trans h₂)⟩).2
  -- from `t₂` on the point `A` is the innermost one
  set e' : Fin (m + 1) → Fin (m + 2) := fun j => if j = k₀ then B else e j with he'
  have he'inj : Function.Injective e' := by
    intro j k hjk
    simp only [he'] at hjk
    by_cases hj : j = k₀
    · by_cases hk' : k = k₀
      · rw [hj, hk']
      · rw [if_pos hj, if_neg hk'] at hjk
        exact absurd hjk.symm (heB k)
    · by_cases hk' : k = k₀
      · rw [if_neg hj, if_pos hk'] at hjk
        exact absurd hjk (heB j)
      · rw [if_neg hj, if_neg hk'] at hjk
        exact he hjk
  have he'A : ∀ j, e' j ≠ A := by
    intro j
    simp only [he']
    by_cases hj : j = k₀
    · rw [if_pos hj]
      exact hAB.symm
    · rw [if_neg hj, ← hk₀]
      exact fun h0 => hj (he h0)
  obtain ⟨x₃, hx₃, rfl⟩ := hg₃.exists_inclSucc_of_innermost he'inj he'A hA
  have e3 : x₃ = g₃' := by
    refine (hx₃.congr (r' := r') (z' := z') (fun j θ hθ => ?_) (fun j θ hθ => ?_)).unique hg₃'
    · simp only [he']
      by_cases hj : j = k₀
      · rw [if_pos hj, hj]
        exact (hk₂ θ hθ).1
      · rw [if_neg hj]
        exact (hoth j hj θ ⟨(h₁.trans h₁₂).trans hθ.1, hθ.2⟩).1
    · simp only [he']
      by_cases hj : j = k₀
      · rw [if_pos hj, hj]
        exact (hk₂ θ hθ).2
      · rw [if_neg hj]
        exact (hoth j hj θ ⟨(h₁.trans h₁₂).trans hθ.1, hθ.2⟩).2
  -- in between the two points exchange their places
  obtain ⟨x₂, ε, hε, hx₂, rfl, hεA⟩ := hg₂.exists_of_pair hAB he heB hpair hcA hcB hz
    (hB t₁ ⟨h₁, le_rfl⟩ A hAB) (hA t₂ ⟨le_rfl, h₂⟩ B hAB.symm)
  have e2 : x₂ = g₂' := by
    refine (hx₂.congr_of_innermost (S := k₀) (r₁ := r') (z₁ := z')
      (fun x hx θ hθ => hoth x hx θ ⟨h₁.trans hθ.1, hθ.2.trans h₂⟩) (fun θ hθ x hx => ?_)
      hk).unique hg₂'
    rw [hk₀]
    exact (hpair θ hθ (e x) (fun h0 => hx (he (h0.trans hk₀.symm))) (heB x)).1
  subst e1
  subst e2
  subst e3
  exact ⟨x₁ * x₂, x₃, ε, hε, (mul_assoc _ _ _).symm, by rw [map_mul]; group, hεA⟩

/-! ### Reading a path backwards -/

/-- The braid from the second of two configurations with the same pattern to the first is the
inverse of the braid from the first to the second. -/
theorem transport_symm {r z r' z' : Fin (m + 1) → ℝ} (h : SamePattern r z r' z') :
    transport r' z' r z = (transport r z r' z')⁻¹ := by
  have c := transport_mul_transport h h.symm h.left
  rw [transport_self] at c
  exact eq_inv_of_mul_eq_one_right c

/-- **Time reversal.** The holonomy of a path of configurations read backwards is the inverse of
its holonomy. -/
theorem Holonomy.comp_const_sub {r z : Fin (m + 1) → ℝ → ℝ} {α β : ℝ} {g : BraidGroup (m + 1)}
    (h : Holonomy r z α β g) (c : ℝ) :
    Holonomy (fun a θ => r a (c - θ)) (fun a θ => z a (c - θ)) (c - β) (c - α) g⁻¹ := by
  induction h with
  | @piece α β hαβ hp =>
    have hp' : PatternOn (fun a θ => r a (c - θ)) (fun a θ => z a (c - θ)) (c - β) (c - α) :=
      fun θ hθ θ' hθ' => hp (c - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ (c - θ')
        ⟨by linarith [hθ'.2], by linarith [hθ'.1]⟩
    have h1 := Holonomy.piece (sub_le_sub_left hαβ c) hp'
    have h2 : transportAt (fun a θ => r a (c - θ)) (fun a θ => z a (c - θ)) (c - β) (c - α) =
        (transportAt r z α β)⁻¹ := by
      simp only [transportAt, sub_sub_cancel]
      exact transport_symm (hp α ⟨le_rfl, hαβ⟩ β ⟨hαβ, le_rfl⟩)
    rwa [h2] at h1
  | @trans α β γ g g' h h' ih ih' =>
    rw [mul_inv_rev]
    exact ih'.trans ih

end Braid

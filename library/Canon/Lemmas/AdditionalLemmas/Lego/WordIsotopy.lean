/-
Words in the half twists of neighbouring holes and the twists of the holes with equal framed braids.
-/
import Canon.Lemmas.Braid.DiscMotion.BraidRelation
import Canon.Lemmas.AdditionalLemmas.Lego.FramedBraid

/-!
# Words with equal framed braids are isotopic

The half twists of neighbouring holes of the model disc satisfy the braid relations up to isotopy,
since the motions of the centres are homotopic.  So the class of a word in the half twists and the
twists of the holes depends on its framed braid alone.

## Main results

* `AdditionalLemmas.Lego.modelIsotopic_wordHomeo_iff`: words are isotopic if and only if their framed
  braids are equal.
-/

open Set BordismPresentation.GenusZero Surface Braid
open FreeGroup (of)

noncomputable section

namespace AdditionalLemmas.Lego

variable {k : ℕ}

/-! ### The braid relation -/

/-- Three half twists one after the other, as a motion of the centres. -/
theorem exists_isDiscMotion_triple (hk : 2 ≤ k) (i j : Fin (k - 1)) (α : Equiv.Perm (Fin k)) :
    ∃ G, IsDiscMotion (nodeRadius k) (1 / 2) (fun t => configPoints k
      ((rotPath k i true α).trans ((rotPath k j true (BraidGroup.adjSwap k i * α)).trans
        (rotPath k i true (BraidGroup.adjSwap k j * (BraidGroup.adjSwap k i * α)))) t)) G ∧
      G 1 = adjacentTwist k i * adjacentTwist k j * adjacentTwist k i := by
  obtain ⟨G, hG, e⟩ := exists_isDiscMotion_trans
    (isDiscMotion_partialTwist hk j (BraidGroup.adjSwap k i * α))
    (isDiscMotion_partialTwist hk i (BraidGroup.adjSwap k j * (BraidGroup.adjSwap k i * α)))
  obtain ⟨G', hG', e'⟩ := exists_isDiscMotion_trans (isDiscMotion_partialTwist hk i α) hG
  refine ⟨G', hG', ?_⟩
  rw [e', e]
  simp only [Icc.coe_one, partialTwist_one]

/-- The half twists and the twists of the holes translate the holes. -/
theorem wordHomeo_mem (hk : 2 ≤ k) (w : FreeGroup (Fin (k - 1) ⊕ Fin k)) :
    wordHomeo k w ∈ translatingGroup (holePoint k) (nodeRadius k) (1 / 2) := by
  refine FreeGroup.range_lift_le (s := translatingGroup _ _ _) ?_ ⟨w, rfl⟩
  rintro _ ⟨i | j, rfl⟩
  · exact mem_translatingGroup_iff_isModelHomeo.2 (isModelHomeo_adjacentTwist (by omega))
  · exact mem_translatingGroup_iff_isModelHomeo.2 (isModelHomeo_holeTwist hk j.2)

/-- **The braid relation** for half twists of neighbouring holes, up to isotopy. -/
theorem smallIsotopic_braid (hk : 2 ≤ k) (i j : Fin (k - 1)) (hij : (i : ℕ) + 1 = j) :
    SmallIsotopic (holePoint k) (nodeRadius k)
      (adjacentTwist k i * adjacentTwist k j * adjacentTwist k i)
      (adjacentTwist k j * adjacentTwist k i * adjacentTwist k j) := by
  obtain ⟨F, hF, e⟩ := exists_isDiscMotion_triple hk i j 1
  obtain ⟨F', hF', e'⟩ := exists_isDiscMotion_triple hk j i 1
  rw [← e, ← e']
  exact smallIsotopic_of_homotopic hk (rotPath_braid_homotopic k i j hij true 1
    (stdConf_adjSwap_braid k i j hij 1)) one_half_pos one_half_pos hF hF'

/-! ### Commuting homeomorphisms -/

/-- Homeomorphisms which fix the complements of two disjoint discs commute. -/
theorem commute_of_fixed {a b : ℂ} {r s : ℝ} (hab : r + s ≤ ‖a - b‖) {g h : ℂ ≃ₜ ℂ}
    (hg : ∀ z, r ≤ ‖z - a‖ → g z = z) (hh : ∀ z, s ≤ ‖z - b‖ → h z = z) : Commute g h := by
  have key {a b : ℂ} {r s : ℝ} (hab : r + s ≤ ‖a - b‖) {g h : ℂ ≃ₜ ℂ}
      (hg : ∀ z, r ≤ ‖z - a‖ → g z = z) (hh : ∀ z, s ≤ ‖z - b‖ → h z = z) {z : ℂ}
      (hz : ‖z - a‖ < r) : g (h z) = h (g z) := by
    have far (w : ℂ) (hw : ‖w - a‖ < r) : s ≤ ‖w - b‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub a w b
      rw [norm_sub_rev a w] at this
      linarith
    rw [hh z (far z hz), hh (g z) (far (g z) ?_)]
    by_contra h'
    rw [g.injective (hg (g z) (not_lt.1 h'))] at h'
    exact h' hz
  refine Homeomorph.ext fun z => ?_
  show g (h z) = h (g z)
  rcases lt_or_ge ‖z - a‖ r with hz | hz
  · exact key hab hg hh hz
  rcases lt_or_ge ‖z - b‖ s with hz' | hz'
  · exact (key (by rwa [norm_sub_rev, add_comm]) hh hg hz').symm
  · rw [hg z hz, hh z hz', hg z hz]

/-- A homeomorphism which turns the circles about `a` onto those about `b` carries turns about `a`
to turns about `b`. -/
theorem mul_turnHomeo {a b : ℂ} {r s : ℝ} (hrs : r < s) {g : ℂ ≃ₜ ℂ} (c : ℝ → ℂ)
    (hc : ∀ x, ‖c x‖ = 1) (hg : ∀ w, ‖w‖ ≤ s → g (a + w) = b + c ‖w‖ * w) (θ : ℝ) :
    g * Planar.turnHomeo a θ r s = Planar.turnHomeo b θ r s * g := by
  refine Homeomorph.ext fun z => ?_
  show g (Planar.turn a θ r s z) = Planar.turn b θ r s (g z)
  rcases le_or_gt ‖z - a‖ s with hz | hz
  · have e : g z = b + c ‖z - a‖ * (z - a) := by rw [← hg _ hz, add_sub_cancel]
    have hn : ‖g z - b‖ = ‖z - a‖ := by rw [e, add_sub_cancel_left, norm_mul, hc, one_mul]
    have h1 := hg ((z - a) * Complex.exp ((θ * Planar.profile r s ‖z - a‖ : ℝ) * Complex.I))
      (by rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    rw [Planar.turn, Planar.turn, hn]
    push_cast at h1 ⊢
    rw [h1, e]
    ring
  · rw [Planar.turn_of_ge hrs hz.le, Planar.turn_of_ge hrs]
    by_contra h
    have h' := (not_le.1 h).le
    set w := (c ‖g z - b‖)⁻¹ * (g z - b) with hw
    have hn : ‖w‖ = ‖g z - b‖ := by rw [hw, norm_mul, norm_inv, hc, inv_one, one_mul]
    have e := hg w (hn.trans_le h')
    rw [hn, hw, mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)),
      add_sub_cancel] at e
    rw [← g.injective e, add_sub_cancel_left] at hz
    rw [← hn] at h'
    exact absurd hz (not_lt.2 h')

/-- A half twist of neighbouring holes as three turns. -/
theorem adjacentTwist_apply (k i : ℕ) (z : ℂ) :
    adjacentTwist k i z = Planar.turn (nodeCentre k i 2) Real.pi (8 / 5) (7 / 4)
      (Planar.turn (holeCentre k i) (-Real.pi) (1 / 2) (3 / 5)
        (Planar.turn (holeCentre k (i + 1)) (-Real.pi) (1 / 2) (3 / 5) z)) :=
  rfl

/-- A half twist of neighbouring holes fixes the outside of a disc about their midpoint. -/
theorem adjacentTwist_of_ge {i : ℕ} {z : ℂ} (hz : 7 / 4 ≤ ‖z - nodeCentre k i 2‖) :
    adjacentTwist k i z = z := by
  have hc := nodeCentre_two k i
  have h0 := norm_sub_le_norm_sub_add_norm_sub z (holeCentre k i) (nodeCentre k i 2)
  have h1 := norm_sub_le_norm_sub_add_norm_sub z (holeCentre k (i + 1)) (nodeCentre k i 2)
  rw [hc, sub_add_cancel_left, norm_neg, norm_one, ← hc] at h0
  rw [hc, holeCentre_succ, add_sub_add_left_eq_sub, show ‖(2 - 1 : ℂ)‖ = 1 by norm_num, ← hc,
    ← holeCentre_succ] at h1
  rw [adjacentTwist_apply, Planar.turn_of_ge (z := z) (by norm_num) (by linarith),
    Planar.turn_of_ge (z := z) (by norm_num) (by linarith), Planar.turn_of_ge (by norm_num) hz]

/-- Near the holes a half twist of neighbouring holes turns the circles about a hole onto those about
another. -/
theorem adjacentTwist_near (i : Fin (k - 1)) (j : Fin k) :
    ∃ c : ℝ → ℂ, (∀ x, ‖c x‖ = 1) ∧ ∀ w, ‖w‖ ≤ 3 / 5 → adjacentTwist k i (holeCentre k j + w) =
      holeCentre k (BraidGroup.adjSwap k i j) + c ‖w‖ * w := by
  have far {a b w : ℂ} (h : 2 ≤ ‖a - b‖) (hw : ‖w‖ ≤ 3 / 5) : 3 / 5 ≤ ‖a + w - b‖ := by
    have := norm_sub_le_norm_sub_add_norm_sub a (a + w) b
    rw [sub_add_cancel_left, norm_neg] at this
    linarith
  let c (x : ℝ) : ℂ := -Complex.exp ((-Real.pi * Planar.profile (1 / 2) (3 / 5) x : ℝ) * Complex.I)
  have hc (x : ℝ) : ‖c x‖ = 1 := by rw [norm_neg, Complex.norm_exp_ofReal_mul_I]
  have ht (a w : ℂ) : Planar.turn a (-Real.pi) (1 / 2) (3 / 5) (a + w) = a - c ‖w‖ * w := by
    rw [Planar.turn, add_sub_cancel_left]
    ring
  have hs := holeCentre_succ k i
  have hm := nodeCentre_two k i
  have hn (w : ℂ) : ‖c ‖w‖ * w‖ = ‖w‖ := by rw [norm_mul, hc, one_mul]
  obtain ⟨j, hj⟩ := j
  by_cases h₁ : j = i
  · subst h₁
    refine ⟨c, hc, fun w hw => ?_⟩
    have h := norm_sub_le (-1 : ℂ) (c ‖w‖ * w)
    rw [hn, norm_neg, norm_one] at h
    rw [adjacentTwist_apply, Planar.turn_of_ge (by norm_num) (far (by
      rw [hs, sub_add_cancel_left]; norm_num) hw), ht, Planar.turn_of_le (by norm_num) (by
      rw [hm, show holeCentre k i - c ‖w‖ * w - (holeCentre k i + 1) = -1 - c ‖w‖ * w by ring]
      linarith), Complex.exp_pi_mul_I, hm, BraidGroup.adjSwap, Equiv.swap_apply_left]
    simp only [hs]
    ring
  by_cases h₂ : j = i + 1
  · subst h₂
    refine ⟨c, hc, fun w hw => ?_⟩
    have h := norm_sub_le (1 : ℂ) (c ‖w‖ * w)
    rw [hn, norm_one] at h
    have h2 := far (a := holeCentre k (i + 1)) (b := holeCentre k i) (w := -(c ‖w‖ * w))
      (by rw [hs, add_sub_cancel_left]; norm_num) (by rwa [norm_neg, hn])
    rw [← sub_eq_add_neg] at h2
    rw [adjacentTwist_apply, ht, Planar.turn_of_ge (by norm_num) h2,
      Planar.turn_of_le (by norm_num) (by
      rw [hm, hs, show holeCentre k i + 2 - c ‖w‖ * w - (holeCentre k i + 1) = 1 - c ‖w‖ * w by ring]
      linarith), Complex.exp_pi_mul_I, hm, BraidGroup.adjSwap, Equiv.swap_apply_right]
    simp only [hs]
    ring
  · refine ⟨fun _ => 1, fun _ => norm_one, fun w hw => ?_⟩
    rw [BraidGroup.adjSwap, Equiv.swap_apply_of_ne_of_ne (fun e => h₁ (congrArg Fin.val e))
      fun e => h₂ (congrArg Fin.val e), one_mul]
    refine adjacentTwist_of_ge ?_
    have h := norm_sub_le_norm_sub_add_norm_sub (holeCentre k j) (holeCentre k j + w)
      (nodeCentre k i 2)
    have h3 : 3 ≤ ‖holeCentre k j - nodeCentre k i 2‖ := by
      rw [holeCentre_eq_nodeCentre, norm_nodeCentre_sub]
      push_cast
      rcases Nat.lt_or_ge j i with h | h
      · have : (j : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
        exact le_trans (by linarith) (neg_le_abs _)
      · have : ((i : ℕ) : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : (i : ℕ) + 2 ≤ j)
        exact le_trans (by linarith) (le_abs_self _)
    rw [sub_add_cancel_left, norm_neg] at h
    linarith

/-- Homeomorphisms of the model which differ by an isotopy of its interior are isotopic translating
the holes. -/
theorem isotopicThrough_of_modelIsotopic {g g' : ℂ ≃ₜ ℂ}
    (hg' : g' ∈ translatingGroup (holePoint k) (nodeRadius k) (1 / 2)) (h : ModelIsotopic k g g') :
    Homeomorph.IsotopicThrough (translatingGroup (holePoint k) (nodeRadius k) (1 / 2)) g g' := by
  rw [ModelIsotopic, compl_modelRegion] at h
  have := (Homeomorph.IsotopicThrough.refl hg').mul (isotopicThrough_mono fixing_heldSet_le h)
  rwa [mul_inv_cancel_left, mul_one] at this

/-- Words with equal framed braids are isotopic translating the holes. -/
theorem isotopicThrough_of_framedBraid_eq (hk : 2 ≤ k) {v w : FreeGroup (Fin (k - 1) ⊕ Fin k)}
    (h : framedBraid k v = framedBraid k w) :
    Homeomorph.IsotopicThrough (translatingGroup (holePoint k) (nodeRadius k) (1 / 2))
      (wordHomeo k v) (wordHomeo k w) := by
  set G := translatingGroup (holePoint k) (nodeRadius k) (1 / 2) with hG
  let f : FreeGroup (Fin (k - 1) ⊕ Fin k) →* G ⧸ Homeomorph.isotopicToOne G :=
    (QuotientGroup.mk' _).comp ((wordHomeo k).codRestrict G (wordHomeo_mem hk))
  have hf {x y} : f x = f y ↔ Homeomorph.IsotopicThrough G (wordHomeo k x) (wordHomeo k y) :=
    Homeomorph.mk_eq_mk_iff_isotopicThrough
  have hc {x y} (h : wordHomeo k x = wordHomeo k y) : f (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one, hf, h]
    exact .refl (wordHomeo_mem hk y)
  have hσ (i : Fin (k - 1)) : wordHomeo k (of (Sum.inl i)) = adjacentTwist k i := by
    simp [wordHomeo]
  have hτ (i : Fin k) : wordHomeo k (of (Sum.inr i)) = holeTwist k i := by
    simp [wordHomeo]
  have hf₁ (r) (hr : r ∈ framedRelators k) : f r = 1 := by
    rcases hr with (⟨_, ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩, rfl⟩ | ⟨i, j, rfl⟩) | ⟨i, j, rfl⟩
    · rw [map_mul, map_inv]
      refine hc ?_
      simp only [map_mul, FreeGroup.map.of, hσ]
      refine commute_of_fixed (a := nodeCentre k i 2) (b := nodeCentre k j 2) (r := 7 / 4)
        (s := 7 / 4) ?_ (fun _ => adjacentTwist_of_ge) fun _ => adjacentTwist_of_ge
      have : ((i : ℕ) : ℝ) + 2 ≤ (j : ℕ) := by exact_mod_cast hij
      rw [norm_nodeCentre_sub]
      exact le_trans (by push_cast; linarith) (neg_le_abs _)
    · rw [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one, hf]
      refine isotopicThrough_of_modelIsotopic (wordHomeo_mem hk _)
        (SmallIsotopic.modelIsotopic hk (wordHomeo_mem hk _) (wordHomeo_mem hk _) ?_)
      simp only [map_mul, FreeGroup.map.of, hσ]
      exact smallIsotopic_braid hk i j hij
    · refine hc ?_
      rw [map_mul, map_mul, hτ, hτ]
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · exact commute_of_fixed (a := holeCentre k i) (b := holeCentre k j) (r := 3 / 5) (s := 3 / 5)
          (le_trans (by norm_num) (two_le_norm_holeCentre_sub (Fin.val_ne_of_ne hij)))
          (fun _ => Planar.turn_of_ge (by norm_num)) fun _ => Planar.turn_of_ge (by norm_num)
    · refine hc ?_
      rw [map_mul, map_mul, hτ, hτ, hσ]
      obtain ⟨c, hc, h⟩ := adjacentTwist_near i j
      exact mul_turnHomeo (by norm_num) c hc h _
  obtain ⟨E, hE⟩ := exists_comp_framedBraid hf₁
  rw [← hf, ← hE, MonoidHom.comp_apply, MonoidHom.comp_apply, h]

/-- Relators of the framed braid group are trivial there, and so are their consequences. -/
theorem framedBraid_eq_one_of_mem_normalClosure {w : FreeGroup (Fin (k - 1) ⊕ Fin k)}
    (hw : w ∈ Subgroup.normalClosure (framedRelators k)) : framedBraid k w = 1 :=
  Subgroup.normalClosure_le_normal (N := (framedBraid k).ker)
    (fun _ hr => framedBraid_eq_one_of_mem hr) hw

/-- **Words are isotopic if and only if their framed braids are equal.** -/
theorem modelIsotopic_wordHomeo_iff (hk : 2 ≤ k) {v w : FreeGroup (Fin (k - 1) ⊕ Fin k)} :
    ModelIsotopic k (wordHomeo k v) (wordHomeo k w) ↔ framedBraid k v = framedBraid k w := by
  refine ⟨fun h => ?_, fun h => SmallIsotopic.modelIsotopic hk (wordHomeo_mem hk v)
    (wordHomeo_mem hk w) (.of_isotopic one_half_pos (isotopicThrough_of_framedBraid_eq hk h))⟩
  refine (inv_mul_eq_one.1 ?_).symm
  rw [← map_inv, ← map_mul]
  refine framedBraid_eq_one_of_mem_normalClosure (mem_normalClosure_of_modelIsotopic hk ?_)
  rw [ModelIsotopic, inv_one, one_mul, map_mul, map_inv]
  exact h

end AdditionalLemmas.Lego

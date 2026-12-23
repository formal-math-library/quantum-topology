/-
Holonomies of nearby paths of configurations, and the closure of a loop with given holonomy.
-/
import Canon.Lemmas.Braid.ConfLoop.TorusHolonomy
import Canon.Lemmas.Braid.ClosedBraid.OfConfLoop
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Holonomies of nearby paths, and closures of loops with given holonomy

## Main results

* `Braid.Holonomy.of_ne`: a path on which no two points exchange their radial order has trivial
  holonomy.
* `Braid.Holonomy.comp_antitone`: running through a path backwards inverts the holonomy.
* `Braid.Holonomy.eq_of_close`: a path uniformly close to a path with separated points, and
  radially separated ends, has the same holonomy.
* `Braid.IsClosure.exists_equivalent_of_holonomy`: the link swept by a loop of configurations
  whose holonomy is conjugate to `β` is equivalent to every closure of `β`.
-/

open Set
open scoped Manifold ContDiff

namespace Braid

variable {m : ℕ}

/-- Two configurations in which the radii are in the same strict order have the same slots. -/
theorem slotPerm_eq_of_forall {r z r' z' : Fin (m + 1) → ℝ} (hne : ∀ a b, a ≠ b → r a ≠ r b)
    (h : ∀ a b, r b < r a → r' b < r' a) : slotPerm r z = slotPerm r' z' := by
  have hp : SamePattern r z r z := fun a b hab =>
    Or.inl (mul_self_pos.2 (sub_ne_zero.2 (hne a b hab)))
  have hlt : ∀ a b, (slotPerm r z)⁻¹ a < (slotPerm r z)⁻¹ b → r b < r a := fun a b hab => by
    rcases (slotPerm_inv_lt_iff hp).1 hab with h1 | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 (hne a b fun he => by simp [he] at hab)
  rw [slotPerm_eq_of_idle (e := (slotPerm r z)⁻¹) (r := r') fun a b hab => h a b (hlt a b hab)]
  exact (inv_inv _).symm

/-- A path on which no two points exchange their radial order has trivial holonomy. -/
theorem Holonomy.of_ne {r : Fin (m + 1) → ℝ → ℝ} (z : Fin (m + 1) → ℝ → ℝ) {α β : ℝ}
    (hαβ : α ≤ β) (hr : ∀ a, ContinuousOn (r a) (Icc α β))
    (hne : ∀ θ ∈ Icc α β, ∀ a b, a ≠ b → r a θ ≠ r b θ) : Holonomy r z α β 1 := by
  have hord : ∀ θ ∈ Icc α β, ∀ θ' ∈ Icc α β, ∀ a b, r b θ < r a θ → r b θ' < r a θ' := by
    intro θ hθ θ' hθ' a b hab
    have hab' : a ≠ b := by rintro rfl; exact lt_irrefl _ hab
    by_contra hcon
    obtain ⟨x, hx, hx0⟩ := isPreconnected_Icc.intermediate_value₂ hθ' hθ (hr a) (hr b)
      (not_lt.1 hcon) hab.le
    exact hne x hx a b hab' hx0
  have hp : PatternOn r z α β := fun θ hθ θ' hθ' a b hab => by
    rcases lt_or_gt_of_ne (hne θ hθ a b hab) with h | h
    · exact Or.inl (mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (hord θ hθ θ' hθ' b a h)))
    · exact Or.inl (mul_pos (sub_pos.2 h) (sub_pos.2 (hord θ hθ θ' hθ' a b h)))
  have h1 := Holonomy.piece hαβ hp
  rwa [transportAt, transport_eq_one_of_slotPerm_eq
    (slotPerm_eq_of_forall (hne α ⟨le_rfl, hαβ⟩) (hord α ⟨le_rfl, hαβ⟩ β ⟨hαβ, le_rfl⟩))] at h1

/-- Running through a path backwards inverts the holonomy. -/
theorem Holonomy.comp_antitone {r z : Fin (m + 1) → ℝ → ℝ} {α β : ℝ} {g : BraidGroup (m + 1)}
    (h : Holonomy r z α β g) {φ : ℝ → ℝ} {α' β' : ℝ} (hc : ContinuousOn φ (Icc α' β'))
    (hm : AntitoneOn φ (Icc α' β')) (hle : α' ≤ β') (h0 : φ α' = β) (h1 : φ β' = α) :
    Holonomy (fun a θ => r a (φ θ)) (fun a θ => z a (φ θ)) α' β' g⁻¹ := by
  induction h generalizing α' β' with
  | @piece α β hαβ hp =>
    have hmem : ∀ θ ∈ Icc α' β', φ θ ∈ Icc α β := fun θ hθ => by
      rw [← h0, ← h1]
      exact ⟨hm hθ ⟨hle, le_rfl⟩ hθ.2, hm ⟨le_rfl, hle⟩ hθ hθ.1⟩
    have h2 := Holonomy.piece (r := fun a θ => r a (φ θ)) (z := fun a θ => z a (φ θ)) hle
      fun θ hθ θ' hθ' => hp (φ θ) (hmem θ hθ) (φ θ') (hmem θ' hθ')
    have h3 : transportAt r z β α = (transportAt r z α β)⁻¹ := eq_inv_of_mul_eq_one_left <| by
      rw [hp.transportAt_mul ⟨hαβ, le_rfl⟩ ⟨le_rfl, hαβ⟩ ⟨hαβ, le_rfl⟩, transportAt,
        transport_self]
    rw [← h3]
    simpa only [transportAt, h0, h1] using h2
  | @trans α β γ g g' h h' ih ih' =>
    obtain ⟨β₁, hβ₁, hφ⟩ := intermediate_value_Icc' hle hc
      (show β ∈ Icc (φ β') (φ α') by rw [h0, h1]; exact ⟨h.le, h'.le⟩)
    rw [mul_inv_rev]
    exact (ih' (hc.mono (Icc_subset_Icc le_rfl hβ₁.2)) (hm.mono (Icc_subset_Icc le_rfl hβ₁.2))
      hβ₁.1 h0 hφ).trans (ih (hc.mono (Icc_subset_Icc hβ₁.1 le_rfl))
      (hm.mono (Icc_subset_Icc hβ₁.1 le_rfl)) hβ₁.2 hφ h1)

/-- Two configurations close to a configuration with separated points have the same pattern. -/
theorem samePattern_of_near {r₀ z₀ r z r' z' : Fin (m + 1) → ℝ} {δ : ℝ}
    (hsep : ∀ a b, a ≠ b → δ ≤ |r₀ a - r₀ b| ∨ δ ≤ |z₀ a - z₀ b|)
    (hr : ∀ a, |r a - r₀ a| < δ / 2) (hz : ∀ a, |z a - z₀ a| < δ / 2)
    (hr' : ∀ a, |r' a - r₀ a| < δ / 2) (hz' : ∀ a, |z' a - z₀ a| < δ / 2) :
    SamePattern r z r' z' := by
  intro a b hab
  rcases hsep a b hab with h | h
  · left
    rcases le_abs'.1 h with h1 | h1
    · apply mul_pos_of_neg_of_neg <;>
        linarith [abs_lt.1 (hr a), abs_lt.1 (hr b), abs_lt.1 (hr' a), abs_lt.1 (hr' b)]
    · apply mul_pos <;>
        linarith [abs_lt.1 (hr a), abs_lt.1 (hr b), abs_lt.1 (hr' a), abs_lt.1 (hr' b)]
  · right
    rcases le_abs'.1 h with h1 | h1
    · apply mul_pos_of_neg_of_neg <;>
        linarith [abs_lt.1 (hz a), abs_lt.1 (hz b), abs_lt.1 (hz' a), abs_lt.1 (hz' b)]
    · apply mul_pos <;>
        linarith [abs_lt.1 (hz a), abs_lt.1 (hz b), abs_lt.1 (hz' a), abs_lt.1 (hz' b)]

/-- A configuration close to a radially separated configuration has the same slots. -/
theorem slotPerm_eq_of_near {r₀ z₀ r z : Fin (m + 1) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ a b, a ≠ b → δ ≤ |r₀ a - r₀ b|) (hr : ∀ a, |r a - r₀ a| < δ / 2) :
    slotPerm r₀ z₀ = slotPerm r z := by
  refine slotPerm_eq_of_forall (fun a b hab he => ?_) fun a b hab => ?_
  · have := hsep a b hab
    rw [he, sub_self, abs_zero] at this
    linarith
  · have h := hsep a b (by rintro rfl; exact lt_irrefl _ hab)
    rw [abs_of_pos (sub_pos.2 hab)] at h
    linarith [abs_lt.1 (hr a), abs_lt.1 (hr b)]

/-- **A path close to a path of separated points has the same holonomy.** The points of the path
`r`, `z` are `δ` apart, in radius or in height, and `δ` apart in radius at both ends; the second
path is within `δ / 4` of it. -/
theorem Holonomy.eq_of_close {r z r' z' : Fin (m + 1) → ℝ → ℝ} {α β δ : ℝ} (hαβ : α ≤ β)
    (hδ : 0 < δ) (hr : ∀ a, ContinuousOn (r a) (Icc α β))
    (hz : ∀ a, ContinuousOn (z a) (Icc α β))
    (hsep : ∀ θ ∈ Icc α β, ∀ a b, a ≠ b → δ ≤ |r a θ - r b θ| ∨ δ ≤ |z a θ - z b θ|)
    (hα : ∀ a b, a ≠ b → δ ≤ |r a α - r b α|) (hβ : ∀ a b, a ≠ b → δ ≤ |r a β - r b β|)
    (hr' : ∀ θ ∈ Icc α β, ∀ a, |r' a θ - r a θ| ≤ δ / 4)
    (hz' : ∀ θ ∈ Icc α β, ∀ a, |z' a θ - z a θ| ≤ δ / 4)
    {g : BraidGroup (m + 1)} (hg : Holonomy r z α β g) : Holonomy r' z' α β g := by
  -- the mesh of a subdivision on whose pieces the first path moves little
  set F : ℝ → Fin (m + 1) → ℝ × ℝ := fun θ a => (r a θ, z a θ) with hF
  have hFc : ContinuousOn F (Icc α β) := continuousOn_pi.2 fun a => (hr a).prodMk (hz a)
  obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hFc) (δ / 4) (by linarith)
  have hmove : ∀ θ ∈ Icc α β, ∀ θ' ∈ Icc α β, dist θ θ' < d →
      ∀ a, |r a θ - r a θ'| < δ / 4 ∧ |z a θ - z a θ'| < δ / 4 := fun θ hθ θ' hθ' hdd a => by
    have h1 := lt_of_le_of_lt (dist_le_pi_dist (F θ) (F θ') a) (hmod θ hθ θ' hθ' hdd)
    rw [hF, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h1
    exact h1
  obtain ⟨N, hN⟩ := exists_nat_gt ((β - α) / d)
  set h := (β - α) / (N + 1 : ℕ) with hh
  have hN1 : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.2 N.succ_pos
  have hh0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hαβ) hN1.le
  have hhd : h < d := by
    rw [hh, div_lt_iff₀ hN1]
    rw [div_lt_iff₀ hd] at hN
    push_cast
    nlinarith
  set Θ : ℕ → ℝ := fun i => α + i * h with hΘ
  have hΘN : Θ (N + 1) = β := by
    simp only [hΘ, hh]
    field_simp
    ring
  have hΘmem : ∀ i ≤ N + 1, Θ i ∈ Icc α β := fun i hi => by
    have h1 : (i : ℝ) * h ≤ (N + 1 : ℕ) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hh0
    exact ⟨le_add_of_nonneg_right (by positivity), by rw [← hΘN]; simpa [hΘ] using h1⟩
  -- on a piece every configuration of either path is close to the left end of the first
  have hnear : ∀ i ≤ N, ∀ θ ∈ Icc (Θ i) (Θ (i + 1)), ∀ a,
      (|r a θ - r a (Θ i)| < δ / 2 ∧ |z a θ - z a (Θ i)| < δ / 2) ∧
        |r' a θ - r a (Θ i)| < δ / 2 ∧ |z' a θ - z a (Θ i)| < δ / 2 := fun i hi θ hθ a => by
    have hθI : θ ∈ Icc α β :=
      ⟨(hΘmem i (by omega)).1.trans hθ.1, hθ.2.trans (hΘmem (i + 1) (by omega)).2⟩
    have hdd : dist θ (Θ i) < d := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hθ.1)]
      refine lt_of_le_of_lt ?_ hhd
      have := hθ.2
      simp only [hΘ] at this ⊢
      push_cast at this
      linarith
    obtain ⟨h1, h2⟩ := hmove θ hθI (Θ i) (hΘmem i (by omega)) hdd a
    have h3 := hr' θ hθI a
    have h4 := hz' θ hθI a
    refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
    · linarith [abs_sub_le (r' a θ) (r a θ) (r a (Θ i))]
    · linarith [abs_sub_le (z' a θ) (z a θ) (z a (Θ i))]
  have hle : ∀ i, Θ i ≤ Θ (i + 1) := fun i => by simp only [hΘ]; push_cast; linarith
  have hmix : ∀ i ≤ N, ∀ θ ∈ Icc (Θ i) (Θ (i + 1)), ∀ θ' ∈ Icc (Θ i) (Θ (i + 1)),
      SamePattern (fun a => r a θ) (fun a => z a θ) (fun a => r a θ') (fun a => z a θ') ∧
      SamePattern (fun a => r a θ) (fun a => z a θ) (fun a => r' a θ') (fun a => z' a θ') ∧
      SamePattern (fun a => r' a θ) (fun a => z' a θ) (fun a => r' a θ') (fun a => z' a θ') := by
    intro i hi θ hθ θ' hθ'
    have hs := hsep (Θ i) (hΘmem i (by omega))
    have n1 := hnear i hi θ hθ
    have n2 := hnear i hi θ' hθ'
    exact ⟨samePattern_of_near hs (fun a => (n1 a).1.1) (fun a => (n1 a).1.2)
      (fun a => (n2 a).1.1) (fun a => (n2 a).1.2), samePattern_of_near hs (fun a => (n1 a).1.1)
      (fun a => (n1 a).1.2) (fun a => (n2 a).2.1) (fun a => (n2 a).2.2),
      samePattern_of_near hs (fun a => (n1 a).2.1) (fun a => (n1 a).2.2) (fun a => (n2 a).2.1)
      (fun a => (n2 a).2.2)⟩
  set V : ℝ → BraidGroup (m + 1) := fun θ =>
    transport (fun a => r a θ) (fun a => z a θ) (fun a => r' a θ) (fun a => z' a θ) with hV
  have key : ∀ i ≤ N + 1, ∃ a b, Holonomy r z α (Θ i) a ∧ Holonomy r' z' α (Θ i) b ∧
      a * V (Θ i) = V α * b := by
    intro i
    induction i with
    | zero =>
      intro _
      have h0 : Θ 0 = α := by simp [hΘ]
      have hmem : α ∈ Icc (Θ 0) (Θ (0 + 1)) := by rw [← h0]; exact ⟨le_rfl, hle 0⟩
      rw [h0]
      refine ⟨transportAt r z α α, transportAt r' z' α α, Holonomy.piece le_rfl ?_,
        Holonomy.piece le_rfl ?_, by simp [transportAt]⟩ <;>
      · intro θ hθ θ' hθ'
        rw [le_antisymm hθ.2 hθ.1, le_antisymm hθ'.2 hθ'.1]
        first
          | exact (hmix 0 (Nat.zero_le _) α hmem α hmem).1
          | exact (hmix 0 (Nat.zero_le _) α hmem α hmem).2.2
    | succ i ih =>
      intro hi
      have hiN : i ≤ N := by omega
      obtain ⟨a, b, ha, hb, hab⟩ := ih (by omega)
      have hp : PatternOn r z (Θ i) (Θ (i + 1)) := fun θ hθ θ' hθ' => (hmix i hiN θ hθ θ' hθ').1
      have hp' : PatternOn r' z' (Θ i) (Θ (i + 1)) :=
        fun θ hθ θ' hθ' => (hmix i hiN θ hθ θ' hθ').2.2
      refine ⟨_, _, ha.trans (Holonomy.piece (hle i) hp), hb.trans (Holonomy.piece (hle i) hp'),
        ?_⟩
      have m0 : Θ i ∈ Icc (Θ i) (Θ (i + 1)) := ⟨le_rfl, hle i⟩
      have m1 : Θ (i + 1) ∈ Icc (Θ i) (Θ (i + 1)) := ⟨hle i, le_rfl⟩
      have c1 : transportAt r z (Θ i) (Θ (i + 1)) * V (Θ (i + 1)) =
          V (Θ i) * transportAt r' z' (Θ i) (Θ (i + 1)) :=
        (transport_mul_transport (hp _ m0 _ m1) (hmix i hiN _ m1 _ m1).2.1
          (hmix i hiN _ m0 _ m1).2.1).trans
        (transport_mul_transport (hmix i hiN _ m0 _ m0).2.1 (hp' _ m0 _ m1)
          (hmix i hiN _ m0 _ m1).2.1).symm
      rw [mul_assoc, c1, ← mul_assoc, hab, mul_assoc]
  obtain ⟨a, b, ha, hb, hab⟩ := key (N + 1) le_rfl
  rw [hΘN] at ha hb hab
  have hends : ∀ θ ∈ Icc α β, (∀ a b, a ≠ b → δ ≤ |r a θ - r b θ|) → V θ = 1 := fun θ hθ hs =>
    transport_eq_one_of_slotPerm_eq
      (slotPerm_eq_of_near hδ hs fun a => lt_of_le_of_lt (hr' θ hθ a) (by linarith))
  rw [hends β ⟨hαβ, le_rfl⟩ hβ, hends α ⟨le_rfl, hαβ⟩ hα, mul_one, one_mul] at hab
  rwa [hg.unique ha, hab]

open ClosedBraid in
/-- **The link swept by a loop of configurations with holonomy conjugate to `β` is equivalent to
every closure of `β`.** -/
theorem IsClosure.exists_equivalent_of_holonomy {N k : ℕ} {π : Equiv.Perm (Fin (N + 1))}
    {r z : Fin (N + 1) → ℝ → ℝ} (hc : IsConfLoop π r z) {g β : BraidGroup (N + 1)}
    (hg : Holonomy r z 0 (2 * Real.pi) g) (hconj : IsConj g β)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hK : IsClosure β K) :
    ∃ (f : Fin k → Fin (N + 1))
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k),
      (∀ a, ∃! c, π.SameCycle (f c) a) ∧
      (∀ c t, L c t = cyl (r (f c) (Function.minimalPeriod π (f c) * t),
        z (f c) (Function.minimalPeriod π (f c) * t)) (Function.minimalPeriod π (f c) * t)) ∧
      L.Equivalent K := by
  obtain ⟨e, w, hπw, hhom⟩ := exists_confHomotopic_strandPos hc
  obtain ⟨R, Z, hR, hZ, hI, hR0, hZ0, hR1, hZ1⟩ := hhom
  -- the holonomy of the loop is conjugate to the braid of the word
  have hg' : IsConj g (BraidGroup.mk (N + 1) (FreeGroup.mk w)) :=
    Holonomy.isConj_of_family (π := strandPerm w) (fun a => (hR a).continuous)
      (fun a => (hZ a).continuous) (fun u hu θ _ a b hab => (hI u hu).ne_or_ne θ hab)
      (fun u hu a => by simpa using (hI u hu).shift_r a 0)
      (fun u hu a => by simpa using (hI u hu).shift_z a 0)
      (by rw [hR0, hZ0]; exact hg.relabel e.symm)
      (by rw [hR1, hZ1]; exact (readsOn_strandPos w).holonomy)
  obtain ⟨c, hcw⟩ := isConj_iff.1 (hg'.symm.trans hconj)
  set f₀ := cycleMin (strandPerm w) with hf₀
  have hf₀' := existsUnique_sameCycle_cycleMin (strandPerm w)
  have hw : IsClosure β (closedBraid w f₀ hf₀') := by
    rw [← hcw]
    exact IsClosure.conj ⟨w, _, rfl, isClosedBraid_closedBraid w f₀ hf₀', .refl _⟩ c
  -- the closure has as many components as the monodromy has cycles
  obtain ⟨w₁, L₁, hw₁, hL₁, -⟩ := id hw
  obtain ⟨w₂, L₂, hw₂, hL₂, -⟩ := id hK
  obtain ⟨L₃, hL₃, -⟩ := hL₂.exists_isotopic_of_mk_eq (hw₂.trans hw₁.symm)
  obtain rfl : k = numCycles (strandPerm w) := hL₃.eq_numCycles.trans hL₁.eq_numCycles.symm
  have hf : ∀ a, ∃! c, π.SameCycle (e.symm (f₀ c)) a := by
    intro a
    have hiff : ∀ c, π.SameCycle (e.symm (f₀ c)) a ↔ (strandPerm w).SameCycle (f₀ c) (e a) := by
      intro c
      have h := sameCycle_conj_iff e π (e.symm (f₀ c)) (e a)
      rw [hπw, e.apply_symm_apply, e.symm_apply_apply] at h
      exact h.symm
    obtain ⟨c, hc1, hc2⟩ := hf₀' (e a)
    exact ⟨c, (hiff c).2 hc1, fun c' hc' => hc2 c' ((hiff c').1 hc')⟩
  have hper : ∀ c, Function.minimalPeriod π (e.symm (f₀ c)) =
      Function.minimalPeriod (strandPerm w) (f₀ c) := fun c => by
    have h := minimalPeriod_conj e π (e.symm (f₀ c))
    rw [hπw, e.apply_symm_apply] at h
    exact h.symm
  let L := strandLink π (fun a θ => (r a θ, z a θ)) (fun c => e.symm (f₀ c)) hf
    (fun a => (hc.contDiff_r a).prodMk (hc.contDiff_z a))
    (fun a θ => Prod.ext (hc.shift_r a θ) (hc.shift_z a θ))
    (fun θ a b hab => hc.inj θ a b (congrArg Prod.fst hab) (congrArg Prod.snd hab))
    (fun a θ => hc.pos a θ)
  have hiso : L.IsotopicB (closedBraid w f₀ hf₀') :=
    isotopic_of_confHomotopic (r := fun b => r (e.symm b)) (z := fun b => z (e.symm b))
      ⟨R, Z, hR, hZ, hI, hR0, hZ0, hR1, hZ1⟩ f₀ hf₀' L _
      (fun c t => by rw [← hper]; rfl) (closedBraid_apply w f₀ hf₀')
  exact ⟨fun c => e.symm (f₀ c), L, hf, fun c t => strandLink_apply .., hiso.equivalent.trans
    (hw.equivalent hK)⟩

end Braid

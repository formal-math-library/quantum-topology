/-
Cones on the subdivided frontier of a matched piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.SubdivisionWalks
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Matched

/-!
# Cones relative to the frontier

A subdivision of the target pulls back to the frontier of a matched piece, as the map of the
frontier is simplicial.  A cone set consists of pulled back vertices in one simplex of the frontier
over one member of the subdivision and of centres of an increasing family of faces above them that
are not in the frontier.  Every point of the piece has unique weights on a cone set.

## Main definitions

* `LowDimensionalTopology.Tower.supportCentre`, `LowDimensionalTopology.Tower.IsPulledVertex`,
  `LowDimensionalTopology.Tower.IsCoreVertex`, `LowDimensionalTopology.Tower.IsConeSet`.

## Main results

* `LowDimensionalTopology.Tower.IsConeSet.weights_unique`: the weights are unique.
-/

open Set Function NormalSurfaces Manifold3
open NormalSurfaces.Conjugacy (faceSet mem_faceSet convex_faceSet)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {s : ℕ} {dY dZ d : ℕ × List (List ℕ)} {X : Set (EuclideanSpace ℝ (Fin 3))}
  {g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ}
  {P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)} {f : Fin (d.1 + 1) → Fin (dY.1 + 1)}
  {π : Fin (d.1 + 1) → Fin (d.1 + 1) → List (Fin (dY.1 + 1))}
  {R : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ}

/-- The centre of the face on the labels `G`. -/
def supportCentre {n : ℕ} (G : Finset (Fin n)) : Fin n → ℝ :=
  fun i => if i ∈ G then (G.card : ℝ)⁻¹ else 0

/-- The support of a centre. -/
theorem supportCentre_ne_zero {n : ℕ} {G : Finset (Fin n)} {i : Fin n} :
    supportCentre G i ≠ 0 ↔ i ∈ G := by
  unfold supportCentre
  split_ifs with h
  · simpa [h] using Finset.card_ne_zero.2 ⟨i, h⟩
  · simp [h]

/-- A weight on the piece over a vertex of the subdivision. -/
def IsPulledVertex (dZ : ℕ × List (List ℕ)) (R : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ)
    (d : ℕ × List (List ℕ)) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ)
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (a : Fin (d.1 + 1) → ℝ) : Prop :=
  a ∈ tetrahedraSpace d ∧ P a ∈ frontier X ∧
    ∃ z : Fin (dZ.1 + 1), (z : ℕ) ∈ dZ.2.flatten ∧ g (P a) = R (Pi.single z 1)

/-- The centre of a face off the frontier. -/
def IsCoreVertex (d : ℕ × List (List ℕ)) (X : Set (EuclideanSpace ℝ (Fin 3)))
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (a : Fin (d.1 + 1) → ℝ) : Prop :=
  P a ∉ frontier X ∧ ∃ G, a = supportCentre G

/-- On the frontier the map of a piece is linear in the weights. -/
theorem IsPulledPiece.exists_frontierLinear (hp : IsPulledPiece s dY X g d P f π) :
    ∃ G₀ : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ,
      (∀ a ∈ tetrahedraSpace d, P a ∈ frontier X → g (P a) = G₀ a) ∧
      ∀ i, G₀ (Pi.single i 1) = g (P (Pi.single i 1)) :=
  ⟨∑ i, (LinearMap.proj i : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] ℝ).smulRight (g (P (Pi.single i 1))),
    fun a ha hax => by
      rw [hp.linear_frontier a ha hax]
      simp,
    fun i => by simp [Pi.single_apply]⟩

/-- The vertices of a cone relative to the frontier. -/
structure IsConeSet (dZ : ℕ × List (List ℕ))
    (R : (Fin (dZ.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ) (d : ℕ × List (List ℕ))
    (X : Set (EuclideanSpace ℝ (Fin 3))) (g : EuclideanSpace ℝ (Fin 3) → Fin (dY.1 + 1) → ℝ)
    (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin (d.1 + 1) → ℝ)) : Prop where
  vertex : ∀ a ∈ S, IsPulledVertex dZ R d X g P a ∨ IsCoreVertex d X P a
  member : ∃ l ∈ d.2, ∀ a ∈ S, a ∈ faceSet d.1 l
  core_chain : ∀ a ∈ S, ∀ b ∈ S, IsCoreVertex d X P a → IsCoreVertex d X P b →
    (∀ i, a i ≠ 0 → b i ≠ 0) ∨ ∀ i, b i ≠ 0 → a i ≠ 0
  pulled_below : ∀ a ∈ S, ∀ b ∈ S, IsPulledVertex dZ R d X g P a → IsCoreVertex d X P b →
    ∀ i, a i ≠ 0 → b i ≠ 0
  /-- The pulled vertices lie over one member. -/
  over_member : ∀ a ∈ S, IsPulledVertex dZ R d X g P a → ∃ L ∈ dZ.2, ∀ b ∈ S,
    IsPulledVertex dZ R d X g P b →
      ∃ z : Fin (dZ.1 + 1), (z : ℕ) ∈ L ∧ g (P b) = R (Pi.single z 1)
  /-- The pulled vertices lie in one simplex of the frontier. -/
  frontier_face : ∀ v ∈ tetrahedraSpace d,
    (∀ i, v i ≠ 0 → ∃ a ∈ S, IsPulledVertex dZ R d X g P a ∧ a i ≠ 0) → P v ∈ frontier X

namespace IsConeSet

variable {S T : Finset (Fin (d.1 + 1) → ℝ)} {c : (Fin (d.1 + 1) → ℝ) → ℝ}

/-- A part of a cone set is one. -/
theorem subset (h : IsConeSet dZ R d X g P S) (hTS : T ⊆ S) : IsConeSet dZ R d X g P T where
  vertex a ha := h.vertex a (hTS ha)
  member := let ⟨l, hl, hS⟩ := h.member; ⟨l, hl, fun a ha => hS a (hTS ha)⟩
  core_chain a ha b hb := h.core_chain a (hTS ha) b (hTS hb)
  pulled_below a ha b hb := h.pulled_below a (hTS ha) b (hTS hb)
  over_member a ha hp :=
    let ⟨L, hL, hS⟩ := h.over_member a (hTS ha) hp
    ⟨L, hL, fun b hb => hS b (hTS hb)⟩
  frontier_face v hv hS :=
    h.frontier_face v hv fun i hi => let ⟨a, ha, h⟩ := hS i hi; ⟨a, hTS ha, h⟩

/-- The total of a combination is the sum of its coordinates. -/
theorem sum_coord (h : IsConeSet dZ R d X g P S) :
    ∑ i, (∑ a ∈ S, c a • a) i = ∑ a ∈ S, c a := by
  obtain ⟨l, -, hS⟩ := h.member
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a ha => by rw [← Finset.mul_sum, (hS a ha).1.2, mul_one]

/-- A scaled combination is a weight of the member. -/
theorem scaled_mem (h : IsConeSet dZ R d X g P S) (hc : ∀ a, 0 ≤ c a)
    (hpos : ∑ a ∈ S, c a ≠ 0) :
    (∑ a ∈ S, c a)⁻¹ • (∑ a ∈ S, c a • a) ∈ tetrahedraSpace d := by
  obtain ⟨l, hl, hS⟩ := h.member
  refine faceSet_member_subset hl ?_
  rw [Finset.smul_sum]
  simp only [smul_smul]
  exact (convex_faceSet d.1 l).sum_mem
    (fun a _ => mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun a _ => hc a)) (hc a))
    (by rw [← Finset.mul_sum, inv_mul_cancel₀ hpos]) hS

/-- A coordinate of a combination vanishes only where all its vertices do. -/
theorem coord_ne_zero (h : IsConeSet dZ R d X g P S) (hc : ∀ a, 0 ≤ c a)
    {a : Fin (d.1 + 1) → ℝ} (ha : a ∈ S) (hca : c a ≠ 0) {i : Fin (d.1 + 1)} (hai : a i ≠ 0) :
    (∑ b ∈ S, c b • b) i ≠ 0 := by
  obtain ⟨l, -, hS⟩ := h.member
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine (lt_of_lt_of_le (mul_pos ((hc a).lt_of_ne' hca) (((hS a ha).1.1 i).lt_of_ne' hai)) ?_).ne'
  exact Finset.single_le_sum (f := fun b => c b * b i)
    (fun b hb => mul_nonneg (hc b) ((hS b hb).1.1 i)) ha

/-- The centres in a cone set have a largest one. -/
theorem exists_top (h : IsConeSet dZ R d X g P S) (p : (Fin (d.1 + 1) → ℝ) → Prop)
    (hp : ∃ a ∈ S, p a ∧ IsCoreVertex d X P a) :
    ∃ b ∈ S, p b ∧ IsCoreVertex d X P b ∧
      ∀ a ∈ S, p a → IsCoreVertex d X P a → ∀ i, a i ≠ 0 → b i ≠ 0 := by
  classical
  obtain ⟨b, hb, hmax⟩ := (S.filter fun a => p a ∧ IsCoreVertex d X P a).exists_max_image
    (fun a => (Finset.univ.filter fun i => a i ≠ 0).card)
    (let ⟨a, ha, h⟩ := hp; ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩)
  obtain ⟨hbS, hpb, hbc⟩ := Finset.mem_filter.1 hb
  refine ⟨b, hbS, hpb, hbc, fun a ha hpa hac => ?_⟩
  rcases h.core_chain a ha b hbS hac hbc with h' | h'
  · exact h'
  · intro i hi
    have hsub : (Finset.univ.filter fun i => b i ≠ 0) ⊆ Finset.univ.filter fun i => a i ≠ 0 :=
      fun j hj => by simpa using h' j (by simpa using hj)
    have := Finset.eq_of_subset_of_card_le hsub
      (hmax a (Finset.mem_filter.2 ⟨ha, hpa, hac⟩))
    simpa using (this ▸ by simpa using hi :
      i ∈ Finset.univ.filter fun i => b i ≠ 0)

variable (hp : IsMatchedPiece s dY X g d P f π)
include hp

/-- A combination with a centre: its point is off the frontier, and the top centre has the
support of the combination and a label that no other vertex has. -/
theorem exists_peel (h : IsConeSet dZ R d X g P S) (hc : ∀ a, 0 ≤ c a)
    (hcore : ∃ a ∈ S, c a ≠ 0 ∧ IsCoreVertex d X P a) :
    (∑ a ∈ S, c a ≠ 0) ∧ P ((∑ a ∈ S, c a)⁻¹ • (∑ a ∈ S, c a • a)) ∉ frontier X ∧
    ∃ b ∈ S, c b ≠ 0 ∧ IsCoreVertex d X P b ∧
      (∀ i, (∑ a ∈ S, c a • a) i ≠ 0 ↔ b i ≠ 0) ∧
      ∃ i, b i ≠ 0 ∧ (∑ a ∈ S, c a • a) i = c b * b i := by
  classical
  obtain ⟨l, hl, hS⟩ := h.member
  obtain ⟨b, hb, hcb, hbc, htop⟩ := h.exists_top (fun a => c a ≠ 0) hcore
  have hall : ∀ a ∈ S, c a ≠ 0 → ∀ i, a i ≠ 0 → b i ≠ 0 := fun a ha hca => by
    rcases h.vertex a ha with hv | hv
    · exact h.pulled_below a ha b hb hv hbc
    · exact htop a ha hca hv
  have hsupp : ∀ i, (∑ a ∈ S, c a • a) i ≠ 0 ↔ b i ≠ 0 := fun i => by
    refine ⟨fun hi => ?_, h.coord_ne_zero hc hb hcb⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact hall a ha (left_ne_zero_of_mul hne) i (right_ne_zero_of_mul hne)
  have htot : ∑ a ∈ S, c a ≠ 0 :=
    (lt_of_lt_of_le ((hc b).lt_of_ne' hcb) (Finset.single_le_sum (fun a _ => hc a) hb)).ne'
  refine ⟨htot, fun hfr => hbc.1 (hp.frontier_faces _ (h.scaled_mem hc htot) b
    (faceSet_member_subset hl (hS b hb)) (fun i hi => ?_) hfr), b, hb, hcb, hbc, hsupp, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero] at hi
    exact not_not.1 fun hbi => (hsupp i).2 hbi (hi.resolve_left (inv_ne_zero htot))
  -- a label that no other vertex has
  obtain ⟨G, hG⟩ := id hbc.2
  obtain ⟨i, hi, hmiss⟩ : ∃ i, b i ≠ 0 ∧ ∀ a ∈ S, a ≠ b → c a ≠ 0 → a i = 0 := by
    by_cases hother : ∃ a ∈ S, (c a ≠ 0 ∧ a ≠ b) ∧ IsCoreVertex d X P a
    · obtain ⟨a₁, ha₁, ⟨hca₁, hab⟩, hac, htop₁⟩ := h.exists_top (fun a => c a ≠ 0 ∧ a ≠ b) hother
      obtain ⟨G₁, hG₁⟩ := id hac.2
      obtain ⟨i, hi, hi'⟩ : ∃ i, b i ≠ 0 ∧ a₁ i = 0 := by
        by_contra! hn
        refine hab (hG₁.trans (.trans (congrArg supportCentre (Finset.ext fun i => ?_)) hG.symm))
        rw [← supportCentre_ne_zero, ← supportCentre_ne_zero (G := G), ← hG, ← hG₁]
        exact ⟨hall a₁ ha₁ hca₁ i, hn i⟩
      refine ⟨i, hi, fun a ha hne hca => not_not.1 fun hai => ?_⟩
      rcases h.vertex a ha with hv | hv
      · exact h.pulled_below a ha a₁ ha₁ hv hac i hai hi'
      · exact htop₁ a ha ⟨hca, hne⟩ hv i hai hi'
    · by_contra! hn
      refine hbc.1 (h.frontier_face b (faceSet_member_subset hl (hS b hb)) fun i hi => ?_)
      obtain ⟨a, ha, hne, hca, hai⟩ := hn i hi
      exact ⟨a, ha, (h.vertex a ha).resolve_right fun hv => hother ⟨a, ha, ⟨hca, hne⟩, hv⟩, hai⟩
  refine ⟨i, hi, ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_single b (fun a ha hne => ?_) fun h' => absurd hb h'
  by_cases hca : c a = 0
  · simp [hca]
  · simp [hmiss a ha hne hca]

/-- A combination without a centre is a weight over the subdivision. -/
theorem map_pulled (hR : IsSubdividedTarget s dY dZ R) (h : IsConeSet dZ R d X g P S)
    (hc : ∀ a, 0 ≤ c a) (hnone : ∀ a ∈ S, c a ≠ 0 → IsPulledVertex dZ R d X g P a)
    (htot : ∑ a ∈ S, c a ≠ 0) {z : (Fin (d.1 + 1) → ℝ) → Fin (dZ.1 + 1)}
    (hz : ∀ a, IsPulledVertex dZ R d X g P a →
      (z a : ℕ) ∈ dZ.2.flatten ∧ g (P a) = R (Pi.single (z a) 1)) :
    P ((∑ a ∈ S, c a)⁻¹ • (∑ a ∈ S, c a • a)) ∈ frontier X ∧
    (∑ a ∈ S, c a)⁻¹ • (∑ a ∈ S, c a • Pi.single (z a) 1) ∈ tetrahedraSpace dZ ∧
    g (P ((∑ a ∈ S, c a)⁻¹ • (∑ a ∈ S, c a • a))) =
      R ((∑ a ∈ S, c a)⁻¹ • (∑ a ∈ S, c a • Pi.single (z a) 1)) := by
  classical
  set m := ∑ a ∈ S, c a
  have hfr : P (m⁻¹ • ∑ a ∈ S, c a • a) ∈ frontier X := by
    refine h.frontier_face _ (h.scaled_mem hc htot) fun i hi => ?_
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hi
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hi)
    exact ⟨a, ha, hnone a ha (left_ne_zero_of_mul hne), right_ne_zero_of_mul hne⟩
  refine ⟨hfr, ?_, ?_⟩
  · obtain ⟨a, ha, hca⟩ := Finset.exists_ne_zero_of_sum_ne_zero htot
    obtain ⟨L, hL, hS⟩ := h.over_member a ha (hnone a ha hca)
    refine faceSet_member_subset hL ?_
    rw [← Finset.sum_filter_of_ne (p := fun a => c a ≠ 0)
      (fun b _ hb hcb => hb (by rw [hcb, zero_smul])), Finset.smul_sum]
    simp only [smul_smul]
    refine (convex_faceSet dZ.1 L).sum_mem
      (fun b _ => mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun b _ => hc b)) (hc b)) ?_ ?_
    · rw [← Finset.mul_sum, Finset.sum_filter_ne_zero, inv_mul_cancel₀ htot]
    · intro b hb
      obtain ⟨hb, hcb⟩ := Finset.mem_filter.1 hb
      obtain ⟨w, hw, hgw⟩ := hS b hb (hnone b hb hcb)
      obtain ⟨l', hl', hz'⟩ := List.mem_flatten.1 (hz b (hnone b hb hcb)).1
      have he := hR.injOn (faceSet_member_subset hl' (single_mem_faceSet hz'))
        (faceSet_member_subset hL (single_mem_faceSet hw))
        ((hz b (hnone b hb hcb)).2.symm.trans hgw)
      rw [he]
      exact single_mem_faceSet hw
  · obtain ⟨G₀, hG₀, -⟩ := hp.exists_frontierLinear
    rw [hG₀ _ (h.scaled_mem hc htot) hfr, map_smul, map_sum, map_smul R, map_sum R]
    refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
    by_cases hca : c a = 0
    · simp [hca]
    · have hv := hnone a ha hca
      rw [map_smul, map_smul, ← hG₀ a hv.1 hv.2.1, (hz a hv).2]

/-- **The weights on cone sets are unique.** -/
theorem weights_unique (hR : IsSubdividedTarget s dY dZ R) (h : IsConeSet dZ R d X g P S)
    (h' : IsConeSet dZ R d X g P T) {c' : (Fin (d.1 + 1) → ℝ) → ℝ} (hc : ∀ a, 0 ≤ c a)
    (hc' : ∀ a, 0 ≤ c' a) (hS : ∀ a ∉ S, c a = 0) (hT : ∀ a ∉ T, c' a = 0)
    (he : ∑ a ∈ S, c a • a = ∑ a ∈ T, c' a • a) : c = c' := by
  classical
  suffices ∀ (n : ℕ) (S T : Finset (Fin (d.1 + 1) → ℝ)) (c c' : (Fin (d.1 + 1) → ℝ) → ℝ),
      S.card ≤ n → IsConeSet dZ R d X g P S → IsConeSet dZ R d X g P T → (∀ a, 0 ≤ c a) →
      (∀ a, 0 ≤ c' a) → (∀ a ∉ S, c a = 0) → (∀ a ∉ T, c' a = 0) →
      ∑ a ∈ S, c a • a = ∑ a ∈ T, c' a • a → c = c' by
    exact this _ S T c c' le_rfl h h' hc hc' hS hT he
  clear! S T c c'
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S T c c' hn h h' hc hc' hS hT he
    have htot : ∑ a ∈ S, c a = ∑ a ∈ T, c' a := by rw [← h.sum_coord, he, h'.sum_coord]
    by_cases hcore : ∃ a ∈ S, c a ≠ 0 ∧ IsCoreVertex d X P a
    · obtain ⟨hm, hoff, b, hb, -, hbc, hsupp, i, hi, hbi⟩ := h.exists_peel hp hc hcore
      by_cases hcore' : ∃ a ∈ T, c' a ≠ 0 ∧ IsCoreVertex d X P a
      · obtain ⟨-, -, b', hb', -, hbc', hsupp', j, hj, hbj⟩ := h'.exists_peel hp hc' hcore'
        obtain ⟨G, rfl⟩ := id hbc.2
        obtain ⟨G', rfl⟩ := id hbc'.2
        obtain rfl : G = G' := Finset.ext fun k => by
          rw [← supportCentre_ne_zero, ← supportCentre_ne_zero (G := G'), ← hsupp, ← hsupp', he]
        have hβ : ∀ k, supportCentre G k ≠ 0 → supportCentre G k = (G.card : ℝ)⁻¹ := fun k hk => by
          simp [supportCentre, supportCentre_ne_zero.1 hk]
        have hge : ∀ (S : Finset (Fin (d.1 + 1) → ℝ)) (c : (Fin (d.1 + 1) → ℝ) → ℝ),
            IsConeSet dZ R d X g P S → (∀ a, 0 ≤ c a) → supportCentre G ∈ S → ∀ k,
            c (supportCentre G) * supportCentre G k ≤ (∑ a ∈ S, c a • a) k := by
          intro S c h hc hb k
          obtain ⟨l, -, hl⟩ := h.member
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          exact Finset.single_le_sum (f := fun a => c a * a k)
            (fun a ha => mul_nonneg (hc a) ((hl a ha).1.1 k)) hb
        have heq : c (supportCentre G) = c' (supportCentre G) := by
          have h₁ := hge T c' h' hc' hb' i
          rw [← he, hbi, hβ i hi] at h₁
          have h₂ := hge S c h hc hb j
          rw [he, hbj, hβ j hj] at h₂
          have hpos : (0 : ℝ) < (G.card : ℝ)⁻¹ :=
            inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, supportCentre_ne_zero.1 hi⟩))
          exact le_antisymm (le_of_mul_le_mul_right h₂ hpos) (le_of_mul_le_mul_right h₁ hpos)
        have := ih (n - 1) (by have := Finset.card_pos.2 ⟨_, hb⟩; omega) (S.erase (supportCentre G))
          (T.erase (supportCentre G)) (Function.update c (supportCentre G) 0)
          (Function.update c' (supportCentre G) 0)
          (by rw [Finset.card_erase_of_mem hb]; omega) (h.subset (Finset.erase_subset _ _))
          (h'.subset (Finset.erase_subset _ _))
          (fun a => by by_cases e : a = supportCentre G <;> simp [e, hc a])
          (fun a => by by_cases e : a = supportCentre G <;> simp [e, hc' a])
          (fun a ha => by by_cases e : a = supportCentre G <;> simp_all)
          (fun a ha => by by_cases e : a = supportCentre G <;> simp_all) (by
            rw [← Finset.add_sum_erase S _ hb, ← Finset.add_sum_erase T _ hb', heq,
              add_right_inj] at he
            rw [Finset.sum_congr rfl fun a ha => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)],
              he]
            exact Finset.sum_congr rfl fun a ha => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)])
        funext a
        by_cases e : a = supportCentre G
        · rw [e, heq]
        · simpa [Function.update_of_ne e] using congrFun this a
      · exfalso
        simp only [not_exists, not_and] at hcore'
        choose! z hz using fun a (h : IsPulledVertex dZ R d X g P a) => h.2.2
        have := (h'.map_pulled hp hR hc'
          (fun a ha hca => (h'.vertex a ha).resolve_right (hcore' a ha hca)) (htot ▸ hm) hz).1
        rw [← htot, ← he] at this
        exact hoff this
    · by_cases hm : ∑ a ∈ S, c a = 0
      · funext a
        have h0 : ∀ (S : Finset (Fin (d.1 + 1) → ℝ)) (c : (Fin (d.1 + 1) → ℝ) → ℝ),
            (∀ a, 0 ≤ c a) → (∀ a ∉ S, c a = 0) → ∑ a ∈ S, c a = 0 → c a = 0 := by
          intro S c hc hS hm
          by_cases ha : a ∈ S
          · exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hc b).1 hm a ha
          · exact hS a ha
        rw [h0 S c hc hS hm, h0 T c' hc' hT (htot ▸ hm)]
      simp only [not_exists, not_and] at hcore
      choose! z hz using fun a (h : IsPulledVertex dZ R d X g P a) => h.2.2
      have hnone : ∀ a ∈ S, c a ≠ 0 → IsPulledVertex dZ R d X g P a :=
        fun a ha hca => (h.vertex a ha).resolve_right (hcore a ha hca)
      obtain ⟨hfr, hmem, hval⟩ := h.map_pulled hp hR hc hnone hm hz
      have hcore' : ∀ a ∈ T, c' a ≠ 0 → IsPulledVertex dZ R d X g P a := fun a ha hca =>
        (h'.vertex a ha).resolve_right fun hv => by
          have := (h'.exists_peel hp hc' ⟨a, ha, hca, hv⟩).2.1
          rw [← htot, ← he] at this
          exact this hfr
      obtain ⟨-, hmem', hval'⟩ := h'.map_pulled hp hR hc' hcore' (htot ▸ hm) hz
      rw [← htot, ← he, hval] at hval'
      rw [← htot] at hmem'
      have hzz : ∑ a ∈ S, c a • Pi.single (M := fun _ => ℝ) (z a) 1 =
          ∑ a ∈ T, c' a • Pi.single (z a) 1 :=
        smul_right_injective _ (inv_ne_zero hm) (hR.injOn hmem hmem' hval')
      have hzinj : ∀ a b, IsPulledVertex dZ R d X g P a → IsPulledVertex dZ R d X g P b →
          z a = z b → a = b := fun a b ha hb e => by
        refine hp.injOn ha.1 hb.1 (hp.bijOn.injOn ha.2.1 hb.2.1 ?_)
        rw [(hz a ha).2, (hz b hb).2, e]
      funext a₀
      by_cases hv : IsPulledVertex dZ R d X g P a₀
      · have hext : ∀ (S : Finset (Fin (d.1 + 1) → ℝ)) (c : (Fin (d.1 + 1) → ℝ) → ℝ),
            (∀ a ∉ S, c a = 0) → (∀ a ∈ S, c a ≠ 0 → IsPulledVertex dZ R d X g P a) →
            (∑ a ∈ S, c a • Pi.single (M := fun _ => ℝ) (z a) 1) (z a₀) = c a₀ := by
          intro S c hS hnone
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single a₀ (fun b hb hne => ?_) fun hn => by simp [hS a₀ hn]]
          · simp
          · by_cases hcb : c b = 0
            · simp [hcb]
            · rw [Pi.single_eq_of_ne (fun e => hne (hzinj b a₀ (hnone b hb hcb) hv e.symm)),
                mul_zero]
        rw [← hext S c hS hnone, hzz, hext T c' hT hcore']
      · have h0 : ∀ (S : Finset (Fin (d.1 + 1) → ℝ)) (c : (Fin (d.1 + 1) → ℝ) → ℝ),
            (∀ a ∉ S, c a = 0) → (∀ a ∈ S, c a ≠ 0 → IsPulledVertex dZ R d X g P a) →
              c a₀ = 0 := by
          intro S c hS hnone
          by_cases ha : a₀ ∈ S
          · exact not_not.1 fun hne => hv (hnone a₀ ha hne)
          · exact hS a₀ ha
        rw [h0 S c hS hnone, h0 T c' hT hcore']

end IsConeSet

end LowDimensionalTopology.Tower

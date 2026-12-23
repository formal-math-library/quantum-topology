/-
Words on the edges of placed triangles shortened to single letters by midpoints.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Placed
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Short edges

A cocycle of a surface with values in a free group gives a reduced word to every edge.  The longest
edge is split at its midpoint, the new vertex getting the first half of the word: the new edges
have at most the longer half.  So finitely many midpoints leave single letters.

## Main definitions

* `LowDimensionalTopology.Tower.IsCocycle`.
* `LowDimensionalTopology.Tower.IsAnchored`: every refined vertex has an old vertex of its triangle.
* `LowDimensionalTopology.Tower.transfer`: the values at the refined vertices.
* `LowDimensionalTopology.Tower.CarriesCocycles`: every cocycle mod 2 of the refinement is carried over.

## Main results

* `LowDimensionalTopology.Tower.exists_forall_count_eq_zero`: the count of the splits.
* `LowDimensionalTopology.Tower.exists_short_cocycle`: **single letters on the edges**.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α κ G : Type*}

/-- Values on the pairs of points that multiply round every triangle. -/
structure IsCocycle [Group G] (T : Finset (Finset α)) (φ : α → α → G) : Prop where
  self : ∀ x, φ x x = 1
  inv : ∀ x y, φ y x = (φ x y)⁻¹
  mul : ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, φ x y * φ y z = φ x z

/-- Every triangle of the refinement lies in an old one, whose vertices hold the anchors of its
vertices. -/
def IsAnchored {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (T S : Finset (Finset V)) (ρ : V → V) : Prop :=
  ∀ s ∈ S, ∃ t ∈ T, s.image ρ ⊆ t ∧ convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V)

/-- The values between points with anchors and offsets from them. -/
def transfer [Group G] (φ : α → α → G) (ρ : α → α) (ω : α → G) (x y : α) : G :=
  (ω x)⁻¹ * φ (ρ x) (ρ y) * ω y

section Transfer

variable [Group G] {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
  {T S : Finset (Finset V)} {φ : V → V → G} {ρ : V → V} {ω : V → G} {a b : V}

/-- Every cocycle mod 2 of the refinement is one of the old triangles carried over. -/
def CarriesCocycles {V : Type*} [DecidableEq V] (T S : Finset (Finset V)) (ρ : V → V) : Prop :=
  ∀ θ : V → V → Multiplicative (ZMod 2), IsCocycle S θ →
    ∃ φ, IsCocycle T φ ∧ ∃ ω : V → Multiplicative (ZMod 2),
      ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, θ x y = Tower.transfer φ ρ ω x y

omit [AddCommGroup V] [Module ℝ V] [DecidableEq V] in
/-- Values that multiply once round every triangle are a cocycle. -/
theorem IsCocycle.of_triangle [DecidableEq V] {θ : V → V → G} (hself : ∀ x, θ x x = 1)
    (hinv : ∀ x y, θ y x = (θ x y)⁻¹)
    (h : ∀ t ∈ T, ∃ a b c, t = {a, b, c} ∧ θ a b * θ b c = θ a c) : IsCocycle T θ := by
  refine ⟨hself, hinv, fun t ht => ?_⟩
  obtain ⟨a, b, c, rfl, habc⟩ := h t ht
  have hbc : θ b c = (θ a b)⁻¹ * θ a c := by rw [← habc]; group
  have hba := hinv a b
  have hca := hinv a c
  have hcb := hinv b c
  have key : ∀ x ∈ ({a, b, c} : Finset V), ∀ y ∈ ({a, b, c} : Finset V),
      θ x y = (θ a x)⁻¹ * θ a y := by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp only [hself, hba, hca, hcb, hbc, inv_one, one_mul, mul_one, mul_inv_rev, inv_inv,
        inv_mul_cancel]
  intro x hx y hy z hz
  rw [key x hx y hy, key y hy z hz, key x hx z hz]
  group

/-- The values at the refined vertices are a cocycle. -/
theorem IsCocycle.transfer (hφ : IsCocycle T φ) (h : IsAnchored T S ρ) :
    IsCocycle S (transfer φ ρ ω) := by
  refine ⟨fun x => ?_, fun x y => ?_, fun s hs x hx y hy z hz => ?_⟩
  · simp [Tower.transfer, hφ.self]
  · simp only [Tower.transfer, hφ.inv (ρ x) (ρ y)]
    group
  · obtain ⟨t, ht, hρ, -⟩ := h s hs
    have key := hφ.mul t ht _ (hρ (Finset.mem_image_of_mem ρ hx)) _
      (hρ (Finset.mem_image_of_mem ρ hy)) _ (hρ (Finset.mem_image_of_mem ρ hz))
    simp only [Tower.transfer, ← key]
    group

/-- A midpoint takes the anchor of an end. -/
theorem IsAnchored.split (h : IsAnchored T S ρ) (hsp : IsSplittable S a b (midpoint ℝ a b)) :
    IsAnchored T (splitEdge S a b (midpoint ℝ a b))
      (Function.update ρ (midpoint ℝ a b) (ρ a)) := by
  intro s hs
  obtain ⟨u, hu, hsu⟩ := mem_splitEdge.1 hs
  obtain ⟨t, ht, hρ, hhull⟩ := h u hu
  have hout : ∀ x ∈ u, Function.update ρ (midpoint ℝ a b) (ρ a) x = ρ x := fun x hx =>
    Function.update_of_ne (fun e : x = midpoint ℝ a b => hsp.notMem_of_mem hu (e ▸ hx)) _ _
  rcases hsu with ⟨-, rfl⟩ | ⟨ha, hb, hs'⟩
  · exact ⟨t, ht, (Finset.image_congr fun x hx => hout x hx).trans_subset hρ, hhull⟩
  have hmem : ∀ x ∈ s, x = midpoint ℝ a b ∨ x ∈ u := fun x hx => by
    rcases hs' with rfl | rfl <;>
      exact (Finset.mem_insert.1 hx).imp id Finset.mem_of_mem_erase
  refine ⟨t, ht, fun z hz => ?_, (convexHull_min ?_ (convex_convexHull ℝ _))⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    rcases hmem x hx with rfl | hxu
    · rw [Function.update_self]
      exact hρ (Finset.mem_image_of_mem ρ ha)
    · rw [hout x hxu]
      exact hρ (Finset.mem_image_of_mem ρ hxu)
  · intro x hx
    rcases hmem x (Finset.mem_coe.1 hx) with rfl | hxu
    · exact (convex_convexHull ℝ _).midpoint_mem (hhull (subset_convexHull ℝ _ ha))
        (hhull (subset_convexHull ℝ _ hb))
    · exact hhull (subset_convexHull ℝ _ hxu)

end Transfer

section Carries

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] {T S : Finset (Finset V)}
  {ρ : V → V} {a b : V}

omit [AddCommGroup V] [Module ℝ V] in
/-- The triangles carry their cocycles. -/
theorem carriesCocycles_refl (T : Finset (Finset V)) : CarriesCocycles T T id :=
  fun θ hθ => ⟨θ, hθ, 1, fun _ _ x _ y _ => by simp [transfer]⟩

/-- A midpoint keeps the cocycles carried. -/
theorem CarriesCocycles.split (h : CarriesCocycles T S ρ)
    (hsp : IsSplittable S a b (midpoint ℝ a b)) :
    CarriesCocycles T (splitEdge S a b (midpoint ℝ a b))
      (Function.update ρ (midpoint ℝ a b) (ρ a)) := by
  classical
  intro θ' hθ'
  set p := midpoint ℝ a b with hp
  obtain ⟨hpa, hpb⟩ := hsp.ne_ends
  set θ : V → V → Multiplicative (ZMod 2) := fun x y =>
    if x = a ∧ y = b then θ' a p * θ' p b else
      if x = b ∧ y = a then θ' b p * θ' p a else θ' x y with hθdef
  have hθ : IsCocycle S θ := by
    refine .of_triangle (fun x => ?_) (fun x y => ?_) fun t ht => ?_
    · simp only [hθdef]
      rw [if_neg fun h => hsp.ne (h.1.symm.trans h.2), if_neg fun h => hsp.ne (h.2.symm.trans h.1),
        hθ'.self]
    · by_cases h₁ : x = a ∧ y = b
      · obtain ⟨rfl, rfl⟩ := h₁
        simp [hθdef, hsp.ne, hsp.ne.symm, hθ'.inv p x, hθ'.inv y p, mul_comm]
      by_cases h₂ : x = b ∧ y = a
      · obtain ⟨rfl, rfl⟩ := h₂
        simp [hθdef, hsp.ne, hsp.ne.symm, hθ'.inv p x, hθ'.inv y p, mul_comm]
      have h₃ : ¬(y = a ∧ x = b) := fun h => h₂ ⟨h.2, h.1⟩
      have h₄ : ¬(y = b ∧ x = a) := fun h => h₁ ⟨h.2, h.1⟩
      simp only [hθdef, if_neg h₁, if_neg h₂, if_neg h₃, if_neg h₄]
      exact hθ'.inv x y
    · by_cases hab : a ∈ t ∧ b ∈ t
      · obtain ⟨c, hca, hcb, hcp, htc, e₁, e₂⟩ := hsp.exists_eq ht hab.1 hab.2
        refine ⟨a, b, c, htc, ?_⟩
        have m₁ := hθ'.mul _ (mem_splitEdge.2 ⟨t, ht, .inr ⟨hab.1, hab.2, .inl rfl⟩⟩) p
          (by simp [e₁]) b (by simp [e₁]) c (by simp [e₁])
        have m₂ := hθ'.mul _ (mem_splitEdge.2 ⟨t, ht, .inr ⟨hab.1, hab.2, .inr rfl⟩⟩) a
          (by simp [e₂]) p (by simp [e₂]) c (by simp [e₂])
        simp [hθdef, hsp.ne, hsp.ne.symm, hca, hcb, mul_assoc, m₁, m₂]
      · obtain ⟨x, y, z, -, -, -, rfl⟩ := Finset.card_eq_three.1 (hsp.card_eq t ht)
        refine ⟨x, y, z, rfl, ?_⟩
        have hne : ∀ u ∈ ({x, y, z} : Finset V), ∀ v ∈ ({x, y, z} : Finset V),
            θ u v = θ' u v := fun u hu v hv => by
          simp only [hθdef]
          rw [if_neg fun h : u = a ∧ v = b => hab ⟨h.1 ▸ hu, h.2 ▸ hv⟩,
            if_neg fun h : u = b ∧ v = a => hab ⟨h.2 ▸ hv, h.1 ▸ hu⟩]
        rw [hne x (by simp) y (by simp), hne y (by simp) z (by simp), hne x (by simp) z (by simp)]
        exact hθ'.mul _ (mem_splitEdge.2 ⟨_, ht, .inl ⟨hab, rfl⟩⟩) x (by simp) y (by simp) z
          (by simp)
  obtain ⟨φ, hφ, ω, hω⟩ := h θ hθ
  refine ⟨φ, hφ, Function.update ω p (ω a * θ' a p), fun f hf x hx y hy => ?_⟩
  rw [hsp.edges_splitEdge, Finset.mem_union, Finset.mem_image] at hf
  rcases hf with hf | ⟨v, hv, rfl⟩
  · obtain ⟨hne, hfS⟩ := Finset.mem_erase.1 hf
    obtain ⟨hf2, t, ht, hft⟩ := TriangleSurface.mem_edges.1 hfS
    have hxp : x ≠ p := fun e => hsp.notMem_of_mem ht (e ▸ hft hx)
    have hyp : y ≠ p := fun e => hsp.notMem_of_mem ht (e ▸ hft hy)
    have hxy : θ x y = θ' x y := by
      have hnot : ¬(a ∈ f ∧ b ∈ f) := fun h => hne (Finset.eq_of_subset_of_card_le
        (by simp [Finset.insert_subset_iff, h.1, h.2])
        (by rw [hf2, Finset.card_pair hsp.ne])).symm
      simp only [hθdef]
      rw [if_neg fun h : x = a ∧ y = b => hnot ⟨h.1 ▸ hx, h.2 ▸ hy⟩,
        if_neg fun h : x = b ∧ y = a => hnot ⟨h.2 ▸ hy, h.1 ▸ hx⟩]
    rw [← hxy, hω f hfS x hx y hy]
    simp [transfer, hxp, hyp]
  · obtain ⟨t, ht, hat, hbt, hvt⟩ := IsSplittable.mem_corners.1 hv
    have hvp : v ≠ p := fun e => hsp.notMem_of_mem ht (e ▸ hvt)
    obtain ⟨c, hca, hcb, hcp, htc, e₁, e₂⟩ := hsp.exists_eq ht hat hbt
    have hθav : θ a v = θ' a p * θ' p v := by
      rw [htc] at hvt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvt
      rcases hvt with rfl | rfl | rfl
      · rw [hθ.self, hθ'.inv v p, mul_inv_cancel]
      · simp [hθdef]
      · simp only [hθdef]
        rw [if_neg fun h => hcb h.2, if_neg fun h => hca h.2]
        exact (hθ'.mul _ (mem_splitEdge.2 ⟨t, ht, .inr ⟨hat, hbt, .inr rfl⟩⟩) a
          (by simp [e₂]) p (by simp [e₂]) v (by simp [e₂])).symm
    have hpv : θ' p v = transfer φ (Function.update ρ p (ρ a))
        (Function.update ω p (ω a * θ' a p)) p v := by
      have e : transfer φ ρ ω a v = θ a v := by
        rcases eq_or_ne a v with rfl | hav
        · simp [transfer, hφ.self, hθ.self]
        · exact (hω {a, v} (TriangleSurface.mem_edges.2 ⟨Finset.card_pair hav, t, ht,
            by simp [Finset.insert_subset_iff, hat, hvt]⟩) a (by simp) v (by simp)).symm
      rw [hθav] at e
      simp only [transfer, Function.update_self, Function.update_of_ne hvp] at e ⊢
      rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (ω a)⁻¹, e]
      group
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp [transfer, hθ'.self, hφ.self]
    · exact hpv
    · rw [hθ'.inv p x, hpv]
      simp only [transfer, Function.update_self, Function.update_of_ne hvp, hφ.inv (ρ a) (ρ x)]
      group
    · simp [transfer, hθ'.self, hφ.self]

end Carries

/-- **The count of the splits.**  When the largest length can be made rarer at the cost of `c`
in size, the lengths become at most one at the cost of a factor exponential in the largest. -/
theorem exists_forall_count_eq_zero {σ : Type*} (size : σ → ℕ) (count : σ → ℕ → ℕ) (c : ℕ)
    (hcount : ∀ s L, count s L ≤ size s)
    (step : ∀ s L, 2 ≤ L → (∀ M, L < M → count s M = 0) → 0 < count s L →
      ∃ s', (∀ M, L < M → count s' M = 0) ∧ count s' L < count s L ∧ size s' ≤ size s + c) :
    ∀ (L : ℕ) (s : σ), (∀ M, L < M → count s M = 0) →
      ∃ s', (∀ M, 2 ≤ M → count s' M = 0) ∧ size s' ≤ (c + 1) ^ L * size s := by
  intro L
  induction L with
  | zero => exact fun s hs => ⟨s, fun M hM => hs M (by omega), by simp⟩
  | succ L ih =>
    intro s hs
    rcases Nat.lt_or_ge (L + 1) 2 with hL | hL
    · exact ⟨s, fun M hM => hs M (by omega), Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))⟩
    -- all of the largest length go first
    have inner : ∀ n s, count s (L + 1) ≤ n → (∀ M, L + 1 < M → count s M = 0) →
        ∃ s', (∀ M, L < M → count s' M = 0) ∧ size s' ≤ size s + c * n := by
      intro n
      induction n with
      | zero =>
        refine fun s hn hs => ⟨s, fun M hM => ?_, le_rfl⟩
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hM) with rfl | h
        exacts [Nat.le_zero.1 hn, hs M h]
      | succ n ihn =>
        intro s hn hs
        rcases Nat.eq_zero_or_pos (count s (L + 1)) with h0 | h0
        · refine ⟨s, fun M hM => ?_, Nat.le_add_right _ _⟩
          rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hM) with rfl | h
          exacts [h0, hs M h]
        obtain ⟨s₁, h₁, h₂, h₃⟩ := step s (L + 1) hL hs h0
        obtain ⟨s₂, h₄, h₅⟩ := ihn s₁ (by omega) h₁
        exact ⟨s₂, h₄, by rw [Nat.mul_succ]; omega⟩
    obtain ⟨s₁, h₁, h₂⟩ := inner _ s (hcount s (L + 1)) hs
    obtain ⟨s₂, h₃, h₄⟩ := ih s₁ h₁
    refine ⟨s₂, h₃, h₄.trans ?_⟩
    rw [pow_succ, mul_assoc]
    exact Nat.mul_le_mul_left _ (h₂.trans (by rw [Nat.add_one_mul]; omega))

section Halfway

open FreeGroup

variable [DecidableEq κ]

/-- Two lists agree up to where their next entries differ. -/
theorem exists_common_prefix : ∀ X Y : List (κ × Bool), ∃ P X' Y', X = P ++ X' ∧ Y = P ++ Y' ∧
    ∀ a ∈ X'.head?, ∀ b ∈ Y'.head?, a ≠ b
  | [], Y => ⟨[], [], Y, rfl, rfl, by simp⟩
  | X, [] => ⟨[], X, [], rfl, rfl, by simp⟩
  | a :: X, b :: Y => by
    by_cases h : a = b
    · obtain ⟨P, X', Y', rfl, rfl, h'⟩ := exists_common_prefix X Y
      exact ⟨a :: P, X', Y', rfl, by rw [h]; rfl, h'⟩
    · exact ⟨[], a :: X, b :: Y, rfl, rfl, by simpa using h⟩

/-- Reduced words with different first letters give a reduced quotient. -/
theorem norm_mk_invRev_append {X Y : List (κ × Bool)} (hX : IsReduced X) (hY : IsReduced Y)
    (h : ∀ a ∈ X.head?, ∀ b ∈ Y.head?, a ≠ b) :
    (FreeGroup.mk (invRev X ++ Y)).norm = X.length + Y.length := by
  have hX' : IsReduced (invRev X) := by
    have := (isReduced_toWord (x := (FreeGroup.mk X)⁻¹))
    rwa [toWord_inv, toWord_mk, hX.reduce_eq] at this
  have : IsReduced (invRev X ++ Y) := by
    refine List.isChain_append.2 ⟨hX', hY, fun a ha b hb hab => ?_⟩
    cases X with
    | nil => simp [invRev] at ha
    | cons x X =>
      have hax : a = (x.1, !x.2) := by simpa [invRev] using ha.symm
      have hne := h x (by simp) b hb
      subst hax
      rcases x with ⟨x₁, x₂⟩
      rcases b with ⟨b₁, b₂⟩
      simp only at hab ⊢
      subst hab
      cases x₂ <;> cases b₂ <;> simp at hne ⊢
  rw [FreeGroup.norm, toWord_mk, this.reduce_eq, List.length_append, invRev_length]

/-- **Half of the longest side.**  The first half of the word of the longest side of a triangle of
words is at most the longer half from the third corner. -/
theorem norm_halfway_le {x y : FreeGroup κ} {L : ℕ} (hx : x.norm = L) (hy : y.norm ≤ L)
    (hxy : (x⁻¹ * y).norm ≤ L) :
    let u := FreeGroup.mk (x.toWord.take (L / 2))
    u.norm ≤ L / 2 ∧ (u⁻¹ * x).norm ≤ L - L / 2 ∧ (u⁻¹ * y).norm ≤ L - L / 2 := by
  intro u
  set m := L / 2 with hm
  obtain ⟨P, X, Y, hX, hY, hne⟩ := exists_common_prefix x.toWord y.toWord
  have hlX : P.length + X.length = L := by rw [← List.length_append, ← hX]; exact hx
  have hlY : P.length + Y.length ≤ L := by rw [← List.length_append, ← hY]; exact hy
  have hsum : X.length + Y.length ≤ L := by
    rw [← norm_mk_invRev_append (X := X) (Y := Y)
      (List.isChain_append.1 (hX ▸ isReduced_toWord (x := x))).2.1
      (List.isChain_append.1 (hY ▸ isReduced_toWord (x := y))).2.1 hne]
    have e : x⁻¹ * y = FreeGroup.mk (invRev X ++ Y) := by
      rw [← mk_toWord (x := x), ← mk_toWord (x := y), hX, hY, ← mul_mk, ← mul_mk, ← mul_mk,
        ← inv_mk]
      group
    rwa [← e]
  refine ⟨norm_mk_le.trans (by rw [List.length_take]; exact min_le_left _ _), ?_, ?_⟩
  · have e : u⁻¹ * x = FreeGroup.mk (x.toWord.drop m) := by
      rw [inv_mul_eq_iff_eq_mul, mul_mk, List.take_append_drop, mk_toWord]
    rw [e]
    refine norm_mk_le.trans (le_of_eq ?_)
    rw [List.length_drop]
    exact congrArg (· - m) hx
  · rcases Nat.le_total m P.length with hP | hP
    · have e : u⁻¹ * y = FreeGroup.mk (P.drop m ++ Y) := by
        rw [inv_mul_eq_iff_eq_mul, mul_mk, ← List.append_assoc, hX,
          List.take_append_of_le_length hP,
          List.take_append_drop, ← hY, mk_toWord]
      rw [e]
      refine norm_mk_le.trans ?_
      rw [List.length_append, List.length_drop]
      omega
    · have e : u⁻¹ * y = (FreeGroup.mk (X.take (m - P.length)))⁻¹ * FreeGroup.mk Y := by
        show (FreeGroup.mk (x.toWord.take m))⁻¹ * y = _
        rw [hX, List.take_append, List.take_of_length_le hP, ← mul_mk, ← mk_toWord (x := y), hY,
          ← mul_mk]
        group
      rw [e]
      refine (FreeGroup.norm_mul_le _ _).trans ?_
      rw [norm_inv_eq]
      refine (Nat.add_le_add norm_mk_le norm_mk_le).trans ?_
      rw [List.length_take]
      omega

end Halfway

section Short

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V] [DecidableEq κ]

/-- **Single letters on the edges.**  From a refinement with anchors whose boundary edges have
single letters, midpoints of inner edges make one with single letters everywhere. -/
theorem exists_short_cocycle {T₀ T : Finset (Finset V)} {φ : V → V → FreeGroup κ} {ρ : V → V}
    {ω : V → FreeGroup κ} {L : ℕ} (hT : IsSurface T) (hP : HasUniqueWeights T) (hφ : IsCocycle T₀ φ)
    (hA : IsAnchored T₀ T ρ)
    (hL : ∀ e ∈ edges T, ∀ x ∈ e, ∀ y ∈ e, (transfer φ ρ ω x y).norm ≤ L)
    (hB : ∀ e ∈ boundary T, ∀ x ∈ e, ∀ y ∈ e, (transfer φ ρ ω x y).norm ≤ 1) :
    ∃ (T' : Finset (Finset V)) (ρ' : V → V) (ω' : V → FreeGroup κ), IsSurface T' ∧
      HasUniqueWeights T' ∧
      IsAnchored T₀ T' ρ' ∧
      (∀ e ∈ edges T', ∀ x ∈ e, ∀ y ∈ e, (transfer φ ρ' ω' x y).norm ≤ 1) ∧
      (⋃ t ∈ T', convexHull ℝ (t : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V) ∧
      (IsConnected T → IsConnected T') ∧ eulerChar T' = eulerChar T ∧
      boundary T' = boundary T ∧ vertices T ⊆ vertices T' ∧
      (∀ x ∈ vertices T, ρ' x = ρ x ∧ ω' x = ω x) ∧
      (CarriesCocycles T₀ T ρ → CarriesCocycles T₀ T' ρ') ∧ T'.card ≤ 7 ^ L * (3 * T.card) := by
  classical
  let ok : Finset (Finset V) × (V → V) × (V → FreeGroup κ) → Prop := fun q => IsSurface q.1 ∧
    HasUniqueWeights q.1 ∧ IsAnchored T₀ q.1 q.2.1 ∧
    (⋃ t ∈ q.1, convexHull ℝ (t : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V) ∧
    (IsConnected T → IsConnected q.1) ∧ eulerChar q.1 = eulerChar T ∧ boundary q.1 = boundary T ∧
    vertices T ⊆ vertices q.1 ∧ (∀ x ∈ vertices T, q.2.1 x = ρ x ∧ q.2.2 x = ω x) ∧
    (CarriesCocycles T₀ T ρ → CarriesCocycles T₀ q.1 q.2.1)
  let σ := {q // ok q}
  let count : σ → ℕ → ℕ := fun s M => ((edges s.1.1).filter fun e =>
    ∃ x ∈ e, ∃ y ∈ e, (transfer φ s.1.2.1 s.1.2.2 x y).norm = M).card
  let size : σ → ℕ := fun s => 3 * s.1.1.card
  have hEd : ∀ {S : Finset (Finset V)}, (∀ t ∈ S, t.card = 3) → (edges S).card ≤ 3 * S.card :=
    fun {S} h3 => by
      refine (card_biUnion_le_card_mul S _ 3 fun t ht => ?_).trans_eq (mul_comm _ _)
      rw [card_powersetCard, h3 t ht]
      rfl
  have hcount : ∀ s M, count s M ≤ size s := fun s M =>
    (card_filter_le _ _).trans (hEd s.2.1.card_eq)
  have step : ∀ s M, 2 ≤ M → (∀ N, M < N → count s N = 0) → 0 < count s M →
      ∃ s', (∀ N, M < N → count s' N = 0) ∧ count s' M < count s M ∧ size s' ≤ size s + 6 := by
    rintro ⟨⟨S, r, o⟩, hS, hSP, hSA, hU, hSc, hχ, hb, hvs, hold, hcar⟩ M hM
      htop hpos
    dsimp only at hS hSP hSA hU hSc hχ hb hvs hold hcar
    set ψ := transfer φ r o with hψdef
    have hψ : IsCocycle S ψ := hφ.transfer hSA
    have hle : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, (ψ x y).norm ≤ M := fun e he x hx y hy => by
      by_contra hc
      have := Finset.card_eq_zero.1 (htop _ (Nat.lt_of_not_le hc))
      exact Finset.eq_empty_iff_forall_notMem.1 this e
        (Finset.mem_filter.2 ⟨he, x, hx, y, hy, rfl⟩)
    obtain ⟨e, he⟩ := card_pos.1 hpos
    obtain ⟨he, a, ha, b, hb', hab⟩ := Finset.mem_filter.1 he
    dsimp only at he hab
    rw [← hψdef] at hab
    have hne : a ≠ b := by
      rintro rfl
      rw [hψ.self a, FreeGroup.norm_one] at hab
      omega
    obtain rfl : e = {a, b} := (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, ha, hb'])
      (by rw [(TriangleSurface.mem_edges.1 he).1, Finset.card_pair hne])).symm
    obtain ⟨hsp, hP', hU', hcard⟩ := hSP.exists_split hS hne he
    set p := midpoint ℝ a b with hp
    set u := FreeGroup.mk ((ψ a b).toWord.take (M / 2))
    set r' := Function.update r p (r a)
    set o' := Function.update o p (o a * u)
    have hA' : IsAnchored T₀ (splitEdge S a b p) r' := hSA.split hsp
    have hcyc : IsCocycle (splitEdge S a b p) (transfer φ r' o') := hφ.transfer hA'
    have hsame : ∀ x y, x ≠ p → y ≠ p → transfer φ r' o' x y = ψ x y := fun x y hx hy => by
      simp [r', o', ψ, transfer, hx, hy]
    -- the lengths after the split
    have hnew : ∀ f ∈ edges (splitEdge S a b p), ∀ x ∈ f, ∀ y ∈ f,
        (transfer φ r' o' x y).norm < M ∨
          (f ∈ (edges S).erase {a, b} ∧ transfer φ r' o' x y = ψ x y) := by
      intro f hf x hx y hy
      rw [hsp.edges_splitEdge, Finset.mem_union, Finset.mem_image] at hf
      rcases hf with hf | ⟨v, hv, rfl⟩
      · obtain ⟨-, t, ht, hft⟩ := TriangleSurface.mem_edges.1 (Finset.mem_of_mem_erase hf)
        exact .inr ⟨hf, hsame x y (fun e => hsp.notMem_of_mem ht (hft (e ▸ hx)))
          (fun e => hsp.notMem_of_mem ht (hft (e ▸ hy)))⟩
      · obtain ⟨t, ht, hat, hbt, hvt⟩ := IsSplittable.mem_corners.1 hv
        have hvp : v ≠ p := fun e => hsp.notMem_of_mem ht (e ▸ hvt)
        have hpair : ∀ {c d : V}, c ∈ t → d ∈ t → (ψ c d).norm ≤ M := fun {c d} hc hd => by
          rcases eq_or_ne c d with rfl | hcd
          · rw [hψ.self, FreeGroup.norm_one]; omega
          · exact hle {c, d} (TriangleSurface.mem_edges.2 ⟨Finset.card_pair hcd, t, ht,
              by simp [Finset.insert_subset_iff, hc, hd]⟩) c (by simp) d (by simp)
        have hpv : (transfer φ r' o' p v).norm < M := by
          have e : transfer φ r' o' p v = u⁻¹ * ψ a v := by
            simp [r', o', ψ, transfer, hvp, mul_assoc]
          rw [e]
          have := (norm_halfway_le (x := ψ a b) hab (hpair hat hvt) (by
            rw [← hψ.inv, hψ.mul t ht b hbt a hat v hvt]; exact hpair hbt hvt)).2.2
          exact this.trans_lt (by omega)
        left
        have hzero : (1 : FreeGroup κ).norm < M := by rw [FreeGroup.norm_one]; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rwa [hcyc.self]
        · exact hpv
        · rw [hcyc.inv, FreeGroup.norm_inv_eq]; exact hpv
        · rwa [hcyc.self]
    have hnb : ({a, b} : Finset V) ∉ boundary S := fun h => by
      have := hB _ (hb ▸ h) a (by simp) b (by simp)
      have hmem : ∀ z ∈ ({a, b} : Finset V), z ∈ vertices T := fun z hz =>
        vertices_boundary_subset (TriangleSurface.mem_vertices.2 ⟨_, hb ▸ h, hz⟩)
      have hba : ψ a b = transfer φ ρ ω a b := by
        simp [ψ, transfer, hold a (hmem a (by simp)), hold b (hmem b (by simp))]
      rw [hba] at hab
      omega
    refine ⟨⟨(splitEdge S a b p, r', o'), hsp.isSurface hS, hP', hA', hU'.trans hU,
      fun h => hsp.isConnected (hSc h), hsp.eulerChar_splitEdge.trans hχ, ?_,
      hvs.trans (by rw [hsp.vertices_splitEdge]; exact Finset.subset_insert _ _),
      fun x hx => ?_, fun h => (hcar h).split hsp⟩, fun N hN => ?_, ?_, ?_⟩
    · rw [hsp.boundary_splitEdge, if_neg hnb, hb]
    · have hxp : x ≠ p := fun e : x = p => hsp.notMem (e ▸ hvs hx)
      simpa [r', o', hxp] using hold x hx
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun f hf => ?_)
      rintro ⟨x, hx, y, hy, hxy⟩
      dsimp only at hxy
      rcases hnew f hf x hx y hy with h | ⟨hf', heq⟩
      · omega
      · rw [heq] at hxy
        have := hle f (Finset.mem_of_mem_erase hf') x hx y hy
        omega
    · refine lt_of_le_of_lt (Finset.card_le_card ?_)
        (Finset.card_erase_lt_of_mem (Finset.mem_filter.2
          ⟨he, a, by simp, b, by simp, hab⟩ : ({a, b} : Finset V) ∈
            (edges S).filter fun e => ∃ x ∈ e, ∃ y ∈ e, (ψ x y).norm = M))
      intro f hf
      obtain ⟨hf, x, hx, y, hy, hxy⟩ := Finset.mem_filter.1 hf
      dsimp only at hxy
      rcases hnew f hf x hx y hy with h | ⟨hf', heq⟩
      · omega
      · show f ∈ ((edges S).filter fun e => ∃ x ∈ e, ∃ y ∈ e, (ψ x y).norm = M).erase {a, b}
        exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hf').1, Finset.mem_filter.2
          ⟨(Finset.mem_erase.1 hf').2, x, hx, y, hy, heq ▸ hxy⟩⟩
    · show 3 * (splitEdge S a b p).card ≤ 3 * S.card + 6
      omega
  obtain ⟨⟨⟨T', ρ', ω'⟩, hok⟩, hzero, hsize⟩ :=
    exists_forall_count_eq_zero size count 6 hcount step L
    ⟨(T, ρ, ω), hT, hP, hA, rfl, id, rfl, rfl, Finset.Subset.refl _, fun _ _ => ⟨rfl, rfl⟩, id⟩
    fun N hN => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he =>
      fun ⟨x, hx, y, hy, h⟩ => absurd h (ne_of_lt ((hL e he x hx y hy).trans_lt hN)))
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, hA'⟩ := hok
  refine ⟨T', ρ', ω', h₁, h₂, h₃, fun e he x hx y hy => ?_, h₄, h₅, h₆, h₇, h₈, h₉, hA', ?_⟩
  · by_contra hc
    exact Finset.eq_empty_iff_forall_notMem.1
      (Finset.card_eq_zero.1 (hzero _ (Nat.lt_of_not_le hc))) e
      (Finset.mem_filter.2 ⟨he, x, hx, y, hy, rfl⟩)
  · exact (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 3)).trans hsize

end Short

end LowDimensionalTopology.Tower

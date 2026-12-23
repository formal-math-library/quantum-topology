/-
The boundary circles of a spanning subgraph of a ribbon graph are its faces.
-/
import Canon.Combinatorics.RibbonGraph.BollobasRiordan

/-!
# The faces of a spanning subgraph of a ribbon graph

The faces of a ribbon graph `(σ₀, σ₁, σ₂)`, three permutations of the half-edges with
`σ₀ σ₁ σ₂ = 1`, are the orbits of `σ₂`, and a spanning subgraph is made by leaving out the
half-edges of the other edges from the cyclic orders.  `Combinatorics.RibbonGraph.numBoundary`
counts the boundary circles of the subgraph without leaving anything out.  The two agree:
`numBoundary_eq` says that it is the number of faces of the subgraph `subgraph G F`, where a vertex
that has lost all its half-edges has one face of its own.
-/

namespace Checks.SpanningRibbonGraph

open Combinatorics Equiv

section Return

variable {α : Type*} [Finite α] (π : Perm α) (P : α → Prop)

/-- A point of a finite set comes back under a permutation. -/
theorem exists_return (a : {a // P a}) : ∃ n : ℕ, P ((π ^ (n + 1)) a) :=
  ⟨orderOf π - 1, by
    rw [Nat.sub_add_cancel (orderOf_pos π), pow_orderOf_eq_one]
    exact a.2⟩

open Classical in
/-- The first point after a given one, along a permutation, that lies in the set `P`. -/
noncomputable def returnMap (a : {a // P a}) : {a // P a} :=
  ⟨(π ^ (Nat.find (exists_return π P a) + 1)) a, Nat.find_spec (exists_return π P a)⟩

/-- Different points of `P` have different first returns to `P`. -/
theorem returnMap_injective : Function.Injective (returnMap π P) := by
  classical
  suffices h : ∀ a b : {a // P a}, returnMap π P a = returnMap π P b →
      Nat.find (exists_return π P a) ≤ Nat.find (exists_return π P b) → a = b from fun a b hab =>
    (le_total (Nat.find (exists_return π P a)) (Nat.find (exists_return π P b))).elim (h a b hab)
      fun h' => (h b a hab.symm h').symm
  intro a b hab hle
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have h : (a : α) = (π ^ k) b := by
    refine (π ^ (Nat.find (exists_return π P a) + 1)).injective ?_
    rw [← Perm.mul_apply, ← pow_add, show Nat.find (exists_return π P a) + 1 + k =
      Nat.find (exists_return π P b) + 1 by omega]
    exact congrArg Subtype.val hab
  rcases k with _ | k
  · exact Subtype.ext h
  · exact absurd (h ▸ a.2) (Nat.find_min (exists_return π P b) (by omega))

/-- The permutation of a set `P` that takes a point to the next one in `P` along `π`. -/
noncomputable def returnPerm : Perm {a // P a} :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (returnMap_injective π P))

variable {π P}

/-- A permutation of `P` that goes to the next point of `P` along `π` has the cycles of `π`. -/
theorem sameCycle_iff {q : Perm {a // P a}}
    (hq : ∀ a : {a // P a}, ∃ n : ℕ, (π ^ (n + 1)) a = q a ∧ ∀ m < n, ¬ P ((π ^ (m + 1)) a))
    (a b : {a // P a}) :
    q.SameCycle a b ↔ π.SameCycle a b := by
  constructor
  · intro h
    obtain ⟨n, -, rfl⟩ := h.exists_pow_eq'
    clear h
    induction n with
    | zero => exact .refl _ _
    | succ n ih =>
      obtain ⟨k, hk, -⟩ := hq ((q ^ n) a)
      rw [pow_succ', Perm.mul_apply, ← hk]
      exact ih.trans ⟨(k + 1 : ℕ), by rw [zpow_natCast]⟩
  · intro h
    obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
    clear h
    induction n using Nat.strong_induction_on generalizing a with
    | h n ih =>
      rcases n with _ | n
      · exact Subtype.ext hn ▸ .refl _ _
      · obtain ⟨k, hk, hk'⟩ := hq a
        have hkn : k ≤ n := by
          by_contra h
          exact hk' n (by omega) (hn ▸ b.2)
        refine Perm.SameCycle.trans ⟨1, by rw [zpow_one]⟩ (ih (n - k) (by omega) (q a) ?_)
        rw [← hk, ← Perm.mul_apply, ← pow_add, ← hn]
        congr 2
        omega

open Classical in
/-- The first return of a point of `P` is the first of its iterates, after the point itself, that
lies in `P`. -/
theorem returnPerm_spec (a : {a // P a}) :
    ∃ n : ℕ, (π ^ (n + 1)) a = returnPerm π P a ∧ ∀ m < n, ¬ P ((π ^ (m + 1)) a) :=
  ⟨Nat.find (exists_return π P a), rfl, fun _ hm => Nat.find_min (exists_return π P a) hm⟩

end Return

variable {V H : Type*} [Finite V] [Finite H] (G : RibbonGraph V H) (F : Set G.Edge)

/-- The spanning subgraph of a ribbon graph with the edges in `F`: the half-edges of the other edges
are left out of the cyclic orders. -/
noncomputable def subgraph : RibbonGraph V {h // G.edgeOf h ∈ F} where
  vert h := G.vert h
  flip h := ⟨G.flip h, by rw [G.edgeOf_flip]; exact h.2⟩
  flip_flip h := Subtype.ext (G.flip_flip h)
  flip_ne h hh := G.flip_ne h (congrArg Subtype.val hh)
  next := returnPerm G.next fun h => G.edgeOf h ∈ F
  vert_next h := by
    obtain ⟨n, hn, -⟩ := returnPerm_spec (π := G.next) h
    rw [← hn]
    generalize n + 1 = n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply, G.vert_next, ih]
  exists_pow_next_eq h h' hh := by
    obtain ⟨n, hn⟩ := G.exists_pow_next_eq h h' hh
    obtain ⟨m, -, hm⟩ := ((sameCycle_iff returnPerm_spec h h').2
      ⟨n, by rw [zpow_natCast, hn]⟩).exists_pow_eq'
    exact ⟨m, hm⟩

/-- One step along the boundary of the surface of the subgraph: from a half-edge that is kept the
next such half-edge is that after its other end. -/
theorem exists_pow_eq_next_flip (h : {h // G.edgeOf h ∈ F}) :
    ∃ n : ℕ, ((G.next * G.flipOn F) ^ (n + 1)) h = (subgraph G F).next ((subgraph G F).flip h) ∧
      ∀ m < n, G.edgeOf (((G.next * G.flipOn F) ^ (m + 1)) h) ∉ F := by
  obtain ⟨n, hn, hn'⟩ := returnPerm_spec (π := G.next) ((subgraph G F).flip h)
  have key : ∀ m ≤ n, ((G.next * G.flipOn F) ^ (m + 1)) h = (G.next ^ (m + 1)) (G.flip h) := by
    intro m hm
    induction m with
    | zero =>
      rw [zero_add, pow_one, pow_one, Perm.mul_apply]
      exact congrArg G.next (if_pos h.2)
    | succ m ih =>
      have hF : G.edgeOf ((G.next ^ (m + 1)) (G.flip h)) ∉ F := hn' m (by omega)
      rw [pow_succ', Perm.mul_apply, ih (by omega), pow_succ' G.next (m + 1), Perm.mul_apply,
        Perm.mul_apply]
      exact congrArg G.next (if_neg hF)
  exact ⟨n, (key n le_rfl).trans hn, fun m hm => by rw [key m hm.le]; exact hn' m hm⟩

/-- Along the boundary of the disc of a vertex that has lost its half-edges one stays at the
vertex. -/
theorem pow_eq_of_forall {h : H} (hF : ∀ h', G.vert h' = G.vert h → G.edgeOf h' ∉ F) (n : ℕ) :
    ((G.next * G.flipOn F) ^ n) h = (G.next ^ n) h ∧ G.vert ((G.next ^ n) h) = G.vert h := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, ih.1, G.vert_next]
    exact ⟨congrArg G.next (if_neg (hF _ ih.2)), ih.2⟩

/-- Half-edges at a vertex that has lost all its half-edges lie on one boundary circle, and only
those do. -/
theorem sameCycle_iff_vert_eq {h h' : H} (hF : ∀ k, G.vert k = G.vert h → G.edgeOf k ∉ F) :
    (G.next * G.flipOn F).SameCycle h h' ↔ G.vert h' = G.vert h := by
  constructor
  · intro hh
    obtain ⟨n, -, rfl⟩ := hh.exists_pow_eq'
    rw [(pow_eq_of_forall G F hF n).1, (pow_eq_of_forall G F hF n).2]
  · intro hh
    obtain ⟨n, rfl⟩ := G.exists_pow_next_eq h h' hh.symm
    exact ⟨n, by rw [zpow_natCast, (pow_eq_of_forall G F hF n).1]⟩

/-- A boundary circle runs along no band exactly when it is that of a vertex that has lost all its
half-edges. -/
theorem forall_sameCycle_iff (h : H) :
    (∀ k, G.edgeOf k ∈ F → ¬ (G.next * G.flipOn F).SameCycle k h) ↔
      ∀ k, G.vert k = G.vert h → G.edgeOf k ∉ F := by
  classical
  constructor
  · intro hh k hk hkF
    have hex : ∃ n : ℕ, G.edgeOf ((G.next ^ n) h) ∈ F := by
      obtain ⟨n, hn⟩ := G.exists_pow_next_eq h k hk.symm
      exact ⟨n, hn ▸ hkF⟩
    have key : ∀ m ≤ Nat.find hex, ((G.next * G.flipOn F) ^ m) h = (G.next ^ m) h := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, ih (by omega)]
        exact congrArg G.next (if_neg (Nat.find_min hex (by omega)))
    exact hh _ (Nat.find_spec hex)
      (Perm.SameCycle.symm ⟨Nat.find hex, by rw [zpow_natCast, key _ le_rfl]⟩)
  · exact fun hF k hk hh => hF k ((sameCycle_iff_vert_eq G F hF).1 hh.symm) hk

/-- The boundary circles of a spanning subgraph are its faces: the orbits of the permutation `σ₂`
with `σ₀ σ₁ σ₂ = 1`, where `σ₀` is the successor and `σ₁` the exchange of the two ends in the ribbon
graph of the subgraph, and one more for each vertex without half-edges of the subgraph. -/
theorem numBoundary_eq {σ₂ : Perm {h // G.edgeOf h ∈ F}}
    (hσ : ∀ h, (subgraph G F).next ((subgraph G F).flip (σ₂ h)) = h) :
    G.numBoundary F = Nat.card (Quotient (Perm.SameCycle.setoid σ₂)) +
      {v | ∀ h, G.vert h = v → G.edgeOf h ∉ F}.ncard := by
  classical
  set π := G.next * G.flipOn F with hπ
  have hq : ∀ a b : {h // G.edgeOf h ∈ F}, σ₂.SameCycle a b ↔ π.SameCycle a b := fun a b => by
    rw [← Perm.sameCycle_inv]
    refine sameCycle_iff (fun h => ?_) a b
    have : (subgraph G F).next ((subgraph G F).flip h) = σ₂⁻¹ h := by
      simpa using hσ (σ₂⁻¹ h)
    rw [← this]
    exact exists_pow_eq_next_flip G F h
  let M : Quotient (Perm.SameCycle.setoid π) → Prop := fun c =>
    ∃ h : {h // G.edgeOf h ∈ F}, Quotient.mk _ (h : H) = c
  have h₁ : Nat.card {c // M c} = Nat.card (Quotient (Perm.SameCycle.setoid σ₂)) := by
    refine (Nat.card_congr (Equiv.ofBijective (fun c : Quotient (Perm.SameCycle.setoid σ₂) =>
      (⟨Quotient.map' Subtype.val (fun a b h => (hq a b).1 h) c,
        c.inductionOn fun a => ⟨a, rfl⟩⟩ : {c // M c})) ⟨?_, ?_⟩)).symm
    · rintro ⟨a⟩ ⟨b⟩ h
      exact Quotient.sound ((hq a b).2 (Quotient.exact (congrArg Subtype.val h)))
    · rintro ⟨_, a, rfl⟩
      exact ⟨Quotient.mk _ a, rfl⟩
  have h₂ : Nat.card {c // ¬ M c} =
      {v | v ∈ Set.range G.vert ∧ ∀ h, G.vert h = v → G.edgeOf h ∉ F}.ncard := by
    have hM : ∀ h : H, ¬ M (Quotient.mk _ h) ↔ ∀ k, G.vert k = G.vert h → G.edgeOf k ∉ F :=
      fun h => by
        rw [← forall_sameCycle_iff]
        exact ⟨fun hh k hk hkh => hh ⟨⟨k, hk⟩, Quotient.sound hkh⟩, fun hh ⟨k, hk⟩ =>
          hh k k.2 (Quotient.exact hk)⟩
    refine (Nat.card_congr (Equiv.ofBijective (fun v : {v | v ∈ Set.range G.vert ∧
      ∀ h, G.vert h = v → G.edgeOf h ∉ F} => (⟨Quotient.mk _ v.2.1.choose, (hM _).2 fun h hh =>
        v.2.2 h (hh.trans v.2.1.choose_spec)⟩ : {c // ¬ M c})) ⟨fun v w h => ?_, ?_⟩)).symm
    · have := (sameCycle_iff_vert_eq G F fun k hk => v.2.2 k (hk.trans v.2.1.choose_spec)).1
        (Quotient.exact (congrArg Subtype.val h))
      rw [v.2.1.choose_spec, w.2.1.choose_spec] at this
      exact Subtype.ext this.symm
    · rintro ⟨⟨h⟩, hh⟩
      have hF := (hM h).1 hh
      refine ⟨⟨G.vert h, ⟨h, rfl⟩, hF⟩, Subtype.ext (Quotient.sound ?_)⟩
      refine Perm.SameCycle.symm ((sameCycle_iff_vert_eq G F hF).2 ?_)
      exact Exists.choose_spec (⟨h, rfl⟩ : ∃ k, G.vert k = G.vert h)
  have h₃ : {v | ∀ h, G.vert h = v → G.edgeOf h ∉ F} =
      {v | v ∈ Set.range G.vert ∧ ∀ h, G.vert h = v → G.edgeOf h ∉ F} ∪ (Set.range G.vert)ᶜ := by
    ext v
    refine ⟨fun h => ?_, fun h => h.elim And.right fun hv h hh => absurd ⟨h, hh⟩ hv⟩
    by_cases hv : v ∈ Set.range G.vert
    · exact Or.inl ⟨hv, h⟩
    · exact Or.inr hv
  have h₄ : Disjoint {v | v ∈ Set.range G.vert ∧ ∀ h, G.vert h = v → G.edgeOf h ∉ F}
      (Set.range G.vert)ᶜ := Set.disjoint_left.2 fun v hv hv' => hv' hv.1
  rw [RibbonGraph.numBoundary, ← hπ, ← Nat.card_congr (Equiv.sumCompl M), Nat.card_sum, h₁, h₂, h₃,
    Set.ncard_union_eq h₄, add_assoc]

end Checks.SpanningRibbonGraph

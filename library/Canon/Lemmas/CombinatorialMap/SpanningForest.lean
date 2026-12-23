import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.Orbits

/-!
# Spanning forests of a map and the faces around them

Every vertex outside a set of roots has an edge to a vertex that is closer to the roots.  These
edges make a forest, and the faces of the map are joined to one another across the other edges.

## Main definitions

* `CombinatorialMapB.IsForest`: a forest with given roots.
* `CombinatorialMapB.IsForestDart`: the darts of its edges.

## Main results

* `CombinatorialMapB.exists_isForest`: a connected map has a forest with any roots.
* `CombinatorialMapB.IsForest.mem_iff_of_step`: a set of faces that is closed under passing the
  other edges is closed under passing the edges of the forest.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- There are twice as many darts as edges. -/
theorem card_darts (M : CombinatorialMapB D V E F) : Nat.card D = 2 * Nat.card E := by
  have : Finite E := .of_surjective _ M.edge_surjective
  have := Fintype.ofFinite E
  rw [card_darts_eq_sum M.edge, Finset.sum_congr rfl fun e _ => M.card_darts_of_edge e]
  simp [mul_comm]

/-- A forest with the roots `U`: the dart `p v` leads from every other vertex `v` to a vertex of
smaller rank. -/
structure IsForest (U : Set V) (p : V → D) (r : V → ℕ) : Prop where
  vert_eq : ∀ v ∉ U, M.vert (p v) = v
  rank_lt : ∀ v ∉ U, r (M.vert (M.flip (p v))) < r v

/-- The dart runs along an edge of the forest. -/
def IsForestDart (U : Set V) (p : V → D) (x : D) : Prop :=
  ∃ v ∉ U, x = p v ∨ x = M.flip (p v)

variable {M} in
/-- The two darts of an edge lie on the forest together. -/
theorem isForestDart_flip_iff {U : Set V} {p : V → D} {x : D} :
    M.IsForestDart U p (M.flip x) ↔ M.IsForestDart U p x := by
  have key : ∀ x, M.IsForestDart U p x → M.IsForestDart U p (M.flip x) := by
    rintro x ⟨v, hv, rfl | rfl⟩
    · exact ⟨v, hv, Or.inr rfl⟩
    · exact ⟨v, hv, Or.inl (M.flip_flip _)⟩
  exact ⟨fun h => M.flip_flip x ▸ key _ h, key x⟩

/-- If every set that contains `U` and is closed under the steps of `R` is everything, the points
have ranks such that a step leads to each point outside `U` from one of smaller rank. -/
theorem exists_rank {X : Type*} {R : X → X → Prop} {U : Set X}
    (h : ∀ S : Set X, U ⊆ S → (∀ x ∈ S, ∀ y, R x y → y ∈ S) → ∀ x, x ∈ S) :
    ∃ r : X → ℕ, ∀ x ∉ U, ∃ y, R y x ∧ r y < r x := by
  classical
  let P (n : ℕ) : Set X := (fun S : Set X => S ∪ {y | ∃ x ∈ S, R x y})^[n] U
  have hs (n : ℕ) : P (n + 1) = P n ∪ {y | ∃ x ∈ P n, R x y} :=
    Function.iterate_succ_apply' _ _ _
  have hP : ∀ x, ∃ n, x ∈ P n := h {x | ∃ n, x ∈ P n} (fun x hx => ⟨0, hx⟩)
    fun x ⟨n, hn⟩ y hy => ⟨n + 1, hs n ▸ .inr ⟨x, hn, hy⟩⟩
  refine ⟨fun x : X => Nat.find (hP x), fun x hx => ?_⟩
  have hf := Nat.find_spec (hP x)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find (hP x) = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => hx (by
    rw [h0] at hf
    exact hf)
  rw [hn, hs] at hf
  rcases hf with hf | ⟨y, hy, hyx⟩
  · exact absurd hf (Nat.find_min (hP x) (by omega))
  · exact ⟨y, hyx, (Nat.find_min' (hP y) hy).trans_lt (n.lt_succ_self.trans_eq hn.symm)⟩

variable {M} {U : Set V}

/-- **A connected map has a spanning forest with any roots.** -/
theorem exists_isForest (hM : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d')
    (hU : U.Nonempty) : ∃ p r, M.IsForest U p r := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨x, rfl⟩ := M.vert_surjective u
  obtain ⟨r, hr⟩ := exists_rank (U := U)
    (R := fun u v => ∃ d, M.vert d = v ∧ M.vert (M.flip d) = u) fun S hS hR v => by
      obtain ⟨y, rfl⟩ := M.vert_surjective v
      obtain ⟨s, hs, rfl⟩ := hM x y
      have hflip (d : D) (hd : M.vert d ∈ S) : M.vert (M.flip d) ∈ S :=
        hR _ hd _ ⟨_, rfl, by rw [M.flip_flip]⟩
      refine (apply_closure_eq (f := fun d => M.vert d ∈ S) (S := {M.rot, M.flip}) ?_ hs x).mpr
        (hS hu)
      rintro g (rfl | rfl) d
      · simp only [M.vert_rot_eq]
      · exact propext ⟨fun h => M.flip_flip d ▸ hflip _ h, hflip d⟩
  have hp (v : V) (hv : v ∉ U) : ∃ d, M.vert d = v ∧ r (M.vert (M.flip d)) < r v := by
    obtain ⟨_, ⟨d, hd, rfl⟩, h⟩ := hr v hv
    exact ⟨d, hd, h⟩
  have : Nonempty D := ⟨x⟩
  choose! p hp using hp
  exact ⟨p, r, fun v hv => (hp v hv).1, fun v hv => (hp v hv).2⟩

/-- A condition that a permutation keeps at all points of a cycle but one is kept there, too. -/
theorem iff_of_forall_ne {σ : Equiv.Perm D} {φ : D → Prop} {x : D}
    (h : ∀ y, σ.SameCycle x y → y ≠ x → (φ (σ y) ↔ φ y)) : φ (σ x) ↔ φ x := by
  have hx : 0 < Function.minimalPeriod σ x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
  have key : ∀ n < Function.minimalPeriod σ x, φ (σ^[n + 1] x) ↔ φ (σ x) := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', h, ih (by omega)]
      · exact ⟨(n + 1 : ℕ), by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
      · exact fun h' => Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) hn h'
  have := key (Function.minimalPeriod σ x - 1) (by omega)
  rwa [Nat.sub_add_cancel hx, Function.iterate_minimalPeriod, iff_comm] at this

namespace IsForest

variable {p : V → D} {r : V → ℕ} (h : M.IsForest U p r)
include h

/-- Two vertices with one parent edge are equal. -/
theorem eq_of_edge {v w : V} (hv : v ∉ U) (hw : w ∉ U) (e : p v = p w ∨ p v = M.flip (p w)) :
    v = w := by
  rcases e with e | e
  · rw [← h.vert_eq v hv, e, h.vert_eq w hw]
  · have h1 := h.rank_lt v hv
    have h2 := h.rank_lt w hw
    rw [e, M.flip_flip, h.vert_eq w hw] at h1
    rw [← e, h.vert_eq v hv] at h2
    omega

/-- A forest has an edge for every vertex that is not a root. -/
theorem ncard_isForestDart : {x | M.IsForestDart U p x}.ncard = 2 * Uᶜ.ncard := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have h1 : Set.InjOn p Uᶜ := fun v hv w hw e => h.eq_of_edge hv hw (Or.inl e)
  have h2 : {x | M.IsForestDart U p x} = p '' Uᶜ ∪ (fun v => M.flip (p v)) '' Uᶜ := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, hv, Or.inl rfl⟩
      · exact ⟨v, hv, Or.inr rfl⟩
  have h3 : Set.InjOn (fun v => M.flip (p v)) Uᶜ :=
    fun v hv w hw e => h1 hv hw (M.flip.injective e)
  rw [h2, Set.ncard_union_eq, h1.ncard_image, h3.ncard_image, two_mul]
  · rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
    obtain rfl := h.eq_of_edge hv hw (Or.inr e.symm)
    exact M.flip_ne _ e

/-- **A set of faces that is closed under passing the edges outside a forest is closed under passing
its edges**, if no face left out has a corner outside the roots. -/
theorem mem_iff_of_step {K S : Set F} (hK : ∀ x, M.face x ∈ K → M.vert x ∈ U)
    (hS : ∀ x, M.face x ∉ K → M.face (M.flip x) ∉ K → ¬ M.IsForestDart U p x →
      M.face x ∈ S → M.face (M.flip x) ∈ S) (v : V) (hv : v ∉ U) :
    M.face (M.flip (p v)) ∈ S ↔ M.face (p v) ∈ S := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  by_contra hne
  obtain ⟨w, ⟨hw, hnw⟩, hmax⟩ := Set.exists_max_image
    {w | w ∉ U ∧ ¬ (M.face (M.flip (p w)) ∈ S ↔ M.face (p w) ∈ S)} r (Set.toFinite _) ⟨v, hv, hne⟩
  refine hnw ?_
  have hface : ∀ x, M.face (M.rot⁻¹ x) = M.face (M.flip x) := fun x => (M.face_flip_eq x).symm
  rw [← hface]
  refine iff_of_forall_ne (σ := M.rot⁻¹) (φ := fun x => M.face x ∈ S) fun x hx hne => ?_
  have hxw : M.vert x = w := by
    rw [← h.vert_eq w hw, eq_comm, M.vert_eq_iff]
    exact Equiv.Perm.sameCycle_inv.1 hx
  rw [hface]
  by_cases hf : M.IsForestDart U p x
  · obtain ⟨u, hu, rfl | rfl⟩ := hf
    · obtain rfl : u = w := (h.vert_eq u hu).symm.trans hxw
      exact absurd rfl hne
    · by_contra hc
      have h1 := hmax u ⟨hu, fun h' => hc (by rw [M.flip_flip]; exact h'.symm)⟩
      have h2 := h.rank_lt u hu
      rw [hxw] at h2
      omega
  · have hx1 : M.face x ∉ K := fun h' => hw (hxw ▸ hK x h')
    have hx2 : M.face (M.flip x) ∉ K := fun h' => hw (by
      have h1 : M.vert (M.rot (M.rot⁻¹ x)) = M.vert x := congrArg M.vert (M.rot.apply_symm_apply x)
      rw [← hxw, ← h1, M.vert_rot_eq]
      exact hK _ (by rwa [hface]))
    refine ⟨fun h' => ?_, hS x hx1 hx2 hf⟩
    have := hS (M.flip x) hx2 (by rwa [M.flip_flip]) (fun h => hf (isForestDart_flip_iff.1 h)) h'
    rwa [M.flip_flip] at this

end IsForest

end CombinatorialMapB

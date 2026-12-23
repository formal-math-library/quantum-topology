import Canon.CombinatorialMap.Surface
import Canon.Lemmas.CombinatorialMap.SurfaceClassification

/-!
# The moves join all decompositions of one surface, component by component

A map is the disjoint sum of its parts on the connected components, moves on a summand are moves
on the sum, and on each component the classification of connected surfaces applies.

## Main results

* `CombinatorialMapB.disjSum`: the disjoint sum of two maps.
* `CombinatorialMapB.Joined.disjSum`: sums of joined maps are joined.
* `CombinatorialMapB.part`: the part of a map on some of its components.
* `CombinatorialMapB.joined_of_haveHomeomorphicSurfaces`: maps of one surface are joined.
-/

universe u

open Equiv

namespace CombinatorialMapB

variable {D V E F D' V' E' F' D'' V'' E'' F'' D''' V''' E''' F''' : Type u} [Finite D] [Finite D']
  [Finite D''] [Finite D''']

omit [Finite D] [Finite D'] in
/-- A power of a sum of two permutations acts on the first summand as the power of the first. -/
theorem sumCongr_zpow_inl (p : Perm D) (q : Perm D') (i : ℤ) (x : D) :
    (Perm.sumCongr p q ^ i) (Sum.inl x) = Sum.inl ((p ^ i) x) := by
  rw [show Perm.sumCongr p q ^ i = Perm.sumCongr (p ^ i) (q ^ i) from
    (map_zpow (Perm.sumCongrHom D D') (p, q) i).symm]
  rfl

omit [Finite D] [Finite D'] in
/-- A power of a sum of two permutations acts on the second summand as the power of the second. -/
theorem sumCongr_zpow_inr (p : Perm D) (q : Perm D') (i : ℤ) (x : D') :
    (Perm.sumCongr p q ^ i) (Sum.inr x) = Sum.inr ((q ^ i) x) := by
  rw [show Perm.sumCongr p q ^ i = Perm.sumCongr (p ^ i) (q ^ i) from
    (map_zpow (Perm.sumCongrHom D D') (p, q) i).symm]
  rfl

omit [Finite D] [Finite D'] in
/-- Two points are in one cycle of a sum of two permutations exactly when they are in one cycle
of the same summand. -/
theorem sameCycle_sumCongr {p : Perm D} {q : Perm D'} (x y : D ⊕ D') :
    (Perm.sumCongr p q).SameCycle x y ↔ Sum.LiftRel p.SameCycle q.SameCycle x y := by
  constructor
  · rintro ⟨i, rfl⟩
    rcases x with x | x
    · rw [sumCongr_zpow_inl]
      exact .inl ⟨i, rfl⟩
    · rw [sumCongr_zpow_inr]
      exact .inr ⟨i, rfl⟩
  · rintro (⟨⟨i, rfl⟩⟩ | ⟨⟨i, rfl⟩⟩)
    · exact ⟨i, sumCongr_zpow_inl p q i _⟩
    · exact ⟨i, sumCongr_zpow_inr p q i _⟩

/-- The disjoint sum of two maps. -/
def disjSum (M : CombinatorialMapB D V E F) (N : CombinatorialMapB D' V' E' F') :
    CombinatorialMapB (D ⊕ D') (V ⊕ V') (E ⊕ E') (F ⊕ F') where
  rot := Perm.sumCongr M.rot N.rot
  flip := Perm.sumCongr M.flip N.flip
  vert := Sum.map M.vert N.vert
  edge := Sum.map M.edge N.edge
  face := Sum.map M.face N.face
  flip_flip := by rintro (x | x) <;> simp [M.flip_flip, N.flip_flip]
  flip_ne := by rintro (x | x) <;> simp [M.flip_ne, N.flip_ne]
  vert_surjective := M.vert_surjective.sumMap N.vert_surjective
  edge_surjective := M.edge_surjective.sumMap N.edge_surjective
  face_surjective := M.face_surjective.sumMap N.face_surjective
  vert_eq_iff := by
    rintro (x | x) (y | y) <;> simp [sameCycle_sumCongr, M.vert_eq_iff, N.vert_eq_iff]
  edge_eq_iff := by
    rintro (x | x) (y | y) <;> simp [M.edge_eq_iff, N.edge_eq_iff]
  face_eq_iff := by
    rw [Perm.sumCongr_inv, Perm.sumCongr_mul]
    rintro (x | x) (y | y) <;> simp [sameCycle_sumCongr, M.face_eq_iff, N.face_eq_iff]

variable {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}

/-- An edge erased in a summand is erased in the sum. -/
theorem IsEdgeErasure.disjSum {ι : D' → D} {d : D} (h : M.IsEdgeErasure M' ι d)
    (N : CombinatorialMapB D'' V'' E'' F'') :
    (M.disjSum N).IsEdgeErasure (M'.disjSum N) (Sum.map ι id) (Sum.inl d) where
  vert_ne h' := h.vert_ne (Sum.inl_injective h')
  face_ne h' := h.face_ne (Sum.inl_injective h')
  injective := h.injective.sumMap Function.injective_id
  range_eq := by
    have h1 := Set.ext_iff.1 h.range_eq
    ext (y | y)
    · simpa [CombinatorialMapB.disjSum] using h1 y
    · simp [CombinatorialMapB.disjSum]
  flip_apply := by
    rintro (x | x)
    · exact congrArg Sum.inl (h.flip_apply x)
    · rfl
  rot_apply := by
    rintro (x | x)
    · obtain ⟨n, hn, hm⟩ := h.rot_apply x
      have key : ∀ (m : ℕ) (z : D), (M.disjSum N).rot^[m] (Sum.inl z) =
          Sum.inl (M.rot^[m] z) := fun m z => by
        induction m generalizing z with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          exact ih (M.rot z)
      refine ⟨n, (congrArg Sum.inl hn).trans (key _ _).symm, fun m hm' => ?_⟩
      rw [show Sum.map ι id (Sum.inl x) = (Sum.inl (ι x) : D ⊕ D'') from rfl, key]
      rcases hm m hm' with h2 | h2
      · exact Or.inl (congrArg Sum.inl h2)
      · exact Or.inr (congrArg Sum.inl h2)
    · exact ⟨0, rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩

/-- A vertex erased in a summand is erased in the sum. -/
theorem IsVertexErasure.disjSum {ι : D' → D} {d : D} (h : M.IsVertexErasure M' ι d)
    (N : CombinatorialMapB D'' V'' E'' F'') :
    (M.disjSum N).IsVertexErasure (M'.disjSum N) (Sum.map ι id) (Sum.inl d) where
  rot_rot := congrArg Sum.inl h.rot_rot
  rot_ne h' := h.rot_ne (Sum.inl_injective h')
  rot_ne_flip h' := h.rot_ne_flip (Sum.inl_injective h')
  injective := h.injective.sumMap Function.injective_id
  range_eq := by
    have h1 := Set.ext_iff.1 h.range_eq
    ext (y | y)
    · simpa [CombinatorialMapB.disjSum] using h1 y
    · simp [CombinatorialMapB.disjSum]
  rot_apply := by
    rintro (x | x)
    · exact congrArg Sum.inl (h.rot_apply x)
    · rfl
  flip_apply := by
    rintro (x | x) h1 h2
    · exact congrArg Sum.inl (h.flip_apply x (fun h' => h1 (congrArg Sum.inl h'))
        fun h' => h2 (congrArg Sum.inl h'))
    · rfl
  flip_apply_flip := by
    rintro (x | x) h1
    · exact congrArg Sum.inl (h.flip_apply_flip x (Sum.inl_injective h1))
    · exact absurd h1 Sum.inr_ne_inl

/-- Moves in a summand join the sums. -/
theorem Joined.disjSum_right (h : M.Joined M') (N : CombinatorialMapB D'' V'' E'' F'') :
    (M.disjSum N).Joined (M'.disjSum N) :=
  h.rel (P := fun A B => (A.map.disjSum N).Joined (B.map.disjSum N))
    (fun _ => Joined.refl _) (fun _ _ h => h.symm) (fun _ _ _ h h' => h.trans h')
    (fun _ _ _ _ h => (h.disjSum N).joined) (fun _ _ _ _ h => (h.disjSum N).joined)

/-- The disjoint sum of two maps is joined to the sum in the other order. -/
theorem disjSum_comm (d : D) (M : CombinatorialMapB D V E F)
    (N : CombinatorialMapB D' V' E' F') : (M.disjSum N).Joined (N.disjSum M) :=
  joined_of_equiv (Sum.inl d) (Equiv.sumComm D' D) (by rintro (x | x) <;> rfl)
    (by rintro (x | x) <;> rfl)

/-- Sums of joined maps are joined. -/
theorem Joined.disjSum {N : CombinatorialMapB D'' V'' E'' F''}
    {N' : CombinatorialMapB D''' V''' E''' F'''} (d : D') (h : M.Joined M') (h' : N.Joined N') :
    (M.disjSum N).Joined (M'.disjSum N') :=
  (h.disjSum_right N).trans ((disjSum_comm d M' N).trans ((h'.disjSum_right M').trans
    (disjSum_comm d M' N').symm))

variable (M)

/-- The group generated by the rotation and the flip keeps every component. -/
theorem component_apply {s : Perm D} (hs : s ∈ Subgroup.closure {M.rot, M.flip}) (x : D) :
    M.component (s x) = M.component x :=
  Quotient.sound' ⟨⟨s, hs⟩, rfl⟩

/-- The rotation keeps every component. -/
theorem component_rot (x : D) : M.component (M.rot x) = M.component x :=
  M.component_apply (Subgroup.subset_closure (Set.mem_insert ..)) x

/-- The flip keeps every component. -/
theorem component_flip (x : D) : M.component (M.flip x) = M.component x :=
  M.component_apply (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) x

/-- The part of a map on some of its components. -/
def part (s : Set M.Component) :
    CombinatorialMapB {x // M.component x ∈ s} (M.vert '' {x | M.component x ∈ s})
      (M.edge '' {x | M.component x ∈ s}) (M.face '' {x | M.component x ∈ s}) where
  rot := M.rot.subtypePerm fun x => by rw [component_rot]
  flip := M.flip.subtypePerm fun x => by rw [component_flip]
  vert x := ⟨M.vert x.1, Set.mem_image_of_mem _ x.2⟩
  edge x := ⟨M.edge x.1, Set.mem_image_of_mem _ x.2⟩
  face x := ⟨M.face x.1, Set.mem_image_of_mem _ x.2⟩
  flip_flip x := Subtype.ext (M.flip_flip x.1)
  flip_ne x h := M.flip_ne x.1 (congrArg Subtype.val h)
  vert_surjective := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  edge_surjective := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  face_surjective := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  vert_eq_iff x y := Subtype.ext_iff.trans
    ((M.vert_eq_iff _ _).trans Perm.sameCycle_subtypePerm.symm)
  edge_eq_iff x y := Subtype.ext_iff.trans
    ((M.edge_eq_iff _ _).trans (or_congr Subtype.ext_iff.symm (by simp [Subtype.ext_iff])))
  face_eq_iff x y := by
    rw [Perm.inv_subtypePerm, Perm.subtypePerm_mul]
    exact Subtype.ext_iff.trans ((M.face_eq_iff _ _).trans Perm.sameCycle_subtypePerm.symm)

/-- The rotation of a part of a map is the rotation of the map. -/
theorem part_rot_val (s : Set M.Component) (x : {x // M.component x ∈ s}) :
    ((M.part s).rot x).1 = M.rot x.1 := by simp [part]

/-- The flip of a part of a map is the flip of the map. -/
theorem part_flip_val (s : Set M.Component) (x : {x // M.component x ∈ s}) :
    ((M.part s).flip x).1 = M.flip x.1 := by simp [part]

variable {M}

/-- The parts on two sets of components make up the part on their union. -/
theorem part_union_joined {s t : Set M.Component} (hst : Disjoint s t) (d : D)
    (hd : M.component d ∈ s) : (M.part (s ∪ t)).Joined ((M.part s).disjSum (M.part t)) := by
  let g : {x // M.component x ∈ s} ⊕ {x // M.component x ∈ t} → {x // M.component x ∈ s ∪ t} :=
    Sum.elim (fun x => ⟨x.1, Or.inl x.2⟩) fun x => ⟨x.1, Or.inr x.2⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro (x | x) (y | y) h <;> have h := congrArg Subtype.val h <;>
        simp only [g, Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (Set.disjoint_left.1 hst x.2 (h ▸ y.2)).elim
      · exact (Set.disjoint_left.1 hst y.2 (h ▸ x.2)).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · rintro ⟨x, hx | hx⟩
      exacts [⟨Sum.inl ⟨x, hx⟩, rfl⟩, ⟨Sum.inr ⟨x, hx⟩, rfl⟩]
  exact joined_of_equiv ⟨d, Or.inl hd⟩ (Equiv.ofBijective g hg)
    (by rintro (x | x) <;> exact Subtype.ext (by simp [g, CombinatorialMapB.disjSum, part_rot_val]))
    (by rintro (x | x) <;>
      exact Subtype.ext (by simp [g, CombinatorialMapB.disjSum, part_flip_val]))

/-- The part on a component is connected. -/
theorem connected_part_singleton (c : M.Component)
    (x y : {x // M.component x ∈ ({c} : Set M.Component)}) :
    ∃ s ∈ Subgroup.closure {(M.part {c}).rot, (M.part {c}).flip}, s x = y := by
  obtain ⟨⟨s, hs⟩, hsx⟩ := Quotient.exact' ((y.2 : M.component y.1 = c).trans x.2.symm)
  have key : ∀ z : {x // M.component x ∈ ({c} : Set M.Component)},
      ∃ t ∈ Subgroup.closure {(M.part {c}).rot, (M.part {c}).flip}, (t z).1 = s z.1 := by
    refine Subgroup.closure_induction (p := fun (π : Perm D) _ => ∀ z, ∃ t ∈ Subgroup.closure
      {(M.part {c}).rot, (M.part {c}).flip}, (t z).1 = π z.1) ?_ (fun z => ⟨1, one_mem _, rfl⟩)
      (fun π ρ _ _ hπ hρ z => ?_) (fun π hπm hπ z => ?_) hs
    · rintro π (rfl | rfl) z
      · exact ⟨_, Subgroup.subset_closure (Set.mem_insert ..), M.part_rot_val _ z⟩
      · exact ⟨_, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl), M.part_flip_val _ z⟩
    · obtain ⟨r, hr, hrz⟩ := hρ z
      obtain ⟨t, ht, htz⟩ := hπ (r z)
      exact ⟨t * r, mul_mem ht hr, by rw [Perm.mul_apply, htz, hrz, Perm.mul_apply]⟩
    · let w : {x // M.component x ∈ ({c} : Set M.Component)} :=
        ⟨π⁻¹ z.1, by rw [M.component_apply (inv_mem hπm)]; exact z.2⟩
      obtain ⟨t, ht, htw⟩ := hπ w
      have h1 : t w = z := Subtype.ext (by rw [htw, ← Perm.mul_apply, mul_inv_cancel,
        Perm.one_apply])
      exact ⟨t⁻¹, inv_mem ht, by rw [Perm.inv_eq_iff_eq.2 h1.symm]⟩
  obtain ⟨t, ht, htx⟩ := key x
  exact ⟨t, ht, Subtype.ext (htx.trans hsx)⟩

/-- **Maps that decompose one surface are joined by moves.** -/
theorem joined_of_haveHomeomorphicSurfaces (d : D) (h : M.HaveHomeomorphicSurfaces M') :
    M.Joined M' := by
  classical
  obtain ⟨σ, hσ⟩ := h
  have key : ∀ s : Finset M.Component, s.Nonempty →
      (M.part s).Joined (M'.part (σ '' s)) := by
    intro s hs
    have single : ∀ c : M.Component, (M.part {c}).Joined (M'.part {σ c}) := fun c => by
      obtain ⟨x, hx⟩ := Quotient.exists_rep c
      obtain ⟨x', hx'⟩ := Quotient.exists_rep (σ c)
      obtain ⟨g, hg⟩ := exists_hasGenus (M.part {c}) ⟨⟨x, hx⟩⟩ (connected_part_singleton c)
      refine joined_of_hasGenus hg ⟨⟨⟨x', hx'⟩⟩, connected_part_singleton (σ c), ?_⟩
      rw [← hg.2.2]
      simp only [Nat.card_coe_set_eq]
      exact (hσ c).symm
    induction hs using Finset.Nonempty.cons_induction with
    | singleton c =>
      rw [Finset.coe_singleton, Set.image_singleton]
      exact single c
    | cons c s hc hs ih =>
      rw [Finset.coe_cons, Set.insert_eq, Set.image_union, Set.image_singleton]
      obtain ⟨x, hx⟩ := Quotient.exists_rep c
      obtain ⟨x', hx'⟩ := Quotient.exists_rep (σ c)
      exact (part_union_joined (Set.disjoint_singleton_left.2 hc) x hx).trans
        (((single c).disjSum ⟨x', hx'⟩ ih).trans (part_union_joined
          (Set.disjoint_singleton_left.2 fun h => hc (σ.injective.mem_set_image.1 h)) x' hx').symm)
  have := Fintype.ofFinite M.Component
  have h1 := key Finset.univ ⟨M.component d, Finset.mem_univ _⟩
  rw [Finset.coe_univ, Set.image_univ, σ.range_eq_univ] at h1
  obtain ⟨d', -⟩ := Quotient.exists_rep (σ (M.component d))
  have hM : (M.part Set.univ).Joined M :=
    (joined_of_equiv d (Equiv.subtypeUnivEquiv fun x => Set.mem_univ (M.component x))
      (M.part_rot_val _) (M.part_flip_val _)).symm
  have hM' : (M'.part Set.univ).Joined M' :=
    (joined_of_equiv d' (Equiv.subtypeUnivEquiv fun x => Set.mem_univ (M'.component x))
      (M'.part_rot_val _) (M'.part_flip_val _)).symm
  exact hM.symm.trans (h1.trans hM')

end CombinatorialMapB

import Canon.Lemmas.CombinatorialMap.Components

/-!
# The moves keep the surface

A move matches the connected components of the surfaces of the two maps, and on every component it
is a move or a renaming, so it keeps the Euler characteristic of each component.

## Main results

* `CombinatorialMapB.Joined.haveHomeomorphicSurfaces`: joined maps decompose one surface.
-/

universe u

open Equiv

namespace CombinatorialMapB

variable {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}

/-- A function kept by `rot` and `flip` is constant on the components. -/
theorem eq_of_component_eq {α : Type*} (f : D → α) (hr : ∀ x, f (M.rot x) = f x)
    (hf : ∀ x, f (M.flip x) = f x) {x y : D} (h : M.component x = M.component y) : f x = f y := by
  obtain ⟨⟨s, hs⟩, rfl⟩ := Quotient.exact' h
  have key : ∀ z, f (s z) = f z := by
    refine Subgroup.closure_induction (p := fun (π : Perm D) _ => ∀ z, f (π z) = f z)
      ?_ (fun _ => rfl) (fun π ρ _ _ hπ hρ z => ?_) (fun π _ hπ z => ?_) hs
    · rintro π (rfl | rfl)
      exacts [hr, hf]
    · rw [Perm.mul_apply, hπ, hρ]
    · rw [← hπ, Perm.inv_def, Equiv.apply_symm_apply]
  exact key y

/-- Darts at one vertex are in one component. -/
theorem component_eq_of_vert_eq {x y : D} (h : M.vert x = M.vert y) :
    M.component x = M.component y := by
  obtain ⟨i, rfl⟩ := (M.vert_eq_iff x y).1 h
  exact (M.component_apply (zpow_mem (Subgroup.subset_closure (Set.mem_insert ..)) i) x).symm

/-- Darts of one face are in one component. -/
theorem component_eq_of_face_eq {x y : D} (h : M.face x = M.face y) :
    M.component x = M.component y := by
  obtain ⟨i, rfl⟩ := (M.face_eq_iff x y).1 h
  have hrot : M.rot ∈ Subgroup.closure {M.rot, M.flip} :=
    Subgroup.subset_closure (Set.mem_insert ..)
  have hflip : M.flip ∈ Subgroup.closure {M.rot, M.flip} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  exact (M.component_apply
    (Subgroup.zpow_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hrot) hflip) i) x).symm

/-- Darts of the new map that name the darts of the old one up to components match the
components. -/
theorem exists_componentEquiv (hr : ∀ x, M.component (ι (M'.rot x)) = M.component (ι x))
    (hf : ∀ x, M.component (ι (M'.flip x)) = M.component (ι x)) (κ : D → M'.Component)
    (κr : ∀ z, κ (M.rot z) = κ z) (κf : ∀ z, κ (M.flip z) = κ z)
    (κι : ∀ x, κ (ι x) = M'.component x)
    (hs : ∀ z, ∃ x, M.component (ι x) = M.component z) :
    ∃ σ : M'.Component ≃ M.Component, ∀ x, σ (M'.component x) = M.component (ι x) := by
  refine ⟨Equiv.ofBijective
    (Quotient.lift (fun x => M.component (ι x)) fun x y h =>
      eq_of_component_eq (fun x => M.component (ι x)) hr hf (Quotient.sound' h)) ⟨?_, ?_⟩,
    fun x => rfl⟩
  · refine fun a b => Quotient.inductionOn₂' a b fun x y h => ?_
    have h1 := eq_of_component_eq κ κr κf (h : M.component (ι x) = M.component (ι y))
    rwa [κι, κι] at h1
  · refine fun c => Quotient.inductionOn' c fun z => ?_
    obtain ⟨x, hx⟩ := hs z
    exact ⟨M'.component x, hx⟩

/-- An edge erasure matches the components. -/
theorem IsEdgeErasure.exists_componentEquiv (h : M.IsEdgeErasure M' ι d) :
    ∃ σ : M'.Component ≃ M.Component, ∀ x, σ (M'.component x) = M.component (ι x) := by
  let κ : D → M'.Component := fun z =>
    M'.component (Function.surjInv M'.vert_surjective (h.vertEquiv.symm (M.vert z)))
  have κι : ∀ x, κ (ι x) = M'.component x := fun x => component_eq_of_vert_eq (by
    rw [Function.surjInv_eq M'.vert_surjective, ← h.vertEquiv_vert, Equiv.symm_apply_apply])
  have κr : ∀ z, κ (M.rot z) = κ z := fun z => by simp only [κ, M.vert_rot_eq]
  have hd : κ (M.flip d) = κ d := by
    obtain ⟨z, hz⟩ : ∃ z, ι z = M.rot.symm (M.flip d) := h.exists_eq
      (fun h1 => h.vert_ne (by
        conv_lhs => rw [← h1]
        rw [← M.vert_rot_eq, Equiv.apply_symm_apply]))
      (fun h1 => h.face_ne (by
        have h2 := M.face_flip_eq (M.flip d)
        rw [h1, M.flip_flip] at h2
        exact h2))
    obtain ⟨w, hw⟩ : ∃ w, ι w = M.rot.symm d := h.exists_eq
      (fun h1 => h.face_ne (by
        have h2 := M.face_flip_eq d
        rw [h1] at h2
        exact h2.symm))
      (fun h1 => h.vert_ne (by
        conv_rhs => rw [← h1]
        rw [← M.vert_rot_eq (M.rot.symm d), Equiv.apply_symm_apply]))
    have h1 : κ (ι z) = κ (ι w) := by
      rw [κι, κι]
      refine component_eq_of_face_eq ((h.face_eq_iff z w).2 (Or.inr ⟨Or.inl ?_, Or.inr ?_⟩))
      · have h2 := M.face_flip_eq (M.flip d)
        rw [M.flip_flip] at h2
        rw [hz, h2]
      · rw [hw, M.face_flip_eq]
    rw [hz, hw, ← κr, Equiv.apply_symm_apply, ← κr (M.rot.symm d), Equiv.apply_symm_apply] at h1
    exact h1
  refine CombinatorialMapB.exists_componentEquiv (fun x => ?_)
    (fun x => by rw [h.flip_apply, component_flip]) κ κr (fun z => ?_) κι fun z => ?_
  · obtain ⟨n, hn, -⟩ := h.rot_apply x
    rw [hn, Perm.iterate_eq_pow]
    exact M.component_apply (pow_mem (Subgroup.subset_closure (Set.mem_insert ..)) _) _
  · by_cases h1 : z = d
    · rw [h1, hd]
    by_cases h2 : z = M.flip d
    · rw [h2, M.flip_flip, hd]
    obtain ⟨x, rfl⟩ := h.exists_eq h1 h2
    rw [← h.flip_apply, κι, κι, component_flip]
  · obtain ⟨x, hx⟩ := h.vert_surjective (M.vert z)
    exact ⟨x, component_eq_of_vert_eq hx⟩

/-- A vertex erasure matches the components. -/
theorem IsVertexErasure.exists_componentEquiv (h : M.IsVertexErasure M' ι d) :
    ∃ σ : M'.Component ≃ M.Component, ∀ x, σ (M'.component x) = M.component (ι x) := by
  classical
  obtain ⟨a, ha⟩ := h.exists_eq_flip
  let κ : D → M'.Component := fun z =>
    if hz : ∃ x, ι x = z then M'.component hz.choose else M'.component a
  have κι : ∀ x, κ (ι x) = M'.component x := fun x => by
    have hz : ∃ y, ι y = ι x := ⟨x, rfl⟩
    simp only [κ, dif_pos hz, h.injective hz.choose_spec]
  have κd : κ d = M'.component a := dif_neg fun ⟨x, hx⟩ => h.ne_left x hx
  have κd' : κ (M.rot d) = M'.component a := dif_neg fun ⟨x, hx⟩ => h.ne_right x hx
  have ha' : κ (M.flip (M.rot d)) = M'.component a := by
    rw [← h.flip_apply_flip a ha, κι, component_flip]
  have κa : κ (M.flip d) = M'.component a := by rw [← ha, κι]
  refine CombinatorialMapB.exists_componentEquiv
    (fun x => by rw [h.rot_apply, component_rot]) (fun x => ?_) κ (fun z => ?_) (fun z => ?_)
    κι fun z => ?_
  · by_cases h1 : ι x = M.flip d
    · rw [h.flip_apply_flip x h1, h1, component_flip, component_rot, component_flip]
    by_cases h2 : ι x = M.flip (M.rot d)
    · rw [h.flip_apply_flip_rot x h2, h2, component_flip, component_flip, component_rot]
    · rw [h.flip_apply x h1 h2, component_flip]
  · by_cases h1 : z = d
    · rw [h1, κd, κd']
    by_cases h2 : z = M.rot d
    · rw [h2, h.rot_rot, κd, κd']
    obtain ⟨x, rfl⟩ := h.exists_eq h1 h2
    rw [← h.rot_apply, κι, κι, component_rot]
  · by_cases h1 : z = d
    · rw [h1, κa, κd]
    by_cases h2 : z = M.rot d
    · rw [h2, ha', κd']
    obtain ⟨x, rfl⟩ := h.exists_eq h1 h2
    by_cases h3 : ι x = M.flip d
    · rw [h3, M.flip_flip, κd, κa]
    by_cases h4 : ι x = M.flip (M.rot d)
    · rw [h4, M.flip_flip, κd', ha']
    · rw [← h.flip_apply x h3 h4, κι, κι, component_flip]
  · by_cases h1 : z = d
    · exact ⟨a, by rw [ha, h1, component_flip]⟩
    by_cases h2 : z = M.rot d
    · exact ⟨a, by rw [ha, h2, component_flip, component_rot]⟩
    obtain ⟨x, rfl⟩ := h.exists_eq h1 h2
    exact ⟨x, rfl⟩

/-- The Euler characteristic of a component, counted on the darts of the component. -/
theorem componentEulerChar_eq_part (c : M.Component) :
    M.componentEulerChar c =
      (Nat.card ↥(M.vert '' {x | M.component x ∈ ({c} : Set M.Component)}) : ℤ) -
        Nat.card ↥(M.edge '' {x | M.component x ∈ ({c} : Set M.Component)}) +
        Nat.card ↥(M.face '' {x | M.component x ∈ ({c} : Set M.Component)}) := by
  simp only [Nat.card_coe_set_eq]
  rfl

/-- Matched components have one Euler characteristic when on each the parts of the maps are
joined. -/
theorem haveHomeomorphicSurfaces_of_part_joined (σ : M'.Component ≃ M.Component)
    (h : ∀ c, (M'.part {c}).Joined (M.part {σ c})) : M'.HaveHomeomorphicSurfaces M :=
  ⟨σ, fun c => by
    rw [componentEulerChar_eq_part, componentEulerChar_eq_part]
    exact (h c).card_sub_card_add_card⟩

/-- An edge erasure keeps the surface. -/
theorem IsEdgeErasure.haveHomeomorphicSurfaces (h : M.IsEdgeErasure M' ι d) :
    M'.HaveHomeomorphicSurfaces M := by
  obtain ⟨σ, hσ⟩ := h.exists_componentEquiv
  refine haveHomeomorphicSurfaces_of_part_joined σ fun c => ?_
  have hm : ∀ x, M'.component x = c ↔ M.component (ι x) = σ c := fun x => by
    rw [← hσ, σ.injective.eq_iff]
  let ι' : {x // M'.component x ∈ ({c} : Set M'.Component)} →
      {z // M.component z ∈ ({σ c} : Set M.Component)} :=
    fun x => ⟨ι x.1, (hm x.1).1 x.2⟩
  have hinj : Function.Injective ι' := fun x y hxy =>
    Subtype.ext (h.injective (congrArg Subtype.val hxy))
  have hiter : ∀ (z : {z // M.component z ∈ ({σ c} : Set M.Component)}) (n : ℕ),
      ((M.part {σ c}).rot^[n] z).1 = M.rot^[n] z.1 := fun z n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', part_rot_val, ih]
  by_cases hd : M.component d = σ c
  · refine ((IsEdgeErasure.joined (ι := ι') (d := ⟨d, hd⟩)
      { vert_ne := fun e => h.vert_ne (by
          have e' := congrArg Subtype.val e
          simpa [part, part_flip_val] using e')
        face_ne := fun e => h.face_ne (by
          have e' := congrArg Subtype.val e
          simpa [part, part_flip_val] using e')
        injective := hinj
        range_eq := Set.ext fun z => ?_
        flip_apply := fun x => Subtype.ext (by
          simp only [ι', part_flip_val, h.flip_apply])
        rot_apply := fun x => ?_ })).symm
    · simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨fun e => h.ne_left x.1 (congrArg Subtype.val e),
          fun e => h.ne_right x.1 ((congrArg Subtype.val e).trans (part_flip_val M _ _))⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨x, hx⟩ := h.exists_eq (fun e => h1 (Subtype.ext e))
          (fun e => h2 (Subtype.ext (e.trans (part_flip_val M _ ⟨d, hd⟩).symm)))
        exact ⟨⟨x, (hm x).2 (by rw [hx]; exact z.2)⟩, Subtype.ext hx⟩
    · obtain ⟨n, hn, hm'⟩ := h.rot_apply x.1
      refine ⟨n, Subtype.ext ?_, fun m hmn => ?_⟩
      · simp only [ι', hiter, part_rot_val, hn]
      · rcases hm' m hmn with e | e
        · exact Or.inl (Subtype.ext ((hiter _ _).trans e))
        · exact Or.inr (Subtype.ext (((hiter _ _).trans (Set.mem_singleton_iff.1 e)).trans
            (part_flip_val M _ ⟨d, hd⟩).symm))
  · have hd' : M.component (M.flip d) ≠ σ c := by rwa [component_flip]
    obtain ⟨z, hz⟩ := Quotient.exists_rep c
    refine (joined_of_equiv (ι' ⟨z, hz⟩) (Equiv.ofBijective ι' ⟨hinj, fun w => ?_⟩)
      (fun x => Subtype.ext ?_) fun x => Subtype.ext ?_).symm
    · obtain ⟨x, hx⟩ := h.exists_eq (fun e => hd ((congrArg M.component e).symm.trans w.2))
        (fun e => hd' ((congrArg M.component e).symm.trans w.2))
      exact ⟨⟨x, (hm x).2 (by rw [hx]; exact w.2)⟩, Subtype.ext hx⟩
    · obtain ⟨n, hn, hm'⟩ := h.rot_apply x.1
      obtain rfl : n = 0 := by
        by_contra hne
        have hc : M.component (M.rot^[0 + 1] (ι x.1)) = σ c :=
          (component_rot M _).trans ((hm x.1).1 x.2)
        rcases hm' 0 (Nat.pos_of_ne_zero hne) with e | e <;> rw [e] at hc
        exacts [hd hc, hd' hc]
      change ι ((M'.part {c}).rot x).1 = M.rot (ι x.1)
      rw [part_rot_val, hn]
      rfl
    · change ι ((M'.part {c}).flip x).1 = M.flip (ι x.1)
      rw [part_flip_val, h.flip_apply]

/-- A vertex erasure keeps the surface. -/
theorem IsVertexErasure.haveHomeomorphicSurfaces (h : M.IsVertexErasure M' ι d) :
    M'.HaveHomeomorphicSurfaces M := by
  obtain ⟨σ, hσ⟩ := h.exists_componentEquiv
  refine haveHomeomorphicSurfaces_of_part_joined σ fun c => ?_
  have hm : ∀ x, M'.component x = c ↔ M.component (ι x) = σ c := fun x => by
    rw [← hσ, σ.injective.eq_iff]
  let ι' : {x // M'.component x ∈ ({c} : Set M'.Component)} →
      {z // M.component z ∈ ({σ c} : Set M.Component)} :=
    fun x => ⟨ι x.1, (hm x.1).1 x.2⟩
  have hinj : Function.Injective ι' := fun x y hxy =>
    Subtype.ext (h.injective (congrArg Subtype.val hxy))
  by_cases hd : M.component d = σ c
  · refine ((IsVertexErasure.joined (ι := ι') (d := ⟨d, hd⟩)
      { rot_rot := Subtype.ext (by simp only [part_rot_val, h.rot_rot])
        rot_ne := fun e => h.rot_ne ((part_rot_val M _ _).symm.trans (congrArg Subtype.val e))
        rot_ne_flip := fun e => h.rot_ne_flip (((part_rot_val M _ _).symm.trans
          (congrArg Subtype.val e)).trans (part_flip_val M _ _))
        injective := hinj
        range_eq := Set.ext fun z => ?_
        rot_apply := fun x => Subtype.ext (by simp only [ι', part_rot_val, h.rot_apply])
        flip_apply := fun x h1 h2 => Subtype.ext ?_
        flip_apply_flip := fun x h1 => Subtype.ext ?_ })).symm
    · simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨fun e => h.ne_left x.1 (congrArg Subtype.val e),
          fun e => h.ne_right x.1 ((congrArg Subtype.val e).trans (part_rot_val M _ _))⟩
      · rintro ⟨h1, h2⟩
        obtain ⟨x, hx⟩ := h.exists_eq (fun e => h1 (Subtype.ext e))
          (fun e => h2 (Subtype.ext (e.trans (part_rot_val M _ ⟨d, hd⟩).symm)))
        exact ⟨⟨x, (hm x).2 (by rw [hx]; exact z.2)⟩, Subtype.ext hx⟩
    · simp only [ι', part_flip_val]
      refine h.flip_apply x.1 (fun e => h1 (Subtype.ext ?_)) fun e => h2 (Subtype.ext ?_)
      · rw [part_flip_val]; exact e
      · rw [part_flip_val, part_rot_val]; exact e
    · simp only [ι', part_flip_val, part_rot_val]
      refine h.flip_apply_flip x.1 ?_
      have e := congrArg Subtype.val h1
      rw [part_flip_val] at e
      exact e
  · obtain ⟨z, hz⟩ := Quotient.exists_rep c
    refine (joined_of_equiv (ι' ⟨z, hz⟩) (Equiv.ofBijective ι' ⟨hinj, fun w => ?_⟩)
      (fun x => Subtype.ext ?_) fun x => Subtype.ext ?_).symm
    · obtain ⟨x, hx⟩ := h.exists_eq (fun e => hd ((congrArg M.component e).symm.trans w.2))
        (fun e => hd ((component_rot M d).symm.trans ((congrArg M.component e).symm.trans w.2)))
      exact ⟨⟨x, (hm x).2 (by rw [hx]; exact w.2)⟩, Subtype.ext hx⟩
    · change ι ((M'.part {c}).rot x).1 = M.rot (ι x.1)
      rw [part_rot_val, h.rot_apply]
    · change ι ((M'.part {c}).flip x).1 = M.flip (ι x.1)
      rw [part_flip_val]
      have hx : M.component (ι x.1) = σ c := (hm x.1).1 x.2
      refine h.flip_apply x.1 (fun e => hd ?_) fun e => hd ?_
      · rwa [e, component_flip] at hx
      · rwa [e, component_flip, component_rot] at hx

/-- **Joined maps decompose one surface.** -/
theorem Joined.haveHomeomorphicSurfaces (h : M.Joined M') : M.HaveHomeomorphicSurfaces M' :=
  h.rel (P := fun A B => A.map.HaveHomeomorphicSurfaces B.map)
    (fun _ => ⟨Equiv.refl _, fun _ => rfl⟩)
    (fun _ _ ⟨σ, hσ⟩ => ⟨σ.symm, fun c => by rw [hσ (σ.symm c), σ.apply_symm_apply]⟩)
    (fun _ _ _ ⟨σ, hσ⟩ ⟨τ, hτ⟩ => ⟨σ.trans τ, fun c => (hσ c).trans (hτ (σ c))⟩)
    (fun A B _ _ h => by
      obtain ⟨σ, hσ⟩ := h.haveHomeomorphicSurfaces
      exact ⟨σ.symm, fun c => by rw [hσ (σ.symm c), σ.apply_symm_apply]⟩)
    (fun A B _ _ h => by
      obtain ⟨σ, hσ⟩ := h.haveHomeomorphicSurfaces
      exact ⟨σ.symm, fun c => by rw [hσ (σ.symm c), σ.apply_symm_apply]⟩)

/-- A map that is not empty is joined exactly to the maps of the same surface. -/
theorem joined_iff_haveHomeomorphicSurfaces (d : D) :
    M.Joined M' ↔ M.HaveHomeomorphicSurfaces M' :=
  ⟨Joined.haveHomeomorphicSurfaces, joined_of_haveHomeomorphicSurfaces d⟩

end CombinatorialMapB

import Canon.Bridge.Proofs.Stellar.Linked

/-!
# A ball is joined to the cone on its boundary by starrings of edges

Inside a carried complex, a ball all whose vertices are carried by one member `σ` of the base may
be replaced by the cone on its boundary at a new vertex with carrier `σ`, and this by starrings of
edges, their inverses and relabellings. The vertices of the interior of the ball have the
carrier `σ`, as do all new ones.

## Main results

* `Canon.Stellar.Ball.linked_contract`: the cone at `a` on a ball `P` with boundary `Q` is
  linked to the cone at a new vertex `c` on `P` and on the cone at `a` on `Q`.
* `Canon.Stellar.Ball.linked_cone`: a ball is linked to the cone on its boundary.
-/

open Set

namespace Canon.Stellar

variable {U V : Type*} [DecidableEq U] [DecidableEq V] {car : U → Finset V} {K : Set (Finset V)}
  {σ : Finset V} {R X X' Y P P' Q S B : Set (Finset U)} {a c d x : U}

omit [DecidableEq U] in
/-- The vertices of a complex are faces. -/
theorem IsComplex.singleton_mem (hX : IsComplex X) (hx : x ∈ verts X) : {x} ∈ X := by
  obtain ⟨s, hs, hxs⟩ := hx
  exact hX.mono hs (Finset.singleton_subset_iff.2 hxs)

/-- The vertices of a join. -/
theorem verts_join (hX : IsComplex X) (hY : IsComplex Y) :
    verts (join X Y) = verts X ∪ verts Y := by
  refine verts_join_subset.antisymm (union_subset ?_ ?_)
  · rintro x ⟨s, hs, hx⟩
    exact ⟨_, union_mem_join hs hY.empty_mem, Finset.mem_union_left _ hx⟩
  · rintro x ⟨s, hs, hx⟩
    exact ⟨_, union_mem_join hX.empty_mem hs, Finset.mem_union_right _ hx⟩

omit [DecidableEq U] in
/-- The full complex on one vertex has that vertex. -/
theorem verts_full_singleton : verts (full {a}) = {a} := by simp [verts_full]

/-- An edge is the join of its ends. -/
theorem full_pair : full {a, c} = join (full {a}) (full {c}) :=
  (full_join_full.trans (by rw [← Finset.insert_eq])).symm

/-- A vertex of a cone is the apex or a vertex of the base. -/
theorem eq_or_mem_of_mem_verts_cone (h : x ∈ verts (join (full {a}) X)) : x = a ∨ x ∈ verts X :=
  (verts_join_subset h).imp (fun h => by rwa [verts_full_singleton, mem_singleton_iff] at h) id

/-- A vertex of the join with an edge is an end of the edge or a vertex of the other factor. -/
theorem eq_or_mem_of_mem_verts_edge (h : x ∈ verts (join (full {a, c}) X)) :
    x = a ∨ x = c ∨ x ∈ verts X := by
  rw [full_pair, join_assoc] at h
  exact (eq_or_mem_of_mem_verts_cone h).imp id eq_or_mem_of_mem_verts_cone

/-- A vertex of the join with the two ends of an edge is an end or a vertex of the other factor. -/
theorem eq_or_mem_of_mem_verts_ends (h : x ∈ verts (join (boundary {a, c}) X)) :
    x = a ∨ x = c ∨ x ∈ verts X := by
  rcases verts_join_subset h with h | h
  · have := verts_boundary_subset h
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at this
    tauto
  · exact Or.inr (Or.inr h)

omit [DecidableEq U] in
/-- A vertex shared by two complexes is a vertex of their intersection. -/
theorem mem_verts_inter (hX : IsComplex X) (hX' : IsComplex X') (hx : x ∈ verts X)
    (hx' : x ∈ verts X') : x ∈ verts (X ∩ X') :=
  ⟨{x}, ⟨hX.singleton_mem hx, hX'.singleton_mem hx'⟩, Finset.mem_singleton_self x⟩

/-- The join of the boundary of an edge with a complex carried with a set is carried with it. -/
theorem union_mem_of_mem_join (hX : ∀ y ∈ verts X, car y ⊆ σ)
    (hY : ∀ l ∈ Y, σ ∪ l.biUnion car ∈ K) (hK : IsLowerSet K) :
    ∀ l ∈ join X Y, σ ∪ l.biUnion car ∈ K := by
  rintro _ ⟨m, hm, l, hl, rfl⟩
  refine hK (Finset.union_subset Finset.subset_union_left ?_) (hY l hl)
  intro y hy
  rw [Finset.mem_biUnion] at hy
  obtain ⟨z, hz, hyz⟩ := hy
  rcases Finset.mem_union.1 hz with hz | hz
  · exact Finset.mem_union_left _ (hX z ⟨m, hm, hz⟩ hyz)
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, hz, hyz⟩)

omit [DecidableEq U] [DecidableEq V] in
/-- There are vertices with a given carrier outside a finite set. -/
theorem exists_new (hσ : {x | car x = σ}.Infinite) {F : Set U} (hF : F.Finite) :
    ∃ x, car x = σ ∧ x ∉ F :=
  (hσ.sdiff hF).nonempty

/-- The apex of a cone in a carried complex may be renamed with the same carrier. -/
theorem linked_apex (hK : IsLowerSet K) (hR : IsComplex R) (hX : IsComplex X)
    (hY : IsComplex Y) (hcR : Carried car K R) (hX' : ∀ y ∈ verts X, car y ⊆ σ)
    (hY' : ∀ l ∈ Y, σ ∪ l.biUnion car ∈ K) (hc : car d = car c) (hd : car d ⊆ σ)
    (hcR' : c ∉ verts R) (hcX : c ∉ verts X) (hcY : c ∉ verts Y)
    (hdR : d ∉ verts R) (hdX : d ∉ verts X) (hdY : d ∉ verts Y) :
    Linked car K (R ∪ join (join (full {c}) X) Y) (R ∪ join (join (full {d}) X) Y) := by
  have hcarried : ∀ b, car b ⊆ σ → Carried car K (R ∪ join (join (full {b}) X) Y) := fun b hb =>
    hcR.union (carried_join hK (fun y hy => (verts_join_subset hy).elim
      (fun h => by rw [verts_full_singleton] at h; exact (mem_singleton_iff.1 h) ▸ hb) (hX' y)) hY')
  set e : U → U := Function.update id c d with he
  have hfix : ∀ {Z : Set (Finset U)}, c ∉ verts Z → Finset.image e '' Z = Z := fun {Z} hZ => by
    have : ∀ s ∈ Z, s.image e = s := fun s hs => by
      conv_rhs => rw [← Finset.image_id (s := s)]
      exact Finset.image_congr fun y hy =>
        Function.update_of_ne (fun h : y = c => hZ ⟨s, hs, h ▸ hy⟩) d id
    exact (image_congr this).trans (image_id' Z)
  have hjoin : ∀ {Z Z' : Set (Finset U)}, Finset.image e '' join Z Z'
      = join (Finset.image e '' Z) (Finset.image e '' Z') := fun {Z Z'} => by
    rw [join, join, image_image2, image2_image_left, image2_image_right]
    exact image2_congr' fun s t => Finset.image_union s t
  have hfull : Finset.image e '' full {c} = full {d} := by
    ext s
    simp only [mem_image, mem_full, Finset.subset_singleton_iff]
    constructor
    · rintro ⟨t, rfl | rfl, rfl⟩ <;> simp [he]
    · rintro (rfl | rfl)
      exacts [⟨∅, Or.inl rfl, by simp⟩, ⟨{c}, Or.inr rfl, by simp [he]⟩]
  have key : Finset.image e '' (R ∪ join (join (full {c}) X) Y)
      = R ∪ join (join (full {d}) X) Y := by
    rw [image_union, hjoin, hjoin, hfull, hfix hcR', hfix hcX, hfix hcY]
  have hverts : verts (R ∪ join (join (full {c}) X) Y) = verts R ∪ ({c} ∪ verts X ∪ verts Y) := by
    rw [verts_union, verts_join (isComplex_full.join hX) hY, verts_join isComplex_full hX,
      verts_full_singleton]
  rw [← key]
  refine Relation.EqvGen.rel _ _ (EdgeStep.rename e (hR.union ((isComplex_full.join hX).join hY))
    ?_ ?_ (hcarried c (hc ▸ hd)) (key ▸ hcarried d hd))
  · rw [hverts]
    intro y hy z hz h
    simp only [he, Function.update_apply, id_eq] at h
    simp only [mem_union, mem_singleton_iff] at hy hz
    grind
  · intro y _
    by_cases h : y = c
    · subst h
      simpa [he] using hc
    · simp [he, h]

omit [DecidableEq U] in
/-- A complex is the part avoiding the interior of a subcomplex together with the subcomplex. -/
theorem sep_union_eq (hP : P ⊆ S) : {s ∈ S | s ∉ P ∨ s ∈ Q} ∪ P = S := by
  ext s
  have := @hP s
  simp only [mem_union, mem_ofPred_eq]
  tauto

omit [DecidableEq U] in
/-- The vertices of a part avoiding the interior of a subcomplex lie off that interior. -/
theorem mem_verts_of_mem_sep (hP : IsComplex P)
    (hout : ∀ s ∈ S, s ∉ P → ∀ t ⊆ s, t ∈ P → t ∈ Q) (hx : x ∈ verts P)
    (hx' : x ∈ verts {s ∈ S | s ∉ P ∨ s ∈ Q}) : x ∈ verts Q := by
  obtain ⟨s, ⟨hs, hs'⟩, hxs⟩ := hx'
  rcases hs' with h | h
  · exact ⟨{x}, hout s hs h _ (Finset.singleton_subset_iff.2 hxs) (hP.singleton_mem hx),
      Finset.mem_singleton_self x⟩
  · exact ⟨s, h, hxs⟩

namespace Ball

/-- The part of the boundary of the earlier ball which survives the gluing is a complex. -/
theorem isComplex_sep (hP : Ball P Q) (hS : IsComplex S)
    (hout : ∀ s ∈ S, s ∉ P → ∀ t ⊆ s, t ∈ P → t ∈ Q) :
    IsComplex {s ∈ S | s ∉ P ∨ s ∈ Q} where
  finite := hS.finite.subset fun _ h => h.1
  empty_mem := ⟨hS.empty_mem, Or.inr hP.isComplex_boundary.empty_mem⟩
  mono {s t} hs hts := by
    refine ⟨hS.mono hs.1 hts, ?_⟩
    rcases hs.2 with h | h
    · exact or_iff_not_imp_left.2 fun ht => hout s hs.1 h t hts (not_not.1 ht)
    · exact Or.inr (hP.isComplex_boundary.mono h hts)

end Ball

variable (car K σ) in
/-- The cone at `a` on `P` may be traded for the cone at a new vertex `c` on `P` and on the cone
at `a` on `Q`, as long as the edges from `a` to the interior of `P` avoid the rest. -/
def Contracts (P Q : Set (Finset U)) : Prop :=
  ∀ ⦃R Y : Set (Finset U)⦄ ⦃a c : U⦄, IsComplex R → IsComplex Y → Carried car K R →
    (∀ y ∈ verts P, car y ⊆ σ) → (∀ l ∈ Y, σ ∪ l.biUnion car ∈ K) →
    (∀ y ∈ verts P, y ∉ verts Y) → car a = σ → car c = σ → a ≠ c → a ∉ verts P → a ∉ verts Y →
    c ∉ verts P → c ∉ verts Y → c ∉ verts R →
    (∀ s ∈ R, a ∈ s → ∀ y ∈ s, y ∈ verts P → y ∈ verts Q) →
    Linked car K (R ∪ join (join (full {c}) P ∪ join (full {a, c}) Q) Y)
      (R ∪ join (join (full {a}) P) Y)

/-- The join of `P` with the edges from `b` to `u` and to `v` may be traded for the join of the
edge `uv` with `P` and the cone at `b` on `Q`. -/
theorem Contracts.exchange (h : Contracts car K σ P Q) (hK : IsLowerSet K)
    (hσ : {x | car x = σ}.Infinite) (hP : IsComplex P) (hQ : IsComplex Q)
    (hQP : verts Q ⊆ verts P) {u v b : U} (hR : IsComplex R) (hY : IsComplex Y)
    (hcR : Carried car K R) (hP' : ∀ y ∈ verts P, car y ⊆ σ)
    (hY' : ∀ l ∈ Y, σ ∪ l.biUnion car ∈ K) (hPY : ∀ y ∈ verts P, y ∉ verts Y)
    (hu : car u = σ) (hv : car v ⊆ σ) (hb : car b = σ) (huv : u ≠ v) (hbu : b ≠ u) (hbv : b ≠ v)
    (huP : u ∉ verts P) (hvP : v ∉ verts P) (hbP : b ∉ verts P)
    (huY : u ∉ verts Y) (hvY : v ∉ verts Y) (hbY : b ∉ verts Y)
    (havoid : ∀ s ∈ R, b ∈ s → ∀ y ∈ s, y ∈ verts P → y ∈ verts Q)
    (havoid' : ∀ s ∈ R, u ∈ s → v ∈ s → False) :
    Linked car K (R ∪ join (join (full {b}) (join (boundary {u, v}) P)) Y)
      (R ∪ join (join (full {u, v}) (P ∪ join (full {b}) Q)) Y) := by
  obtain ⟨w, hw, hwF⟩ := exists_new hσ ((((finite_verts hR.finite).union
    (finite_verts hY.finite)).union (finite_verts hP.finite)).union (toFinite {u, v, b}))
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hwF
  have hadY : ∀ l ∈ join (boundary {u, v}) Y, σ ∪ l.biUnion car ∈ K :=
    union_mem_of_mem_join (fun y hy => by
      have := verts_boundary_subset hy
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at this
      rcases this with rfl | rfl
      exacts [hu.le, hv]) hY' hK
  have s₁ := h (R := R) (Y := join (boundary {u, v}) Y) (a := b) (c := w) hR
    ((isComplex_boundary (Finset.insert_nonempty u {v})).join hY) hcR hP' hadY
    (fun y hy h => by
      rcases eq_or_mem_of_mem_verts_ends h with rfl | rfl | h
      exacts [huP hy, hvP hy, hPY y hy h])
    hb hw (Ne.symm hwF.2.2.2) hbP
    (fun h => by rcases eq_or_mem_of_mem_verts_ends h with h | h | h; exacts [hbu h, hbv h, hbY h])
    hwF.1.2
    (fun h => by
      rcases eq_or_mem_of_mem_verts_ends h with h | h | h
      exacts [hwF.2.1 h, hwF.2.2.1 h, hwF.1.1.2 h])
    hwF.1.1.1 havoid
  have hX : ∀ {y}, y ∈ verts (join (P ∪ join (full {b}) Q) Y) →
      y = b ∨ y ∈ verts P ∨ y ∈ verts Y := fun {y} hy => by
    rcases verts_join_subset hy with h | h
    · rw [verts_union] at h
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact (eq_or_mem_of_mem_verts_cone h).imp id fun h => Or.inl (hQP h)
    · exact Or.inr (Or.inr h)
  have s₂ := linked_edge (car := car) (K := K) (u := u) (v := v) (w := w)
    (Y := join (P ∪ join (full {b}) Q) Y) hK hR ((hP.union (isComplex_full.join hQ)).join hY)
    huv hwF.2.1 hwF.2.2.1
    (fun h => by rcases hX h with h | h | h; exacts [hbu h.symm, huP h, huY h])
    (fun h => by rcases hX h with h | h | h; exacts [hbv h.symm, hvP h, hvY h])
    (fun h => by rcases hX h with h | h | h; exacts [hwF.2.2.2 h, hwF.1.2 h, hwF.1.1.2 h])
    hwF.1.1.1 (fun s hs hsub => havoid' s hs (hsub (by simp)) (hsub (by simp))) hcR
    (fun l hl => hw ▸ union_mem_of_mem_join (fun y hy => by
      rw [verts_union] at hy
      rcases hy with hy | hy
      · exact hP' y hy
      · rcases eq_or_mem_of_mem_verts_cone hy with rfl | hy
        exacts [hb.le, hP' y (hQP hy)]) hY' hK l hl)
    (by rw [hw, hu, Finset.union_eq_left.2 hv])
  refine Linked.trans (Linked.of_eq ?_) (s₁.symm.trans (Linked.trans
    (Linked.of_eq ?_) (s₂.symm.trans (Linked.of_eq ?_))))
  all_goals
    simp only [full_pair, join_union_right, join_comm, join_left_comm]

namespace Ball

/-- The cone at `a` on a ball is obtained from the cone at a new vertex `c` on the ball and on the
cone at `a` on its boundary. -/
theorem linked_contract (h : Ball P Q) (hK : IsLowerSet K) (hσ : {x | car x = σ}.Infinite) :
    Contracts car K σ P Q := by
  induction h with
  | @cone d Q hQ hd =>
    intro R Y a c hR hY hcR hP' hY' hPY ha hc hac haP haY hcP hcY hcR' havoid
    have hdP : d ∈ verts (join (full {d}) Q) := by
      rw [verts_join isComplex_full hQ, verts_full_singleton]; exact Or.inl rfl
    have hQP : verts Q ⊆ verts (join (full {d}) Q) := by
      rw [verts_join isComplex_full hQ]; exact subset_union_right
    have had : a ≠ d := fun e => haP (e ▸ hdP)
    have hmem : ∀ {z}, z ∉ verts Q → z ∉ verts Y → z ∉ verts (join Q Y) := fun h h' hz =>
      (verts_join_subset hz).elim h h'
    have key := linked_edge (car := car) (K := K) (u := a) (v := d) (w := c) hK hR
      (hQ.join hY) had hac.symm (fun e => hcP (e ▸ hdP))
      (hmem (fun h => haP (hQP h)) haY) (hmem hd (hPY d hdP)) (hmem (fun h => hcP (hQP h)) hcY)
      hcR' (fun s hs hsub => hd (havoid s hs (hsub (by simp)) d (hsub (by simp)) hdP)) hcR
      (fun l hl => hc ▸ union_mem_of_mem_join (fun y hy => hP' y (hQP hy)) hY' hK l hl)
      (by rw [hc, ha, Finset.union_eq_left.2 (hP' d hdP)])
    refine Linked.trans (Linked.of_eq ?_) (key.symm.trans (Linked.of_eq ?_))
    · simp only [boundary_pair had, full_pair, join_union_right, join_comm, join_left_comm]
      ac_rfl
    · simp only [full_pair, join_comm, join_left_comm]
  | @glue P₁ Q₁ T T' O d h₁ hT hT' hd₁ hdT hdT' hTT' hmeet hTS hout ih₁ ihT ihT' =>
    intro R Y a c hR hY hcR hP' hY' hPY ha hc hac haP haY hcP hcY hcR' havoid
    have cP₁ := h₁.isComplex
    have cT := hT.isComplex
    have cT' := hT'.isComplex
    have cO := hT.isComplex_boundary
    set Q' : Set (Finset U) := {s ∈ Q₁ | s ∉ T ∨ s ∈ O} with hQ'
    have cQ' : IsComplex Q' := hT.isComplex_sep h₁.isComplex_boundary hout
    have vP : verts (P₁ ∪ join (full {d}) (T ∪ T')) =
        verts P₁ ∪ ({d} ∪ (verts T ∪ verts T')) := by
      rw [verts_union, verts_join isComplex_full (cT.union cT'), verts_union, verts_full_singleton]
    have hQP : verts Q' ⊆ verts P₁ := fun y ⟨s, hs, hy⟩ => ⟨s, h₁.boundary_subset hs.1, hy⟩
    have hOT : verts O ⊆ verts T := fun y ⟨s, hs, hy⟩ => ⟨s, hT.boundary_subset hs, hy⟩
    have hOT' : verts O ⊆ verts T' := fun y ⟨s, hs, hy⟩ => ⟨s, hT'.boundary_subset hs, hy⟩
    have hTO : ∀ {y}, y ∈ verts T → y ∈ verts T' → y ∈ verts O := fun h h' =>
      hTT' ▸ mem_verts_inter cT cT' h h'
    have hTQ₁ : ∀ {y}, y ∈ verts T → y ∈ verts Q₁ := fun ⟨t, ht, hz⟩ => ⟨t, hTS ht, hz⟩
    have h₁T' : ∀ {y}, y ∈ verts P₁ → y ∈ verts T' → y ∈ verts T := fun h h' => by
      rw [← hmeet]
      refine mem_verts_inter cP₁ (isComplex_full.join (cT.union cT')) h ?_
      rw [verts_join isComplex_full (cT.union cT'), verts_union]
      exact Or.inr (Or.inr h')
    have hTQ : ∀ {y}, y ∈ verts T → y ∈ verts Q' → y ∈ verts O := fun h h' =>
      mem_verts_of_mem_sep cT hout h h'
    simp only [vP, mem_union, mem_singleton_iff, not_or] at haP hcP hP' hPY
    obtain ⟨haP₁, had, haT, haT'⟩ := haP
    obtain ⟨hcP₁, hcd, hcT, hcT'⟩ := hcP
    have hd' : car d ⊆ σ := hP' d (Or.inr (Or.inl rfl))
    have hdY : d ∉ verts Y := hPY d (Or.inr (Or.inl rfl))
    have hT₀ : ∀ y ∈ verts T, car y ⊆ σ := fun y hy => hP' y (Or.inr (Or.inr (Or.inl hy)))
    have hT₀' : ∀ y ∈ verts T', car y ⊆ σ := fun y hy => hP' y (Or.inr (Or.inr (Or.inr hy)))
    have hTY : ∀ y ∈ verts T, y ∉ verts Y := fun y hy => hPY y (Or.inr (Or.inr (Or.inl hy)))
    have hTY' : ∀ y ∈ verts T', y ∉ verts Y := fun y hy => hPY y (Or.inr (Or.inr (Or.inr hy)))
    have hQ₀ : ∀ {y}, y ∈ verts (join (full {a, c}) Q') → car y ⊆ σ := fun {y} hy => by
      rcases eq_or_mem_of_mem_verts_edge hy with rfl | rfl | hy
      exacts [ha.le, hc.le, hP' y (Or.inl (hQP hy))]
    have hP₀ : ∀ {y}, y ∈ verts (join (full {c}) P₁) → car y ⊆ σ := fun {y} hy => by
      rcases eq_or_mem_of_mem_verts_cone hy with rfl | hy
      exacts [hc.le, hP' y (Or.inl hy)]
    -- exchange on `T'`
    have s₁ := (ihT').exchange (u := a) (v := d) (b := c)
      (R := R ∪ join (join (full {c}) P₁ ∪ join (full {c, d}) T ∪ join (full {a, c}) Q') Y)
      (Y := Y) hK hσ cT' cO hOT'
      (hR.union ((((isComplex_full.join cP₁).union (isComplex_full.join cT)).union
        (isComplex_full.join cQ')).join hY)) hY
      (hcR.union (carried_join hK (fun y hy => by
        simp only [verts_union, mem_union] at hy
        rcases hy with (hy | hy) | hy
        · exact hP₀ hy
        · rcases eq_or_mem_of_mem_verts_edge hy with rfl | rfl | hy
          exacts [hc.le, hd', hT₀ y hy]
        · exact hQ₀ hy) hY'))
      hT₀' hY' hTY' ha hd' hc had hac.symm hcd haT' hdT' hcT' haY hdY hcY
      (fun s hs hcs y hy hyT' => by
        rw [join_union_left, join_union_left] at hs
        rcases hs with hs | (hs | hs) | hs
        · exact absurd ⟨s, hs, hcs⟩ hcR'
        all_goals rcases verts_join_subset ⟨s, hs, hy⟩ with h | h
        · exact (eq_or_mem_of_mem_verts_cone h).elim (fun e => absurd (e ▸ hyT') hcT')
            fun h => hTO (h₁T' h hyT') hyT'
        · exact absurd h (hTY' y hyT')
        · rcases eq_or_mem_of_mem_verts_edge h with rfl | rfl | h
          exacts [absurd hyT' hcT', absurd hyT' hdT', hTO h hyT']
        · exact absurd h (hTY' y hyT')
        · rcases eq_or_mem_of_mem_verts_edge h with rfl | rfl | h
          exacts [absurd hyT' haT', absurd hyT' hcT', hTO (h₁T' (hQP h) hyT') hyT']
        · exact absurd h (hTY' y hyT'))
      (fun s hs has hds => by
        rw [join_union_left, join_union_left] at hs
        rcases hs with hs | (hs | hs) | hs
        · have := havoid s hs has d hds (by rw [vP]; exact Or.inr (Or.inl rfl))
          rw [verts_union] at this
          exact this.elim (fun h => hd₁ (hQP h)) hdT'
        · rcases verts_join_subset ⟨s, hs, has⟩ with h | h
          · exact (eq_or_mem_of_mem_verts_cone h).elim hac haP₁
          · exact haY h
        · rcases verts_join_subset ⟨s, hs, has⟩ with h | h
          · rcases eq_or_mem_of_mem_verts_edge h with h | h | h
            exacts [hac h, had h, haT h]
          · exact haY h
        · rcases verts_join_subset ⟨s, hs, hds⟩ with h | h
          · rcases eq_or_mem_of_mem_verts_edge h with h | h | h
            exacts [had h.symm, hcd h.symm, hd₁ (hQP h)]
          · exact hdY h)
    -- exchange on `T`
    have s₂ := (ihT).exchange (u := c) (v := d) (b := a)
      (R := R ∪ join (join (full {c}) P₁ ∪ join (full {a, d}) T' ∪ join (full {a, c}) Q') Y)
      (Y := Y) hK hσ cT cO hOT
      (hR.union ((((isComplex_full.join cP₁).union (isComplex_full.join cT')).union
        (isComplex_full.join cQ')).join hY)) hY
      (hcR.union (carried_join hK (fun y hy => by
        simp only [verts_union, mem_union] at hy
        rcases hy with (hy | hy) | hy
        · exact hP₀ hy
        · rcases eq_or_mem_of_mem_verts_edge hy with rfl | rfl | hy
          exacts [ha.le, hd', hT₀' y hy]
        · exact hQ₀ hy) hY'))
      hT₀ hY' hTY hc hd' ha hcd hac had hcT hdT haT hcY hdY haY
      (fun s hs has y hy hyT => by
        rw [join_union_left, join_union_left] at hs
        rcases hs with hs | (hs | hs) | hs
        · have := havoid s hs has y hy (by rw [vP]; exact Or.inr (Or.inr (Or.inl hyT)))
          rw [verts_union] at this
          exact this.elim (hTQ hyT) (hTO hyT)
        all_goals rcases verts_join_subset ⟨s, hs, hy⟩ with h | h
        · rcases verts_join_subset ⟨s, hs, has⟩ with h | h
          · exact absurd h fun h => (eq_or_mem_of_mem_verts_cone h).elim hac haP₁
          · exact absurd h haY
        · exact absurd h (hTY y hyT)
        · rcases eq_or_mem_of_mem_verts_edge h with rfl | rfl | h
          exacts [absurd hyT haT, absurd hyT hdT, hTO hyT h]
        · exact absurd h (hTY y hyT)
        · rcases eq_or_mem_of_mem_verts_edge h with rfl | rfl | h
          exacts [absurd hyT haT, absurd hyT hcT, hTQ hyT h]
        · exact absurd h (hTY y hyT))
      (fun s hs hcs hds => by
        rw [join_union_left, join_union_left] at hs
        rcases hs with hs | (hs | hs) | hs
        · exact hcR' ⟨s, hs, hcs⟩
        · rcases verts_join_subset ⟨s, hs, hds⟩ with h | h
          · exact (eq_or_mem_of_mem_verts_cone h).elim (Ne.symm hcd) hd₁
          · exact hdY h
        · rcases verts_join_subset ⟨s, hs, hcs⟩ with h | h
          · rcases eq_or_mem_of_mem_verts_edge h with h | h | h
            exacts [hac h.symm, hcd h, hcT' h]
          · exact hcY h
        · rcases verts_join_subset ⟨s, hs, hds⟩ with h | h
          · rcases eq_or_mem_of_mem_verts_edge h with h | h | h
            exacts [had h.symm, hcd h.symm, hd₁ (hQP h)]
          · exact hdY h)
    -- contract the earlier ball
    have s₃ := ih₁ (R := R ∪ join (join (full {a, d}) (T ∪ T')) Y) (Y := Y) (a := a) (c := c)
      (hR.union ((isComplex_full.join (cT.union cT')).join hY)) hY
      (hcR.union (carried_join hK (fun y hy => by
        rcases eq_or_mem_of_mem_verts_edge hy with rfl | rfl | hy
        · exact ha.le
        · exact hd'
        · rw [verts_union] at hy
          exact hy.elim (hT₀ y) (hT₀' y)) hY'))
      (fun y hy => hP' y (Or.inl hy)) hY' (fun y hy => hPY y (Or.inl hy)) ha hc hac haP₁ haY hcP₁
      hcY
      (fun h => by
        rw [verts_union] at h
        rcases h with h | h
        · exact hcR' h
        · rcases verts_join_subset h with h | h
          · rcases eq_or_mem_of_mem_verts_edge h with h | h | h
            · exact hac h.symm
            · exact hcd h
            · rw [verts_union] at h
              exact h.elim hcT hcT'
          · exact hcY h)
      (fun s hs has y hy hyP => by
        rcases hs with hs | hs
        · have := havoid s hs has y hy (by rw [vP]; exact Or.inl hyP)
          rw [verts_union] at this
          rcases this with ⟨t, ht, hz⟩ | h
          exacts [⟨t, ht.1, hz⟩, hTQ₁ (h₁T' hyP h)]
        · rcases verts_join_subset ⟨s, hs, hy⟩ with h | h
          · rcases eq_or_mem_of_mem_verts_edge h with rfl | rfl | h
            · exact absurd hyP haP₁
            · exact absurd hyP hd₁
            · rw [verts_union] at h
              exact hTQ₁ (h.elim id (h₁T' hyP))
          · exact absurd h (hPY y (Or.inl hyP)))
    refine Linked.trans (Linked.of_eq ?_) (s₁.trans (Linked.trans
      (Linked.of_eq ?_) (s₂.symm.trans (Linked.trans (Linked.of_eq ?_)
        (s₃.trans (Linked.of_eq ?_))))))
    case' refine_3 => rw [← sep_union_eq (Q := O) hTS, ← hQ']
    all_goals
      simp only [boundary_pair had, boundary_pair hcd, full_pair, join_union_left,
        join_union_right, join_assoc, join_comm, join_left_comm]
    all_goals ac_rfl

/-- A ball whose vertices are carried by `σ` is linked to the cone on its boundary at a new
vertex with carrier `σ`. Only the vertices of the interior must avoid the rest of the complex. -/
theorem linked_cone (h : Ball B S) (hK : IsLowerSet K) (hσ : {x | car x = σ}.Infinite)
    (hR : IsComplex R) (hY : IsComplex Y) (hcR : Carried car K R)
    (hB : ∀ y ∈ verts B, car y ⊆ σ)
    (hint : ∀ y ∈ verts B, y ∉ verts S → car y = σ) (hY' : ∀ l ∈ Y, σ ∪ l.biUnion car ∈ K)
    (hBY : ∀ y ∈ verts B, y ∉ verts Y) (hBR : ∀ y ∈ verts B, y ∈ verts R → y ∈ verts S)
    (ha : car a = σ) (haB : a ∉ verts B) (haY : a ∉ verts Y) (haR : a ∉ verts R) :
    Linked car K (R ∪ join B Y) (R ∪ join (join (full {a}) S) Y) := by
  induction h generalizing R Y a with
  | @cone d S hS hd =>
    simp only [verts_join isComplex_full hS, verts_full_singleton, mem_union, mem_singleton_iff,
      not_or] at hB hint hBY hBR haB
    exact linked_apex hK hR hS hY hcR (fun y hy => hB y (Or.inr hy)) hY'
      (ha.trans (hint d (Or.inl rfl) hd).symm) ha.le (fun hdR => hd (hBR d (Or.inl rfl) hdR)) hd
      (hBY d (Or.inl rfl)) haR haB.2 haY
  | @glue B₁ S₁ P P' Q d h₁ hP hP' hd₁ hdP hdP' hPP' hmeet hPS hout ih₁ ihP _ =>
    have cB₁ := h₁.isComplex
    have cS₁ := h₁.isComplex_boundary
    have cP := hP.isComplex
    have cP' := hP'.isComplex
    have cQ := hP.isComplex_boundary
    set S' : Set (Finset U) := {s ∈ S₁ | s ∉ P ∨ s ∈ Q} with hS'
    have cS' : IsComplex S' := hP.isComplex_sep cS₁ hout
    have vB : verts (B₁ ∪ join (full {d}) (P ∪ P')) = verts B₁ ∪ ({d} ∪ (verts P ∪ verts P')) := by
      rw [verts_union, verts_join isComplex_full (cP.union cP'), verts_union, verts_full_singleton]
    simp only [vB, mem_union, mem_singleton_iff, not_or] at hB hint hBY hBR haB
    obtain ⟨haB₁, had, haP, haP'⟩ := haB
    have hPS₁ : ∀ {y}, y ∈ verts P → y ∈ verts S₁ := fun ⟨t, ht, hy⟩ => ⟨t, hPS ht, hy⟩
    have hS'B : ∀ {y}, y ∈ verts S' → y ∈ verts B₁ := fun ⟨t, ht, hy⟩ =>
      ⟨t, h₁.boundary_subset ht.1, hy⟩
    have h₁P' : ∀ {y}, y ∈ verts B₁ → y ∈ verts P' → y ∈ verts P := fun h h' => by
      rw [← hmeet]
      refine mem_verts_inter cB₁ (isComplex_full.join (cP.union cP')) h ?_
      rw [verts_join isComplex_full (cP.union cP'), verts_union]
      exact Or.inr (Or.inr h')
    have hPQ : ∀ {y}, y ∈ verts P → y ∈ verts P' → y ∈ verts Q := fun h h' =>
      hPP' ▸ mem_verts_inter cP cP' h h'
    have hP'Q : ∀ {y}, y ∈ verts P → y ∈ verts S' → y ∈ verts Q := fun h h' =>
      mem_verts_of_mem_sep cP hout h h'
    have vS : ∀ {y}, y ∈ verts (S' ∪ P') → y ∈ verts S' ∨ y ∈ verts P' := fun hy => by
      rwa [verts_union] at hy
    have hd' : car d ⊆ σ := hB d (Or.inr (Or.inl rfl))
    have hd'' : car d = σ := hint d (Or.inr (Or.inl rfl)) fun h =>
      (vS h).elim (fun h => hd₁ (hS'B h)) hdP'
    have hdR : d ∉ verts R := fun h => (vS (hBR d (Or.inr (Or.inl rfl)) h)).elim
      (fun h => hd₁ (hS'B h)) hdP'
    set F : Set U := verts R ∪ verts Y ∪ verts (B₁ ∪ join (full {d}) (P ∪ P')) ∪ {a} with hF
    have hFfin : F.Finite := ((((finite_verts hR.finite).union (finite_verts hY.finite)).union
      (finite_verts (cB₁.union (isComplex_full.join (cP.union cP'))).finite)).union
        (finite_singleton a))
    obtain ⟨c, hc, hcF⟩ := exists_new hσ hFfin
    obtain ⟨q, hq, hqF⟩ := exists_new hσ (hFfin.union (finite_singleton c))
    simp only [hF, vB, mem_union, mem_singleton_iff, not_or] at hcF hqF
    have carr : ∀ {Z : Set (Finset U)}, (∀ y ∈ verts Z, car y ⊆ σ) →
        Carried car K (join Z Y) := fun hZ => carried_join hK hZ hY'
    have vfull : ∀ {b : U} {Z : Set (Finset U)} {y : U}, y ∈ verts (join (full {b}) Z) →
        y = b ∨ y ∈ verts Z := fun hy => (verts_join_subset hy).imp
      (fun h => by rwa [verts_full_singleton, mem_singleton_iff] at h) id
    -- the earlier ball becomes a cone
    have s₁ := ih₁ (R := R ∪ join (join (full {d}) (P ∪ P')) Y) (Y := Y) (a := a)
      (hR.union ((isComplex_full.join (cP.union cP')).join hY)) hY
      (hcR.union (carr fun y hy => by
        rcases vfull hy with rfl | hy
        exacts [hd', hB y (Or.inr (Or.inr (by rwa [verts_union] at hy)))]))
      (fun y hy => hB y (Or.inl hy))
      (fun y hy hyS => hint y (Or.inl hy) fun h => hyS ((vS h).elim
        (fun ⟨t, ht, hz⟩ => ⟨t, ht.1, hz⟩) fun h => hPS₁ (h₁P' hy h)))
      hY' (fun y hy => hBY y (Or.inl hy))
      (fun y hy h => by
        rw [verts_union] at h
        rcases h with h | h
        · rcases vS (hBR y (Or.inl hy) h) with ⟨t, ht, hz⟩ | h
          exacts [⟨t, ht.1, hz⟩, hPS₁ (h₁P' hy h)]
        · rcases verts_join_subset h with h | h
          · rcases vfull h with rfl | h
            · exact absurd hy hd₁
            · rw [verts_union] at h
              exact hPS₁ (h.elim id (h₁P' hy))
          · exact absurd h (hBY y (Or.inl hy)))
      ha haB₁ haY
      (fun h => by
        rw [verts_union] at h
        rcases h with h | h
        · exact haR h
        · rcases verts_join_subset h with h | h
          · rcases vfull h with h | h
            · exact had h
            · rw [verts_union] at h
              exact h.elim haP haP'
          · exact haY h)
    -- the apex of the new cone gets a new name
    have s₂ := linked_apex (R := R ∪ join (join (full {a}) S₁) Y) (X := P ∪ P') (Y := Y)
      (c := d) (d := c) (σ := σ) (car := car) hK (hR.union ((isComplex_full.join cS₁).join hY))
      (cP.union cP') hY
      (hcR.union (carr fun y hy => by
        rcases vfull hy with rfl | ⟨t, ht, hz⟩
        exacts [ha.le, hB y (Or.inl ⟨t, h₁.boundary_subset ht, hz⟩)]))
      (fun y hy => hB y (Or.inr (Or.inr (by rwa [verts_union] at hy)))) hY'
      (hc.trans hd''.symm) hc.le
      (fun h => by
        rw [verts_union] at h
        rcases h with h | h
        · exact hdR h
        · rcases verts_join_subset h with h | h
          · rcases vfull h with h | ⟨t, ht, hz⟩
            exacts [had h.symm, hd₁ ⟨t, h₁.boundary_subset ht, hz⟩]
          · exact hBY d (Or.inr (Or.inl rfl)) h)
      (fun h => by rw [verts_union] at h; exact h.elim hdP hdP')
      (hBY d (Or.inr (Or.inl rfl)))
      (fun h => by
        rw [verts_union] at h
        rcases h with h | h
        · exact hcF.1.1.1 h
        · rcases verts_join_subset h with h | h
          · rcases vfull h with h | ⟨t, ht, hz⟩
            exacts [hcF.2 h, hcF.1.2.1 ⟨t, h₁.boundary_subset ht, hz⟩]
          · exact hcF.1.1.2 h)
      (fun h => by rw [verts_union] at h; exact h.elim hcF.1.2.2.2.1 hcF.1.2.2.2.2)
      hcF.1.1.2
    -- the common half becomes a cone
    set R₁ : Set (Finset U) := R ∪ join (join (full {a}) S' ∪ join (full {c}) P') Y with hR₁
    have cR₁ : IsComplex R₁ := hR.union (((isComplex_full.join cS').union
      (isComplex_full.join cP')).join hY)
    have crR₁ : Carried car K R₁ := hcR.union (carr fun y hy => by
      rw [verts_union] at hy
      rcases hy with hy | hy
      · rcases vfull hy with rfl | hy
        exacts [ha.le, hB y (Or.inl (hS'B hy))]
      · rcases vfull hy with rfl | hy
        exacts [hc.le, hB y (Or.inr (Or.inr (Or.inr hy)))])
    have vR₁ : ∀ {y}, y ∈ verts R₁ →
        y ∈ verts R ∨ y = a ∨ y = c ∨ y ∈ verts S' ∨ y ∈ verts P' ∨ y ∈ verts Y := fun {y} hy => by
      rw [hR₁, verts_union] at hy
      rcases hy with h | h
      · exact Or.inl h
      · rcases verts_join_subset h with h | h
        · rw [verts_union] at h
          rcases h with h | h <;> rcases vfull h with h | h <;> simp [h]
        · simp [h]
    have vac : ∀ {y}, y ∈ verts (join (boundary {a, c}) Y) → y = a ∨ y = c ∨ y ∈ verts Y :=
      fun {y} hy => by
        rcases verts_join_subset hy with h | h
        · have := verts_boundary_subset h
          simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
            mem_singleton_iff] at this
          tauto
        · exact Or.inr (Or.inr h)
    have s₃ := ihP (R := R₁) (Y := join (boundary {a, c}) Y) (a := q) cR₁
      ((Stellar.isComplex_boundary (Finset.insert_nonempty a {c})).join hY) crR₁
      (fun y hy => hB y (Or.inr (Or.inr (Or.inl hy))))
      (fun y hy hyQ => hint y (Or.inr (Or.inr (Or.inl hy))) fun h => hyQ ((vS h).elim
        (hP'Q hy) (hPQ hy)))
      (union_mem_of_mem_join (fun y hy => by
        have := verts_boundary_subset hy
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
          at this
        rcases this with rfl | rfl
        exacts [ha.le, hc.le]) hY' hK)
      (fun y hy h => by
        rcases vac h with rfl | rfl | h
        exacts [haP hy, hcF.1.2.2.2.1 hy, hBY y (Or.inr (Or.inr (Or.inl hy))) h])
      (fun y hy h => by
        rcases vR₁ h with h | rfl | rfl | h | h | h
        · exact (vS (hBR y (Or.inr (Or.inr (Or.inl hy))) h)).elim (hP'Q hy) (hPQ hy)
        · exact absurd hy haP
        · exact absurd hy hcF.1.2.2.2.1
        · exact hP'Q hy h
        · exact hPQ hy h
        · exact absurd h (hBY y (Or.inr (Or.inr (Or.inl hy)))))
      hq hqF.1.1.2.2.2.1
      (fun h => by rcases vac h with h | h | h; exacts [hqF.1.2 h, hqF.2 h, hqF.1.1.1.2 h])
      (fun h => by
        rcases vR₁ h with h | h | h | h | h | h
        exacts [hqF.1.1.1.1 h, hqF.1.2 h, hqF.2 h, hqF.1.1.2.1 (hS'B h), hqF.1.1.2.2.2.2 h,
          hqF.1.1.1.2 h])
    -- unstar the new apex
    have hQ₁ : ∀ {y}, y ∈ verts Q → y ∈ verts P := fun ⟨t, ht, hy⟩ =>
      ⟨t, hP.boundary_subset ht, hy⟩
    have vQY : ∀ {y}, y ∈ verts (join Q Y) → y ∈ verts P ∨ y ∈ verts Y := fun hy =>
      (verts_join_subset hy).imp hQ₁ id
    have s₄ := linked_edge (car := car) (K := K) (u := a) (v := c) (w := q)
      (Y := join Q Y) hK cR₁ (cQ.join hY) (Ne.symm hcF.2) hqF.1.2 hqF.2
      (fun h => (vQY h).elim haP haY) (fun h => (vQY h).elim hcF.1.2.2.2.1 hcF.1.1.2)
      (fun h => (vQY h).elim hqF.1.1.2.2.2.1 hqF.1.1.1.2)
      (fun h => by
        rcases vR₁ h with h | h | h | h | h | h
        exacts [hqF.1.1.1.1 h, hqF.1.2 h, hqF.2 h, hqF.1.1.2.1 (hS'B h), hqF.1.1.2.2.2.2 h,
          hqF.1.1.1.2 h])
      (fun s hs hsub => by
        have haS : a ∈ s := hsub (by simp)
        have hcS : c ∈ s := hsub (by simp)
        rw [hR₁, join_union_left] at hs
        rcases hs with hs | hs | hs
        · exact haR ⟨s, hs, haS⟩
        · rcases verts_join_subset ⟨s, hs, hcS⟩ with h | h
          · exact (vfull h).elim hcF.2 fun h => hcF.1.2.1 (hS'B h)
          · exact hcF.1.1.2 h
        · rcases verts_join_subset ⟨s, hs, haS⟩ with h | h
          · exact (vfull h).elim (Ne.symm hcF.2) haP'
          · exact haY h)
      crR₁
      (fun l hl => hq ▸ union_mem_of_mem_join
        (fun y hy => hB y (Or.inr (Or.inr (Or.inl (hQ₁ hy))))) hY' hK l hl)
      (by rw [hq, ha, hc, Finset.union_self])
    -- contract the other half
    have s₅ := hP'.linked_contract (car := car) (K := K) (σ := σ) hK hσ
      (R := R ∪ join (join (full {a}) S') Y) (Y := Y) (a := a) (c := c)
      (hR.union ((isComplex_full.join cS').join hY)) hY
      (hcR.union (carr fun y hy => by
        rcases vfull hy with rfl | hy
        exacts [ha.le, hB y (Or.inl (hS'B hy))]))
      (fun y hy => hB y (Or.inr (Or.inr (Or.inr hy)))) hY'
      (fun y hy => hBY y (Or.inr (Or.inr (Or.inr hy)))) ha hc (Ne.symm hcF.2) haP' haY
      hcF.1.2.2.2.2 hcF.1.1.2
      (fun h => by
        rw [verts_union] at h
        rcases h with h | h
        · exact hcF.1.1.1 h
        · rcases verts_join_subset h with h | h
          · exact (vfull h).elim hcF.2 fun h => hcF.1.2.1 (hS'B h)
          · exact hcF.1.1.2 h)
      (fun s hs has y hy hyP => by
        rcases hs with hs | hs
        · exact absurd ⟨s, hs, has⟩ haR
        · rcases verts_join_subset ⟨s, hs, hy⟩ with h | h
          · rcases vfull h with rfl | h
            · exact absurd hyP haP'
            · exact hPQ (h₁P' (hS'B h) hyP) hyP
          · exact absurd h (hBY y (Or.inr (Or.inr (Or.inr hyP)))))
    refine Linked.trans (Linked.of_eq ?_) (s₁.trans (Linked.trans
      (Linked.of_eq ?_) (s₂.trans (Linked.trans (Linked.of_eq ?_)
        (s₃.trans (Linked.trans (Linked.of_eq ?_) (s₄.symm.trans (Linked.trans
          (Linked.of_eq ?_) (s₅.trans (Linked.of_eq ?_))))))))))
    case' refine_3 => rw [← sep_union_eq (Q := Q) hPS, ← hS']
    all_goals
      simp only [hR₁, boundary_pair (Ne.symm hcF.2), full_pair, join_union_left,
        join_union_right, join_comm, join_left_comm]
    all_goals ac_rfl

end Ball

end Canon.Stellar

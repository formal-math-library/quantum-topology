/-
Acyclic regions about the sets of faces that lie in a disc.
-/
import Canon.Lemmas.CombinatorialMap.Homology
import Canon.Lemmas.CombinatorialMap.PureGauge
import Canon.Lemmas.LatticeConjectures.Surface.Hull

/-!
# Acyclic regions

A set of faces of a combinatorial map that lies in a disc is contained in a connected region, made
of edges and faces of one component, that misses a face of the component and in which every cycle
modulo two bounds. From such a region a face at its rim can be taken away with an edge between it
and the outside, and a region without faces is a tree.

## Main definitions and results

* `CombinatorialMapB.IsAcyclicRegion`: these regions.
* `CombinatorialMapB.LiesInDisc.exists_isAcyclicRegion`: a region that contains a given set of
  faces.
* `CombinatorialMapB.IsAcyclicRegion.exists_erase`: a face is taken away.
* `CombinatorialMapB.IsAcyclicRegion.not_joined`: regions without faces are trees.
-/

namespace CombinatorialMapB

open LatticeConjectures.Surface

variable {D V E F : Type*} [Fintype D] [DecidableEq V] {M : CombinatorialMapB D V E F}

/-- The edges of the darts in `K` and the faces in `H` form a connected region about the vertex of
the dart `d₀`, whose face is not in it, and every cycle modulo two of the region bounds in it. -/
structure IsAcyclicRegion (M : CombinatorialMapB D V E F) (d₀ : D) (K : Set D) (H : Set F) :
    Prop where
  flip_mem : ∀ d ∈ K, M.flip d ∈ K
  mem_of_face : ∀ d, M.face d ∈ H → d ∈ K
  joined : ∀ d ∈ K, Joined M K (M.vert d₀) (M.vert d)
  face_notMem : M.face d₀ ∉ H
  bounds : ∀ z : D → ZMod 2, (∀ d, z (M.flip d) = z d) → (∀ d, z d ≠ 0 → d ∈ K) →
    (∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), z d = 0) →
    ∃ T : F → ZMod 2, (∀ f ∉ H, T f = 0) ∧ ∀ d, T (M.face d) + T (M.face (M.flip d)) = z d

omit [DecidableEq V] in
/-- Flat connections with values in a commutative group are multiplied. -/
theorem IsFlat.mul {G : Type*} [CommGroup G] {c c' : D → G} (hc : M.IsFlat c) (hc' : M.IsFlat c') :
    M.IsFlat fun d => c d * c' d :=
  ⟨fun d => by simp only [hc.1 d, hc'.1 d, mul_inv], fun d n hn => by
    rw [List.prod_map_mul, hc.2 d n hn, hc'.2 d n hn, one_mul]⟩

omit [DecidableEq V] in
/-- Two flat connections make one with values in the product of the groups. -/
theorem IsFlat.prodMk {G G' : Type*} [Group G] [Group G'] {c : D → G} {c' : D → G'}
    (hc : M.IsFlat c) (hc' : M.IsFlat c') : M.IsFlat fun d => (c d, c' d) :=
  ⟨fun d => Prod.ext (hc.1 d) (hc'.1 d), fun d n hn => by
    refine Prod.ext ?_ ?_
    · refine (map_list_prod (MonoidHom.fst G G') _).trans ?_
      rw [List.map_map]
      exact hc.2 d n hn
    · refine (map_list_prod (MonoidHom.snd G G') _).trans ?_
      rw [List.map_map]
      exact hc'.2 d n hn⟩

/-- **The region about a set of faces that lies in a disc.** -/
theorem LiesInDisc.exists_isAcyclicRegion {S : Set F} (hS : M.LiesInDisc S) :
    ∃ d₀ K H, M.IsAcyclicRegion d₀ K H ∧ S ⊆ H := by
  classical
  obtain ⟨K, hKflip, hSK, hK, hspan⟩ := exists_kills_spanning hS
  obtain ⟨⟨d₁, hd₁S, hd₁⟩, -⟩ := id hS
  have hjoin : ∀ d, Joined M K (M.vert d) (M.vert (M.flip d)) :=
    fun d => hspan M.flip (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) d
  -- the edges on which some flat connection with values modulo two does not vanish
  let J : D → Prop := fun e => ∃ c : D → Multiplicative (ZMod 2), M.IsFlat c ∧
    (∀ d ∈ K, c d = 1) ∧ c e ≠ 1
  have hfin : Finite (Multiplicative (ZMod 2)) := Finite.of_equiv _ Multiplicative.ofAdd
  have hJ : ∀ e e', J e → J e' → Joined M K (M.vert e) (M.vert e') →
      SameRegion M K (M.face e) (M.face e') := by
    rintro e e' ⟨c, hc, hcK, hce⟩ ⟨c', hc', hcK', hce'⟩ h
    exact sameRegion_of_ne_one hKflip hK (hc.prodMk hc')
      (fun d hd => Prod.ext (hcK d hd) (hcK' d hd)) (fun h => hce (congrArg Prod.fst h))
      (fun h => hce' (congrArg Prod.snd h)) hjoin h
  -- the dart at whose face the complement of the region is
  obtain ⟨d₀, hd₀S, hd₀₁, hd₀⟩ : ∃ d₀, M.face d₀ ∉ S ∧ Joined M K (M.vert d₁) (M.vert d₀) ∧
      ∀ e, J e → Joined M K (M.vert d₀) (M.vert e) → SameRegion M K (M.face d₀) (M.face e) := by
    by_cases h : ∃ e, J e ∧ Joined M K (M.vert d₁) (M.vert e)
    · obtain ⟨e, he, h⟩ := h
      refine ⟨e, fun heS => ?_, h, fun e' he' h' => hJ e e' he he' h'⟩
      obtain ⟨c, -, hcK, hce⟩ := he
      exact hce (hcK e (hSK e (Or.inl heS)))
    · exact ⟨d₁, hd₁S, Relation.ReflTransGen.refl, fun e he h' => absurd ⟨e, he, h'⟩ h⟩
  let C : D → Prop := fun d => Joined M K (M.vert d₀) (M.vert d)
  have hCflip : ∀ d, C (M.flip d) ↔ C d := fun d =>
    ⟨fun h => h.trans (Joined.symm hKflip (hjoin d)), fun h => h.trans (hjoin d)⟩
  have hCface : ∀ d d', M.face d = M.face d' → (C d ↔ C d') := fun d d' h => by
    refine Eq.to_iff (apply_eq_of_sameCycle (g := C) (fun x => propext ?_)
      ((M.face_eq_iff d d').1 h))
    rw [← hCflip x]
    show Joined M K _ (M.vert (M.rot.symm (M.flip x))) ↔ _
    rw [vert_rot_symm_eq]
  let H : Set F := {f | ∃ d, M.face d = f ∧ C d ∧ ¬SameRegion M K (M.face d₀) f}
  have hH : ∀ d, M.face d ∈ H ↔ C d ∧ ¬SameRegion M K (M.face d₀) (M.face d) := fun d =>
    ⟨fun ⟨d', h, hd', hr⟩ => ⟨(hCface _ _ h).1 hd', hr⟩, fun h => ⟨d, rfl, h⟩⟩
  have hHflip : ∀ d ∉ K, (M.face (M.flip d) ∈ H ↔ M.face d ∈ H) := fun d hd => by
    have h : SameRegion M K (M.face d) (M.face (M.flip d)) :=
      Relation.EqvGen.rel _ _ ⟨d, hd, rfl, rfl⟩
    rw [hH, hH, hCflip]
    exact and_congr_right fun _ => not_congr
      ⟨fun h1 => h1.trans _ _ _ h.symm, fun h1 => h1.trans _ _ _ h⟩
  let K' : Set D := {d | C d ∧ (d ∈ K ∨ M.face d ∈ H ∨ M.face (M.flip d) ∈ H)}
  refine ⟨d₀, K', H, ⟨fun d hd => ?_, fun d hd => ⟨((hH d).1 hd).1, Or.inr (Or.inl hd)⟩,
    fun d hd => ?_, fun h => ((hH d₀).1 h).2 (Relation.EqvGen.refl _), fun z hz hzK hzv => ?_⟩,
    fun f hf => ?_⟩
  · refine ⟨(hCflip d).2 hd.1, ?_⟩
    rw [M.flip_flip]
    exact hd.2.imp (hKflip d) Or.symm
  · have key : ∀ u, Joined M K (M.vert d₀) u → Joined M K' (M.vert d₀) u := fun u hu => by
      induction hu with
      | refl => exact Relation.ReflTransGen.refl
      | tail hu hx ih =>
        obtain ⟨x, hx, rfl, rfl⟩ := hx
        exact ih.tail ⟨x, ⟨hu, Or.inl hx⟩, rfl, rfl⟩
    exact key _ hd.1
  · obtain ⟨T, hT⟩ := exists_fill_of_potential (K := K') (fun c hc => by
        obtain ⟨pot, hpot⟩ := hK.exists_potential hKflip hc
        refine ⟨pot, fun d hd => ?_⟩
        by_contra h
        have hdK : d ∉ K := fun h' => h (hpot d h')
        have hJd : J d := by
          refine ⟨_, hc.mul (isFlat_of_potential M fun v => (pot v)⁻¹), fun x hx => ?_,
            fun h' => h ?_⟩
          · simp only [hpot x hx, inv_inv]
            rw [mul_mul_mul_comm, inv_mul_cancel, mul_inv_cancel, one_mul]
          · rw [eq_inv_of_mul_eq_one_left h', mul_inv_rev, inv_inv, inv_inv, mul_comm]
        have hr := hd₀ d hJd hd.1
        have hdH : M.face d ∉ H := fun h => ((hH d).1 h).2 hr
        exact hd.2.elim hdK fun h => h.elim hdH fun h => hdH ((hHflip d hdK).1 h)) z hz hzK hzv
    -- the chain is constant on the complement of the region
    have hconst : ∀ p, SameRegion M K (M.face d₀) p → T p = T (M.face d₀) := fun p hp => by
      have key : ∀ p q, SameRegion M K p q →
          (if SameRegion M K (M.face d₀) p then T p else 0) =
            if SameRegion M K (M.face d₀) q then T q else 0 := fun p q h => by
        induction h with
        | rel p q h =>
          obtain ⟨d, hd, rfl, rfl⟩ := h
          have h : SameRegion M K (M.face d) (M.face (M.flip d)) :=
            Relation.EqvGen.rel _ _ ⟨d, hd, rfl, rfl⟩
          by_cases hr : SameRegion M K (M.face d₀) (M.face d)
          · have hdH : M.face d ∉ H := fun h => ((hH d).1 h).2 hr
            have hz0 : z d = 0 := by
              by_contra h0
              exact (hzK d h0).2.elim hd fun h => h.elim hdH fun h => hdH ((hHflip d hd).1 h)
            have hr' : SameRegion M K (M.face d₀) (M.face (M.flip d)) := hr.trans _ _ _ h
            rw [if_pos hr, if_pos hr']
            exact CharTwo.add_eq_zero.1 ((hT d).trans hz0)
          · rw [if_neg hr, if_neg fun h' => hr (h'.trans _ _ _ h.symm)]
        | refl p => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      have h := key _ _ hp
      rw [if_pos hp, if_pos (show SameRegion M K (M.face d₀) (M.face d₀) from
        Relation.EqvGen.refl _)] at h
      exact h.symm
    have hTH : ∀ d, C d → (if M.face d ∈ H then T (M.face d) + T (M.face d₀) else 0) =
        T (M.face d) + T (M.face d₀) := fun d hd => by
      split_ifs with h
      · rfl
      · rw [hconst _ (by_contra fun h' => h ((hH d).2 ⟨hd, h'⟩)), CharTwo.add_self_eq_zero]
    refine ⟨fun f => if f ∈ H then T f + T (M.face d₀) else 0, fun f hf => if_neg hf, fun d => ?_⟩
    dsimp only
    by_cases hd : C d
    · rw [hTH d hd, hTH _ ((hCflip d).2 hd), add_add_add_comm, CharTwo.add_self_eq_zero, add_zero,
        hT]
    · rw [if_neg fun h => hd ((hH d).1 h).1, if_neg fun h => hd ((hCflip d).1 ((hH _).1 h).1),
        add_zero]
      by_contra h
      exact hd (hzK d (Ne.symm h)).1
  · obtain ⟨d, rfl⟩ := M.face_surjective f
    obtain ⟨s, hs, rfl⟩ := hd₁ d hf
    exact (hH _).2 ⟨(Joined.symm hKflip hd₀₁).trans (hspan s hs d₁),
      fun h => hd₀S ((face_mem_iff_of_sameRegion hSK h).2 hf)⟩

namespace IsAcyclicRegion

variable {d₀ : D} {K : Set D} {H : Set F}

omit [DecidableEq V] in
/-- The ends of an edge of a face are joined by the other edges of the face, when the face is on
one side of the edge only. -/
theorem joined_sdiff_of_face [Finite D] {K : Set D} {d : D}
    (hK : ∀ x, M.face x = M.face d → x ∈ K) (hd : M.face (M.flip d) ≠ M.face d) :
    Joined M (K \ {d, M.flip d}) (M.vert (M.flip d)) (M.vert d) := by
  by_contra h
  have key : ∀ n : ℕ, Joined M (K \ {d, M.flip d}) (M.vert (M.flip d))
      (M.vert (((M.rot⁻¹ * M.flip) ^ (n + 1)) d)) := fun n => by
    induction n with
    | zero =>
      rw [zero_add, pow_one]
      show Joined M _ _ (M.vert (M.rot.symm (M.flip d)))
      rw [vert_rot_symm_eq]
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      set x := ((M.rot⁻¹ * M.flip) ^ (n + 1)) d
      have hx : M.face x = M.face d :=
        ((M.face_eq_iff d x).2 ⟨(n + 1 : ℕ), by rw [zpow_natCast]⟩).symm
      refine ih.tail ⟨x, ⟨hK x hx, ?_⟩, rfl, ?_⟩
      · rintro (hxd | hxd)
        · exact h (hxd ▸ ih)
        · exact hd (hxd ▸ hx)
      · rw [pow_succ', Equiv.Perm.mul_apply]
        exact (vert_rot_symm_eq (M.flip x)).symm
  refine h ?_
  have h' := key (orderOf (M.rot⁻¹ * M.flip) - 1)
  rwa [Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one] at h'

/-- **A face is taken away** from a region, with an edge between it and the outside. -/
theorem exists_erase (h : M.IsAcyclicRegion d₀ K H) (hH : H.Nonempty) :
    ∃ d ∈ K, M.face d ∈ H ∧ M.face (M.flip d) ∉ H ∧
      M.IsAcyclicRegion d₀ (K \ {d, M.flip d}) (H \ {M.face d}) ∧
      ∀ v, Joined M K (M.vert d₀) v → Joined M (K \ {d, M.flip d}) (M.vert d₀) v := by
  obtain ⟨d, hdH, hd⟩ : ∃ d, M.face d ∈ H ∧ M.face (M.flip d) ∉ H := by
    by_contra! hflip
    obtain ⟨f, hf⟩ := hH
    obtain ⟨x, rfl⟩ := M.face_surjective f
    have h1 : ∀ y, M.face (M.flip y) ∈ H ↔ M.face y ∈ H := fun y =>
      ⟨fun hy => by simpa [M.flip_flip] using hflip _ hy, hflip y⟩
    have key : ∀ s ∈ Subgroup.closure {M.rot, M.flip}, ∀ y, M.face (s y) ∈ H ↔ M.face y ∈ H :=
      fun s hs => by
        induction hs using Subgroup.closure_induction with
        | mem s hs =>
          intro y
          rcases hs with rfl | rfl
          · rw [← h1, face_flip_eq, Equiv.symm_apply_apply]
          · exact h1 y
        | one => exact fun y => Iff.rfl
        | mul s t _ _ hs ht => exact fun y => (hs (t y)).trans (ht y)
        | inv s _ hs =>
          intro y
          rw [← hs (s⁻¹ y), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    obtain ⟨s, hs, rfl⟩ := exists_mem_closure_of_joined (h.joined x (h.mem_of_face x hf))
    exact h.face_notMem ((key s hs d₀).1 hf)
  have hdd : M.face (M.flip d) ≠ M.face d := fun h' => hd (h' ▸ hdH)
  have hdK := h.mem_of_face d hdH
  have hj := joined_sdiff_of_face (K := K)
    (fun x hx => h.mem_of_face x (hx ▸ hdH : M.face x ∈ H)) hdd
  have hflip : ∀ x ∈ K \ {d, M.flip d}, M.flip x ∈ K \ {d, M.flip d} := fun x hx =>
    ⟨h.flip_mem x hx.1, fun h' => hx.2 (h'.elim (fun h' => Or.inr (by
      rw [Set.mem_singleton_iff, ← h', M.flip_flip])) fun h' => Or.inl (M.flip.injective h'))⟩
  have hjoin : ∀ v, Joined M K (M.vert d₀) v → Joined M (K \ {d, M.flip d}) (M.vert d₀) v :=
    fun v hv => by
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hx ih =>
        obtain ⟨x, hx, rfl, rfl⟩ := hx
        by_cases hxd : x ∈ ({d, M.flip d} : Set D)
        · rcases hxd with rfl | rfl
          · exact ih.trans (Joined.symm hflip hj)
          · rw [M.flip_flip]
            exact ih.trans hj
        · exact ih.tail ⟨x, ⟨hx, hxd⟩, rfl, rfl⟩
  refine ⟨d, hdK, hdH, hd, ⟨hflip, fun x hx => ⟨h.mem_of_face x hx.1, ?_⟩,
    fun x hx => hjoin _ (h.joined x hx.1), fun h' => h.face_notMem h'.1, fun z hz hzK hzv => ?_⟩,
    hjoin⟩
  · rintro (rfl | rfl)
    · exact hx.2 rfl
    · exact hd hx.1
  · obtain ⟨T, hT, hTz⟩ := h.bounds z hz (fun x hx => (hzK x hx).1) hzv
    refine ⟨T, fun f hf => ?_, hTz⟩
    by_cases hfd : f = M.face d
    · have h1 := hTz d
      rw [hT _ hd, add_zero, show z d = 0 from by_contra fun h' => (hzK d h').2 (Or.inl rfl)] at h1
      rw [hfd, h1]
    · exact hT f fun h' => hf ⟨h', hfd⟩

/-- **Regions without faces are trees**: an edge outside a set of edges of the region joins
vertices that the set does not join. -/
theorem not_joined (h : M.IsAcyclicRegion d₀ K ∅) {A : Set D} (hA : ∀ x ∈ A, M.flip x ∈ A)
    (hAK : A ⊆ K) {d : D} (hd : d ∈ K) (hdA : d ∉ A) :
    ¬Joined M A (M.vert d) (M.vert (M.flip d)) := fun hj => by
  classical
  have : Fintype E := Fintype.ofSurjective M.edge M.edge_surjective
  obtain ⟨γ, hγ, hγA⟩ := (Joined.symm hA hj).exists_isPath
  have hp : M.IsPath (d :: γ) (M.vert d) (M.vert d) := ⟨rfl, hγ⟩
  have hmem : ∀ {γ : List D} {x : D}, M.pathChain γ (M.edge x) ≠ 0 → x ∈ γ ∨ M.flip x ∈ γ :=
    fun {γ x} hx => by
      obtain ⟨y, hy, hxy⟩ := List.mem_map.1 (List.count_pos_iff.1
        (Nat.pos_of_ne_zero fun h0 => hx (by rw [pathChain, h0, Nat.cast_zero])))
      rcases (M.edge_eq_iff x y).1 hxy.symm with rfl | rfl
      · exact Or.inl hy
      · exact Or.inr hy
  have hK : ∀ y ∈ d :: γ, y ∈ K := fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hd
    · exact hAK (hγA y hy)
  obtain ⟨T, hT, hTz⟩ := h.bounds (fun x => M.pathChain (d :: γ) (M.edge x))
    (fun x => by rw [M.edge_flip])
    (fun x hx => (hmem hx).elim (hK x) fun hx => by
      simpa [M.flip_flip] using h.flip_mem _ (hK _ hx))
    fun v => by
      rw [← star_dotProduct, star_dotProduct_pathChain M v _ _ _ hp, CharTwo.add_self_eq_zero]
  have h1 := hTz d
  rw [hT _ (Set.notMem_empty _), hT _ (Set.notMem_empty _), pathChain_cons, Pi.add_apply,
    Pi.single_eq_same, add_zero, by_contra fun h0 => (hmem h0).elim (fun h' => hdA (hγA d h'))
      fun h' => hdA (by simpa [M.flip_flip] using hA _ (hγA _ h'))] at h1
  exact zero_ne_one (h1.trans (add_zero _))

end IsAcyclicRegion

end CombinatorialMapB

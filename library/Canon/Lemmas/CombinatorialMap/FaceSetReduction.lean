import Canon.Lemmas.CombinatorialMap.Cycles
import Canon.Lemmas.CombinatorialMap.EdgeInsertion
import Canon.Lemmas.CombinatorialMap.FaceSetInvariance
import Canon.Lemmas.CombinatorialMap.MoveExistence
import Canon.Lemmas.CombinatorialMap.OrbitCount

/-!
# Reducing a face cut of the sphere to a cycle

By moves M1, M2 and their inverses inside a connected set `R` of faces and inside its connected
complement, every map on the sphere becomes a cycle of `n` edges between two faces, where `n` is
the number of edges between `R` and the other faces: two faces of one side are merged along an
edge, a loop being cut in two first, and with one face on each side a vertex with one edge is
removed by a chord, a vertex erasure and an edge erasure.

## Main results

* `CombinatorialMapB.vert_ne_of_two_faces`: with two faces and two edges between them, none of
  these edges is a loop.
* `CombinatorialMapB.face_ne_of_forall_valence_two`: on a map all of whose vertices have valency
  two, every edge has two different faces on its sides.
* `CombinatorialMapB.IsFaceCut.induction`: the induction principle.
-/

universe u

namespace CombinatorialMapB

open Equiv

variable {D V E F : Type u} [Finite D] (M : CombinatorialMapB D V E F)

/-- On the sphere, with two faces and two edges between them, none of these edges is a loop. -/
theorem vert_ne_of_two_faces (hM : M.HasGenus 0) {z z' : D} (hne : M.edge z ≠ M.edge z')
    (hz : M.face z ≠ M.face (M.flip z)) (h1 : M.face z' = M.face z)
    (h2 : M.face (M.flip z') = M.face (M.flip z)) : M.vert z ≠ M.vert (M.flip z) := by
  classical
  intro hloop
  have : Fintype D := Fintype.ofFinite D
  obtain ⟨⟨d₀⟩, hconn, he⟩ := hM
  have hV : numOrbits ({M.rot⁻¹} : Set (Perm D)) = Nat.card V :=
    numOrbits_singleton_eq_card_of_classifier _ M.vert
      (fun d => by rw [← M.vert_rot_eq (M.rot⁻¹ d), Perm.inv_def, apply_symm_apply])
      M.vert_surjective fun a b h => ((M.vert_eq_iff a b).1 h).inv
  have hE : numOrbits ({M.flip} : Set (Perm D)) = Nat.card E :=
    numOrbits_singleton_eq_card_of_classifier _ M.edge (M.edge_flip_eq) M.edge_surjective
      fun a b h => by
        rcases (M.edge_eq_iff a b).1 h with rfl | rfl
        · exact Perm.SameCycle.refl _ _
        · exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hF : numOrbits ({M.rot⁻¹ * M.flip} : Set (Perm D)) = Nat.card F :=
    numOrbits_singleton_eq_card_of_classifier _ M.face
      (fun d => ((M.face_eq_iff d _).2
        (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))).symm)
      M.face_surjective fun a b h => (M.face_eq_iff a b).1 h
  have hC : numOrbits ({M.rot⁻¹, M.flip} : Set (Perm D)) = 1 := by
    refine numOrbits_eq_one d₀ fun d => ?_
    obtain ⟨s, hs, hd⟩ := hconn d₀ d
    refine ⟨s, ?_, hd⟩
    refine (Subgroup.closure_le _).2 ?_ hs
    rintro g (rfl | rfl)
    · exact inv_inv M.rot ▸ inv_mem (Subgroup.subset_closure (Set.mem_insert _ _))
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  obtain ⟨g, hg, hgz⟩ := exists_face_potential (K := ℚ) M.rot⁻¹ M.flip M.flip_flip M.flip_ne
    (by push_cast at he; rw [hV, hE, hF, hC]; omega)
    (fun x => (if x = z then 1 else 0) - if x = M.flip z then 1 else 0)
    (fun x => by
      have e1 : M.flip x = z ↔ x = M.flip z := by
        constructor
        · rintro rfl
          exact (M.flip_flip x).symm
        · rintro rfl
          exact M.flip_flip z
      have e2 : M.flip x = M.flip z ↔ x = z := M.flip.injective.eq_iff
      simp [e1, e2])
    (fun w hw => by
      have hw' : w z = w (M.flip z) :=
        apply_eq_of_sameCycle hw ((M.vert_eq_iff _ _).1 hloop).inv
      simp [mul_sub, Finset.sum_sub_distrib, hw'])
  have hface : ∀ a b, M.face a = M.face b → g a = g b := fun a b h =>
    apply_eq_of_sameCycle hg ((M.face_eq_iff a b).1 h)
  have h3 := hgz z
  have h4 := hgz z'
  rw [← hface _ _ h1.symm, ← hface _ _ h2.symm] at h4
  have hzz : z ≠ M.flip z := (M.flip_ne z).symm
  have hz1 : z' ≠ z := fun h => hne (by rw [h])
  have hz2 : z' ≠ M.flip z := fun h => hne (by rw [h, M.edge_flip_eq])
  simp [hzz, hz1, hz2] at h3 h4
  linarith

/-- On a map all of whose vertices have valency two, every edge has two different faces on its
sides. -/
theorem face_ne_of_forall_valence_two (hv : ∀ z, M.rot (M.rot z) = z ∧ M.rot z ≠ z) (x : D) :
    M.face x ≠ M.face (M.flip x) := by
  intro h
  set φ : Perm D := M.rot⁻¹ * M.flip with hφ
  have hφ' : ∀ z, φ z = M.rot (M.flip z) := fun z => by
    rw [hφ, Perm.mul_apply, Perm.inv_eq_iff_eq, (hv _).1]
  have hrev : ∀ j z, (φ ^ j) (M.flip ((φ ^ j) z)) = M.flip z := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro z
      rw [show (φ ^ (j + 1)) z = (φ ^ j) (φ z) by rw [pow_succ, Perm.mul_apply],
        show ∀ w, (φ ^ (j + 1)) w = φ ((φ ^ j) w) from fun w => by rw [pow_succ', Perm.mul_apply],
        ih, hφ' z, hφ', M.flip_flip, (hv _).1]
  obtain ⟨k, hk⟩ := ((M.face_eq_iff _ _).1 h).exists_nat_pow_eq
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [two_mul, pow_add, Perm.mul_apply, ← hrev j x] at hk
    exact M.flip_ne _ ((φ ^ j).injective hk).symm
  · rw [show 2 * j + 1 = j + 1 + j by omega, pow_add, Perm.mul_apply, ← hrev j x, pow_succ,
      Perm.mul_apply] at hk
    have h' := (φ ^ j).injective hk
    rw [hφ'] at h'
    exact (hv _).2 h'

/-- A map with as many vertices as edges and no vertex of valency one has only vertices of valency
two. -/
theorem valence_two_of_card_eq (hVE : Nat.card V = Nat.card E) (h : ∀ z, M.rot z ≠ z) (z : D) :
    M.rot (M.rot z) = z ∧ M.rot z ≠ z := by
  classical
  refine ⟨?_, h z⟩
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Fintype V := Fintype.ofFinite V
  have : Fintype E := Fintype.ofFinite E
  have hD : Nat.card D = 2 * Nat.card V := by
    rw [hVE, card_darts_eq_sum M.edge]
    simp [M.card_darts_of_edge, mul_comm]
  have hge : ∀ v, 2 ≤ Nat.card {d // M.vert d = v} := fun v => by
    obtain ⟨x, rfl⟩ := M.vert_surjective v
    have : Nontrivial {d // M.vert d = M.vert x} :=
      ⟨⟨⟨x, rfl⟩, ⟨M.rot x, M.vert_rot_eq x⟩, fun e => h x (congrArg Subtype.val e).symm⟩⟩
    exact Finite.one_lt_card
  have hsum : ∑ v, Nat.card {d // M.vert d = v} = ∑ _v : V, 2 := by
    rw [← card_darts_eq_sum M.vert, hD]
    simp [mul_comm]
  have h2 := (Finset.sum_eq_sum_iff_of_le fun v _ => hge v).1 hsum.symm (M.vert z)
    (Finset.mem_univ _)
  obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.1 h2.symm
  have hm : ∀ y : {d // M.vert d = M.vert z}, y.1 = a.1 ∨ y.1 = b.1 := fun y => by
    have h3 : y ∈ ({a, b} : Set _) := hab ▸ Set.mem_univ y
    rcases h3 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hm ⟨z, rfl⟩ with h0 | h0 <;> rcases hm ⟨M.rot z, M.vert_rot_eq z⟩ with h1 | h1 <;>
    rcases hm ⟨M.rot (M.rot z), by rw [M.vert_rot_eq, M.vert_rot_eq]⟩ with h2 | h2 <;>
    simp only at h0 h1 h2
  all_goals first
    | exact h2.trans h0.symm
    | exact absurd (h1.trans h0.symm) (h z)
    | exact absurd (h2.trans h1.symm) (h _)

variable {M} {R : Set F} {n : ℕ}

/-- When no edge has two different faces of one side on its sides, a side has one face. -/
theorem eq_of_forall_face_eq {S : Set F}
    (hS : ∀ f ∈ S, ∀ g ∈ S, Relation.ReflTransGen (M.FaceStep S) f g)
    (h : ∀ z, M.face z ∈ S → M.face (M.flip z) ∈ S → M.face z = M.face (M.flip z)) {f g : F}
    (hf : f ∈ S) (hg : g ∈ S) : f = g := by
  have hp := hS f hf g hg
  clear hg
  induction hp with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨z, rfl, rfl, ha, hb⟩ := hstep
    exact ih.trans (h z ha hb)

/-- A step of the reduction merges two faces of one side: there is a smaller face cut from which a
property that is invariant under moves inside the sides is carried back. -/
theorem IsFaceCut.exists_smaller_of_face_ne
    {P : ∀ {D V E F : Type u} [Finite D], CombinatorialMapB D V E F → Set F → Prop}
    (hedge : ∀ {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
      (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') (ι : D' → D) (d : D)
      (R : Set F) (R' : Set F'), M.IsEdgeErasure M' ι d →
      (M.face d ∈ R ↔ M.face (M.flip d) ∈ R) → (∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) →
      M.IsFaceCut R n → M'.IsFaceCut R' n → (P M R ↔ P M' R'))
    (hvert : ∀ {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
      (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') (ι : D' → D) (d : D)
      (R : Set F) (R' : Set F'), M.IsVertexErasure M' ι d →
      (M.face d ∈ R ↔ M.face (M.rot d) ∈ R) → (∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) →
      M.IsFaceCut R n → M'.IsFaceCut R' n → (P M R ↔ P M' R'))
    (hc : M.IsFaceCut R n) {d : D} (hf : M.face d ≠ M.face (M.flip d))
    (hd : M.face d ∈ R ↔ M.face (M.flip d) ∈ R) :
    ∃ (D' V' E' F' : Type u) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F') (R' : Set F'),
      M'.IsFaceCut R' n ∧ Nat.card E' + Nat.card F' < Nat.card E + Nat.card F ∧
        (P M' R' → P M R) := by
  by_cases hv : M.vert d = M.vert (M.flip d)
  · obtain ⟨V₂, E₂, F₂, M₂, h2, hflip⟩ := M.exists_isVertexErasure_inl d
    set R₂ : Set F₂ := {f | h2.faceEquiv.symm f ∈ R} with hR₂
    have hmem : ∀ x, M₂.face (Sum.inl x) ∈ R₂ ↔ M.face x ∈ R := fun x => by
      rw [hR₂, Set.mem_ofPred_eq, show h2.faceEquiv.symm (M₂.face (Sum.inl x)) = M.face x by
        rw [Equiv.symm_apply_eq, h2.faceEquiv_face]]
    have hrot : M₂.rot (Sum.inr false) = Sum.inr true := by
      rcases hc' : M₂.rot (Sum.inr false) with x | (_ | _)
      · have : (Sum.inl x : D ⊕ Bool) ∈ Set.range Sum.inl := ⟨x, rfl⟩
        rw [h2.range_eq] at this
        exact absurd (Or.inr hc'.symm) this
      · exact absurd hc' h2.rot_ne
      · rfl
    have hfl : M₂.flip (Sum.inr true) = Sum.inl d := by rw [← hflip, M₂.flip_flip]
    have hside : M₂.face (Sum.inr false) = M₂.face (Sum.inl d) := by
      have := h2.face_flip_right
      rwa [hrot, hfl, eq_comm] at this
    have hside' : M₂.face (Sum.inr true) = M₂.face (Sum.inl (M.flip d)) := by
      have h' := h2.flip_apply_flip_rot d (by rw [hrot, hfl])
      have := h2.face_flip_left
      rwa [hrot, ← h', eq_comm] at this
    have hd₂ : M₂.face (Sum.inr false) ∈ R₂ ↔ M₂.face (M₂.rot (Sum.inr false)) ∈ R₂ := by
      rw [hrot, hside, hside', hmem, hmem]
      exact hd
    have hc₂ := (h2.isFaceCut_iff hd₂ (fun x => (hmem x).symm)).2 hc
    have hv₂ : M₂.vert (Sum.inl d) ≠ M₂.vert (M₂.flip (Sum.inl d)) := by
      rw [hflip, ← hrot, M₂.vert_rot_eq, ← h2.vertMap_vert d]
      exact Set.ext_iff.1 h2.range_vertMap _ |>.1 ⟨_, rfl⟩
    have hf₂ : M₂.face (Sum.inl d) ≠ M₂.face (M₂.flip (Sum.inl d)) := by
      rw [hflip, hside']
      exact fun e => hf ((h2.face_eq_iff _ _).2 e)
    have hdd : M₂.face (Sum.inl d) ∈ R₂ ↔ M₂.face (M₂.flip (Sum.inl d)) ∈ R₂ := by
      rw [hflip, hside', hmem, hmem]
      exact hd
    obtain ⟨D', V', E', F', _, M', ι, h3⟩ := M₂.exists_isEdgeErasure hv₂ hf₂
    have hR' : ∀ x, M'.face x ∈ h3.faceMap '' R₂ ↔ M₂.face (ι x) ∈ R₂ := fun x => by
      constructor
      · rintro ⟨f, hf', e⟩
        rw [← h3.faceMap_face x] at e
        rcases (h3.faceMap_eq_iff _ _).1 e with rfl | ⟨e1, e2⟩
        · exact hf'
        · rcases e1 with rfl | rfl <;> rcases e2 with e2 | e2 <;> rw [e2]
          exacts [hf', hdd.1 hf', hdd.2 hf', hf']
      · exact fun hx => ⟨_, hx, h3.faceMap_face x⟩
    have hc₃ := (h3.isFaceCut_iff hdd hR').1 hc₂
    have := h2.card_edge
    have := h2.card_face
    have := h3.card_edge
    have := h3.card_face
    exact ⟨D', V', E', F', inferInstance, M', _, hc₃, by omega, fun hP =>
      (hvert _ _ _ _ _ _ h2 hd₂ (fun x => (hmem x).symm) hc₂ hc).1
        ((hedge _ _ _ _ _ _ h3 hdd hR' hc₂ hc₃).2 hP)⟩
  · obtain ⟨D', V', E', F', _, M', ι, h3⟩ := M.exists_isEdgeErasure hv hf
    have hR' : ∀ x, M'.face x ∈ h3.faceMap '' R ↔ M.face (ι x) ∈ R := fun x => by
      constructor
      · rintro ⟨f, hf', e⟩
        rw [← h3.faceMap_face x] at e
        rcases (h3.faceMap_eq_iff _ _).1 e with rfl | ⟨e1, e2⟩
        · exact hf'
        · rcases e1 with rfl | rfl <;> rcases e2 with e2 | e2 <;> rw [e2]
          exacts [hf', hd.1 hf', hd.2 hf', hf']
      · exact fun hx => ⟨_, hx, h3.faceMap_face x⟩
    have hc₃ := (h3.isFaceCut_iff hd hR').1 hc
    have := h3.card_edge
    have := h3.card_face
    exact ⟨D', V', E', F', inferInstance, M', _, hc₃, by omega,
      (hedge _ _ _ _ _ _ h3 hd hR' hc hc₃).2⟩

/-- A step of the reduction removes a vertex with one edge when each side has one face: there is a
smaller face cut from which a property that is invariant under moves inside the sides is carried
back. -/
theorem IsFaceCut.exists_smaller_of_rot_eq
    {P : ∀ {D V E F : Type u} [Finite D], CombinatorialMapB D V E F → Set F → Prop}
    (hedge : ∀ {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
      (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') (ι : D' → D) (d : D)
      (R : Set F) (R' : Set F'), M.IsEdgeErasure M' ι d →
      (M.face d ∈ R ↔ M.face (M.flip d) ∈ R) → (∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) →
      M.IsFaceCut R n → M'.IsFaceCut R' n → (P M R ↔ P M' R'))
    (hvert : ∀ {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
      (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') (ι : D' → D) (d : D)
      (R : Set F) (R' : Set F'), M.IsVertexErasure M' ι d →
      (M.face d ∈ R ↔ M.face (M.rot d) ∈ R) → (∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) →
      M.IsFaceCut R n → M'.IsFaceCut R' n → (P M R ↔ P M' R'))
    (hc : M.IsFaceCut R n) {d : D} (hd : M.rot d = d) {f g : F} (hR : R = {f})
    (hall : ∀ h, h = f ∨ h = g) (hfg : f ≠ g) :
    ∃ (D' V' E' F' : Type u) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F') (R' : Set F'),
      M'.IsFaceCut R' n ∧ Nat.card E' + Nat.card F' < Nat.card E + Nat.card F ∧
        (P M' R' → P M R) := by
  classical
  have hfix : M.rot.symm d = d := by rw [Equiv.symm_apply_eq, hd]
  have hdf : M.face (M.flip d) = M.face d := by rw [M.face_flip_eq, hfix]
  have honly : ∀ x, M.vert x = M.vert d → x = d := fun x hx =>
    (((M.vert_eq_iff _ _).1 hx).symm.eq_of_left (Function.mem_fixedPoints_iff.2 hd)).symm
  -- two edges between the sides, seen from the face of `d`
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard).1
    (show 1 < (M.cutDarts R).ncard by rw [hc.ncard_cutDarts]; exact hc.two_le)
  subst hR
  have hcut : ∀ x ∈ M.cutDarts {f}, M.face x = f ∧ M.face (M.flip x) = g := fun x hx =>
    ⟨hx.1, (hall _).resolve_left hx.2⟩
  have hab' : M.edge a ≠ M.edge b := fun e => by
    rcases (M.edge_eq_iff _ _).1 e with rfl | rfl
    · exact hab rfl
    · exact hfg ((hcut _ hb).1.symm.trans (hcut _ ha).2)
  obtain ⟨z, z', hne, hzd, hz', hzf, hzf'⟩ : ∃ z z', M.edge z ≠ M.edge z' ∧
      M.face z = M.face d ∧ M.face z' = M.face d ∧
      M.face (M.flip z) ≠ M.face d ∧ M.face (M.flip z') = M.face (M.flip z) := by
    obtain ⟨ha1, ha2⟩ := hcut a ha
    obtain ⟨hb1, hb2⟩ := hcut b hb
    rcases hall (M.face d) with e | e
    · exact ⟨a, b, hab', by rw [ha1, e], by rw [hb1, e], by rw [ha2, e]; exact hfg.symm,
        by rw [ha2, hb2]⟩
    · exact ⟨M.flip a, M.flip b, by simpa [M.edge_flip_eq] using hab', by rw [ha2, e],
        by rw [hb2, e], by rw [M.flip_flip, ha1, e]; exact hfg,
        by rw [M.flip_flip, M.flip_flip, ha1, hb1]⟩
  have hzne : M.vert z ≠ M.vert (M.flip z) :=
    M.vert_ne_of_two_faces hc.hasGenus hne (by rw [hzd]; exact hzf.symm) (hz'.trans hzd.symm) hzf'
  -- a corner of that face away from both ends of the edge of `d`
  set z₁ := (M.rot⁻¹ * M.flip) z with hz₁
  have hz₁v : M.vert z₁ = M.vert (M.flip z) := by
    rw [← M.vert_rot_eq z₁, hz₁, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply]
  have hz₁f : M.face z₁ = M.face d := by
    rw [← hzd, hz₁]
    exact ((M.face_eq_iff _ _).2
      (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))).symm
  have hzu : M.vert z ≠ M.vert d := fun e => by
    rw [honly z e, hdf] at hzf
    exact hzf rfl
  have hz₁u : M.vert z₁ ≠ M.vert d := fun e => by
    have h1 : M.flip z = d := honly _ (hz₁v.symm.trans e)
    rw [h1] at hzf
    exact hzf rfl
  obtain ⟨y, hyf, hyv, hyu⟩ : ∃ y, M.face y = M.face d ∧ M.vert y ≠ M.vert (M.flip d) ∧
      M.vert y ≠ M.vert d := by
    by_cases e : M.vert z = M.vert (M.flip d)
    · exact ⟨z₁, hz₁f, by rw [hz₁v, ← e]; exact hzne.symm, hz₁u⟩
    · exact ⟨z, hzd, e, hzu⟩
  obtain ⟨V₂, E₂, F₂, M₂, h2, hflip, hφf, hφt⟩ :=
    M.exists_isEdgeErasure_inl (x := d) (y := y) hyf.symm hyu.symm
  set R₂ : Set F₂ := {k | h2.faceMap k ∈ ({f} : Set F)} with hR₂
  have hpair : h2.faceMap (M₂.face (Sum.inr false)) =
      h2.faceMap (M₂.face (M₂.flip (Sum.inr false))) :=
    (h2.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  have hd₂ : M₂.face (Sum.inr false) ∈ R₂ ↔ M₂.face (M₂.flip (Sum.inr false)) ∈ R₂ := by
    simp only [hR₂, Set.mem_ofPred_eq, hpair]
  have hR : ∀ x, M.face x ∈ ({f} : Set F) ↔ M₂.face (Sum.inl x) ∈ R₂ := fun x => by
    rw [hR₂, Set.mem_ofPred_eq, h2.faceMap_face]
  have hc₂ := (h2.isFaceCut_iff hd₂ hR).2 hc
  have hstep : ∀ x, M₂.face ((M₂.rot⁻¹ * M₂.flip) x) = M₂.face x := fun x =>
    ((M₂.face_eq_iff _ _).2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))).symm
  -- the new vertex of valency two
  have hr1 : M₂.rot (Sum.inl d) = Sum.inr false := by
    rw [← hφt, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply, ← hflip, M₂.flip_flip]
  have hr2 : M₂.rot (Sum.inr false) = Sum.inl d := by
    rcases hcs : M₂.rot (Sum.inr false) with x | (_ | _)
    · have h1 : M₂.vert (Sum.inl x) = M₂.vert (Sum.inl d) := by
        rw [← hcs, M₂.vert_rot_eq, ← hr1, M₂.vert_rot_eq]
      rw [honly x ((h2.vert_eq_iff x d).2 h1)]
    · exact absurd (M₂.rot.injective (hcs.trans hr1.symm)) Sum.inr_ne_inl
    · refine absurd ?_ h2.vert_ne
      rw [hflip, ← hcs, M₂.vert_rot_eq]
  have hrr : M₂.rot (M₂.rot (Sum.inl d)) = Sum.inl d := by rw [hr1, hr2]
  have hrne : M₂.rot (Sum.inl d) ≠ Sum.inl d := by rw [hr1]; exact Sum.inr_ne_inl
  have hrnf : M₂.rot (Sum.inl d) ≠ M₂.flip (Sum.inl d) := by
    rw [hr1, ← h2.flip_apply d]; exact Sum.inr_ne_inl
  obtain ⟨D₃, V₃, E₃, F₃, _, M₃, ι₃, h3⟩ := M₂.exists_isVertexErasure hrr hrne hrnf
  have hfalse : M₂.face (Sum.inl d) = M₂.face (Sum.inr true) := by rw [← hφt, hstep]
  have hd₃ : M₂.face (Sum.inl d) ∈ R₂ ↔ M₂.face (M₂.rot (Sum.inl d)) ∈ R₂ := by
    rw [hr1, hfalse, hd₂, hflip]
  set R₃ : Set F₃ := {k | h3.faceEquiv k ∈ R₂} with hR₃
  have hR3 : ∀ x, M₃.face x ∈ R₃ ↔ M₂.face (ι₃ x) ∈ R₂ := fun x => by
    rw [hR₃, Set.mem_ofPred_eq, h3.faceEquiv_face]
  have hc₃ := (h3.isFaceCut_iff hd₃ hR3).1 hc₂
  -- the edge left in the place of the two
  obtain ⟨x, hx⟩ := h3.exists_eq_flip
  have hxf : ι₃ (M₃.flip x) = Sum.inr true := by
    rw [h3.flip_apply_flip x hx, hr1, hflip]
  have hfl : M₂.face (ι₃ x) = M₂.face (Sum.inr false) := by
    rw [hx, h3.face_flip_left, hr1]
  have hv₃ : M₃.vert x ≠ M₃.vert (M₃.flip x) := by
    rw [Ne, h3.vert_eq_iff, hxf, hx, ← h2.flip_apply d]
    have hy : M₂.vert (Sum.inr true) = M₂.vert (Sum.inl y) := by
      rw [← hflip, ← M₂.vert_rot_eq (Sum.inl y), ← hφf, Perm.mul_apply, Perm.inv_def,
        Equiv.apply_symm_apply]
    rw [hy, ← h2.vert_eq_iff]
    exact hyv.symm
  have hf₃ : M₃.face x ≠ M₃.face (M₃.flip x) := by
    rw [Ne, h3.face_eq_iff, hxf, hfl, ← hflip]
    exact h2.face_ne
  have hd₄ : M₃.face x ∈ R₃ ↔ M₃.face (M₃.flip x) ∈ R₃ := by
    rw [hR3, hR3, hxf, hfl, hd₂, hflip]
  obtain ⟨D', V', E', F', _, M', ι, h4⟩ := M₃.exists_isEdgeErasure hv₃ hf₃
  have hR' : ∀ k, M'.face k ∈ h4.faceMap '' R₃ ↔ M₃.face (ι k) ∈ R₃ := fun k => by
    constructor
    · rintro ⟨k', hk, e⟩
      rw [← h4.faceMap_face k] at e
      rcases (h4.faceMap_eq_iff _ _).1 e with rfl | ⟨e1, e2⟩
      · exact hk
      · rcases e1 with rfl | rfl <;> rcases e2 with e2 | e2 <;> rw [e2]
        exacts [hk, hd₄.1 hk, hd₄.2 hk, hk]
    · exact fun hk => ⟨_, hk, h4.faceMap_face k⟩
  have hc₄ := (h4.isFaceCut_iff hd₄ hR').1 hc₃
  have := h2.card_edge
  have := h2.card_face
  have := h3.card_edge
  have := h3.card_face
  have := h4.card_edge
  have := h4.card_face
  exact ⟨D', V', E', F', inferInstance, M', _, hc₄, by omega, fun hP =>
    (hedge _ _ _ _ _ _ h2 hd₂ hR hc₂ hc).1 ((hvert _ _ _ _ _ _ h3 hd₃ hR3 hc₂ hc₃).2
      ((hedge _ _ _ _ _ _ h4 hd₄ hR' hc₃ hc₄).2 hP))⟩

/-- **Induction on face cuts.** A property of face cuts with `n` edges between the sides that is
invariant under erasing an edge or a vertex inside one side, and holds for the cycles of `n` edges
between two faces, holds for all of them. -/
theorem IsFaceCut.induction
    {P : ∀ {D V E F : Type u} [Finite D], CombinatorialMapB D V E F → Set F → Prop}
    (hedge : ∀ {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
      (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') (ι : D' → D) (d : D)
      (R : Set F) (R' : Set F'), M.IsEdgeErasure M' ι d →
      (M.face d ∈ R ↔ M.face (M.flip d) ∈ R) → (∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) →
      M.IsFaceCut R n → M'.IsFaceCut R' n → (P M R ↔ P M' R'))
    (hvert : ∀ {D V E F D' V' E' F' : Type u} [Finite D] [Finite D']
      (M : CombinatorialMapB D V E F) (M' : CombinatorialMapB D' V' E' F') (ι : D' → D) (d : D)
      (R : Set F) (R' : Set F'), M.IsVertexErasure M' ι d →
      (M.face d ∈ R ↔ M.face (M.rot d) ∈ R) → (∀ x, M'.face x ∈ R' ↔ M.face (ι x) ∈ R) →
      M.IsFaceCut R n → M'.IsFaceCut R' n → (P M R ↔ P M' R'))
    (hbase : ∀ {D V E F : Type u} [Finite D] (M : CombinatorialMapB D V E F) (f g : F),
      f ≠ g → (∀ h, h = f ∨ h = g) → (∀ z, M.face z = f ↔ M.face (M.flip z) = g) →
      (∀ z, M.rot (M.rot z) = z ∧ M.rot z ≠ z) → Nat.card E = n → Nat.card V = n →
      M.IsFaceCut {f} n → P M {f})
    (hc : M.IsFaceCut R n) : P M R := by
  induction hk : Nat.card E + Nat.card F using Nat.strong_induction_on generalizing D V E F with
  | _ k ih =>
    by_cases hex : ∃ d, M.face d ≠ M.face (M.flip d) ∧ (M.face d ∈ R ↔ M.face (M.flip d) ∈ R)
    · obtain ⟨d, hf, hd⟩ := hex
      obtain ⟨D', V', E', F', _, M', R', hc', hlt, himp⟩ :=
        hc.exists_smaller_of_face_ne hedge hvert hf hd
      exact himp (ih _ (hk ▸ hlt) hc' rfl)
    push Not at hex
    -- each side has one face
    obtain ⟨f, hf⟩ := hc.nonempty
    obtain ⟨g, hg⟩ := hc.compl_nonempty
    have hside : ∀ z, M.face z ∈ R → M.face (M.flip z) ∈ R → M.face z = M.face (M.flip z) :=
      fun z h1 h2 => by_contra fun e => by
        rcases hex z e with ⟨-, h3⟩ | ⟨h3, -⟩
        · exact h3 h2
        · exact h3 h1
    have hside' : ∀ z, M.face z ∈ Rᶜ → M.face (M.flip z) ∈ Rᶜ →
        M.face z = M.face (M.flip z) := fun z h1 h2 => by_contra fun e => by
      rcases hex z e with ⟨h3, -⟩ | ⟨-, h3⟩
      · exact h1 h3
      · exact h2 h3
    have hfg : f ≠ g := fun e => hg (e ▸ hf)
    have hall : ∀ h, h = f ∨ h = g := fun h => by
      by_cases h1 : h ∈ R
      · exact Or.inl (eq_of_forall_face_eq hc.connected hside h1 hf)
      · exact Or.inr (eq_of_forall_face_eq hc.connected_compl hside' h1 hg)
    have hR : R = {f} := by
      ext h
      rcases hall h with rfl | rfl
      · simp [hf]
      · simp only [Set.mem_singleton_iff, hfg.symm, iff_false]
        exact hg
    by_cases hex' : ∃ d, M.rot d = d
    · obtain ⟨d, hd⟩ := hex'
      obtain ⟨D', V', E', F', _, M', R', hc', hlt, himp⟩ :=
        hc.exists_smaller_of_rot_eq hedge hvert hd hR hall hfg
      exact himp (ih _ (hk ▸ hlt) hc' rfl)
    push Not at hex'
    subst hR
    have hF : Nat.card F = 2 := Nat.card_eq_two_iff.2 ⟨f, g, hfg, Set.eq_univ_of_forall hall⟩
    have hVE : Nat.card V = Nat.card E := by
      have h1 := hc.hasGenus.2.2
      rw [hF] at h1
      push_cast at h1
      omega
    have hv := M.valence_two_of_card_eq hVE hex'
    have hne := M.face_ne_of_forall_valence_two hv
    have hsides : ∀ z, M.face z = f ↔ M.face (M.flip z) = g := fun z => by
      rcases hall (M.face z) with e | e <;> rcases hall (M.face (M.flip z)) with e' | e'
      · exact absurd (e.trans e'.symm) (hne z)
      · exact iff_of_true e e'
      · simp [e, e', hfg, hfg.symm]
      · exact absurd (e.trans e'.symm) (hne z)
    have hE : Nat.card E = n := by
      rw [← hc.ncard_cutDarts, ← Set.ncard_univ]
      refine (Set.ncard_congr (fun z _ => M.edge z) (fun _ _ => Set.mem_univ _) ?_ ?_).symm
      · rintro a b ⟨ha, -⟩ ⟨hb, -⟩ e
        rcases (M.edge_eq_iff a b).1 e with h | h
        · exact h.symm
        · rw [h, Set.mem_singleton_iff] at hb
          exact absurd (ha.trans hb.symm) (hne a)
      · intro e _
        obtain ⟨z, rfl⟩ := M.edge_surjective e
        rcases hall (M.face z) with h | h
        · exact ⟨z, ⟨h, by rw [Set.mem_singleton_iff, (hsides z).1 h]; exact hfg.symm⟩, rfl⟩
        · have h' : M.face (M.flip z) = f := by
            rcases hall (M.face (M.flip z)) with e | e
            · exact e
            · exact absurd (h.trans e.symm) (hne z)
          refine ⟨M.flip z, ⟨h', ?_⟩, M.edge_flip_eq z⟩
          rw [Set.mem_singleton_iff, M.flip_flip, h]
          exact hfg.symm
    exact hbase M f g hfg hall hsides hv hE (hVE.trans hE) hc

end CombinatorialMapB

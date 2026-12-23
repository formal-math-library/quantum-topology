/-
Pieces of bordisms that may touch the ends.
-/
import Canon.Lemmas.DefectTQFT.Bord.Substitution

/-!
# Pieces that may touch the ends

A piece of a bordism whose interior avoids both ends becomes one away from the ends once a
cylinder is attached at each end; so exchanging it for a piece of the same value does not change
the value, whether or not it touches the ends.

* `DefectTQFT.StratifiedComplex.eq_union_of_subs`: a complex covered by two subcomplexes is
  their union.
* `DefectTQFT.DefectBordism.IsPiece P B f R`: `P` is the union of `R`, which holds both ends, and
  of the piece `B` renamed by `f`, meeting along `E`.
* `IsPiece.map_eq_map`: pieces with one value give bordisms with one value.
-/

open Finset CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {A B W : StratifiedComplex L c}

/-- The union of two subcomplexes is one. -/
theorem Sub.union (hA : Sub A W) (hB : Sub B W) : Sub (A.union B) W := by
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · show W.label s = (A.label s).or (B.label s)
    by_cases h : s ∈ A.faces
    · rw [Option.or_of_isSome h, hA.label_eq s h]
    · rw [Option.not_isSome_iff_eq_none.1 h, Option.none_or,
        hB.label_eq s (((faces_union A B).subset hs).resolve_left h)]
  · show W.orient s = if (A.label s).isSome then A.orient s else B.orient s
    by_cases h : s ∈ A.faces
    · rw [if_pos (show (A.label s).isSome from h)]
      exact hA.orient_eq s (((Sub.union_left A B).isTop_iff h).1 hs)
    · rw [if_neg (show ¬(A.label s).isSome from h)]
      refine hB.orient_eq s ?_
      obtain ⟨x, hx, hc⟩ := hs
      refine ⟨x, ?_, hc⟩
      change (A.label s).or (B.label s) = some x at hx
      rwa [Option.not_isSome_iff_eq_none.1 h, Option.none_or] at hx

/-- A complex covered by two subcomplexes is their union. -/
theorem eq_union_of_subs (hA : Sub A W) (hB : Sub B W) (h : W.faces ⊆ A.faces ∪ B.faces) :
    W = A.union B := by
  have hU := hA.union hB
  have hmem : ∀ s ∈ W.faces, s ∈ (A.union B).faces := fun s hs => (faces_union A B).ge (h hs)
  refine ext_of_isTop (fun s => ?_) fun s hs => ?_
  · by_cases hs : s ∈ W.faces
    · exact hU.label_eq s (hmem s hs)
    · rw [Option.not_isSome_iff_eq_none.1 hs,
        Option.not_isSome_iff_eq_none.1 fun h' => hs (hU.mem_faces (s := s) h')]
  · exact hU.orient_eq s ((hU.isTop_iff (hmem s hs.mem_faces)).1 hs)

/-- Subcomplexes of one complex meet along the marked simplices if their common simplices are
marked. -/
theorem MeetAlong.of_subs (hA : Sub A W) (hB : Sub B W) {S : Set (Finset ℕ)} {f : ℕ → ℕ}
    (h : ∀ s ∈ A.faces, s ∈ B.faces → ∃ t ∈ S, t.image f = s ∧ Set.InjOn f t) :
    MeetAlong A B S f :=
  ⟨h, fun s hs hs' => (hA.label_eq s hs).symm.trans (hB.label_eq s hs'),
    fun s hs hs' => (hA.orient_eq s hs).symm.trans (hB.orient_eq s hs')⟩

/-- Subcomplexes are carried along renamings. -/
theorem Sub.map (h : Sub A W) {r : ℕ → ℕ} (hr : Set.InjOn r W.vertices) :
    Sub (A.map r) (W.map r) := by
  have hV : A.vertices ⊆ W.vertices := fun v hv => h.mem_faces hv
  have hrA := hr.mono hV
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht
    rw [label_map_image hr (subset_vertexFinset (h.mem_faces hs)),
      label_map_image hrA (subset_vertexFinset hs), h.label_eq s hs]
  · obtain ⟨s, hs, -, rfl, -, ho⟩ := exists_of_isTop_map hrA ht
    rw [ho, (orient_map_image hr (h.isTop hs)).2, h.orient_eq s hs]

end StratifiedComplex

open StratifiedComplex

namespace DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N E : DefectObj D}

/-- The bordism `P` consists of `R`, which holds both ends, and of the piece `B`, renamed by `f`,
meeting along `E`. -/
structure IsPiece (P : DefectBordism M N) (B : DefectBordism (DefectObj.empty D) E)
    (f : ℕ → ℕ) (R : StratifiedComplex D.Label 0) : Prop where
  outMap_eq : Set.EqOn B.outMap id E.complex.vertices
  injOn : Set.InjOn f B.complex.vertices
  complex_eq : P.complex = R.union (B.complex.map f)
  meet : MeetAlong R (B.complex.map f) E.complex.faces f
  image_mem : ∀ t ∈ E.complex.faces, t.image f ∈ R.faces
  in_mem : ∀ t ∈ M.complex.faces, t.image P.inMap ∈ R.faces
  out_mem : ∀ t ∈ N.complex.faces, t.image P.outMap ∈ R.faces

/-- The bordism with a cylinder glued at each end. -/
def collaredBordism (P : DefectBordism M N) : DefectBordism M N :=
  ((cylinder M).comp P).comp (cylinder N)

theorem toHom_collaredBordism (P : DefectBordism M N) : P.collaredBordism.toHom = P.toHom := by
  rw [collaredBordism, ← toHom_comp, ← toHom_comp, toHom_cylinder, toHom_cylinder,
    Category.id_comp, Category.comp_id]

/-- Where the vertices of a bordism go in the bordism with a cylinder glued at each end. -/
def collaredMap (p : ℕ) : ℕ := 3 * (3 * p + 2)

theorem injOn_collaredMap (s : Set ℕ) : Set.InjOn collaredMap s := fun a _ b _ h => by
  simp only [collaredMap] at h
  omega

/-- The rest around a piece in the bordism with a cylinder glued at each end. -/
def collaredRest (P : DefectBordism M N) (R : StratifiedComplex D.Label 0) :
    StratifiedComplex D.Label 0 :=
  let cM := Prebordism.cylinder M
  let cN := Prebordism.cylinder N
  (((((Prebordism.prism M.complex).map (3 * ·)).union
      ((Prebordism.prism M.complex).map (Prebordism.collarMap cM P.toPrebordism))).map
        (3 * ·)).union
      (R.map collaredMap)).union
    (((Prebordism.prism N.complex).map (Prebordism.collarMap (cM.comp P.toPrebordism) cN)).union
      ((Prebordism.prism N.complex).map (3 * · + 2)))

namespace IsPiece

variable {P : DefectBordism M N} {B : DefectBordism (DefectObj.empty D) E} {f : ℕ → ℕ}
  {R : StratifiedComplex D.Label 0}

/-- After gluing a cylinder at each end the piece is away from both. -/
theorem isInsertion (h : IsPiece P B f R) :
    IsInsertion P.collaredBordism B (collaredMap ∘ f) (collaredRest P R) := by
  classical
  have hM := Prebordism.hasEnds_cylinder M
  have hN := Prebordism.hasEnds_cylinder N
  have hP := P.hasEnds
  have hQ := hM.comp hP
  have i3 := Prebordism.injOn_three
  have i32 := Prebordism.injOn_three_add_two
  have hι := injOn_collaredMap
  set Q := (Prebordism.cylinder M).comp P.toPrebordism with hQdef
  set Qin := ((Prebordism.prism M.complex).map (3 * ·)).union
    ((Prebordism.prism M.complex).map (Prebordism.collarMap (Prebordism.cylinder M) P.toPrebordism))
  set F := B.complex.map (collaredMap ∘ f)
  have hW : P.collaredBordism.complex = (Q.comp (Prebordism.cylinder N)).complex := rfl
  have hQc : Q.complex = Qin.union (P.complex.map (3 * · + 2)) := rfl
  have hι' : (fun p => 3 * p) ∘ (fun p => 3 * p + 2) = collaredMap := rfl
  obtain ⟨sQ, sC, sB⟩ := Prebordism.subs_comp hQ hN
  rw [← hW] at sQ sC sB
  have sQin : Sub (Qin.map (3 * ·)) P.collaredBordism.complex :=
    ((hQc ▸ Sub.union_left _ _ : Sub Qin Q.complex).map (i3 _)).trans sQ
  have sP : Sub (P.complex.map collaredMap) P.collaredBordism.complex := by
    have h' := ((Prebordism.subs_comp hM hP).2.2.map (i3 _)).trans sQ
    rw [map_map (i32 _) (i3 _), hι'] at h'
    exact h'
  have hPι : P.complex.map collaredMap = (R.map collaredMap).union F := by
    rw [h.complex_eq, StratifiedComplex.map_union (hι _), map_map h.injOn (hι _)]
  have hmι : MeetAlong (R.map collaredMap) F E.complex.faces (collaredMap ∘ f) := by
    have h' := h.meet.map (r := collaredMap) (hι _)
    rw [map_map h.injOn (hι _)] at h'
    exact h'
  have sR : Sub (R.map collaredMap) P.collaredBordism.complex :=
    (hPι ▸ Sub.union_left _ _ : Sub (R.map collaredMap) (P.complex.map collaredMap)).trans sP
  have sF : Sub F P.collaredBordism.complex :=
    (hPι ▸ Sub.union_right hmι.label_eq hmι.orient_eq : Sub F (P.complex.map collaredMap)).trans sP
  have sR₁ : Sub (collaredRest P R) P.collaredBordism.complex :=
    (sQin.union sR).union (sC.union sB)
  have hcover : P.collaredBordism.complex.faces ⊆ (collaredRest P R).faces ∪ F.faces := by
    intro s hs
    rw [hW, Prebordism.comp_complex, faces_union, faces_union, hQc,
      StratifiedComplex.map_union (i3 _), faces_union, map_map (i32 _) (i3 _), hι', hPι,
      faces_union] at hs
    simp only [collaredRest, faces_union]
    rcases hs with ((hs | hs | hs) | hs) | hs
    · exact Or.inl (Or.inl (Or.inl hs))
    · exact Or.inl (Or.inl (Or.inr hs))
    · exact Or.inr hs
    · exact Or.inl (Or.inr (Or.inl hs))
    · exact Or.inl (Or.inr (Or.inr hs))
  -- the common simplices come from the boundary of the piece
  have hcap : ∀ s ∈ (collaredRest P R).faces, s ∈ F.faces →
      ∃ t ∈ E.complex.faces, t.image (collaredMap ∘ f) = s ∧ Set.InjOn (collaredMap ∘ f) t := by
    intro s hs hsF
    refine hmι.exists_image s ?_ hsF
    have hsP : s ∈ (P.complex.map collaredMap).faces := by
      rw [hPι, faces_union]; exact Or.inr hsF
    have hmem : ∀ {t : Finset ℕ} {m : ℕ → ℕ}, t.image m ∈ R.faces →
        t.image (fun v => collaredMap (m v)) = s → s ∈ (R.map collaredMap).faces := by
      intro t m ht hts
      refine (mem_faces_map (hι _)).2 ⟨_, ht, ?_⟩
      rw [image_image]
      exact hts
    simp only [collaredRest, faces_union] at hs
    rcases hs with (hs | hs) | hs | hs
    · have h' := (Prebordism.meet_right hM hP).map (r := fun p => 3 * p) (i3 _)
      rw [map_map (i32 _) (i3 _), hι'] at h'
      obtain ⟨t, ht, hts, -⟩ := h'.exists_image s hs hsP
      exact hmem (h.in_mem t ht) hts
    · exact hs
    · have hsQ : s ∈ (Q.complex.map (3 * ·)).faces := by
        rw [hQc, StratifiedComplex.map_union (i3 _), faces_union, map_map (i32 _) (i3 _), hι']
        exact Or.inr hsP
      obtain ⟨t, ht, hts, -⟩ := (Prebordism.meet_left hQ hN).exists_image s hsQ hs
      exact hmem (h.out_mem t ht) hts
    · rw [← hι', ← map_map (i32 _) (i3 _)] at hsP
      exact absurd hs (not_mem_faces_of_disjoint (Prebordism.disjoint_map_three _ _) hsP)
  refine ⟨h.outMap_eq, (hι _).comp h.injOn (Set.mapsTo_univ _ _),
    eq_union_of_subs sR₁ sF hcover, MeetAlong.of_subs sR₁ sF hcap, fun t ht => ?_, ?_, ?_⟩
  · simp only [collaredRest, faces_union]
    exact Or.inl (Or.inr ((mem_faces_map (hι _)).2 ⟨_, h.image_mem t ht, image_image⟩))
  · refine Set.disjoint_left.2 fun p ⟨a, _, ha⟩ ⟨b, _, hb⟩ => ?_
    have hb' : 3 * (3 * (3 * b)) = p := hb
    simp only [collaredMap, Function.comp_apply] at ha
    omega
  · refine Set.disjoint_left.2 fun p ⟨a, _, ha⟩ ⟨b, _, hb⟩ => ?_
    have hb' : 3 * (3 * b + 2) + 2 = p := hb
    simp only [collaredMap, Function.comp_apply] at ha
    omega

/-- A bordism factors through each piece whose interior avoids both ends. -/
theorem exists_toHom_eq (h : IsPiece P B f R) :
    ∃ U : M ⊗ E ⟶ N, ∀ {P' : DefectBordism M N} {B' : DefectBordism (DefectObj.empty D) E}
      {f' : ℕ → ℕ}, IsPiece P' B' f' R → Set.EqOn P'.inMap P.inMap M.complex.vertices →
      Set.EqOn P'.outMap P.outMap N.complex.vertices → Set.EqOn f' f E.complex.vertices →
      (B'.toPrebordism.comp (Prebordism.cylinder E)).IsoRelEnds B'.toPrebordism →
        P'.toHom = (ρ_ M).inv ≫ (M ◁ B'.toHom) ≫ U := by
  obtain ⟨U, hU⟩ := h.isInsertion.exists_toHom_eq
  refine ⟨U, fun {P' B' f'} h' hi ho hf habs => ?_⟩
  have hM := Prebordism.hasEnds_cylinder M
  have hN := Prebordism.hasEnds_cylinder N
  -- the two rests agree, as they see the bordisms through their ends only
  have hc₁ : Set.EqOn (Prebordism.collarMap (Prebordism.cylinder M) P'.toPrebordism)
      (Prebordism.collarMap (Prebordism.cylinder M) P.toPrebordism)
      (Prebordism.prism M.complex).vertices := fun p hp => by
    rcases (show p % 3 = 2 ∨ p % 3 ≠ 2 by omega) with h3 | h3
    · rw [Prebordism.collarMap_high _ _ h3, Prebordism.collarMap_high _ _ h3]
      exact congrArg (fun x => 3 * x + 2) (hi (mem_vertices_prism.1 hp))
    · simp [Prebordism.collarMap, h3]
  have hc₂ : Set.EqOn (Prebordism.collarMap ((Prebordism.cylinder M).comp P'.toPrebordism)
        (Prebordism.cylinder N))
      (Prebordism.collarMap ((Prebordism.cylinder M).comp P.toPrebordism) (Prebordism.cylinder N))
      (Prebordism.prism N.complex).vertices := fun p hp => by
    rcases (show p % 3 = 0 ∨ p % 3 ≠ 0 by omega) with h3 | h3
    · rw [Prebordism.collarMap_low _ _ h3, Prebordism.collarMap_low _ _ h3]
      exact congrArg (fun x => 3 * (3 * x + 2)) (ho (mem_vertices_prism.1 hp))
    · simp [Prebordism.collarMap, h3]
  have hrest : collaredRest P' R = collaredRest P R := by
    simp only [collaredRest]
    rw [map_congr hc₁ (Prebordism.injOn_collarMap hM P'.hasEnds),
      map_congr hc₂ (Prebordism.injOn_collarMap (hM.comp P'.hasEnds) hN)]
  rw [← toHom_collaredBordism P']
  exact hU (hrest ▸ h'.isInsertion) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun v hv => congrArg collaredMap (hf hv)) habs

end IsPiece

end DefectBordism

end DefectTQFT

end

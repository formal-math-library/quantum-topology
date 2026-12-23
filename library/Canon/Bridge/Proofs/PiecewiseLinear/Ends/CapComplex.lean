import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Capped
import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Mathlib.Analysis.Convex.Join

/-!
# The complex of a capped polyhedron

A complex at height zero and the cones from the apex over its faces in a union of cells are the
faces of a complex on the capped polyhedron, and values at the vertices with a value at the apex
extend affinely along the segments from the apex.

## Main definitions

* `Canon.Ends.capValues`: the values on the vertices of the capped polyhedron.

## Main results

* `Canon.Ends.exists_capComplex`: the complex, with its vertex map.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {A : Set E}

/-- Values at height zero, with a value at the apex, interpolated in the height. -/
def capValues (P : E → ℝ) (c : ℝ) (p : E × ℝ) : ℝ :=
  (1 - p.2) * P p.1 + p.2 * c

/-- At height zero they are the given values. -/
theorem capValues_flatten (P : E → ℝ) (c : ℝ) (y : E) : capValues P c (flatten y) = P y := by
  simp [capValues, flatten_apply]

omit [NormedSpace ℝ E] in
/-- At the apex the given value. -/
theorem capValues_apex (P : E → ℝ) (c : ℝ) : capValues P c ((0 : E), (1 : ℝ)) = c := by
  simp [capValues]

/-- A point of the cap is a point of the base moved up. -/
theorem mem_capCone_iff {L : Set E} {p : E × ℝ} :
    p ∈ capCone L ↔ ∃ h ∈ Icc (0 : ℝ) 1, ∃ y ∈ L, p = ((1 - h) • y, h) := by
  constructor
  · rintro ⟨⟨_, t⟩, ⟨⟨y, hy, rfl⟩, ht⟩, rfl⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, y, hy, ?_⟩
    ext <;> simp [flatten_apply]
    ring
  · rintro ⟨h, hh, y, hy, rfl⟩
    refine ⟨(flatten y, 1 - h), ⟨mem_image_of_mem _ hy,
      by linarith [hh.2], by linarith [hh.1]⟩, ?_⟩
    ext <;> simp [flatten_apply]

/-- The join of the apex and a simplex at height zero is the cap over the simplex. -/
theorem convexHull_insert_apex [DecidableEq E] {s : Finset E} (hs : s.Nonempty) :
    convexHull ℝ ((insert ((0 : E), (1 : ℝ)) (s.image flatten) : Finset (E × ℝ)) : Set (E × ℝ)) =
      capCone (convexHull ℝ (s : Set E)) := by
  have himg : convexHull ℝ ((s.image flatten : Finset (E × ℝ)) : Set (E × ℝ)) =
      flatten '' convexHull ℝ (s : Set E) := by
    rw [Finset.coe_image]
    exact ((flatten : E →ᴬ[ℝ] E × ℝ) : E →ᵃ[ℝ] E × ℝ).image_convexHull _ |>.symm
  rw [Finset.coe_insert, convexHull_insert (Finset.coe_nonempty.2 (hs.image _)),
    convexJoin_singleton_left, himg]
  ext p
  simp only [mem_iUnion₂, segment_eq_image', mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩
    exact ⟨(flatten y, t), ⟨mem_image_of_mem _ hy, ht⟩, rfl⟩
  · rintro ⟨⟨_, t⟩, ⟨⟨y, hy, rfl⟩, ht⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, t, ht, rfl⟩

/-- A simplex moved to height zero. -/
theorem convexHull_image_flatten [DecidableEq E] (s : Finset E) :
    convexHull ℝ ((s.image flatten : Finset (E × ℝ)) : Set (E × ℝ)) =
      flatten '' convexHull ℝ (s : Set E) := by
  rw [Finset.coe_image]
  exact ((flatten : E →ᴬ[ℝ] E × ℝ) : E →ᵃ[ℝ] E × ℝ).image_convexHull _ |>.symm

/-- A simplex at height zero, alone or with the apex, is affinely independent. -/
theorem affineIndependent_capFace [DecidableEq E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) :
    AffineIndependent ℝ ((↑) : ↥(s.image flatten) → E × ℝ) ∧
      AffineIndependent ℝ
        ((↑) : ↥(insert ((0 : E), (1 : ℝ)) (s.image flatten)) → E × ℝ) := by
  have h := affineIndependent_image_of_injOn hs (eqOn_refl _ _)
    (flatten_injective.injOn (s := convexHull ℝ (s : Set E)))
  have hno : ((0 : E), (1 : ℝ)) ∉ s.image flatten := fun hmem ↦ by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hmem
    simpa [flatten_apply] using congrArg Prod.snd ha
  refine ⟨h, AffineIndependent.affineIndependent_of_notMem_span
    (p := fun x : ↥(insert ((0 : E), (1 : ℝ)) (s.image flatten)) ↦ (x : E × ℝ))
    (i := ⟨((0 : E), (1 : ℝ)), Finset.mem_insert_self _ _⟩) ?_ fun hmem ↦ ?_⟩
  · let emb : { y : ↥(insert ((0 : E), (1 : ℝ)) (s.image flatten)) //
        y ≠ ⟨((0 : E), (1 : ℝ)), Finset.mem_insert_self _ _⟩ } ↪ ↥(s.image flatten) :=
      ⟨fun y ↦ ⟨y.1.1, (Finset.mem_insert.1 y.1.2).resolve_left fun he ↦ y.2 (Subtype.ext he)⟩,
        fun a b hab ↦ Subtype.ext (Subtype.ext
          (congrArg (fun z : ↥(s.image flatten) ↦ (z : E × ℝ)) hab))⟩
    exact h.comp_embedding emb
  have hle : affineSpan ℝ ((s.image flatten : Finset (E × ℝ)) : Set (E × ℝ)) ≤
      (LinearMap.ker (LinearMap.snd ℝ E ℝ)).toAffineSubspace :=
    affineSpan_le.2 fun p hp ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
      simp [flatten_apply]
  refine absurd (hle (affineSpan_mono ℝ ?_ hmem)) (by simp)
  rintro _ ⟨y, hy, rfl⟩
  exact (Finset.mem_insert.1 y.2).resolve_left fun he ↦ hy (Subtype.ext he)

/-- The points of a join with the apex: the apex and the moved points of the simplex. -/
theorem eq_apex_or_exists [DecidableEq E] {s : Finset E} {p : E × ℝ}
    (hp : p ∈ convexHull ℝ
      ((insert ((0 : E), (1 : ℝ)) (s.image flatten) : Finset (E × ℝ)) : Set (E × ℝ))) :
    p = ((0 : E), (1 : ℝ)) ∨
      ∃ h ∈ Ico (0 : ℝ) 1, ∃ y ∈ convexHull ℝ (s : Set E), p = ((1 - h) • y, h) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [Finset.image_empty, insert_empty_eq, Finset.coe_singleton, convexHull_singleton,
      mem_singleton_iff] at hp
    exact .inl hp
  rw [convexHull_insert_apex hs, mem_capCone_iff] at hp
  obtain ⟨h, hh, y, hy, rfl⟩ := hp
  rcases hh.2.eq_or_lt with rfl | hlt
  · exact .inl (by simp)
  · exact .inr ⟨h, ⟨hh.1, hlt⟩, y, hy, rfl⟩

/-- A base simplex and a join meet in the common part of their bases. -/
theorem inter_cap_base [DecidableEq E] {s u : Finset E}
    (hsu : convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
      convexHull ℝ ((s ∩ u : Finset E) : Set E)) :
    convexHull ℝ ((s.image flatten : Finset (E × ℝ)) : Set (E × ℝ)) ∩ convexHull ℝ
        ((insert ((0 : E), (1 : ℝ)) (u.image flatten) : Finset (E × ℝ)) : Set (E × ℝ)) ⊆
      convexHull ℝ ((s.image flatten ∩ insert ((0 : E), (1 : ℝ)) (u.image flatten) :
        Finset (E × ℝ)) : Set (E × ℝ)) := by
  rintro p ⟨hp, hp'⟩
  rw [convexHull_image_flatten] at hp
  obtain ⟨y, hy, rfl⟩ := hp
  rcases eq_apex_or_exists hp' with he | ⟨h, -, y', hy', he⟩
  · exact absurd (congrArg Prod.snd he) (by simp [flatten_apply])
  obtain rfl : h = 0 := (congrArg Prod.snd he).symm
  obtain rfl : y = y' := by simpa [flatten_apply] using congrArg Prod.fst he
  refine convexHull_mono (Finset.coe_subset.2
    (show (s ∩ u).image flatten ⊆ _ from fun z hz ↦ ?_)) ?_
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨has, hau⟩ := Finset.mem_inter.1 ha
    exact Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ has,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hau)⟩
  · rw [convexHull_image_flatten]
    exact mem_image_of_mem _ (hsu ⟨hy, hy'⟩)

/-- Two joins meet in the join of the common part of their bases. -/
theorem inter_cap_cap [DecidableEq E] {s u : Finset E}
    (hsu : convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
      convexHull ℝ ((s ∩ u : Finset E) : Set E)) :
    convexHull ℝ
          ((insert ((0 : E), (1 : ℝ)) (s.image flatten) : Finset (E × ℝ)) : Set (E × ℝ)) ∩
        convexHull ℝ
          ((insert ((0 : E), (1 : ℝ)) (u.image flatten) : Finset (E × ℝ)) : Set (E × ℝ)) ⊆
      convexHull ℝ ((insert ((0 : E), (1 : ℝ)) (s.image flatten) ∩
        insert ((0 : E), (1 : ℝ)) (u.image flatten) : Finset (E × ℝ)) : Set (E × ℝ)) := by
  rintro p ⟨hp, hp'⟩
  rw [← Finset.insert_inter_distrib, ← Finset.image_inter _ _ flatten_injective]
  rcases eq_apex_or_exists hp with rfl | ⟨h, hh, y, hy, rfl⟩
  · exact subset_convexHull ℝ _ (by simp)
  rcases eq_apex_or_exists hp' with he | ⟨h', -, y', hy', he⟩
  · exact absurd (congrArg Prod.snd he) hh.2.ne
  obtain rfl : h = h' := congrArg Prod.snd he
  obtain rfl : y = y' := smul_right_injective E (sub_ne_zero.2 hh.2.ne') (congrArg Prod.fst he)
  have hy'' := hsu ⟨hy, hy'⟩
  rw [convexHull_insert_apex (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨y, hy''⟩)),
    mem_capCone_iff]
  exact ⟨h, Ico_subset_Icc_self hh, y, hy'', rfl⟩

/-- **The complex of a capped polyhedron.** -/
theorem exists_capComplex [FiniteDimensional ℝ E] (hK : K.faces.Finite) (hA : IsCellUnion K A) :
    ∃ Q : SimplicialComplex ℝ (E × ℝ), Q.faces.Finite ∧ Q.space = capped K.space A ∧
      IsCellUnion Q (capCone A) ∧
      (∀ w ∈ Q.faces, ∀ p ∈ w, p = ((0 : E), (1 : ℝ)) ∨ ∃ s ∈ K.faces, ∃ a ∈ s, p = flatten a) ∧
      ∀ (P : E → ℝ) (c : ℝ),
        (∀ y ∈ K.space, vertexMap Q (capValues P c) (flatten y) = vertexMap K P y) ∧
        ∀ y ∈ A, ∀ h ∈ Icc (0 : ℝ) 1,
          vertexMap Q (capValues P c) ((1 - h) • y, h) = (1 - h) * vertexMap K P y + h * c := by
  classical
  set o : E × ℝ := ((0 : E), (1 : ℝ)) with ho
  have himg := convexHull_image_flatten (E := E)
  have hKinter : ∀ {s u : Finset E}, (s = ∅ ∨ s ∈ K.faces) → (u = ∅ ∨ u ∈ K.faces) →
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (u : Set E) ⊆
        convexHull ℝ ((s ∩ u : Finset E) : Set E) := fun {s u} hs hu ↦ by
    rcases hs with rfl | hs
    · simp
    rcases hu with rfl | hu
    · simp
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs hu
  have hmono : ∀ {s : Finset E} {u : Finset (E × ℝ)}, u ⊆ s.image flatten →
      ∃ r ⊆ s, u = r.image flatten := fun {s u} hu ↦ by
    obtain ⟨r, hr, hru⟩ := Finset.subset_image_iff.1 hu
    exact ⟨r, Finset.coe_subset.1 hr, hru.symm⟩
  have hoimg : ∀ s : Finset E, o ∉ s.image flatten := fun s h ↦ by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
    simpa [o, flatten_apply] using congrArg Prod.snd ha
  -- the faces and cones
  let S : Set (Finset E) := {s | A.Nonempty ∧ (s = ∅ ∨ s ∈ K.faces ∧ convexHull ℝ (s : Set E) ⊆ A)}
  have hSdown : ∀ {s}, s ∈ S → ∀ {r}, r ⊆ s → r ∈ S := by
    rintro s ⟨hne', rfl | ⟨hs, hsA⟩⟩ r hr
    · exact ⟨hne', .inl (Finset.subset_empty.1 hr)⟩
    · rcases r.eq_empty_or_nonempty with rfl | hne
      · exact ⟨hne', .inl rfl⟩
      · exact ⟨hne', .inr ⟨K.down_closed hs hr hne, (convexHull_mono (Finset.coe_subset.2 hr)).trans hsA⟩⟩
  let Q : SimplicialComplex ℝ (E × ℝ) :=
    { faces := {w | ∃ s ∈ K.faces, w = s.image flatten} ∪
        {w | ∃ s ∈ S, w = insert o (s.image flatten)}
      isRelLowerSet_faces := by
        rintro w (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · refine ⟨(K.nonempty_of_mem_faces hs).image _, fun u hu hne ↦ ?_⟩
          obtain ⟨r, hr, rfl⟩ := hmono hu
          exact .inl ⟨r, K.down_closed hs hr (Finset.image_nonempty.1 hne), rfl⟩
        · refine ⟨Finset.insert_nonempty _ _, fun u hu hne ↦ ?_⟩
          obtain ⟨r, hr, hru⟩ := hmono (Finset.subset_insert_iff.1 hu)
          by_cases hou : o ∈ u
          · exact .inr ⟨r, hSdown hs hr, by rw [← hru, Finset.insert_erase hou]⟩
          · rw [Finset.erase_eq_of_notMem hou] at hru
            rcases hs.2 with rfl | ⟨hs, -⟩
            · subst hru
              simp [Finset.subset_empty.1 hr] at hne
            · exact .inl ⟨r, K.down_closed hs hr (Finset.image_nonempty.1 (hru ▸ hne)), hru⟩
      indep := by
        rintro w (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
        · exact (affineIndependent_capFace (K.indep hs)).1
        rcases hs.2 with rfl | ⟨hs, -⟩
        · have : Subsingleton ↥(insert o ((∅ : Finset E).image flatten)) :=
            ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.1 (by simpa using a.2)).trans
              (Finset.mem_singleton.1 (by simpa using b.2)).symm)⟩
          exact affineIndependent_of_subsingleton ℝ _
        exact (affineIndependent_capFace (K.indep hs)).2
      inter_subset_convexHull := by
        rintro w w' (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;>
          rw [← Finset.coe_inter]
        · rw [← Finset.image_inter _ _ flatten_injective, himg, himg, himg,
            ← image_inter flatten_injective]
          exact image_mono (hKinter (.inr hs) (.inr hu))
        · exact inter_cap_base (hKinter (.inr hs) (hu.2.imp_right And.left))
        · rw [inter_comm, Finset.inter_comm]
          exact inter_cap_base (hKinter (.inr hu) (hs.2.imp_right And.left))
        · exact inter_cap_cap (hKinter (hs.2.imp_right And.left) (hu.2.imp_right And.left)) }
  have hQ : Q.faces.Finite := by
    refine ((hK.image fun s ↦ s.image flatten).union
      (((hK.insert ∅).image fun s ↦ insert o (s.image flatten)))).subset ?_
    rintro w (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact .inl ⟨s, hs, rfl⟩
    · exact .inr ⟨s, hs.2.elim (fun h ↦ .inl h) fun h ↦ .inr h.1, rfl⟩
  have hAspace : ∀ y ∈ A, ∃ s ∈ S, s ∈ K.faces ∧ y ∈ convexHull ℝ (s : Set E) := fun y hy ↦ by
    obtain ⟨s, hs, hys⟩ := exists_face_mem_openFace K (hA.subset hy)
    exact ⟨s, ⟨⟨y, hy⟩, .inr ⟨hs, hA.convexHull_subset s hs ⟨y, hys, hy⟩⟩⟩, hs,
      openFace_subset_convexHull s hys⟩
  have hconeface : ∀ {s}, s ∈ S → s.Nonempty → ∀ {y}, y ∈ convexHull ℝ (s : Set E) →
      ∀ {h}, h ∈ Icc (0 : ℝ) 1 → ((1 - h) • y, h) ∈
        convexHull ℝ ((insert o (s.image flatten) : Finset (E × ℝ)) : Set (E × ℝ)) :=
    fun {s} hs hne {y} hy {h} hh ↦ by
      rw [convexHull_insert_apex hne, mem_capCone_iff]
      exact ⟨h, hh, y, hy, rfl⟩
  refine ⟨Q, hQ, ?_, ⟨fun p hp ↦ ?_, fun w hw ⟨p, hpw, hp⟩ ↦ ?_⟩, ?_, fun P c ↦ ⟨fun y hy ↦ ?_, fun y hy h hh ↦ ?_⟩⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨w, hw, hpw⟩ := SimplicialComplex.mem_space_iff.1 hp
      rcases hw with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · rw [himg] at hpw
        exact .inl (image_mono (K.convexHull_subset_space hs) hpw)
      · obtain ⟨hne, rfl | ⟨hs, hsA⟩⟩ := hs
        · simp only [Finset.image_empty, insert_empty_eq, Finset.coe_singleton,
            convexHull_singleton, mem_singleton_iff] at hpw
          subst hpw
          refine .inr (mem_capCone_iff.2 ?_)
          obtain ⟨y, hy⟩ : A.Nonempty := hne
          exact ⟨1, ⟨zero_le_one, le_rfl⟩, y, hy, by simp [o]⟩
        · rw [convexHull_insert_apex (K.nonempty_of_mem_faces hs), mem_capCone_iff] at hpw
          obtain ⟨h, hh, y, hy, rfl⟩ := hpw
          exact .inr (mem_capCone_iff.2 ⟨h, hh, y, hsA hy, rfl⟩)
    · rintro (⟨y, hy, rfl⟩ | hp)
      · obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
        exact Q.convexHull_subset_space (.inl ⟨s, hs, rfl⟩)
          ((himg s).symm ▸ mem_image_of_mem _ hys)
      · obtain ⟨h, hh, y, hy, rfl⟩ := mem_capCone_iff.1 hp
        obtain ⟨s, hs, hsK, hys⟩ := hAspace y hy
        exact Q.convexHull_subset_space (.inr ⟨s, hs, rfl⟩)
          (hconeface hs (K.nonempty_of_mem_faces hsK) hys hh)
  · obtain ⟨h, hh, y, hy, rfl⟩ := mem_capCone_iff.1 hp
    obtain ⟨s, hs, hsK, hys⟩ := hAspace y hy
    exact Q.convexHull_subset_space (.inr ⟨s, hs, rfl⟩)
      (hconeface hs (K.nonempty_of_mem_faces hsK) hys hh)
  · obtain ⟨h, hh, y, hy, rfl⟩ := mem_capCone_iff.1 hp
    obtain ⟨s, hs, hsK, hys⟩ := hAspace y hy
    have hsub := face_subset_of_mem hw (show insert o (s.image flatten) ∈ Q.faces from
      .inr ⟨s, hs, rfl⟩) hpw (hconeface hs (K.nonempty_of_mem_faces hsK) hys hh)
    refine (convexHull_mono (Finset.coe_subset.2 hsub)).trans ?_
    rw [convexHull_insert_apex (K.nonempty_of_mem_faces hsK)]
    intro z hz
    obtain ⟨h, hh, y, hy, rfl⟩ := mem_capCone_iff.1 hz
    rcases hs.2 with rfl | ⟨-, hsA⟩
    · simp at hy
    · exact mem_capCone_iff.2 ⟨h, hh, y, hsA hy, rfl⟩
  · rintro w (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) p hp
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact .inr ⟨s, hs, a, ha, rfl⟩
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · exact .inl rfl
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      rcases hs.2 with rfl | ⟨hs, -⟩
      · simp at ha
      · exact .inr ⟨s, hs, a, ha, rfl⟩
  · obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hs) P
    rw [vertexMap_eq_affine (g := g.comp (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap)
        (show s.image flatten ∈ Q.faces from .inl ⟨s, hs, rfl⟩)
        ((himg s).symm ▸ mem_image_of_mem _ hys) (fun v hv ↦ ?_),
      vertexMap_eq_affine hs hys hg]
    · rfl
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
      rw [capValues_flatten]
      exact hg a ha
  · obtain ⟨s, hs, hsK, hys⟩ := hAspace y hy
    obtain ⟨g, hg⟩ := exists_affine_interpolation (K.indep hsK) P
    have hd : ∀ z, g z = g.contLinear z + g 0 := fun z ↦ congrFun g.decomp z
    let G : E × ℝ →ᴬ[ℝ] ℝ :=
      ((g.contLinear.comp (ContinuousLinearMap.fst ℝ E ℝ) +
        (c - g 0) • ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap) +
        ContinuousAffineMap.const ℝ (E × ℝ) (g 0)
    have hG : ∀ z : E × ℝ, G z = g.contLinear z.1 + z.2 * (c - g 0) + g 0 := fun z ↦ by
      simp [G, mul_comm]
    rw [vertexMap_eq_affine (g := G)
        (show insert o (s.image flatten) ∈ Q.faces from .inr ⟨s, hs, rfl⟩)
        (hconeface hs (K.nonempty_of_mem_faces hsK) hys hh) (fun v hv ↦ ?_),
      vertexMap_eq_affine hsK hys hg, hG, hd y, map_smul, smul_eq_mul]
    · ring
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · rw [hG, capValues_apex]
        simp [o]
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
        rw [hG, capValues_flatten, ← hg a ha, hd a]
        simp [flatten_apply]

end Canon.Ends

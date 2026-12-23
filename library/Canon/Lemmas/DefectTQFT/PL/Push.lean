/-
A complex with coneable boundary links absorbs a staircase collar.
-/
import Canon.Lemmas.DefectTQFT.PL.Contraction
import Canon.Lemmas.DefectTQFT.PL.Staircase
import Mathlib.Data.Finset.Max

/-!
# Absorbing a staircase collar

A complex whose vertices are renamed by `ι` off `P`, with the staircase collar down to the faces
in `P`, is pushed back onto those faces one vertex at a time, the last in the numbering first.
Each push is a contraction, so it only needs coneable links at the vertices in `P`.

* `DefectTQFT.pushed`: the stages.
* `DefectTQFT.folds_staircase_self`: the collared complex folds onto the complex.
* `DefectTQFT.relChain_staircase_self`: so it is joined to the complex.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V]

/-- The stage in which the vertices in `U` have been pushed: the faces `p ∪ ι T` with `p ⊆ P`
for a face `p ∪ T` of `K` with `T` off `U`, either with `p` in `U` or lying over the boundary with
`T` before the part of `p` outside `U`. -/
def pushed (P : Finset V) (r : V → ℕ) (ι : Equiv.Perm V) (U : Finset V) (K : Set (Finset V)) :
    Set (Finset V) :=
  {s | s ∩ P ∪ (s \ P).image ι.symm ∈ K ∧ Disjoint ((s \ P).image ι.symm) U ∧
    (s ∩ P ⊆ U ∨ ((s \ P).image ι.symm ⊆ P ∧
      ∀ a ∈ (s \ P).image ι.symm, ∀ z ∈ (s ∩ P) \ U, r a ≤ r z))}

variable {P R U : Finset V} {r : V → ℕ} {ι : Equiv.Perm V} {K : Set (Finset V)}

/-- Membership in a stage. -/
theorem mem_pushed {s : Finset V} :
    s ∈ pushed P r ι U K ↔ s ∩ P ∪ (s \ P).image ι.symm ∈ K ∧
      Disjoint ((s \ P).image ι.symm) U ∧ (s ∩ P ⊆ U ∨ ((s \ P).image ι.symm ⊆ P ∧
        ∀ a ∈ (s \ P).image ι.symm, ∀ z ∈ (s ∩ P) \ U, r a ≤ r z)) :=
  Iff.rfl

/-- A stage is a finite complex. -/
theorem isFiniteComplex_pushed (hK : IsFiniteComplex K) (P : Finset V) (r : V → ℕ)
    (ι : Equiv.Perm V) (U : Finset V) : IsFiniteComplex (pushed P r ι U K) where
  empty_mem := by simp [mem_pushed, hK.empty_mem]
  mem_of_subset {s t} hs hts := by
    have h1 : (t \ P).image ι.symm ⊆ (s \ P).image ι.symm :=
      image_subset_image (sdiff_subset_sdiff hts subset_rfl)
    have h2 : t ∩ P ⊆ s ∩ P := inter_subset_inter hts subset_rfl
    exact ⟨hK.mem_of_subset hs.1 (union_subset_union h2 h1), hs.2.1.mono_left h1,
      hs.2.2.imp h2.trans fun h => ⟨h1.trans h.1,
        fun a ha z hz => h.2 a (h1 ha) z (sdiff_subset_sdiff h2 subset_rfl hz)⟩⟩
  bounded := by
    obtain ⟨W, hW⟩ := hK.bounded
    refine ⟨P ∪ W.image ι, fun s hs x hx => ?_⟩
    by_cases hxP : x ∈ P
    · exact mem_union_left _ hxP
    · have : ι.symm x ∈ W :=
        hW _ hs.1 (mem_union_right _ (mem_image_of_mem _ (mem_sdiff.2 ⟨hx, hxP⟩)))
      exact mem_union_right _ (mem_image.2 ⟨_, this, ι.apply_symm_apply x⟩)

/-- The boundary of a renamed complex. -/
theorem rename_boundaryPart (π : Equiv.Perm V) (R : Finset V) (K : Set (Finset V)) :
    rename π (boundaryPart R K) = boundaryPart (R.image π) (rename π K) := by
  ext t
  obtain ⟨s, rfl⟩ : ∃ s : Finset V, s.image π = t :=
    ⟨t.image π.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
  rw [mem_boundaryPart, image_subset_image_iff π.injective]
  simp only [Pachner.rename, (image_injective π.injective).mem_set_image]
  exact Iff.rfl

/-- A renamed cone is the cone on the renamed base. -/
theorem rename_coneOn_eq (π : Equiv.Perm V) (d : V) (L : Set (Finset V)) :
    rename π (coneOn d L) = coneOn (π d) (rename π L) := by
  ext t
  obtain ⟨s, rfl⟩ : ∃ s : Finset V, s.image π = t :=
    ⟨t.image π.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
  rw [mem_coneOn, ← image_erase π.injective]
  simp only [Pachner.rename, (image_injective π.injective).mem_set_image]
  exact Iff.rfl

/-- A chain relative to `P` is one relative to a smaller set. -/
theorem RelChain.mono {P' : Finset V} {L : Set (Finset V)} (h : RelChain P K L) (hP : P' ⊆ P) :
    RelChain P' K L := by
  induction h with
  | refl => exact RelChain.refl _ _
  | tail _ hstep ih =>
    obtain ⟨hfin, hcase⟩ := hstep
    refine ih.tail ⟨hfin, hcase.imp ?_ ?_⟩
    · rintro ⟨A, Q, h1, h2, h3, h4⟩
      exact ⟨A, Q, h1, fun hs => h2 (hs.trans hP), fun hs => h3 (hs.trans hP), h4⟩
    · rintro ⟨π, h1, h2⟩
      exact ⟨π, fun x hx => h1 x (hP hx), h2⟩

/-- Coneable complexes stay coneable under renamings. -/
theorem IsConeable.rename (h : IsConeable R K) (π : Equiv.Perm V) :
    IsConeable (R.image π) (Pachner.rename π K) := by
  obtain ⟨d, hd, hch⟩ := h
  refine ⟨π d, fun hm => hd ?_, ?_⟩
  · obtain ⟨y, hy, e⟩ := mem_image.1 hm
    exact π.injective e ▸ hy
  · have := hch.rename π
    rwa [rename_coneOn_eq, rename_boundaryPart] at this

/-- A coneable complex avoiding a vertex is coneable relative to the other boundary vertices. -/
theorem IsConeable.erase {u : V} (h : IsConeable P K) (hu : ∀ t ∈ K, u ∉ t) :
    IsConeable (P.erase u) K := by
  obtain ⟨d, hd, hch⟩ := h
  have e : boundaryPart (P.erase u) K = boundaryPart P K :=
    Set.ext fun t => and_congr_right fun ht => by simp [subset_erase, hu t ht]
  exact ⟨d, fun hm => hd (mem_of_mem_erase hm), e.symm ▸ hch.mono (erase_subset u P)⟩

section Step

variable (hK : IsFiniteComplex K) (hι : ∀ x ∈ P, ι x ∉ P) (hιK : ∀ x ∈ vertexSet K, ι x ∉ P)
  (hr : Set.InjOn r P) (hUP : U ⊆ P) {u : V} (huP : u ∈ P) (huU : u ∉ U)
  (hmax : ∀ z ∈ P, z ∉ U → r z ≤ r u)
include hK hι hιK hr hUP huP huU hmax

omit hr hι huP hmax in
/-- The pushed part of the link of `u`, read from a stage. -/
theorem mem_rename_link_iff {π : Equiv.Perm V}
    (hπ : ∀ z ∈ (P.erase u) ∪ hK.finite_vertexSet.toFinset, z ≠ u → π z = if z ∈ U then z else ι z)
    {t : Finset V} :
    t ∈ rename π (link K {u}) ↔ t ∩ P ⊆ U ∧ Disjoint ((t \ P).image ι.symm) U ∧
      u ∉ (t \ P).image ι.symm ∧ {u} ∪ (t ∩ P ∪ (t \ P).image ι.symm) ∈ K := by
  constructor
  · rintro ⟨s, ⟨hd, hs⟩, rfl⟩
    rw [disjoint_singleton_left] at hd
    have hz : ∀ z ∈ s, π z = if z ∈ U then z else ι z := fun z hz =>
      hπ z (mem_union_right _ (hK.finite_vertexSet.mem_toFinset.2
        (hK.subset_vertexSet hs (mem_union_right _ hz)))) fun e => hd (e ▸ hz)
    have hout : ∀ z ∈ s, z ∉ U → ι z ∉ P := fun z hz _ =>
      hιK z (hK.subset_vertexSet hs (mem_union_right _ hz))
    show s.image π ∩ P ⊆ U ∧ Disjoint ((s.image π \ P).image ι.symm) U ∧
      u ∉ (s.image π \ P).image ι.symm ∧
      {u} ∪ (s.image π ∩ P ∪ (s.image π \ P).image ι.symm) ∈ K
    have e1 : s.image π ∩ P = s ∩ U := by
      ext y
      simp only [mem_inter, mem_image]
      constructor
      · rintro ⟨⟨z, hz', rfl⟩, hP⟩
        rw [hz z hz'] at hP ⊢
        split_ifs with hzU
        · exact ⟨hz', hzU⟩
        · exact absurd (by rwa [if_neg hzU] at hP) (hout z hz' hzU)
      · rintro ⟨hy, hyU⟩
        exact ⟨⟨y, hy, by rw [hz y hy, if_pos hyU]⟩, hUP hyU⟩
    have e2 : (s.image π \ P).image ι.symm = s \ U := by
      ext y
      simp only [mem_image, mem_sdiff]
      constructor
      · rintro ⟨w, ⟨⟨z, hz', rfl⟩, hP⟩, rfl⟩
        rw [hz z hz'] at hP ⊢
        split_ifs with hzU
        · exact absurd (hUP hzU) (by rwa [if_pos hzU] at hP)
        · rw [Equiv.symm_apply_apply]
          exact ⟨hz', hzU⟩
      · rintro ⟨hy, hyU⟩
        exact ⟨ι y, ⟨⟨y, hy, by rw [hz y hy, if_neg hyU]⟩, hout y hy hyU⟩,
          ι.symm_apply_apply y⟩
    rw [e1, e2, union_comm (s ∩ U), sdiff_union_inter]
    exact ⟨inter_subset_right, sdiff_disjoint, fun h => hd (mem_sdiff.1 h).1, hs⟩
  · rintro ⟨hp, hd, hu, hs⟩
    refine ⟨t ∩ P ∪ (t \ P).image ι.symm, ⟨disjoint_singleton_left.2 fun h => ?_, hs⟩, ?_⟩
    · exact (mem_union.1 h).elim (fun h => huU (hp h)) hu
    have hz : ∀ z ∈ t ∩ P ∪ (t \ P).image ι.symm, π z = if z ∈ U then z else ι z := fun z hz =>
      hπ z (mem_union_right _ (hK.finite_vertexSet.mem_toFinset.2
        (hK.subset_vertexSet hs (mem_union_right _ hz))))
        fun e => (mem_union.1 (e ▸ hz)).elim (fun h => huU (hp h)) hu
    have h1 : (t ∩ P).image π = t ∩ P := by
      conv_rhs => rw [← image_id (s := t ∩ P)]
      exact image_congr fun z hz' => by rw [hz z (mem_union_left _ hz'), if_pos (hp hz')]; rfl
    have h2 : ((t \ P).image ι.symm).image π = t \ P := by
      rw [image_image]
      conv_rhs => rw [← image_id (s := t \ P)]
      refine image_congr fun z hz' => ?_
      have hm := mem_image_of_mem ι.symm (mem_coe.1 hz')
      rw [Function.comp_apply, hz _ (mem_union_right _ hm), if_neg (disjoint_left.1 hd hm),
        Equiv.apply_symm_apply, id]
    show (t ∩ P ∪ (t \ P).image ι.symm).image π = t
    rw [image_union, h1, h2, union_comm, sdiff_union_inter]

/-- The conditions for pushing `u`. -/
theorem isContractible_pushed {π : Equiv.Perm V}
    (hπ : ∀ z ∈ (P.erase u) ∪ hK.finite_vertexSet.toFinset, z ≠ u → π z = if z ∈ U then z else ι z) :
    IsContractible P ((P.erase u).image π) (pushed P r ι U K) (ι u) u
      (rename π (link K {u})) := by
  have hxP := hι u huP
  have hR : ∀ {y}, y ∈ (P.erase u).image π ↔ y ∈ U ∨ ∃ z ∈ P, z ∉ U ∧ z ≠ u ∧ ι z = y := by
    intro y
    rw [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hπ z (mem_union_left _ hz) (ne_of_mem_erase hz)]
      split_ifs with hzU
      · exact Or.inl hzU
      · exact Or.inr ⟨z, mem_of_mem_erase hz, hzU, ne_of_mem_erase hz, rfl⟩
    · rintro (hy | ⟨z, hzP, hzU, hzu, rfl⟩)
      · have hyu : y ≠ u := fun e => huU (e ▸ hy)
        have := mem_erase.2 ⟨hyu, hUP hy⟩
        exact ⟨y, this, by rw [hπ y (mem_union_left _ this) hyu, if_pos hy]⟩
      · have := mem_erase.2 ⟨hzu, hzP⟩
        exact ⟨z, this, by rw [hπ z (mem_union_left _ this) hzu, if_neg hzU]⟩
  have hiff := @mem_rename_link_iff V _ P U ι K hK hιK hUP u huU π hπ
  -- a face of the link is in the boundary when its top part is
  have hsub : ∀ {t : Finset V}, t ∩ P ⊆ U → Disjoint ((t \ P).image ι.symm) U →
      u ∉ (t \ P).image ι.symm → (t ⊆ (P.erase u).image π ↔ (t \ P).image ι.symm ⊆ P) := by
    intro t hp hd hu
    constructor
    · intro hs y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      rcases hR.1 (hs (mem_sdiff.1 hz).1) with h | ⟨w, hw, -, -, e⟩
      · exact absurd (hUP h) (mem_sdiff.1 hz).2
      · rwa [← e, Equiv.symm_apply_apply]
    · intro hs y hy
      by_cases hyP : y ∈ P
      · exact hR.2 (Or.inl (hp (mem_inter.2 ⟨hy, hyP⟩)))
      · have hm := mem_image_of_mem ι.symm (mem_sdiff.2 ⟨hy, hyP⟩)
        exact hR.2 (Or.inr ⟨_, hs hm, disjoint_left.1 hd hm, fun e => hu (e ▸ hm),
          ι.apply_symm_apply y⟩)
  -- the two parts of a face with `ι u` added
  have hadd : ∀ t : Finset V, ({ι u} ∪ t) ∩ P = t ∩ P ∧
      (({ι u} ∪ t) \ P).image ι.symm = {u} ∪ (t \ P).image ι.symm := by
    refine fun t => ⟨?_, ?_⟩
    · ext y
      simp only [mem_inter, mem_union, mem_singleton]
      grind
    · rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 hxP),
        image_union, image_singleton, Equiv.symm_apply_apply]
  refine ⟨isFiniteComplex_pushed hK P r ι U, hxP, fun e => hxP (by rw [e]; exact huP), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR]
    rintro (h | ⟨z, -, -, hzu, e⟩)
    · exact hxP (hUP h)
    · exact hzu (ι.injective e)
  · rw [hR]
    rintro (h | ⟨z, hzP, -, -, e⟩)
    · exact huU h
    · exact hι z hzP (by rw [e]; exact huP)
  · ext t
    rw [Set.mem_union, mem_coneOn, mem_boundaryPart, hiff, hiff, Pachner.mem_link,
      disjoint_singleton_left, mem_pushed, (hadd t).1, (hadd t).2, disjoint_union_left,
      disjoint_singleton_left, union_left_comm]
    have e1 : t.erase u \ P = t \ P := by
      rw [erase_sdiff_comm, erase_eq_of_notMem fun h => (mem_sdiff.1 h).2 huP]
    have e2 : t.erase u ∩ P = (t ∩ P).erase u := erase_inter u t P
    rw [e1, e2]
    have hxu : ι u ∈ t ↔ u ∈ (t \ P).image ι.symm := by
      refine ⟨fun h => mem_image.2 ⟨_, mem_sdiff.2 ⟨h, hxP⟩, ι.symm_apply_apply u⟩, fun h => ?_⟩
      obtain ⟨z, hz, rfl⟩ := mem_image.1 h
      rw [Equiv.apply_symm_apply]
      exact (mem_sdiff.1 hz).1
    have hins : {u} ∪ ((t ∩ P).erase u ∪ (t \ P).image ι.symm) =
        {u} ∪ (t ∩ P ∪ (t \ P).image ι.symm) := by
      ext y
      simp only [mem_union, mem_singleton, mem_erase]
      tauto
    rw [hxu, hins]
    constructor
    · rintro ⟨hu, hm, ⟨-, hd⟩, hp | ⟨hTP, hle⟩⟩
      · exact Or.inl ⟨hp, hd, hu, hm⟩
      · rw [union_subset_iff, singleton_subset_iff] at hTP
        have hp : (t ∩ P).erase u ⊆ U := by
          intro z hz
          by_contra hzU
          obtain ⟨hzu, hzt⟩ := mem_erase.1 hz
          have h1 := hle u (mem_union_left _ (mem_singleton_self u)) z (mem_sdiff.2 ⟨hzt, hzU⟩)
          have hzP := mem_of_mem_inter_right hzt
          exact hzu (hr hzP huP ((hmax z hzP hzU).antisymm h1))
        refine Or.inr ⟨⟨hp, hd, hu, hm⟩, (hsub (t := t.erase u) (e2 ▸ hp) ?_ ?_).2 ?_⟩
        all_goals rw [e1]
        exacts [hd, hu, hTP.2]
    · rintro (⟨hp, hd, hu, hm⟩ | ⟨⟨hp, hd, hu, hm⟩, hR'⟩)
      · exact ⟨hu, hm, ⟨huU, hd⟩, Or.inl hp⟩
      · have hT := (hsub (t := t.erase u) (e2 ▸ hp) (by rwa [e1]) (by rwa [e1])).1 hR'
        rw [e1] at hT
        refine ⟨hu, hm, ⟨huU, hd⟩, Or.inr ⟨union_subset (singleton_subset_iff.2 huP) hT,
          fun a ha z hz => ?_⟩⟩
        obtain ⟨hzt, hzU⟩ := mem_sdiff.1 hz
        obtain rfl : z = u := by_contra fun hzu => hzU (hp (mem_erase.2 ⟨hzu, hzt⟩))
        rcases mem_union.1 ha with ha | ha
        · rw [mem_singleton.1 ha]
        · exact hmax a (hT ha) (disjoint_left.1 hd ha)
  · intro t ht hm
    obtain ⟨hp, hd, hu, -⟩ := hiff.1 ht
    refine (hsub hp hd hu).2 ?_
    rcases hm.2.2 with hs | hs
    · exact absurd (hs (mem_inter.2 ⟨mem_insert_self u t, huP⟩)) huU
    · rw [insert_sdiff_of_mem _ huP] at hs
      exact hs.1
  · intro y hy hyR
    obtain ⟨hp, -, hu, -⟩ := hiff.1 hy
    have hyP : y ∉ P := fun hyP =>
      hyR (hR.2 (Or.inl (hp (mem_inter.2 ⟨mem_singleton_self y, hyP⟩))))
    refine ⟨hyP, fun e => hu ?_, fun e => hyP (e ▸ huP)⟩
    exact mem_image.2 ⟨y, mem_sdiff.2 ⟨mem_singleton_self y, hyP⟩, by simp [e]⟩

omit hιK hUP in
/-- Moving `ι u` onto `u` gives the next stage. -/
theorem collapse_pushed :
    collapseVertex (ι u) u (pushed P r ι U K) = pushed P r ι (insert u U) K := by
  have hxP := hι u huP
  have himg : ∀ s : Finset V, ι u ∈ s →
      s.image (Function.update id (ι u) u) ∩ P = insert u (s ∩ P) ∧
      (s.image (Function.update id (ι u) u) \ P).image ι.symm =
        ((s \ P).image ι.symm).erase u := by
    intro s hs
    have e : s.image (Function.update id (ι u) u) = insert u (s.erase (ι u)) := by
      ext y
      simp only [mem_image, mem_insert, mem_erase, Function.update_apply, id_eq]
      grind
    have e' : (insert u (s.erase (ι u))) \ P = (s \ P).erase (ι u) := by grind
    refine ⟨by rw [e]; grind, ?_⟩
    rw [e, e', image_erase ι.symm.injective, Equiv.symm_apply_apply]
  have hsame : ∀ s : Finset V, ι u ∉ s → s.image (Function.update id (ι u) u) = s := fun s hs => by
    conv_rhs => rw [← image_id (s := s)]
    exact image_congr fun y hy => Function.update_of_ne (fun e : y = ι u => hs (e ▸ hy)) _ _
  have hxu : ∀ s : Finset V, ι u ∈ s ↔ u ∈ (s \ P).image ι.symm := fun s => by
    refine ⟨fun h => mem_image.2 ⟨_, mem_sdiff.2 ⟨h, hxP⟩, ι.symm_apply_apply u⟩, fun h => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.1 h
    rw [Equiv.apply_symm_apply]
    exact (mem_sdiff.1 hz).1
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    show s.image (Function.update id (ι u) u) ∈ _
    obtain ⟨hm, hd, hc⟩ := hs
    by_cases hx : ι u ∈ s
    · obtain ⟨e1, e2⟩ := himg s hx
      have hu := (hxu s).1 hx
      have hp : s ∩ P ⊆ insert u U := by
        rcases hc with hp | ⟨-, hle⟩
        · exact hp.trans (subset_insert _ _)
        · intro z hz
          by_contra hzU
          rw [mem_insert, not_or] at hzU
          have h1 := hle u hu z (mem_sdiff.2 ⟨hz, hzU.2⟩)
          exact hzU.1 (hr (mem_of_mem_inter_right hz) huP
            ((hmax z (mem_of_mem_inter_right hz) hzU.2).antisymm h1))
      rw [mem_pushed, e1, e2, disjoint_insert_right]
      refine ⟨hK.mem_of_subset hm ?_, ⟨notMem_erase u _, hd.mono_left (erase_subset _ _)⟩,
        Or.inl (insert_subset (mem_insert_self u U) hp)⟩
      exact union_subset (insert_subset (mem_union_right _ hu) subset_union_left)
        ((erase_subset _ _).trans subset_union_right)
    · rw [hsame s hx, mem_pushed, disjoint_insert_right]
      refine ⟨hm, ⟨fun h => hx ((hxu s).2 h), hd⟩, hc.imp (fun h => h.trans (subset_insert _ _))
        fun h => ⟨h.1, fun a ha z hz => h.2 a ha z (mem_sdiff.2 ⟨(mem_sdiff.1 hz).1,
          fun hU => (mem_sdiff.1 hz).2 (mem_insert_of_mem hU)⟩)⟩⟩
  · rintro ⟨hm, hd, hc⟩
    rw [disjoint_insert_right] at hd
    have hxt : ι u ∉ t := fun h => hd.1 ((hxu t).1 h)
    by_cases hback : t ∩ P ⊆ insert u U ∧ u ∈ t
    · refine ⟨insert (ι u) (t.erase u), ?_, ?_⟩
      · have e1 : insert (ι u) (t.erase u) ∩ P = (t ∩ P).erase u := by
          rw [insert_inter_of_notMem hxP, erase_inter]
        have e2 : insert (ι u) (t.erase u) \ P = insert (ι u) (t \ P) := by
          rw [insert_sdiff_of_notMem _ hxP, erase_sdiff_comm,
            erase_eq_of_notMem fun h => (mem_sdiff.1 h).2 huP]
        rw [mem_pushed, e1, e2, image_insert, Equiv.symm_apply_apply]
        refine ⟨hK.mem_of_subset hm ?_, disjoint_insert_left.2 ⟨huU, hd.2⟩, Or.inl ?_⟩
        · exact union_subset ((erase_subset _ _).trans subset_union_left) (insert_subset
            (mem_union_left _ (mem_inter.2 ⟨hback.2, huP⟩)) subset_union_right)
        · intro z hz
          exact (mem_insert.1 (hback.1 (mem_of_mem_erase hz))).resolve_left (ne_of_mem_erase hz)
      · show (insert (ι u) (t.erase u)).image (Function.update id (ι u) u) = t
        rw [image_insert, Function.update_self, hsame _ fun h => hxt (mem_of_mem_erase h),
          insert_erase hback.2]
    · refine ⟨t, ⟨hm, hd.2, ?_⟩, hsame t hxt⟩
      rcases hc with hp | ⟨hTP, hle⟩
      · refine Or.inl fun z hz => (mem_insert.1 (hp hz)).resolve_left fun e => hback ⟨hp, ?_⟩
        exact e ▸ mem_of_mem_inter_left hz
      · refine Or.inr ⟨hTP, fun a ha z hz => ?_⟩
        obtain ⟨hzt, hzU⟩ := mem_sdiff.1 hz
        obtain rfl | hzu := eq_or_ne z u
        · exact hmax a (hTP ha) (disjoint_left.1 hd.2 ha)
        · exact hle a ha z (mem_sdiff.2 ⟨hzt, by simp [hzU, hzu]⟩)

/-- One push. -/
theorem folds_pushed_insert [Infinite V]
    (hlink : {u} ∈ K → IsConeable P (link K {u})) :
    Folds P (pushed P r ι U K) (Function.update id (ι u) u) := by
  by_cases huK : {u} ∈ K
  swap
  · refine (Folds.refl P _).congr fun y hy => (Function.update_of_ne (fun e : y = ι u => huK
      (hK.mem_of_subset hy.1 ?_)) _ _).symm
    refine singleton_subset_iff.2 (mem_union_right _ (mem_image.2
      ⟨y, mem_sdiff.2 ⟨mem_singleton_self y, e ▸ hι u huP⟩, ?_⟩))
    rw [e, Equiv.symm_apply_apply]
  have hinj : Set.InjOn (fun z => if z ∈ U then z else ι z)
      (((P.erase u) ∪ hK.finite_vertexSet.toFinset : Finset V) : Set V) := by
    intro a ha b hb e
    have hP : ∀ z ∈ ((P.erase u) ∪ hK.finite_vertexSet.toFinset : Finset V), ι z ∉ P := fun z hz =>
      (mem_union.1 hz).elim (fun h => hι z (mem_of_mem_erase h))
        fun h => hιK z (hK.finite_vertexSet.mem_toFinset.1 h)
    simp only at e
    split_ifs at e with h1 h2 h2
    · exact e
    · exact absurd (e ▸ hUP h1) (hP b hb)
    · exact absurd (e ▸ hUP h2) (hP a ha)
    · exact ι.injective e
  obtain ⟨π, hπ⟩ := exists_perm_eqOn hinj
  have hul : ∀ t ∈ link K {u}, u ∉ t := fun t ht => disjoint_singleton_left.1 ht.1
  exact folds_collapse
    (isContractible_pushed hK hι hιK hr hUP huP huU hmax fun z hz _ => hπ z hz)
    ((hK.link huK).rename π) (((hlink huK).erase hul).rename π)

end Step

/-- A complex with its vertices renamed off `P`, together with its staircase collar, folds onto
the complex if the links at the vertices in `P` are coneable: each vertex outside `P` goes back to
its old name. -/
theorem folds_staircase_self [Infinite V] (hK : IsFiniteComplex K)
    (hι : ∀ x ∈ P, ι x ∉ P) (hιK : ∀ x ∈ vertexSet K, ι x ∉ P) (hr : Set.InjOn r P)
    (hlink : ∀ u ∈ P, {u} ∈ K → IsConeable P (link K {u})) :
    Folds P (staircase P (boundaryPart P K) (fun y => {ι.symm y}) r (rename ι K))
        (fun y => if y ∈ P then y else ι.symm y) ∧
      rename (fun y => if y ∈ P then y else ι.symm y)
        (staircase P (boundaryPart P K) (fun y => {ι.symm y}) r (rename ι K)) = K := by
  have hbi : ∀ S : Finset V, S.biUnion (fun y => ({ι.symm y} : Finset V)) = S.image ι.symm :=
    fun S => by
      ext
      simp [eq_comm]
  have hstart : staircase P (boundaryPart P K) (fun y => {ι.symm y}) r (rename ι K) =
      pushed P r ι ∅ K := by
    ext s
    rw [mem_staircase, mem_pushed, hbi, subset_empty, sdiff_empty, mem_boundaryPart]
    have hren : s \ P ∈ rename ι K ↔ (s \ P).image ι.symm ∈ K := by
      conv_lhs => rw [← image_id (s := s \ P), ← Equiv.self_comp_symm ι, ← image_image]
      exact (image_injective ι.injective).mem_set_image
    rw [hren]
    constructor
    · rintro ⟨hT, h | ⟨⟨hm, hsub⟩, hle⟩⟩
      · exact ⟨by rwa [h, empty_union], disjoint_empty_right _, Or.inl h⟩
      · exact ⟨hm, disjoint_empty_right _,
          Or.inr ⟨subset_union_right.trans hsub, hle⟩⟩
    · rintro ⟨hm, -, h | ⟨hTP, hle⟩⟩
      · exact ⟨by rwa [h, empty_union] at hm, Or.inl h⟩
      · exact ⟨hK.mem_of_subset hm subset_union_right,
          Or.inr ⟨⟨hm, union_subset inter_subset_right hTP⟩, hle⟩⟩
  have key : ∀ n, ∀ U : Finset V, U ⊆ P → (P \ U).card = n →
      (∀ z ∈ P, z ∉ U → ∀ w ∈ U, r z ≤ r w) →
      Folds P (pushed P r ι U K)
          (fun y => if y ∉ P ∧ ι.symm y ∈ P \ U then ι.symm y else y) ∧
        rename (fun y => if y ∉ P ∧ ι.symm y ∈ P \ U then ι.symm y else y) (pushed P r ι U K) =
          pushed P r ι P K := by
    intro n
    induction n with
    | zero =>
      intro U hUP hn _
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
      obtain rfl := hUP.antisymm hn
      have e : (fun y => if y ∉ U ∧ ι.symm y ∈ U \ U then ι.symm y else y) = id :=
        funext fun y => if_neg (by simp)
      rw [e]
      exact ⟨Folds.refl _ _, rename_id _⟩
    | succ n ih =>
      intro U hUP hn hup
      obtain ⟨u, hu, hmax⟩ := exists_max_image (P \ U) r (card_pos.1 (by omega))
      obtain ⟨huP, huU⟩ := mem_sdiff.1 hu
      have hmax' : ∀ z ∈ P, z ∉ U → r z ≤ r u := fun z h1 h2 => hmax z (mem_sdiff.2 ⟨h1, h2⟩)
      obtain ⟨h, e⟩ := ih (insert u U) (insert_subset huP hUP)
        (by rw [sdiff_insert, card_erase_of_mem hu]; omega) fun z hz hzU w hw => by
          rw [mem_insert, not_or] at hzU
          rcases mem_insert.1 hw with rfl | hw
          · exact hmax' z hz hzU.2
          · exact hup z hz hzU.2 w hw
      have hfst := folds_pushed_insert hK hι hιK hr hUP huP huU hmax' (hlink u huP)
      have hcol : rename (Function.update id (ι u) u) (pushed P r ι U K) =
          pushed P r ι (insert u U) K := collapse_pushed hK hι hr huP huU hmax'
      rw [← hcol] at h
      have hcomp : ∀ y, (if Function.update id (ι u) u y ∉ P ∧
            ι.symm (Function.update id (ι u) u y) ∈ P \ insert u U then
            ι.symm (Function.update id (ι u) u y) else Function.update id (ι u) u y) =
          if y ∉ P ∧ ι.symm y ∈ P \ U then ι.symm y else y := fun y => by
        rcases eq_or_ne y (ι u) with rfl | hy
        · rw [Function.update_self, if_neg (fun h => h.1 huP),
            if_pos ⟨hι u huP, by rw [Equiv.symm_apply_apply]; exact hu⟩, Equiv.symm_apply_apply]
        · rw [Function.update_of_ne hy, id]
          refine if_congr (and_congr_right fun _ => ?_) rfl rfl
          rw [mem_sdiff, mem_sdiff, mem_insert, not_or]
          exact ⟨fun h => ⟨h.1, h.2.2⟩,
            fun h => ⟨h.1, fun e => hy (by rw [← e, Equiv.apply_symm_apply]), h.2⟩⟩
      refine ⟨(hfst.trans h).congr fun y _ => hcomp y, ?_⟩
      rw [← e, ← hcol, rename_rename]
      exact congrArg (fun g => rename g (pushed P r ι U K)) (funext hcomp).symm
  rw [hstart]
  obtain ⟨hfolds, hpushed⟩ := key _ ∅ (empty_subset P) rfl (by simp)
  -- the last stage is the renamed complex
  set f : V → V := fun z => if z ∈ P then z else ι z with hf
  have hend : rename f K = pushed P r ι P K := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      show s.image f ∈ _
      have hout : ∀ z ∈ s, z ∉ P → ι z ∉ P := fun z hz _ => hιK z (hK.subset_vertexSet hs hz)
      have e1 : s.image f ∩ P = s ∩ P := by
        ext y
        simp only [mem_inter, mem_image, hf]
        grind
      have e2 : (s.image f \ P).image ι.symm = s \ P := by
        ext y
        simp only [mem_image, mem_sdiff, hf]
        constructor
        · rintro ⟨w, ⟨⟨z, hz, rfl⟩, hP⟩, rfl⟩
          split_ifs at hP ⊢ with h
          · exact absurd h hP
          · rw [Equiv.symm_apply_apply]
            exact ⟨hz, h⟩
        · rintro ⟨hy, hyP⟩
          exact ⟨ι y, ⟨⟨y, hy, if_neg hyP⟩, hout y hy hyP⟩, ι.symm_apply_apply y⟩
      rw [mem_pushed, e1, e2, union_comm, sdiff_union_inter]
      exact ⟨hs, sdiff_disjoint, Or.inl inter_subset_right⟩
    · rintro ⟨hm, hd, -⟩
      refine ⟨_, hm, ?_⟩
      show (t ∩ P ∪ (t \ P).image ι.symm).image f = t
      have h1 : (t ∩ P).image f = t ∩ P := by
        conv_rhs => rw [← image_id (s := t ∩ P)]
        exact image_congr fun z hz => if_pos (mem_of_mem_inter_right hz)
      have h2 : ((t \ P).image ι.symm).image f = t \ P := by
        rw [image_image]
        conv_rhs => rw [← image_id (s := t \ P)]
        refine image_congr fun z hz => ?_
        rw [Function.comp_apply, hf]
        simp only [disjoint_left.1 hd (mem_image_of_mem _ (mem_coe.1 hz)), if_false,
          Equiv.apply_symm_apply, id]
      rw [image_union, h1, h2, union_comm, sdiff_union_inter]
  obtain ⟨π, hπ⟩ := exists_perm_eqOn (S := P ∪ hK.finite_vertexSet.toFinset) (f := f) <| by
    intro a ha b hb e
    have key : ∀ z ∈ P ∪ hK.finite_vertexSet.toFinset, z ∈ P ∨ (z ∉ P ∧ ι z ∉ P) := fun z hz => by
      by_cases hzP : z ∈ P
      · exact Or.inl hzP
      · exact Or.inr ⟨hzP, hιK z (hK.finite_vertexSet.mem_toFinset.1
          ((mem_union.1 hz).resolve_left hzP))⟩
    have hA := key a ha
    have hB := key b hb
    grind [ι.injective]
  have hπP : ∀ z ∈ P, π.symm z = z := fun z hz =>
    π.symm_apply_eq.2 ((hπ z (mem_union_left _ hz)).trans (if_pos hz)).symm
  -- the composite on a vertex
  have hval : ∀ y ∈ vertexSet (pushed P r ι ∅ K),
      π.symm (if y ∉ P ∧ ι.symm y ∈ P \ ∅ then ι.symm y else y) =
        if y ∈ P then y else ι.symm y := by
    intro y hy
    by_cases hyP : y ∈ P
    · rw [if_neg (fun h => h.1 hyP), if_pos hyP, hπP y hyP]
    rw [if_neg hyP, sdiff_empty]
    by_cases hzP : ι.symm y ∈ P
    · rw [if_pos ⟨hyP, hzP⟩, hπP _ hzP]
    · rw [if_neg fun h => hzP h.2, Equiv.symm_apply_eq,
        hπ _ (mem_union_right _ (hK.finite_vertexSet.mem_toFinset.2 (hK.mem_of_subset hy.1 ?_))),
        hf]
      · simp [hzP]
      · rw [singleton_subset_iff]
        exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.2 ⟨mem_singleton_self y, hyP⟩))
  have hback : rename π.symm (pushed P r ι P K) = K := by
    rw [← hend, rename_rename]
    refine (rename_congr hK (g := id) fun z hz => ?_).trans (rename_id K)
    exact π.symm_apply_eq.2 (hπ z (mem_union_right _ (hK.finite_vertexSet.mem_toFinset.2 hz))).symm
  refine ⟨(hfolds.trans (Folds.perm π.symm hπP)).congr hval, ?_⟩
  rw [← rename_congr (isFiniteComplex_pushed hK P r ι ∅) hval]
  refine Eq.trans ?_ hback
  rw [← hpushed, rename_rename]
  rfl

/-- A complex with its vertices renamed off `P`, together with its staircase collar, is joined to
the complex, if the links at the vertices in `P` are coneable. -/
theorem relChain_staircase_self [Infinite V] (hK : IsFiniteComplex K)
    (hι : ∀ x ∈ P, ι x ∉ P) (hιK : ∀ x ∈ vertexSet K, ι x ∉ P) (hr : Set.InjOn r P)
    (hlink : ∀ u ∈ P, {u} ∈ K → IsConeable P (link K {u})) :
    RelChain P (staircase P (boundaryPart P K) (fun y => {ι.symm y}) r (rename ι K)) K := by
  obtain ⟨h, e⟩ := folds_staircase_self hK hι hιK hr hlink
  have := h.relChain (isFiniteComplex_staircase (hK.rename ι) (isFiniteComplex_boundaryPart hK P) r _)
  rwa [e] at this

end DefectTQFT

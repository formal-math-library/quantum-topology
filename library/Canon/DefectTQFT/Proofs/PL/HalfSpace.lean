/-
A complex with a fan onto a half-space is coneable over the part on the hyperplane.
-/
import Canon.DefectTQFT.Proofs.PL.Cones
import Canon.DefectTQFT.Proofs.PL.LinkCone
import Canon.DefectTQFT.Proofs.PL.Transfer
import Mathlib.Data.Finset.Option

/-!
# Half-space fans

Vectors at the vertices of a complex form a half-space fan when their cones over the faces cover
a closed half-space bijectively and the faces on the hyperplane are those inside `P`. The cone on
those faces has such a fan too, so the two have a common subdivision over `P`.

* `DefectTQFT.exists_haveCommonSubdivision_coneOn`: the common subdivision with the cone.
* `DefectTQFT.exists_link_fan`: the fan at a vertex, read on the link.
* `DefectTQFT.exists_haveCommonSubdivision_link`: the link of a vertex with a half-space fan.
-/

open Finset Pachner
open Canon.Stellar (baseFaces carrier empty_mem_baseFaces isLowerSet_baseFaces)

namespace DefectTQFT

variable {α V E : Type*} [Fintype α] [DecidableEq α] [DecidableEq V] [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E] {P : Finset V}

omit [DecidableEq α] [FiniteDimensional ℝ E] in
/-- A combination supported on a subtype, summed there. -/
theorem sum_smul_subtype {p : α → Prop} [DecidablePred p] (z : α → ℝ) (a : α → E)
    (h : ∀ i, ¬p i → z i = 0) : ∑ i, z i • a i = ∑ j : {i // p i}, z j • a j := by
  rw [← Finset.sum_subtype (univ.filter p) (fun i => by simp) (fun i => z i • a i)]
  exact (sum_filter_of_ne fun i _ hi => by_contra fun hp => hi (by rw [h i hp, zero_smul])).symm

/-- A complex with a half-space fan has a common subdivision over `P` with the cone on its faces
inside `P`. -/
theorem exists_haveCommonSubdivision_coneOn [Infinite V] {L : AbstractSimplicialComplex α}
    (φ : α ↪ V) (a : α → E) {l : E →ₗ[ℝ] ℝ} (hl : l ≠ 0)
    (hfan : Set.BijOn (Fintype.linearCombination ℝ a) (Canon.Stellar.coneOn (baseFaces L))
      {w | 0 ≤ l w})
    (hbd : ∀ z ∈ Canon.Stellar.coneOn (baseFaces L),
      l (Fintype.linearCombination ℝ a z) = 0 ↔ ∀ i, z i ≠ 0 → φ i ∈ P) :
    ∃ d, d ∉ P ∧ HaveCommonSubdivision P (rename φ (baseFaces L))
      (coneOn d (boundaryPart P (rename φ (baseFaces L)))) := by
  classical
  obtain ⟨d, hd⟩ := exists_notMem (P ∪ univ.image φ)
  rw [mem_union, not_or] at hd
  obtain ⟨hdP, hdφ⟩ := hd
  refine ⟨d, hdP, ?_⟩
  -- the vertices and faces of the cone
  let β := Option {i // φ i ∈ P}
  let K : AbstractSimplicialComplex β :=
    { faces := {s | s.Nonempty ∧ (eraseNone s).image Subtype.val ∈ baseFaces L}
      isRelLowerSet_faces := fun {s} hs => ⟨hs.1, fun t hts ht => ⟨ht, isLowerSet_baseFaces L
        (image_subset_image fun x hx => mem_eraseNone.2 (hts (mem_eraseNone.1 hx))) hs.2⟩⟩
      singleton_mem := fun v => ⟨singleton_nonempty v, by
        cases v with
        | none =>
          rw [show eraseNone {(none : β)} = ∅ by ext; simp, image_empty]
          exact empty_mem_baseFaces L
        | some i =>
          rw [show eraseNone {(some i : β)} = {i} by ext; simp, image_singleton]
          exact Or.inr (L.singleton_mem i.1)⟩ }
  have hKmem : ∀ s : Finset β, s ∈ baseFaces K ↔ (eraseNone s).image Subtype.val ∈ baseFaces L := by
    intro s
    refine ⟨?_, fun h => s.eq_empty_or_nonempty.imp id fun hs => ⟨hs, h⟩⟩
    rintro (rfl | hs)
    · rw [show eraseNone (∅ : Finset β) = ∅ by ext; simp, image_empty]
      exact empty_mem_baseFaces L
    · exact hs.2
  let ψ : β ↪ V := ⟨fun o => o.elim d fun i => φ i.1, by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd (mem_image.2 ⟨j.1, mem_univ _, h.symm⟩) hdφ
    · exact absurd (mem_image.2 ⟨i.1, mem_univ _, h⟩) hdφ
    · exact congrArg some (Subtype.ext (φ.injective h))⟩
  have hcone : rename ψ (baseFaces K) = coneOn d (boundaryPart P (rename φ (baseFaces L))) := by
    have hs : ∀ s : Finset β, (s.image ψ).erase d = ((eraseNone s).image Subtype.val).image φ := by
      intro s
      ext v
      simp only [mem_erase, mem_image, mem_eraseNone]
      constructor
      · rintro ⟨hne, (_ | i), ho, rfl⟩
        exacts [absurd rfl hne, ⟨i.1, ⟨i, ho, rfl⟩, rfl⟩]
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨fun e => hdφ (e ▸ mem_image_of_mem φ (mem_univ _)), some i, hi, rfl⟩
    ext t
    rw [mem_coneOn, mem_boundaryPart]
    constructor
    · rintro ⟨s, hs', rfl⟩
      rw [hs]
      refine ⟨⟨_, (hKmem s).1 hs', rfl⟩, ?_⟩
      intro v hv
      simp only [mem_image] at hv
      obtain ⟨_, ⟨i, -, rfl⟩, rfl⟩ := hv
      exact i.2
    · rintro ⟨⟨u, hu, hut⟩, htP⟩
      have hut' : u.image φ = t.erase d := hut
      have huP : ∀ i ∈ u, φ i ∈ P := fun i hi => htP (hut' ▸ mem_image_of_mem φ hi)
      let s₀ : Finset β := (u.subtype fun i => φ i ∈ P).map Function.Embedding.some
      refine ⟨if d ∈ t then insert none s₀ else s₀, (hKmem _).2 ?_, ?_⟩
      · have e : ∀ s : Finset β, (∀ j, some j ∈ s ↔ j.1 ∈ u) →
            (eraseNone s).image Subtype.val = u := fun s hs => by
          ext i
          simp only [mem_image, mem_eraseNone, hs]
          exact ⟨fun ⟨j, hj, e⟩ => e ▸ hj, fun hi => ⟨⟨i, huP i hi⟩, hi, rfl⟩⟩
        rw [e _ fun j => by split_ifs <;> simp [s₀]]
        exact hu
      · show Finset.image ψ _ = t
        have e₀ : s₀.image ψ = t.erase d := by
          ext v
          rw [← hut']
          simp only [s₀, mem_image, mem_map, mem_subtype]
          exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, e⟩ => ⟨j.1, hj, e⟩,
            fun ⟨i, hi, e⟩ => ⟨_, ⟨⟨i, huP i hi⟩, hi, rfl⟩, e⟩⟩
        split_ifs with hdt
        · rw [image_insert, e₀]
          exact insert_erase hdt
        · rw [e₀, erase_eq_of_notMem hdt]
  -- the fan of the cone
  obtain ⟨e, he⟩ := LinearMap.surjective hl 1
  let Ψ := Fintype.linearCombination ℝ fun o : β => o.elim e fun i => a i.1
  let flat : (β → ℝ) → α → ℝ := fun y i => if h : φ i ∈ P then y (some ⟨i, h⟩) else 0
  have hflat : ∀ y, ∀ i, ¬φ i ∈ P → flat y i = 0 := fun y i h => dif_neg h
  have hflat' : ∀ y (j : {i // φ i ∈ P}), flat y j.1 = y (some j) := fun y j => dif_pos j.2
  have hΨ : ∀ y, Ψ y = y none • e + Fintype.linearCombination ℝ a (flat y) := fun y => by
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, Fintype.sum_option,
      sum_smul_subtype (flat y) a (hflat y)]
    simp only [hflat']
    rfl
  have hmem : ∀ y ∈ Canon.Stellar.coneOn (baseFaces K),
      flat y ∈ Canon.Stellar.coneOn (baseFaces L) ∧
        l (Fintype.linearCombination ℝ a (flat y)) = 0 := by
    rintro y ⟨hy0, s, hs, hys⟩
    have hf : flat y ∈ Canon.Stellar.coneOn (baseFaces L) := by
      refine ⟨fun i => ?_, _, (hKmem s).1 hs, fun i hi => ?_⟩
      · by_cases h : φ i ∈ P
        · exact (hflat' y ⟨i, h⟩).symm ▸ hy0 _
        · rw [hflat y i h]
      · by_cases h : φ i ∈ P
        · exact mem_image.2 ⟨⟨i, h⟩, mem_eraseNone.2 (hys _ (hflat' y ⟨i, h⟩ ▸ hi)), rfl⟩
        · exact absurd (hflat y i h) hi
    exact ⟨hf, (hbd _ hf).2 fun i hi => by_contra fun h => hi (hflat y i h)⟩
  have hlΨ : ∀ y ∈ Canon.Stellar.coneOn (baseFaces K), l (Ψ y) = y none := fun y hy => by
    rw [hΨ, map_add, map_smul, he, (hmem y hy).2, smul_eq_mul, mul_one, add_zero]
  have hbij : Set.BijOn Ψ (Canon.Stellar.coneOn (baseFaces K)) {w | 0 ≤ l w} := by
    refine ⟨fun y hy => (le_of_le_of_eq (hy.1 none) (hlΨ y hy).symm : 0 ≤ l (Ψ y)),
      fun y hy y' hy' h => ?_, fun w hw => ?_⟩
    · have h0 : y none = y' none := by rw [← hlΨ y hy, ← hlΨ y' hy', h]
      have hb : flat y = flat y' := by
        refine hfan.injOn (hmem y hy).1 (hmem y' hy').1 ?_
        rwa [hΨ, hΨ, h0, add_left_cancel_iff] at h
      funext o
      cases o with
      | none => exact h0
      | some j => rw [← hflat' y j, ← hflat' y' j, hb]
    · have hw' : 0 ≤ l (w - l w • e) := by simp [map_sub, map_smul, he]
      obtain ⟨z, hz, hzw⟩ := hfan.surjOn hw'
      have hzP : ∀ i, z i ≠ 0 → φ i ∈ P :=
        (hbd z hz).1 (by rw [hzw]; simp [map_sub, map_smul, he])
      let y : β → ℝ := fun o => o.elim (l w) fun j => z j.1
      have hfy : flat y = z := funext fun i => by
        by_cases h : φ i ∈ P
        · exact hflat' y ⟨i, h⟩
        · rw [hflat y i h]
          exact (not_not.1 (mt (hzP i) h)).symm
      obtain ⟨hz0, s, hs, hzs⟩ := hz
      refine ⟨y, ⟨fun o => ?_, insert none ((s.subtype fun i => φ i ∈ P).map
        Function.Embedding.some), (hKmem _).2 (isLowerSet_baseFaces L ?_ hs), fun o ho => ?_⟩, ?_⟩
      · cases o with
        | none => exact hw
        | some j => exact hz0 _
      · intro i hi
        simp only [mem_image, mem_eraseNone] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        simpa using hj
      · cases o with
        | none => exact mem_insert_self _ _
        | some j => exact mem_insert_of_mem (mem_map_of_mem _ (mem_subtype.2 (hzs _ ho)))
      · rw [hΨ, hfy, hzw]
        exact add_sub_cancel _ _
  have : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨z, -, hz⟩ := hfan.surjOn (show (0 : ℝ) ≤ l e by simp [he])
    rw [Fintype.linearCombination_apply, univ_eq_empty, sum_empty] at hz
    rw [← hz, map_zero] at he
    exact zero_ne_one he
  obtain ⟨A, f, hL, hf, hK, hcar⟩ := exists_common_subdivision_of_fans hfan hbij
  rw [← hcone]
  refine haveCommonSubdivision_of_linked φ ψ hL hf hK fun x hx hor => ?_
  obtain ⟨z, hz, y, hy, hzy, hxz, hxy⟩ := hcar x hx
  have hnone : y none = 0 := by
    rcases hor with h | h
    · rw [← hlΨ y hy, ← hzy]
      exact (hbd z hz).2 fun i hi => h (mem_image_of_mem φ ((hxz i).2 hi))
    · exact by_contra fun hne => hdP (h (mem_image_of_mem ψ ((hxy none).2 hne)))
  have hzf : z = flat y := by
    refine hfan.injOn hz (hmem y hy).1 ?_
    rw [hzy, hΨ, hnone, zero_smul, zero_add]
  ext v
  simp only [mem_image, hxz, hxy]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have h : φ i ∈ P := by_contra fun h => hi (hzf ▸ hflat y i h)
    exact ⟨some ⟨i, h⟩, by rwa [← hflat' y ⟨i, h⟩, ← hzf], rfl⟩
  · rintro ⟨(_ | j), hj, rfl⟩
    · exact absurd hnone hj
    · exact ⟨j.1, by rwa [hzf, hflat'], rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A fan at a vertex is a fan on the cone of a complex whose renaming is the link of the
vertex; the coefficient vectors correspond by leaving out zeros. -/
theorem exists_link_fan {L : AbstractSimplicialComplex α} (φ : α ↪ V) (v : α) (a : α → E)
    {S : Set E} (hfan : Set.BijOn (fun z : α → ℝ => ∑ i, z i • a i) (linkCone L v) S) :
    ∃ (p : α → Prop) (_ : DecidablePred p) (Lk : AbstractSimplicialComplex {i // p i}),
      rename ((Function.Embedding.subtype p).trans φ) (baseFaces Lk) =
        Pachner.link (rename φ (baseFaces L)) {φ v} ∧
      Set.BijOn (Fintype.linearCombination ℝ fun j : {i // p i} => a j.1)
        (Canon.Stellar.coneOn (baseFaces Lk)) S ∧
      ∀ y ∈ Canon.Stellar.coneOn (baseFaces Lk), ∃ z ∈ linkCone L v,
        Fintype.linearCombination ℝ (fun j : {i // p i} => a j.1) y = ∑ i, z i • a i ∧
        (∀ j : {i // p i}, z j.1 = y j) ∧ ∀ i, z i ≠ 0 → ∃ h : p i, y ⟨i, h⟩ ≠ 0 := by
  classical
  let p : α → Prop := fun i => i ≠ v ∧ {v, i} ∈ L.faces
  let Lk : AbstractSimplicialComplex {i // p i} :=
    { faces := {s | s.Nonempty ∧ insert v (s.image Subtype.val) ∈ L.faces}
      isRelLowerSet_faces := fun {s} hs => ⟨hs.1, fun t hts ht => ⟨ht,
        (L.isRelLowerSet_faces hs.2).2
        (insert_subset_insert v (image_subset_image hts)) (insert_nonempty _ _)⟩⟩
      singleton_mem := fun i => ⟨singleton_nonempty i, by rw [image_singleton]; exact i.2.2⟩ }
  let φ' : {i // p i} ↪ V := (Function.Embedding.subtype p).trans φ
  have hLk : ∀ s, s ∈ baseFaces Lk ↔ insert v (s.image Subtype.val) ∈ L.faces := fun s => by
    refine ⟨?_, fun h => s.eq_empty_or_nonempty.imp id fun hs => ⟨hs, h⟩⟩
    rintro (rfl | hs)
    exacts [by simpa using L.singleton_mem v, hs.2]
  have hsub : ∀ t ∈ L.faces, v ∈ t → ∀ i ∈ t.erase v, p i := fun t ht hvt i hi =>
    ⟨ne_of_mem_erase hi, (L.isRelLowerSet_faces ht).2
      (insert_subset hvt (singleton_subset_iff.2 (mem_of_mem_erase hi))) (insert_nonempty _ _)⟩
  have hlink : rename φ' (baseFaces Lk) = Pachner.link (rename φ (baseFaces L)) {φ v} := by
    ext t
    rw [Pachner.mem_link, disjoint_singleton_left]
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨fun h => ?_, insert v (s.image Subtype.val), Or.inr ((hLk s).1 hs), ?_⟩
      · obtain ⟨i, -, hi⟩ := mem_image.1 h
        exact i.2.1 (φ.injective hi)
      · show Finset.image φ _ = {φ v} ∪ Finset.image φ' s
        rw [image_insert, image_image, insert_eq]
        rfl
    · rintro ⟨hv, u, hu, hut⟩
      have hut' : u.image φ = {φ v} ∪ t := hut
      have hvu : v ∈ u := by
        have := hut'.symm ▸ mem_union_left t (mem_singleton_self (φ v))
        obtain ⟨i, hi, e⟩ := mem_image.1 this
        exact φ.injective e ▸ hi
      have huf : u ∈ L.faces := hu.resolve_left (ne_empty_of_mem hvu)
      refine ⟨(u.erase v).subtype p, (hLk _).2 ?_, ?_⟩
      · refine (L.isRelLowerSet_faces huf).2 (insert_subset hvu fun i hi => ?_)
          (insert_nonempty _ _)
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
        exact mem_of_mem_erase (mem_subtype.1 hj)
      · show Finset.image φ' _ = t
        ext x
        simp only [mem_image, mem_subtype]
        constructor
        · rintro ⟨j, hj, rfl⟩
          have h : φ j.1 ∈ {φ v} ∪ t := hut' ▸ mem_image_of_mem φ (mem_of_mem_erase hj)
          exact (mem_union.1 h).resolve_left fun h =>
            ne_of_mem_erase hj (φ.injective (mem_singleton.1 h))
        · intro hx
          obtain ⟨i, hi, rfl⟩ := mem_image.1 (hut'.symm ▸ mem_union_right _ hx : x ∈ u.image φ)
          have hi' : i ∈ u.erase v := mem_erase.2 ⟨fun e => hv (e ▸ hx), hi⟩
          exact ⟨⟨i, hsub u huf hvu i hi'⟩, hi', rfl⟩
  let flat : ({i // p i} → ℝ) → α → ℝ := fun y i => if h : p i then y ⟨i, h⟩ else 0
  have hflat' : ∀ y (j : {i // p i}), flat y j.1 = y j := fun y j => dif_pos j.2
  have hsum : ∀ y, Fintype.linearCombination ℝ (fun j : {i // p i} => a j.1) y =
      ∑ i, flat y i • a i := fun y => by
    rw [Fintype.linearCombination_apply, sum_smul_subtype (flat y) a fun i h => dif_neg h]
    simp only [hflat']
  have hne : ∀ y i, flat y i ≠ 0 → ∃ h : p i, y ⟨i, h⟩ ≠ 0 := fun y i hi => by
    by_cases h : p i
    · exact ⟨h, hflat' y ⟨i, h⟩ ▸ hi⟩
    · exact absurd (dif_neg h) hi
  have hmem : ∀ y ∈ Canon.Stellar.coneOn (baseFaces Lk), flat y ∈ linkCone L v := by
    rintro y ⟨hy0, s, hs, hys⟩
    refine ⟨fun i => ?_, _, (hLk s).1 hs, mem_insert_self _ _, fun i hi => by_contra fun h => hi ?_⟩
    · by_cases h : p i
      · exact (hflat' y ⟨i, h⟩).symm ▸ hy0 _
      · exact (show flat y i = 0 from dif_neg h).ge
    · obtain ⟨hp, hy⟩ := hne y i h
      exact mem_erase.2 ⟨hp.1, mem_insert_of_mem (mem_image.2 ⟨_, hys _ hy, rfl⟩)⟩
  have hbij : Set.BijOn (Fintype.linearCombination ℝ fun j : {i // p i} => a j.1)
      (Canon.Stellar.coneOn (baseFaces Lk)) S := by
    refine ⟨fun y hy => hsum y ▸ hfan.mapsTo (hmem y hy), fun y hy y' hy' h => ?_, fun w hw => ?_⟩
    · rw [hsum, hsum] at h
      funext j
      rw [← hflat' y, ← hflat' y', hfan.injOn (hmem y hy) (hmem y' hy') h]
    · obtain ⟨z, ⟨hz0, t, ht, hvt, hzt⟩, hzw⟩ := hfan.surjOn hw
      refine ⟨fun j => z j.1, ⟨fun j => hz0 _, (t.erase v).subtype p, (hLk _).2 ?_,
        fun j hj => ?_⟩, ?_⟩
      · refine (L.isRelLowerSet_faces ht).2 (insert_subset hvt fun i hi => ?_)
          (insert_nonempty _ _)
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
        exact mem_of_mem_erase (mem_subtype.1 hj)
      · exact mem_subtype.2 (by_contra fun h => hj (hzt _ h))
      · rw [hsum, ← hzw]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : p i
        · rw [hflat' (fun j => z j.1) ⟨i, h⟩]
        · rw [hzt i fun hi => h (hsub t ht hvt i hi),
            show flat (fun j => z j.1) i = 0 from dif_neg h]
  exact ⟨p, inferInstance, Lk, hlink, hbij,
    fun y hy => ⟨flat y, hmem y hy, hsum y, hflat' y, hne y⟩⟩

/-- The link of a vertex with a half-space fan has a common subdivision over `P` with the cone on
its faces inside `P`. -/
theorem exists_haveCommonSubdivision_link [Infinite V] {L : AbstractSimplicialComplex α}
    (φ : α ↪ V) (v : α) (a : α → E) {l : E →ₗ[ℝ] ℝ} (hl : l ≠ 0)
    (hfan : Set.BijOn (fun z : α → ℝ => ∑ i, z i • a i) (linkCone L v) {w | 0 ≤ l w})
    (hbd : ∀ z ∈ linkCone L v, l (∑ i, z i • a i) = 0 ↔ ∀ i, z i ≠ 0 → φ i ∈ P) :
    ∃ d, d ∉ P ∧ HaveCommonSubdivision P (Pachner.link (rename φ (baseFaces L)) {φ v})
      (coneOn d (boundaryPart P (Pachner.link (rename φ (baseFaces L)) {φ v}))) := by
  obtain ⟨p, _, Lk, hlink, hbij, hlift⟩ := exists_link_fan φ v a hfan
  rw [← hlink]
  refine exists_haveCommonSubdivision_coneOn _ (fun j => a j.1) hl hbij fun y hy => ?_
  obtain ⟨z, hz, hyz, hzj, hzi⟩ := hlift y hy
  rw [hyz, hbd z hz]
  refine ⟨fun h j hj => h j.1 (by rwa [hzj]), fun h i hi => ?_⟩
  obtain ⟨hp, hy⟩ := hzi i hi
  exact h ⟨i, hp⟩ hy

end DefectTQFT

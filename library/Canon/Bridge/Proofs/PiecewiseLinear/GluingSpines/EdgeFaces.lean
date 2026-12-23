/-
The outer parts at the triangles and the edges of a spine in a 3-manifold.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Arcs
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SphereClasses

/-!
# Outer parts at triangles and edges

What is below an outer part consists of its chains above a larger face of the subcomplex.  At a
triangle of a spine in the interior of a 3-manifold the outer parts are the centres of its two
tetrahedra.  At an edge each is an arc from one triangle of the spine on the edge to another, and
each joins two triangles.

## Main results

* `Canon.GluingSpines.lowerPart_outer`: what is below an outer part.
* `Canon.GluingSpines.IsInteriorSpine.ncard_classes_triangle`: the classes at a triangle.
* `Canon.GluingSpines.IsInteriorSpine.isPLCell_chainSet_edge`: those at an edge are arcs.
* `Canon.GluingSpines.IsInteriorSpine.ncard_bounds_edge`: each joins two triangles.
-/

noncomputable section

open Set Geometry
open Canon.Ends Canon.TriangleSurface

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c : Finset E → E} {A : Set E}
  {s σ τ t t' P e : Finset E} {S : Set (Finset E)} {q : E}

omit [DecidableEq E] in
/-- An outer face comparable with a member of a class is in the class. -/
theorem mem_of_comparable (hS : IsClassAt K A s S) (hσ : σ ∈ S) (hτ : IsOuterAt K A s τ)
    (h : σ ⊆ τ ∨ τ ⊆ σ) : τ ∈ S := by
  rw [(hS.eq_outerClass hσ).2]
  exact .single ⟨(hS.eq_outerClass hσ).1, hτ, h⟩

omit [DecidableEq E] in
/-- A chain has a face in all its faces. -/
theorem exists_chain_bot {C : Finset (Finset E)} (hC : IsFaceChain K C) (hne : C.Nonempty) :
    ∃ m ∈ C, ∀ σ ∈ C, m ⊆ σ := by
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
  exact ⟨m, hm, fun σ hσ ↦ (hC.2 m hm σ hσ).elim id fun h ↦
    (Finset.eq_of_subset_of_card_le h (hmin σ hσ)).ge⟩

/-- What is below an outer part are its chains above a larger face of the subcomplex. -/
theorem lowerPart_outer (hs : s ∈ K.faces) (hsA : ↑s ⊆ A) (i : BlockIndex K A)
    (hi : IsClassAt K A s i.1) :
    lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i =
      chainSet K c {ρ ∈ i.1 | ∃ t, ↑t ⊆ A ∧ s ⊂ t ∧ t ⊆ ρ} := by
  refine Subset.antisymm (iUnion₂_subset fun j hj ↦ biUnion_subset_biUnion_left
    fun C ⟨hC, hCj⟩ ↦ ⟨hC, fun ρ hρ ↦ ?_⟩) fun x hx ↦ ?_
  · have hlt : j.1 ⊂ i.1 := Subtype.coe_lt_coe.2 (mem_Iio.1 hj)
    obtain ⟨s', hs', hsA', hj'⟩ | ⟨s', σ', -, hsA', hσ', hj'⟩ := j.2
    · exact absurd hsA' (hi.eq_outerClass
        (hlt.1 (hj' ▸ self_mem_blockFaces hs' : s' ∈ j.1))).1.2.2
    have hρj : ρ ∈ outerClass K A s' σ' := hj' ▸ hCj hρ
    refine ⟨hlt.1 (hCj hρ), s ∪ s', by rw [Finset.coe_union]; exact union_subset hsA hsA',
      Finset.subset_union_left.ssubset_of_ne fun heq ↦ hlt.2 ?_, Finset.union_subset
        ((hi.eq_outerClass (hlt.1 (hCj hρ))).1).2.1 (isOuterAt_of_mem hσ' hρj).2.1⟩
    rw [(hi.eq_outerClass (hlt.1 (hCj hρ))).2, hj', ← outerClass_eq hρj]
    exact outerClass_subset (Finset.subset_union_right.trans heq.ge)
  · obtain ⟨C, ⟨hC, hCR⟩, hxC⟩ := mem_iUnion₂.1 hx
    have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC
    obtain ⟨m, hm, hle⟩ := exists_chain_bot hC hne
    obtain ⟨hmi, t, htA, hst, htm⟩ := hCR hm
    have hmo := (hi.eq_outerClass hmi).1
    have htm' : IsOuterAt K A t m := ⟨hmo.1, htm, hmo.2.2⟩
    have ht : t ∈ K.faces := K.down_closed hmo.1 htm ((K.nonempty_of_mem_faces hs).mono hst.1)
    obtain ⟨v, hvm, hvA⟩ := Set.not_subset.1 hmo.2.2
    have hvs : IsOuterAt K A s (insert v s) := ⟨K.down_closed hmo.1
      (Finset.insert_subset hvm hmo.2.1) (Finset.insert_nonempty v s), Finset.subset_insert v s,
      fun h ↦ hvA (h (Finset.mem_insert_self v s))⟩
    refine mem_iUnion₂.2 ⟨⟨outerClass K A t m, .inr ⟨t, m, ht, htA, htm', rfl⟩⟩,
      mem_Iio.2 (Subtype.coe_lt_coe.1 (show outerClass K A t m < i.1 from ⟨?_, fun hsub ↦ ?_⟩)),
      mem_iUnion₂.2 ⟨C, ⟨hC, fun ρ hρ ↦ .single ⟨htm', ?_, .inl (hle ρ hρ)⟩⟩, hxC⟩⟩
    · rw [(hi.eq_outerClass hmi).2]
      exact outerClass_subset hst.1
    · have h := (isOuterAt_of_mem htm' (hsub (mem_of_comparable hi hmi hvs
        (.inr (Finset.insert_subset hvm hmo.2.1))))).2.1
      exact hst.2 fun x hx ↦ (Finset.mem_insert.1 (h hx)).resolve_left
        fun hxv ↦ hvA (hxv ▸ htA hx)
    · exact ⟨hC.1 ρ hρ, htm.trans (hle ρ hρ),
        fun h ↦ hmo.2.2 (Subset.trans (Finset.coe_subset.2 (hle ρ hρ)) h)⟩

/-- The chains of faces of one size are points. -/
theorem chainSet_eq_image {n : ℕ} (h : ∀ ρ ∈ S, ρ ∈ K.faces ∧ ρ.card = n) :
    chainSet K c S = c '' S := by
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · obtain ⟨C, ⟨hC, hCS⟩, hxC⟩ := mem_iUnion₂.1 hx
    obtain ⟨ρ, hρ⟩ : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC
    have heq : C = {ρ} := Finset.eq_singleton_iff_unique_mem.2 ⟨hρ, fun u hu ↦
      (hC.2 u hu ρ hρ).elim
        (fun hs ↦ Finset.eq_of_subset_of_card_le hs
          ((h ρ (hCS hρ)).2.trans (h u (hCS hu)).2.symm).le)
        fun hs ↦ (Finset.eq_of_subset_of_card_le hs
          ((h u (hCS hu)).2.trans (h ρ (hCS hρ)).2.symm).le).symm⟩
    refine ⟨ρ, hCS hρ, ?_⟩
    simpa [heq, eq_comm] using hxC
  · rintro _ ⟨ρ, hρ, rfl⟩
    exact mem_iUnion₂.2 ⟨{ρ}, ⟨⟨by simpa using (h ρ hρ).1, by simp⟩, by simpa using hρ⟩, by simp⟩

/-- The triangles of the spine on an edge. -/
theorem mem_trianglesAt_restrict (hL : (restrict K A).faces.Finite) :
    t ∈ trianglesAt hL e ↔ t ∈ K.faces ∧ ↑t ⊆ A ∧ t.card = 3 ∧ e ⊆ t := by
  simp [trianglesAt, mem_topFaces, restrict, and_assoc]

namespace IsInteriorSpine

variable [FiniteDimensional ℝ E] (h : IsInteriorSpine K A)
include h

/-- An outer face at a triangle of the spine is a tetrahedron. -/
theorem card_eq_four (htA : ↑t ⊆ A) (hc : t.card = 3) (hσ : IsOuterAt K A t σ) : σ.card = 4 := by
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < t.card by omega)
  have := h.card_le_four hσ.1 (hσ.2.1 hq) (htA hq)
  have := Finset.card_lt_card (hσ.2.1.ssubset_of_ne fun he ↦ hσ.2.2 (he ▸ htA))
  omega

/-- A class at a triangle is one tetrahedron. -/
theorem eq_singleton_of_mem (htA : ↑t ⊆ A) (hc : t.card = 3) (hS : IsClassAt K A t S)
    (hσ : σ ∈ S) : S = {σ} := by
  refine Subset.antisymm (fun ρ hρ ↦ ?_) (singleton_subset_iff.2 hσ)
  rw [(hS.eq_outerClass hσ).2] at hρ
  induction hρ with
  | refl => rfl
  | @tail a b _ hab ih =>
    obtain ⟨ha, hb, hab⟩ := hab
    have ha4 := h.card_eq_four htA hc ha
    have hb4 := h.card_eq_four htA hc hb
    refine (hab.elim (fun hs ↦ (Finset.eq_of_subset_of_card_le hs (by omega)).symm)
      fun hs ↦ Finset.eq_of_subset_of_card_le hs (by omega)).trans ih

/-- At a triangle of the spine there are two classes. -/
theorem ncard_classes_triangle (ht : t ∈ K.faces) (htA : ↑t ⊆ A) (hc : t.card = 3) :
    {S | IsClassAt K A t S}.ncard = 2 := by
  obtain ⟨S₁, S₂, h₁, h₂, hne, -, -, honly⟩ :=
    h.exists_two_classes ht htA hc subset_rfl (K.nonempty_of_mem_faces ht)
  refine Set.ncard_eq_two.2 ⟨S₁, S₂, hne, Subset.antisymm (fun S hS ↦ ?_) ?_⟩
  · obtain ⟨σ, hσ, rfl⟩ := id hS
    exact honly _ hS ⟨σ, .refl, hσ.2.1⟩
  · rintro _ (rfl | rfl) <;> assumption

/-- An outer part at a triangle is a point. -/
theorem subsingleton_chainSet_triangle (htA : ↑t ⊆ A) (hc : t.card = 3)
    (hS : IsClassAt K A t S) : (chainSet K c S).Subsingleton := by
  obtain ⟨σ, hσ, rfl⟩ := id hS
  rw [h.eq_singleton_of_mem htA hc hS .refl, chainSet_eq_image
    (n := 4) (fun ρ hρ ↦ by rw [mem_singleton_iff.1 hρ]; exact ⟨hσ.1, h.card_eq_four htA hc hσ⟩),
    image_singleton]
  exact subsingleton_singleton

section Edge

/-- An outer face at an edge is a triangle or a tetrahedron. -/
theorem card_of_isOuterAt_edge (heA : ↑e ⊆ A) (he2 : e.card = 2) (hσ : IsOuterAt K A e σ) :
    σ.card = 3 ∨ σ.card = 4 := by
  obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < e.card by omega)
  have := h.card_le_four hσ.1 (hσ.2.1 hq) (heA hq)
  have := Finset.card_lt_card (hσ.2.1.ssubset_of_ne fun he ↦ hσ.2.2 (he ▸ heA))
  omega

omit [FiniteDimensional ℝ E] in
/-- A tetrahedron has at most one triangle of the spine. -/
theorem eq_of_triangles (hP : P ∈ topFaces h.finite 3) (htA : ↑t ⊆ A) (hc : t.card = 3)
    (htP : t ⊆ P) (htA' : ↑t' ⊆ A) (hc' : t'.card = 3) (htP' : t' ⊆ P) : t = t' := by
  by_contra hne
  obtain ⟨hPK, hP4⟩ := (mem_topFaces h.finite).1 hP
  have hlt : t ⊂ t ∪ t' := Finset.subset_union_left.ssubset_of_ne fun he ↦ hne
    (Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans he.ge) (by omega)).symm
  have := Finset.card_lt_card hlt
  have heq := Finset.eq_of_subset_of_card_le (Finset.union_subset htP htP') (by omega)
  exact (h.isOuterAt_tetrahedron hP htP).2.2
    (heq ▸ by rw [Finset.coe_union]; exact union_subset htA htA')

variable (he : e ∈ K.faces) (heA : ↑e ⊆ A) (he2 : e.card = 2)
include he heA

/-- Every class around an edge reaches a triangle of the spine. -/
theorem exists_bounds_edge (hS : IsClassAt K A e S) :
    ∃ t ∈ trianglesAt h.spine.finite e, Bounds S t := by
  classical
  by_contra hno
  simp only [not_exists, not_and] at hno
  obtain ⟨σ, hσ, hSσ⟩ := id hS
  obtain ⟨q, hq⟩ := K.nonempty_of_mem_faces he
  obtain ⟨P, hP, hσP⟩ := h.exists_tetrahedron hσ.1 (hσ.2.1 hq) (heA hq)
  have hPS : P ∈ S := mem_of_comparable hS (hSσ ▸ Relation.ReflTransGen.refl)
    (h.isOuterAt_tetrahedron hP (hσ.2.1.trans hσP)) (.inl hσP)
  obtain ⟨t, ⟨ht, htA⟩, het, htc⟩ := h.spine.exists_triangle e ⟨he, heA⟩
  obtain ⟨Q, hQ, htQ⟩ := h.exists_tetrahedron ht (het hq) (heA hq)
  refine hno t ((mem_trianglesAt_restrict _).2 ⟨ht, htA, htc, het⟩) ⟨Q, ?_, htQ⟩
  obtain ⟨x, hx, U, f, hf, hxU⟩ := h.exists_chart he hq (heA hq)
  rw [mem_topFaces] at hP hQ
  have := reflTransGen_adjAround h.finite hf he hx hxU hP.1 (hσ.2.1.trans hσP) hP.2 hQ.1
    (het.trans htQ) hQ.2
  clear hQ htQ
  induction this with
  | refl => exact hPS
  | @tail a b _ hab ih =>
    obtain ⟨⟨ha, hea, ha4⟩, ⟨hb, heb, hb4⟩, hcard⟩ := hab
    have hout : IsOuterAt K A e (a ∩ b) :=
      ⟨K.down_closed ha Finset.inter_subset_left ((K.nonempty_of_mem_faces he).mono
        (Finset.subset_inter hea heb)), Finset.subset_inter hea heb, fun hA ↦
        hno (a ∩ b) ((mem_trianglesAt_restrict _).2 ⟨K.down_closed ha Finset.inter_subset_left
          ((K.nonempty_of_mem_faces he).mono (Finset.subset_inter hea heb)), hA, hcard,
          Finset.subset_inter hea heb⟩) ⟨a, ih, Finset.inter_subset_left⟩⟩
    exact mem_of_comparable hS (mem_of_comparable hS ih hout (.inr Finset.inter_subset_left))
      (h.isOuterAt_tetrahedron ((mem_topFaces h.finite).2 ⟨hb, hb4⟩) heb)
      (.inl Finset.inter_subset_right)

include he2 in
/-- An outer part at an edge is an arc, its ends being what is below it. -/
theorem isPLCell_chainSet_edge (hc : IsCentreMap K c) (i : BlockIndex K A)
    (hi : IsClassAt K A e i.1) :
    IsPLCell 0 (chainSet K c i.1) (lowerPart (fun j : BlockIndex K A ↦ chainSet K c j.1) i) := by
  classical
  rw [lowerPart_outer he heA i hi]
  generalize i.1 = S at hi ⊢
  have hmem : ∀ {ρ}, ρ ∈ S → IsOuterAt K A e ρ := fun hρ ↦ (hi.eq_outerClass hρ).1
  let out : Finset E → Finset E := fun P ↦ (P \ e).filter (· ∉ A)
  have hext : ∀ {P x}, P ∈ topFaces h.finite 3 → P ∈ S → x ∈ out P →
      insert x e ∈ S ∧ (insert x e).card = 3 ∧ insert x e ⊆ P := by
    intro P x hP hPS hx
    obtain ⟨hxPe, hxA⟩ := Finset.mem_filter.1 hx
    obtain ⟨hxP, hxe⟩ := Finset.mem_sdiff.1 hxPe
    have hsub := Finset.insert_subset hxP (hmem hPS).2.1
    exact ⟨mem_of_comparable hi hPS ⟨K.down_closed (hmem hPS).1 hsub (Finset.insert_nonempty x e),
      Finset.subset_insert x e, fun hA ↦ hxA (hA (Finset.mem_insert_self x e))⟩ (.inr hsub),
      by rw [Finset.card_insert_of_notMem hxe, he2], hsub⟩
  let Z : Finset (Finset E) := ((topFaces h.finite 3).filter (· ∈ S)).biUnion fun P ↦
    (out P).image fun x ↦ {c (insert x e), c P}
  have hmemZ : ∀ {X}, X ∈ Z ↔ ∃ t P, t ∈ S ∧ t.card = 3 ∧ P ∈ S ∧ P.card = 4 ∧ t ⊆ P ∧
      X = {c t, c P} := by
    intro X
    simp only [Z, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨P, ⟨hP, hPS⟩, x, hx, rfl⟩
      obtain ⟨htS, ht3, htP⟩ := hext hP hPS hx
      exact ⟨_, P, htS, ht3, hPS, ((mem_topFaces h.finite).1 hP).2, htP, rfl⟩
    · rintro ⟨t, P, htS, ht3, hPS, hP4, htP, rfl⟩
      obtain ⟨x, hx⟩ : ∃ x, t \ e = {x} := Finset.card_eq_one.1 (by
        rw [Finset.card_sdiff_of_subset (hmem htS).2.1, ht3, he2])
      obtain ⟨hxt, hxe⟩ := Finset.mem_sdiff.1 (hx ▸ Finset.mem_singleton_self x)
      have htx : insert x e = t := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hxt (hmem htS).2.1)
        (by rw [Finset.card_insert_of_notMem hxe, he2, ht3])
      refine ⟨P, ⟨(mem_topFaces h.finite).2 ⟨(hmem hPS).1, hP4⟩, hPS⟩, x,
        Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨htP hxt, hxe⟩, fun hxA ↦ (hmem htS).2.2 ?_⟩,
        by rw [htx]⟩
      rw [← htx, Finset.coe_insert]
      exact Set.insert_subset hxA heA
  have hinj : ∀ {a b}, a ∈ S → b ∈ S → c a = c b → a = b := fun ha hb hab ↦
    hc.injOn (hmem ha).1 (hmem hb).1 hab
  have hmemX : ∀ {ρ t P}, ρ ∈ S → t ∈ S → P ∈ S →
      c ρ ∈ ({c t, c P} : Finset E) → ρ = t ∨ ρ = P := fun {ρ t P} hρ ht hP hin ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hin
    exact hin.imp (hinj hρ ht) (hinj hρ hP)
  have hdeg4 : ∀ {P}, P ∈ S → P.card = 4 → (Z.filter (c P ∈ ·)).card = (out P).card := by
    intro P hPS hP4
    have hP : P ∈ topFaces h.finite 3 := (mem_topFaces h.finite).2 ⟨(hmem hPS).1, hP4⟩
    rw [← Finset.card_image_of_injOn (s := out P)
      (f := fun x ↦ ({c (insert x e), c P} : Finset E)) fun x hx y hy hxy ↦ ?_]
    · congr 1
      ext X
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hX, hPX⟩
        obtain ⟨Q, hQ, x, hx, rfl⟩ := by simpa [Z] using hX
        obtain ⟨hxS, hx3, -⟩ := hext hQ.1 hQ.2 hx
        rcases hmemX hPS hxS hQ.2 hPX with rfl | rfl
        · omega
        · exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨htS, ht3, htP⟩ := hext hP hPS hx
        exact ⟨hmemZ.2 ⟨_, P, htS, ht3, hPS, hP4, htP, rfl⟩, by simp⟩
    · obtain ⟨hxS, hx3, -⟩ := hext hP hPS hx
      obtain ⟨hyS, -⟩ := hext hP hPS hy
      have hin : c (insert x e) ∈ ({c (insert y e), c P} : Finset E) := by
        simp only at hxy
        simp [← hxy]
      rcases hmemX hxS hyS hPS hin with he' | he'
      · have hxe := (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx).1).2
        exact (Finset.mem_insert.1 (he' ▸ Finset.mem_insert_self x e)).resolve_right hxe
      · rw [he'] at hx3; omega
  have hdeg3 : ∀ {t}, t ∈ S → t.card = 3 → (Z.filter (c t ∈ ·)).card = 2 := by
    intro t htS ht3
    obtain ⟨q, hq⟩ := K.nonempty_of_mem_faces he
    rw [← h.card_tetrahedra (heA hq) (hmem htS).1 ht3 ((hmem htS).2.1 hq),
      ← Finset.card_image_of_injOn (s := (topFaces h.finite 3).filter (t ⊆ ·))
        (f := fun P ↦ ({c t, c P} : Finset E)) fun P hP P' hP' hPP' ↦ ?_]
    · congr 1
      ext X
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hX, htX⟩
        obtain ⟨u, P, huS, -, hPS, hP4, huP, rfl⟩ := hmemZ.1 hX
        rcases hmemX htS huS hPS htX with rfl | rfl
        · exact ⟨P, ⟨(mem_topFaces h.finite).2 ⟨(hmem hPS).1, hP4⟩, huP⟩, rfl⟩
        · omega
      · rintro ⟨P, ⟨hP, htP⟩, rfl⟩
        exact ⟨hmemZ.2 ⟨t, P, htS, ht3, mem_of_comparable hi htS
          (h.isOuterAt_tetrahedron hP ((hmem htS).2.1.trans htP)) (.inl htP),
          ((mem_topFaces h.finite).1 hP).2, htP, rfl⟩, by simp⟩
    · obtain ⟨hP, htP⟩ := Finset.mem_filter.1 hP
      obtain ⟨hP', -⟩ := Finset.mem_filter.1 hP'
      rw [mem_topFaces] at hP hP'
      have hin : c P ∈ ({c t, c P'} : Finset E) := by
        simp only at hPP'
        simp [← hPP']
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin
      rcases hin with he' | he'
      · rw [hc.injOn hP.1 (hmem htS).1 he'] at hP; omega
      · exact hc.injOn hP.1 hP'.1 he'
  have hout : ∀ {P}, P ∈ S → P.card = 4 → (out P).Nonempty ∧ (out P).card ≤ 2 ∧
      ((out P).card = 1 ↔ ∃ t, ↑t ⊆ A ∧ e ⊂ t ∧ t ⊆ P) := by
    intro P hPS hP4
    obtain ⟨v, hvP, hvA⟩ := Set.not_subset.1 (hmem hPS).2.2
    have hPe : (P \ e).card = 2 := by
      rw [Finset.card_sdiff_of_subset (hmem hPS).2.1, hP4, he2]
    refine ⟨⟨v, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hvP, fun hve ↦ hvA (heA hve)⟩, hvA⟩⟩,
      hPe ▸ Finset.card_filter_le _ _, fun h1 ↦ ?_, fun ⟨t, htA, het, htP⟩ ↦ ?_⟩
    · obtain ⟨x, hx, hxA⟩ : ∃ x ∈ P \ e, x ∈ A := by
        by_contra hno
        simp only [not_exists, not_and] at hno
        rw [show out P = P \ e from Finset.filter_true_of_mem hno] at h1
        omega
      obtain ⟨hxP, hxe⟩ := Finset.mem_sdiff.1 hx
      refine ⟨insert x e, ?_, Finset.ssubset_insert hxe,
        Finset.insert_subset hxP (hmem hPS).2.1⟩
      rw [Finset.coe_insert]
      exact Set.insert_subset hxA heA
    · obtain ⟨x, hxt, hxe⟩ := Finset.exists_of_ssubset het
      have hlt : out P ⊂ P \ e := (Finset.filter_subset _ _).ssubset_of_ne fun heq ↦
        (Finset.mem_filter.1 (show x ∈ (P \ e).filter (· ∉ A) by
          rw [heq]; exact Finset.mem_sdiff.2 ⟨htP hxt, hxe⟩)).2
          (htA hxt)
      have := Finset.card_lt_card hlt
      have : 0 < (out P).card := Finset.card_pos.2
        ⟨v, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hvP, fun hve ↦ hvA (heA hve)⟩, hvA⟩⟩
      omega
  obtain ⟨t₀, ht₀, P₀, hP₀, ht₀P⟩ := h.exists_bounds_edge he heA hi
  obtain ⟨-, ht₀A, ht₀3, het₀⟩ := (mem_trianglesAt_restrict _).1 ht₀
  have hP₀4 : P₀.card = 4 :=
    h.card_eq_four ht₀A ht₀3 ⟨(hmem hP₀).1, ht₀P, (hmem hP₀).2.2⟩
  have ha : (Z.filter (c P₀ ∈ ·)).card = 1 := by
    rw [hdeg4 hP₀ hP₀4]
    exact (hout hP₀ hP₀4).2.2.2
      ⟨t₀, ht₀A, het₀.ssubset_of_ne fun h' ↦ by rw [← h'] at ht₀3; omega, ht₀P⟩
  have hcases : ∀ {w X}, X ∈ Z → w ∈ X → ∃ ρ ∈ S, w = c ρ := fun {w X} hX hw ↦ by
    obtain ⟨t, P, ht, -, hP, -, -, rfl⟩ := hmemZ.1 hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    exacts [⟨t, ht, rfl⟩, ⟨P, hP, rfl⟩]
  have hcell := isPLCell_of_path (K := derived K c hc) (Z := Z) (a := c P₀) (fun X hX ↦ ?_)
    (fun w ↦ ?_) ha fun X hX w hw ↦ ?_
  · convert hcell using 1
    · refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun X hX ↦ ?_)
      · obtain ⟨C, ⟨hC, hCS⟩, hxC⟩ := mem_iUnion₂.1 hx
        have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC
        obtain ⟨M, hM, hMle⟩ := hC.exists_top hne
        obtain ⟨q, hq⟩ := K.nonempty_of_mem_faces he
        obtain ⟨P, hP, hMP⟩ :=
          h.exists_tetrahedron (hC.1 M hM) ((hmem (hCS hM)).2.1 hq) (heA hq)
        obtain ⟨hPK, hP4⟩ := (mem_topFaces h.finite).1 hP
        have hPS : P ∈ S := mem_of_comparable hi (hCS hM)
          (h.isOuterAt_tetrahedron hP ((hmem (hCS hM)).2.1.trans hMP)) (.inl hMP)
        obtain ⟨t, htS, ht3, htP, hu⟩ : ∃ t ∈ S, t.card = 3 ∧ t ⊆ P ∧
            ∀ u ∈ C, u.card = 3 → u = t := by
          by_cases h3 : ∃ t ∈ C, t.card = 3
          · obtain ⟨t, ht, ht3⟩ := h3
            exact ⟨t, hCS ht, ht3, (hMle t ht).trans hMP, fun u hu hu3 ↦ (hC.2 u hu t ht).elim
              (fun hs ↦ Finset.eq_of_subset_of_card_le hs (by omega))
              fun hs ↦ (Finset.eq_of_subset_of_card_le hs (by omega)).symm⟩
          · obtain ⟨x, hx⟩ := (hout hPS hP4).1
            exact ⟨_, (hext hP hPS hx).1, (hext hP hPS hx).2.1, (hext hP hPS hx).2.2,
              fun u hu hu3 ↦ absurd ⟨u, hu, hu3⟩ h3⟩
        refine mem_iUnion₂.2 ⟨{c t, c P}, hmemZ.2 ⟨t, P, htS, ht3, hPS, hP4, htP, rfl⟩,
          convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_iff.2 fun u hu' ↦ ?_)) hxC⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h.card_of_isOuterAt_edge heA he2 (hmem (hCS hu')) with h3 | h4
        · exact .inl (by rw [hu u hu' h3])
        · exact .inr (by
            rw [Finset.eq_of_subset_of_card_le ((hMle u hu').trans hMP) (by omega)])
      · obtain ⟨t, P, ht, -, hP, -, htP, rfl⟩ := hmemZ.1 hX
        intro x hx
        refine mem_iUnion₂.2 ⟨{t, P}, ⟨⟨by simp [(hmem ht).1, (hmem hP).1], by simp [htP]⟩,
          by simp [Set.insert_subset_iff, ht, hP]⟩, by simpa using hx⟩
    · rw [chainSet_eq_image (n := 4)]
      · ext w
        constructor
        · rintro ⟨P, ⟨hPS, t, htA, het, htP⟩, rfl⟩
          have ht3 : 3 ≤ t.card := by have := Finset.card_lt_card het; omega
          have hP4 : P.card = 4 := (h.card_of_isOuterAt_edge heA he2 (hmem hPS)).resolve_left
            fun h3 ↦ (hmem hPS).2.2 (Finset.eq_of_subset_of_card_le htP (by omega) ▸ htA)
          exact (hdeg4 hPS hP4).trans ((hout hPS hP4).2.2.2 ⟨t, htA, het, htP⟩)
        · intro hw
          obtain ⟨X, hX⟩ := Finset.card_pos.1 (show 0 < (Z.filter (w ∈ ·)).card by
            rw [show (Z.filter (w ∈ ·)).card = 1 from hw]; exact one_pos)
          obtain ⟨ρ, hρ, rfl⟩ := hcases (Finset.mem_filter.1 hX).1 (Finset.mem_filter.1 hX).2
          change (Z.filter (c ρ ∈ ·)).card = 1 at hw
          rcases h.card_of_isOuterAt_edge heA he2 (hmem hρ) with h3 | h4
          · rw [hdeg3 hρ h3] at hw; omega
          · exact ⟨ρ, ⟨hρ, (hout hρ h4).2.2.1 ((hdeg4 hρ h4).symm.trans hw)⟩, rfl⟩
      · rintro ρ ⟨hρ, t, htA, het, htρ⟩
        refine ⟨(hmem hρ).1, (h.card_of_isOuterAt_edge heA he2 (hmem hρ)).resolve_left fun h3 ↦ ?_⟩
        have := Finset.card_lt_card het
        exact (hmem hρ).2.2 (Finset.eq_of_subset_of_card_le htρ (by omega) ▸ htA)
  · obtain ⟨t, P, ht, ht3, hP, hP4, htP, rfl⟩ := hmemZ.1 hX
    exact ⟨pair_mem_derived (hmem ht).1 (hmem hP).1 (.inl htP),
      Finset.card_pair fun hh ↦ by rw [hinj ht hP hh] at ht3; omega⟩
  · rcases (Z.filter (w ∈ ·)).eq_empty_or_nonempty with h0 | ⟨X, hX⟩
    · simp [h0]
    obtain ⟨ρ, hρ, rfl⟩ := hcases (Finset.mem_filter.1 hX).1 (Finset.mem_filter.1 hX).2
    rcases h.card_of_isOuterAt_edge heA he2 (hmem hρ) with h3 | h4
    · exact (hdeg3 hρ h3).le
    · exact (hdeg4 hρ h4).trans_le (hout hρ h4).2.1
  · obtain ⟨ρ, hρ, rfl⟩ := hcases hX hw
    have hpath : ρ ∈ outerClass K A e P₀ := (hi.eq_outerClass hP₀).2 ▸ hρ
    clear hρ hw
    induction hpath with
    | refl => exact .refl
    | @tail a b hab hstep ih =>
      obtain ⟨ha, hb, hcomp⟩ := hstep
      have haS : a ∈ S := ((hi.eq_outerClass hP₀).2).symm ▸ hab
      rcases eq_or_ne a b with rfl | hne
      · exact ih
      refine ih.tail ⟨{c a, c b}, hmemZ.2 ?_, by simp, by simp⟩
      have hbS := mem_of_comparable hi haS hb hcomp
      rcases h.card_of_isOuterAt_edge heA he2 ha with ha3 | ha4 <;>
        rcases h.card_of_isOuterAt_edge heA he2 hb with hb3 | hb4
      · exact absurd (hcomp.elim (fun hs ↦ Finset.eq_of_subset_of_card_le hs (by omega))
          fun hs ↦ (Finset.eq_of_subset_of_card_le hs (by omega)).symm) hne
      · exact ⟨a, b, haS, ha3, hbS, hb4, hcomp.resolve_right fun hs ↦ by
          have := Finset.card_le_card hs; omega, rfl⟩
      · exact ⟨b, a, hbS, hb3, haS, ha4, hcomp.resolve_left fun hs ↦ by
          have := Finset.card_le_card hs; omega, Finset.pair_comm _ _⟩
      · exact absurd (hcomp.elim (fun hs ↦ Finset.eq_of_subset_of_card_le hs (by omega))
          fun hs ↦ (Finset.eq_of_subset_of_card_le hs (by omega)).symm) hne

include he2 in
/-- Every class around an edge reaches exactly two triangles of the spine. -/
theorem ncard_bounds_edge (hS : IsClassAt K A e S) :
    {t | t ∈ trianglesAt h.spine.finite e ∧ Bounds S t}.ncard = 2 := by
  classical
  set c : Finset E → E := fun u ↦ if hu : u.Nonempty then (openFace_nonempty hu).some else 0
  have hc : IsCentreMap K c := fun u hu ↦ by
    simp only [c, dif_pos (K.nonempty_of_mem_faces hu)]
    exact (openFace_nonempty (K.nonempty_of_mem_faces hu)).some_mem
  obtain ⟨σ, hσ, hSσ⟩ := id hS
  set R : Set (Finset E) := {ρ ∈ S | ∃ t, ↑t ⊆ A ∧ e ⊂ t ∧ t ⊆ ρ}
  have hR : ∀ {P}, P ∈ R → P ∈ topFaces h.finite 3 ∧
      ∃ t ∈ trianglesAt h.spine.finite e, t ⊆ P := by
    rintro P ⟨hPS, t, htA, het, htP⟩
    have hP := (hS.eq_outerClass hPS).1
    have htK : t ∈ K.faces := K.down_closed hP.1 htP ((K.nonempty_of_mem_faces he).mono het.1)
    have := h.spine.card_le t ⟨htK, htA⟩
    have := Finset.card_lt_card het
    exact ⟨(mem_topFaces h.finite).2 ⟨hP.1, h.card_eq_four htA (by omega)
      ⟨hP.1, htP, hP.2.2⟩⟩, t, (mem_trianglesAt_restrict _).2 ⟨htK, htA, by omega, het.1⟩, htP⟩
  obtain ⟨j, hj, hrim⟩ := h.isPLCell_chainSet_edge he heA he2 hc
    ⟨S, .inr ⟨e, σ, he, heA, hσ, hSσ⟩⟩ hS
  rw [lowerPart_outer he heA _ hS, chainSet_eq_image (n := 4) fun P hP ↦
    (mem_topFaces h.finite).1 (hR hP).1, plSphere_zero, image_pair] at hrim
  change {j fun _ ↦ -1, j fun _ ↦ 1} = c '' R at hrim
  obtain ⟨P₁, hP₁, e₁⟩ : j (fun _ ↦ -1) ∈ c '' R := hrim ▸ mem_insert _ _
  obtain ⟨P₂, hP₂, e₂⟩ : j (fun _ ↦ 1) ∈ c '' R := hrim ▸ mem_insert_of_mem _ rfl
  have hne : P₁ ≠ P₂ := fun hh ↦ by
    have := congrFun (hj.2.injOn (by simp [plBall]) (by simp [plBall])
      (e₁.symm.trans ((congrArg c hh).trans e₂))) 0
    norm_num at this
  obtain ⟨hT₁, t₁, ht₁, htP₁⟩ := hR hP₁
  obtain ⟨hT₂, t₂, ht₂, htP₂⟩ := hR hP₂
  obtain ⟨hK₁, hA₁, hc₁, het₁⟩ := (mem_trianglesAt_restrict _).1 ht₁
  obtain ⟨-, hA₂, hc₂, -⟩ := (mem_trianglesAt_restrict _).1 ht₂
  refine Set.ncard_eq_two.2 ⟨t₁, t₂, fun hh ↦ ?_, Subset.antisymm
    (fun t ⟨ht, Q, hQS, htQ⟩ ↦ ?_) ?_⟩
  · subst hh
    exact h.outerClass_ne hK₁ hA₁ hc₁ het₁ (K.nonempty_of_mem_faces he) hT₁ htP₁ hT₂ htP₂ hne
      (((hS.eq_outerClass hP₁.1).2).symm.trans ((hS.eq_outerClass hP₂.1).2))
  · obtain ⟨htK, htA, htc, het⟩ := (mem_trianglesAt_restrict _).1 ht
    have hQ : Q ∈ R := ⟨hQS, t, htA, het.ssubset_of_ne fun hh ↦ by rw [hh] at he2; omega, htQ⟩
    have hin : c Q ∈ ({j fun _ ↦ -1, j fun _ ↦ 1} : Set E) := hrim ▸ mem_image_of_mem c hQ
    rcases hin with hin | hin
    · obtain rfl := hc.injOn ((mem_topFaces h.finite).1 (hR hQ).1).1
        ((mem_topFaces h.finite).1 hT₁).1 (hin.trans e₁.symm)
      exact .inl (h.eq_of_triangles hT₁ htA htc htQ hA₁ hc₁ htP₁)
    · obtain rfl := hc.injOn ((mem_topFaces h.finite).1 (hR hQ).1).1
        ((mem_topFaces h.finite).1 hT₂).1 ((mem_singleton_iff.1 hin).trans e₂.symm)
      exact .inr (h.eq_of_triangles hT₂ htA htc htQ hA₂ hc₂ htP₂)
  · rintro _ (rfl | rfl)
    exacts [⟨ht₁, P₁, hP₁.1, htP₁⟩, ⟨ht₂, P₂, hP₂.1, htP₂⟩]

end Edge

end IsInteriorSpine

end Canon.GluingSpines

/-
Triangulated three-manifolds cut open along surfaces.
-/
import Canon.Lemmas.DefectTQFT.Bord.CutOpen
import Canon.Lemmas.DefectTQFT.Bord.TopIso
import Canon.Lemmas.PL.CutOpen.Proofs.ChainComplex
import Canon.Lemmas.PL.CutOpen.Proofs.SideOrder

/-!
# Three-manifolds cut open along surfaces

A complex whose realisation is a three-manifold with boundary is cut open along a subcomplex of
pure dimension two that has connected links at its vertices and contains the boundary.  What remains
is a piecewise-linear three-manifold, and its boundary lies over the subcomplex.

## Main results

* `DefectTQFT.StratifiedComplex.isPLManifoldSet_cutSpace`
* `DefectTQFT.StratifiedComplex.mem_plBoundary_cutSpace_iff`
-/

open Set Topology PL Canon Canon.TriangleSurface

universe u

namespace PL

/-- The complex of the chains of sides, as a simplicial complex. -/
theorem space_chainComplex_side {V : Type*} {R : Set (Finset V)} [Fintype (Side R)]
    [DecidableEq (Side R)] : (chainComplex (Side R)).space = cutSpace R :=
  Set.ext fun _ => mem_space_chainComplex.trans mem_cutSpace.symm

/-- The boundary of a manifold that is cut open. -/
theorem mem_plBoundary_cutSpace {V : Type*} {R : Set (Finset V)} [Fintype (Side R)]
    [DecidableEq (Side R)] (hR : IsPLManifoldSet 3 (cutSpace R)) {y : Side R → ℝ}
    (hy : y ∈ cutSpace R) : y ∈ plBoundary 3 (cutSpace R) ↔
      ∃ a, ∃ e ∈ boundary (chainLink a), ∀ b, y b ≠ 0 → b ∈ insert a e := by
  rw [← space_chainComplex_side] at hR hy ⊢
  exact mem_plBoundary_chainComplex_iff hR hy

end PL

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {P : StratifiedComplex L 0} {A : Set (Finset ℕ)}

/-- Without a cut the complex is a subdivision of the realisation. -/
theorem isHomeomorph_uncut [Fintype (Side P.faces)] :
    IsHomeomorph (uncut subset_rfl : cutSpace P.faces → P.Space) := by
  have h := isCutOpen_uncut (P := P) subset_rfl
  have hu : {x : P.Space | P.support x.1 ∈ P.faces} = univ :=
    eq_univ_of_forall fun x => x.2.2.2.1
  rw [hu] at h
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨h.isProperMap.continuous, h.isProperMap.isClosedMap, bijOn_univ.1 h.bijOn⟩

/-- The simplices outside `A`. -/
def outside (P : StratifiedComplex L 0) (A : Set (Finset ℕ)) : Set (Side P.faces) :=
  {a | a.face ∈ P.faces \ A}

theorem face_mem (a : Side P.faces) : a.face ∈ P.faces := by
  obtain ⟨t, ht⟩ := a.side_nonempty
  exact P.isSome_of_subset (Side.mem_and_subset ht).1 (Side.mem_and_subset ht).2 a.face_nonempty

theorem card_face_le (a : Side P.faces) : a.face.card ≤ 4 := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (face_mem a)
  exact (P.card_le hx).trans (Nat.succ_le_succ (Nat.lt_succ_iff.1 x.1.2))

theorem face_subset_iff {a b : Side P.faces} : a ≤ b ↔ a.face ⊆ b.face :=
  Side.le_iff_face_subset fun _ ht _ hs hne => P.isSome_of_subset ht hs hne

theorem eq_of_face_eq {a b : Side P.faces} (h : a.face = b.face) : a = b :=
  Side.eq_of_mem (face_mem a) h

theorem exists_face_eq {s : Finset ℕ} (hs : s ∈ P.faces) : ∃ a : Side P.faces, a.face = s :=
  ⟨Side.of hs subset_rfl (nonempty_of_mem_faces hs), rfl⟩

variable [Fintype (Side P.faces)] [DecidableEq (Side P.faces)] {a : Side P.faces}
  {t : Finset (Side P.faces)}

omit [Fintype (Side P.faces)] [DecidableEq (Side P.faces)] in
/-- The elements of a chain have different dimensions. -/
theorem injOn_card_face {c : Finset (Side P.faces)} (hc : ∀ x ∈ c, ∀ y ∈ c, x ≤ y ∨ y ≤ x) :
    InjOn (fun b : Side P.faces => b.face.card) c := by
  intro b hb b' hb' e
  rcases hc b hb b' hb' with h | h
  · exact eq_of_face_eq (Finset.eq_of_subset_of_card_le h.1 e.ge)
  · exact (eq_of_face_eq (Finset.eq_of_subset_of_card_le h.1 e.le)).symm

/-- The chains of four elements have elements of all dimensions. -/
theorem image_card_face (ht : t ∈ chainLink a) :
    (insert a t).image (fun b => b.face.card) = Finset.Icc 1 4 := by
  obtain ⟨hc, hat, hch⟩ := mem_chainLink.1 ht
  refine Finset.eq_of_subset_of_card_le (fun n hn => ?_) ?_
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_Icc.2 ⟨b.face_nonempty.card_pos, card_face_le b⟩
  · rw [Finset.card_image_of_injOn (injOn_card_face hch), Finset.card_insert_of_notMem hat, hc,
      Nat.card_Icc]

variable (hP : ∀ x : P.Space,
  ∃ e : OpenPartialHomeomorph P.Space (EuclideanHalfSpace 3), x ∈ e.source)
include hP

omit [DecidableEq (Side P.faces)] in
theorem isTopologicalManifoldWithBoundary_cutSpace :
    IsTopologicalManifoldWithBoundary 3 (cutSpace P.faces) :=
  IsTopologicalManifoldWithBoundary.of_homeomorph (M := P.Space)
    ⟨inferInstance, inferInstance, hP⟩ isHomeomorph_uncut.homeomorph.symm

theorem isChainManifold : IsChainManifold (Side P.faces) :=
  isChainManifold_of_manifold <| by
    rw [space_chainComplex_side]
    exact isTopologicalManifoldWithBoundary_cutSpace hP

/-- In a surface complex every chain lies in a chain of three elements. -/
theorem exists_mem_wallLink (hA : P.IsSurfaceComplex A) {c : Finset (Side P.faces)} (hac : a ∉ c)
    (hc : ∀ x ∈ insert a c, ∀ y ∈ insert a c, x ≤ y ∨ y ≤ x)
    (hcA : ∀ x ∈ insert a c, x.face ∈ A) :
    ∃ e ∈ wallLink (outside P A) a, c ⊆ e := by
  classical
  obtain ⟨m, hm, hcm⟩ := exists_forall_le (Finset.insert_nonempty a c) hc
  obtain ⟨τ, hτ, hmτ, hτ3⟩ := hA.exists_triangle _ (hcA m hm)
  obtain ⟨T, rfl⟩ := exists_face_eq (hA.subset_faces hτ)
  have hmT : m ≤ T := face_subset_iff.2 hmτ
  have ha : a ∈ insert T (insert a c) := Finset.mem_insert_of_mem (Finset.mem_insert_self a c)
  obtain ⟨t, ht, hct⟩ := (isChainManifold hP).exists_mem a ((insert T (insert a c)).erase a)
    (Finset.notMem_erase _ _) (by
      rw [Finset.insert_erase ha]
      exact forall_insert hc fun x hx => (hcm x hx).trans hmT)
  obtain ⟨htc, hat, hch⟩ := mem_chainLink.1 ht
  have hTt : T ∈ insert a t := by
    rcases eq_or_ne T a with rfl | h
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hct (Finset.mem_erase.2 ⟨h, Finset.mem_insert_self _ _⟩))
  have hinj := injOn_card_face hch
  obtain ⟨w, hw, hw4⟩ := Finset.mem_image.1
    ((image_card_face ht).symm ▸ Finset.mem_Icc.2 ⟨by norm_num, le_rfl⟩ : 4 ∈ _)
  have hA4 {x : Side P.faces} (hx : x.face ∈ A) : x.face.card ≠ 4 := fun h =>
    absurd (hA.card_le_three _ hx) (by omega)
  have hwt : w ∈ t := (Finset.mem_insert.1 hw).resolve_left fun h =>
    hA4 (hcA a (Finset.mem_insert_self a c)) (h ▸ hw4)
  have hxA {x : Side P.faces} (hx : x ∈ t.erase w) : x.face ∈ A := by
    obtain ⟨hxw, hx⟩ := Finset.mem_erase.1 hx
    rcases hch x (Finset.mem_insert_of_mem hx) T hTt with h | h
    · exact hA.mem_of_subset _ hτ _ h.1 x.face_nonempty
    · have h4 : x.face.card ≠ 4 := fun h => hxw (hinj (Finset.mem_insert_of_mem hx) hw
        (h.trans hw4.symm))
      have h5 := card_face_le x
      rwa [← Finset.eq_of_subset_of_card_le h.1 (by omega)]
  refine ⟨t.erase w, mem_wallLink.2 ⟨mem_edges.2 ⟨?_, t, ht, Finset.erase_subset w t⟩,
    fun x hx h => h.2 (hxA hx)⟩, fun x hx => Finset.mem_erase.2 ⟨?_, hct (Finset.mem_erase.2
      ⟨fun h => hac (h ▸ hx), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)⟩)⟩⟩
  · rw [Finset.card_erase_of_mem hwt, htc]
  · rintro rfl
    exact hA4 (hcA x (Finset.mem_insert_of_mem hx)) hw4

/-- Two comparable elements of a surface complex form an edge of a link. -/
theorem pair_mem_wallLink (hA : P.IsSurfaceComplex A) {x y : Side P.faces} (ha : a.face ∈ A)
    (hx : x.face ∈ A) (hy : y.face ∈ A) (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≠ y)
    (hax : a ≤ x ∨ x ≤ a) (hay : a ≤ y ∨ y ≤ a) (hxy' : x ≤ y ∨ y ≤ x) :
    ({x, y} : Finset (Side P.faces)) ∈ wallLink (outside P A) a := by
  obtain ⟨e, he, hxye⟩ := exists_mem_wallLink hP hA (a := a) (c := {x, y})
    (by simp [hxa.symm, hya.symm]) (by simp; tauto) (by simp [ha, hx, hy])
  rwa [Finset.eq_of_subset_of_card_le hxye]
  rw [(mem_edges.1 (mem_wallLink.1 he).1).1, Finset.card_pair hxy]

/-- The links of a surface complex are connected. -/
theorem reflTransGen_wallLink (hA : P.IsSurfaceComplex A) (ha : a.face ∈ A) {v w : Side P.faces}
    (hv : v ∈ TriangleSurface.vertices (wallLink (outside P A) a))
    (hw : w ∈ TriangleSurface.vertices (wallLink (outside P A) a)) :
    Relation.ReflTransGen (fun x y => ({x, y} : Finset (Side P.faces)) ∈
      wallLink (outside P A) a) v w := by
  set r : Side P.faces → Side P.faces → Prop := fun x y => ({x, y} : Finset (Side P.faces)) ∈
    wallLink (outside P A) a
  let C (x : Side P.faces) : Prop := x.face ∈ A ∧ x ≠ a ∧ (a ≤ x ∨ x ≤ a)
  have hC {v : Side P.faces}
      (hv : v ∈ TriangleSurface.vertices (wallLink (outside P A) a)) : C v := by
    obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
    obtain ⟨he, heA⟩ := mem_wallLink.1 he
    obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
    obtain ⟨-, hat, hch⟩ := mem_chainLink.1 ht
    exact ⟨not_not.1 fun h => heA v hve ⟨face_mem v, h⟩, fun h => hat (h ▸ het hve),
      hch a (Finset.mem_insert_self a t) v (Finset.mem_insert_of_mem (het hve))⟩
  have hstep {x y : Side P.faces} (hx : C x) (hy : C y) (hxy : x ≤ y ∨ y ≤ x) :
      Relation.ReflTransGen r x y := by
    by_cases h : x = y
    · exact h ▸ .refl
    · exact .single (pair_mem_wallLink hP hA ha hx.1 hy.1 hx.2.1 hy.2.1 h hx.2.2 hy.2.2 hxy)
  replace hv := hC hv
  replace hw := hC hw
  have h3 := hA.card_le_three _ ha
  have hne {x : Side P.faces} (h : x.face.card ≠ a.face.card) : x ≠ a := fun e => h (e ▸ rfl)
  have hlt {x : Side P.faces} (hx : C x) (h : x ≤ a) : x.face.card < a.face.card :=
    Finset.card_lt_card (h.1.ssubset_of_ne fun e => hx.2.1 (eq_of_face_eq e))
  have hgt {x : Side P.faces} (hx : C x) (h : a ≤ x) : a.face.card < x.face.card :=
    Finset.card_lt_card (h.1.ssubset_of_ne fun e => hx.2.1 (eq_of_face_eq e).symm)
  have hex {s : Finset ℕ} (hs : s ⊆ a.face) (hne : s.Nonempty) : ∃ x : Side P.faces, x.face = s ∧
      x.face ∈ A ∧ x ≤ a := by
    have hsA := hA.mem_of_subset _ ha s hs hne
    obtain ⟨x, rfl⟩ := exists_face_eq (hA.subset_faces hsA)
    exact ⟨x, rfl, hsA, face_subset_iff.2 hs⟩
  have hpos := a.face_nonempty.card_pos
  obtain h1 | h1 | h1 : a.face.card = 1 ∨ a.face.card = 2 ∨ a.face.card = 3 := by omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    have hedge {v : Side P.faces} (hv : C v) : ∃ q ≠ p, ∃ x : Side P.faces, x.face = {p, q} ∧
        C x ∧ x ≤ v := by
      have hav : a ≤ v := hv.2.2.resolve_right fun h => by
        have := hlt hv h
        have := v.face_nonempty.card_pos
        omega
      obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (h1 ▸ hgt hv hav) p
      have hpv : p ∈ v.face := hav.1 (hp ▸ Finset.mem_singleton_self p)
      have hs : {p, q} ⊆ v.face := Finset.insert_subset hpv (Finset.singleton_subset_iff.2 hq)
      have hsA := hA.mem_of_subset _ hv.1 _ hs (Finset.insert_nonempty p {q})
      obtain ⟨x, hx⟩ := exists_face_eq (hA.subset_faces hsA)
      exact ⟨q, hqp, x, hx, ⟨hx ▸ hsA, hne (by rw [hx, h1, Finset.card_pair hqp.symm]; norm_num),
        .inl (face_subset_iff.2 (by rw [hp, hx]; simp))⟩, face_subset_iff.2 (hx ▸ hs)⟩
    obtain ⟨q, hqp, x, hx, hxC, hxv⟩ := hedge hv
    obtain ⟨q', hqp', x', hx', hxC', hxv'⟩ := hedge hw
    refine (hstep hv hxC (.inr hxv)).trans (.trans ?_ (hstep hxC' hw (.inl hxv')))
    have hpq := hA.connected p q q' (hx ▸ hxC.1) (hx' ▸ hxC'.1) hqp hqp'
    clear hxv hxv'
    induction hpq generalizing x' with
    | refl => exact eq_of_face_eq (hx.trans hx'.symm) ▸ .refl
    | @tail y z _ hyz ih =>
      obtain ⟨hyp, hzp, hA'⟩ := hyz
      have hyA := hA.mem_of_subset _ hA' {p, y} (by simp [Finset.insert_subset_iff]) (by simp)
      obtain ⟨b, hb⟩ := exists_face_eq (hA.subset_faces hyA)
      obtain ⟨c, hc⟩ := exists_face_eq (hA.subset_faces hA')
      have hbC : C b := ⟨hb ▸ hyA, hne (by rw [hb, h1, Finset.card_pair hyp.symm]; norm_num),
        .inl (face_subset_iff.2 (by rw [hp, hb]; simp))⟩
      have hcC : C c := ⟨hc ▸ hA', fun e => hyp (Finset.mem_singleton.1
        (by rw [← hp, ← e, hc]; simp)), .inl (face_subset_iff.2 (by rw [hp, hc]; simp))⟩
      refine (ih hyp b hb hbC).trans ((hstep hbC hcC (.inl (face_subset_iff.2 ?_))).trans
        (hstep hcC hxC' (.inr (face_subset_iff.2 ?_))))
      · rw [hb, hc]
        simp [Finset.insert_subset_iff]
      · rw [hx', hc]
        simp [Finset.insert_subset_iff]
  · have hup {v w : Side P.faces} (hv : C v) (hw : C w) (hva : v ≤ a) (hwa : w ≤ a) :
        Relation.ReflTransGen r v w := by
      obtain ⟨τ, hτ, haτ, hτ3⟩ := hA.exists_triangle _ ha
      obtain ⟨x, rfl⟩ := exists_face_eq (hA.subset_faces hτ)
      have hax : a ≤ x := face_subset_iff.2 haτ
      have hxC : C x := ⟨hτ, hne (by omega), .inl hax⟩
      exact (hstep hv hxC (.inl (hva.trans hax))).trans (hstep hxC hw (.inr (hwa.trans hax)))
    have hdown {v w : Side P.faces} (hv : C v) (hw : C w) (hva : a ≤ v) (hwa : a ≤ w) :
        Relation.ReflTransGen r v w := by
      obtain ⟨p, hp⟩ := a.face_nonempty
      obtain ⟨x, hx, hxA, hxa⟩ := hex (Finset.singleton_subset_iff.2 hp)
        (Finset.singleton_nonempty p)
      have hxC : C x := ⟨hxA, hne (by rw [hx, h1]; simp), .inr hxa⟩
      exact (hstep hv hxC (.inr (hxa.trans hva))).trans (hstep hxC hw (.inl (hxa.trans hwa)))
    rcases hv.2.2 with hva | hva <;> rcases hw.2.2 with hwa | hwa
    exacts [hdown hv hw hva hwa, hstep hv hw (.inr (hwa.trans hva)),
      hstep hv hw (.inl (hva.trans hwa)), hup hv hw hva hwa]
  · have hva : v ≤ a := hv.2.2.resolve_left fun h => by
      have := hgt hv h
      have := hA.card_le_three _ hv.1
      omega
    have hwa : w ≤ a := hw.2.2.resolve_left fun h => by
      have := hgt hw h
      have := hA.card_le_three _ hw.1
      omega
    obtain ⟨p, hp⟩ := v.face_nonempty
    obtain ⟨q, hq⟩ := w.face_nonempty
    obtain ⟨x, hx, hxA, hxa⟩ := hex (Finset.singleton_subset_iff.2 (hva.1 hp))
      (Finset.singleton_nonempty p)
    obtain ⟨y, hy, hyA, hya⟩ := hex (Finset.singleton_subset_iff.2 (hwa.1 hq))
      (Finset.singleton_nonempty q)
    obtain ⟨z, hz, hzA, hza⟩ := hex (Finset.insert_subset (hva.1 hp)
      (Finset.singleton_subset_iff.2 (hwa.1 hq))) (Finset.insert_nonempty p {q})
    have hxC : C x := ⟨hxA, hne (by rw [hx, h1]; simp), .inr hxa⟩
    have hyC : C y := ⟨hyA, hne (by rw [hy, h1]; simp), .inr hya⟩
    have hzC : C z := ⟨hzA, hne (by rw [hz, h1]; exact (Finset.card_le_two.trans_lt (by simp)).ne),
      .inr hza⟩
    refine (hstep hv hxC (.inr (face_subset_iff.2 ?_))).trans
      ((hstep hxC hzC (.inl (face_subset_iff.2 ?_))).trans
        ((hstep hzC hyC (.inr (face_subset_iff.2 ?_))).trans
          (hstep hyC hw (.inl (face_subset_iff.2 ?_)))))
    · rwa [hx, Finset.singleton_subset_iff]
    · rw [hx, hz]
      simp
    · rw [hy, hz]
      simp
    · rwa [hy, Finset.singleton_subset_iff]

variable (hint : ∀ x : P.Space, P.support x.1 ∉ A →
  ∃ e : OpenPartialHomeomorph P.Space (EuclideanSpace ℝ (Fin 3)), x ∈ e.source)
include hint

/-- Outside a subcomplex that contains the boundary there is no boundary. -/
theorem degree_chainLink_eq_two (hA : P.IsSurfaceComplex A) {e : Finset (Side P.faces)}
    (he : e ∈ edges (chainLink a)) {m : Side P.faces} (hm : m ∈ insert a e) (hmA : m.face ∉ A) :
    degree (chainLink a) e = 2 := by
  have hO := isChainManifold hP
  refine degree_eq_two (hO.isSurface a).1.degree_le (Finset.mem_sdiff.2 ⟨he, fun hb => ?_⟩)
  obtain ⟨hec, t, ht, het⟩ := mem_edges.1 he
  obtain ⟨-, hat, hch⟩ := mem_chainLink.1 ht
  have hX : IsPLManifoldSet 3 (cutSpace P.faces) := by
    rw [← space_chainComplex_side]
    exact hO.isPLManifoldSet
  -- the barycentre of the triangle
  let y : Side P.faces → ℝ := fun b => if b ∈ insert a e then 3⁻¹ else 0
  have hye (b : Side P.faces) (hb : y b ≠ 0) : b ∈ insert a e := by
    by_contra h
    exact hb (if_neg h)
  have hy : y ∈ cutSpace P.faces := mem_cutSpace.2 ⟨fun b => by
    dsimp only [y]
    split_ifs <;> norm_num, by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_insert_of_notMem
      fun h => hat (het h), hec]
    norm_num, fun b b' hb hb' => hch b (Finset.insert_subset_insert a het (hye b hb)) b'
      (Finset.insert_subset_insert a het (hye b' hb'))⟩
  have hyb := (mem_plBoundary_iff_mem_manifoldBoundary hX ⟨y, hy⟩).1
    ((mem_plBoundary_cutSpace hX hy).2 ⟨a, e, hb, hye⟩)
  obtain ⟨b, hb⟩ := exists_isTop hy
  refine (OpenPartialHomeomorph.mem_manifoldBoundary_iff
    (isHomeomorph_uncut (P := P)).homeomorph.toOpenPartialHomeomorph (mem_univ _)).1 hyb
    (hint (uncut subset_rfl ⟨y, hy⟩) ?_)
  rw [support_uncut subset_rfl hb]
  have hmb : m ≤ b := hb.2 m ((if_pos hm).trans_ne (by norm_num))
  exact fun h => hmA (hA.mem_of_subset _ h _ hmb.1 m.face_nonempty)

/-- The complement of a surface complex. -/
theorem isCutSet (hA : P.IsSurfaceComplex A) : IsCutSet (outside P A) := by
  have hnot {x : Side P.faces} (hx : x ∉ outside P A) : x.face ∈ A :=
    not_not.1 fun h => hx ⟨face_mem x, h⟩
  refine ⟨fun a t ht => ?_, fun a e he ⟨m, hm, hmA⟩ => degree_chainLink_eq_two hP hint hA he hm
    hmA.2, fun a c hac hc hcA => exists_mem_wallLink hP hA hac hc fun x hx => hnot (hcA x hx),
    fun a ha v hv w hw => reflTransGen_wallLink hP hA (hnot ha) hv hw⟩
  obtain ⟨w, hw, hw4⟩ := Finset.mem_image.1
    ((image_card_face ht).symm ▸ Finset.mem_Icc.2 ⟨by norm_num, le_rfl⟩ : 4 ∈ _)
  exact ⟨w, hw, face_mem w, fun h => absurd (hA.card_le_three _ h) (by omega)⟩

omit hP hint [Fintype (Side P.faces)] [DecidableEq (Side P.faces)] in
/-- The sides outside a subcomplex cut the ordered set of the simplices open. -/
theorem isOrderCut (hA : P.IsSurfaceComplex A) : IsOrderCut (outside P A)
    (Side.toFace (fun _ ht _ hs hne => P.isSome_of_subset ht hs hne) sdiff_subset :
      Side (P.faces \ A) → Side P.faces) :=
  Side.isOrderCut_toFace _ _ fun s hs t ht hst =>
    ⟨ht, fun h => hs.2 (hA.mem_of_subset t h s hst (nonempty_of_mem_faces hs.1))⟩

variable [Fintype (Side (P.faces \ A))]

omit [Fintype (Side P.faces)] [DecidableEq (Side P.faces)] in
/-- **A three-manifold cut open along a surface is a three-manifold.** -/
theorem isPLManifoldSet_cutSpace (hA : P.IsSurfaceComplex A) :
    IsPLManifoldSet 3 (cutSpace (P.faces \ A)) := by
  classical
  have : Finite P.faces := P.finite_faces
  have := Fintype.ofFinite (Side P.faces)
  rw [← space_chainComplex_side]
  exact ((isOrderCut hA).isChainManifold (isChainManifold hP)
    (isCutSet hP hint hA)).isPLManifoldSet

omit [Fintype (Side P.faces)] [DecidableEq (Side P.faces)] in
/-- The boundary of a three-manifold cut open along a surface lies over the surface. -/
theorem mem_plBoundary_cutSpace_iff (hA : P.IsSurfaceComplex A) (y : cutSpace (P.faces \ A)) :
    y.1 ∈ plBoundary 3 (cutSpace (P.faces \ A)) ↔ P.support (uncut sdiff_subset y).1 ∈ A := by
  classical
  have : Finite P.faces := P.finite_faces
  have := Fintype.ofFinite (Side P.faces)
  have hO := isChainManifold hP
  have hR := isCutSet hP hint hA
  have hnot {a : Side (P.faces \ A)} : a.face ∈ A ↔ Side.toFace (K := P.faces)
      (fun _ ht _ hs hne => P.isSome_of_subset ht hs hne) sdiff_subset a ∉ outside P A :=
    ⟨fun h h' => h'.2 h, fun h => not_not.1 fun h' => h ⟨face_mem _, h'⟩⟩
  obtain ⟨a, ha⟩ := exists_isTop y.2
  rw [mem_plBoundary_cutSpace (isPLManifoldSet_cutSpace hP hint hA) y.2, support_uncut _ ha]
  constructor
  · rintro ⟨b, e, he, hye⟩
    obtain ⟨he, hd⟩ := mem_boundary.1 he
    exact hnot.2 (((isOrderCut hA).degree_eq_one_iff hO hR he).1 hd a (hye a ha.1))
  · intro haA
    have hins : insert a ((Finset.univ.filter fun b => y.1 b ≠ 0).erase a) =
        Finset.univ.filter fun b => y.1 b ≠ 0 := Finset.insert_erase (by simpa using ha.1)
    obtain ⟨e, he, hce⟩ := (isOrderCut hA).exists_mem_boundary hO hR
      (Finset.notMem_erase a (Finset.univ.filter fun b => y.1 b ≠ 0)) (by
        rw [hins]
        exact fun b hb c hc => (mem_cutSpace.1 y.2).2.2 b c (by simpa using hb) (by simpa using hc))
      (by
        rw [hins]
        exact fun b hb => hnot.1 (hA.mem_of_subset _ haA _ (ha.2 b (by simpa using hb)).1
          b.face_nonempty))
    refine ⟨a, e, he, fun b hb => ?_⟩
    refine Finset.insert_subset_insert a hce ?_
    rw [hins]
    simpa using hb

end DefectTQFT.StratifiedComplex

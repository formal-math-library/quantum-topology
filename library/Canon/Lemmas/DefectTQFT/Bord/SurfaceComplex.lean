/-
Complexes of surfaces in decorated bordisms of dimension three.
-/
import Canon.Lemmas.DefectTQFT.Bord.Barycentric
import Canon.Lemmas.DefectTQFT.Bord.ConnectedLinks
import Canon.Lemmas.DefectTQFT.Bord.SmallStars
import Canon.Lemmas.DefectTQFT.Bord.TopIso
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.DecoratedFacets
import Canon.Lemmas.FurtherTheory.PointDefects.SubdividedPieces

/-!
# Complexes of surfaces in bordisms

A decorated bordism of dimension three can be cut open along surfaces with connected links.  They
contain the walls and the ends, and are otherwise as close as one likes to the points, the lines
without walls, the ends and the vertices: in the barycentric subdivision of a fine subdivision they
consist of the chains of simplices in the walls, and of the chains of at most three simplices with
a common vertex near those places.

## Main results

* `DefectTQFT.DefectBordism.isLinked_link`: the links in a bordism are connected.
* `DefectTQFT.DefectBordism.exists_stars_subset`: subdivisions of a bordism with small stars.
* `DefectTQFT.DefectBordism.exists_isSurfaceComplex`: the surfaces.
-/

open Finset Topology

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- The points of a subcomplex are closed. -/
theorem isClosed_support_mem {T : Set (Finset ℕ)} (hT : ∀ s ∈ T, ∀ t ⊆ s, t.Nonempty → t ∈ T) :
    IsClosed {x : P.Space | P.support x.1 ∈ T} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  filter_upwards [eventually_support_subset x] with z hz h
  exact hx (hT _ h _ hz (nonempty_of_mem_faces x.2.2.2.1))

/-- A point lies in the closure of a stratum exactly if the stratum has a simplex around it. -/
theorem mem_closure_labelAt_iff {x : P.Space} {z : Σ i, L i} :
    x ∈ closure {y | P.labelAt y = some z} ↔ ∃ t, P.support x.1 ⊆ t ∧ P.label t = some z := by
  constructor
  · intro h
    obtain ⟨y, hy, hyz⟩ := mem_closure_iff_nhds.1 h _ (eventually_support_subset x)
    exact ⟨_, hy, hyz⟩
  · rintro ⟨t, ht, htz⟩
    have htf : t ∈ P.faces := mem_faces.2 (htz ▸ rfl)
    obtain ⟨y, hy⟩ := exists_support_eq htf
    obtain ⟨γ, hγ⟩ := exists_segment htf ht hy.subset
    have h0 : γ 0 = x := Subtype.ext (by simp [hγ])
    have hsub : γ '' Set.Ioc 0 1 ⊆ {y | P.labelAt y = some z} := by
      rintro _ ⟨τ, hτ, rfl⟩
      rw [Set.mem_ofPred_eq, labelAt]
      rcases hτ.2.eq_or_lt with rfl | h1
      · rw [show (γ 1).1 = y.1 by simp [hγ], hy, htz]
      · rw [support_segment hτ.1 h1 (hγ τ), hy, union_eq_right.2 ht, htz]
    rw [← h0]
    refine closure_mono hsub (image_closure_subset_closure_image γ.continuous
      (Set.mem_image_of_mem γ ?_))
    rw [closure_Ioc (by simp)]
    simp

/-- An isomorphism keeps the strata around a point. -/
theorem Iso.exists_label_eq_at (e : Iso P Q) {x : P.Space} {t : Finset ℕ} {z : Σ i, L i}
    (ht : Q.support (e.toHomeomorph x).1 ⊆ t) (htz : Q.label t = some z) :
    ∃ s, P.support x.1 ⊆ s ∧ P.label s = some z := by
  rw [← mem_closure_labelAt_iff]
  have h := mem_closure_labelAt_iff.2 ⟨t, ht, htz⟩
  rw [← Set.mem_preimage, e.toHomeomorph.preimage_closure] at h
  refine closure_mono (fun y hy => ?_) h
  exact (e.labelAt_eq y).symm.trans hy

/-- The points of the faces of the simplex of a point lie in its component. -/
theorem mem_connectedComponent_of_subset {x y : P.Space} (h : P.support y.1 ⊆ P.support x.1) :
    y ∈ connectedComponent x := by
  obtain ⟨γ, hγ⟩ := exists_segment x.2.2.2.1 subset_rfl h
  exact (isPreconnected_range γ.continuous).subset_connectedComponent
    ⟨0, Subtype.ext (by simp [hγ])⟩ ⟨1, Subtype.ext (by simp [hγ])⟩

end StratifiedComplex

namespace DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- In a bordism of dimension at least two the links are connected. -/
theorem isLinked_link (W : DefectBordism M N) (hn : 2 ≤ n) {a : ℕ} (ha : a ∈ W.complex.vertices) :
    IsLinked (W.complex.link a).faces := by
  have hend : ∀ (E : DefectObj D) (m : ℕ → ℕ) (κ : ℤˣ), (∀ v ∈ E.complex.vertices,
      EquivalentRel (E.complex.link v).faces (W.complex.link (m v), m)
        (E.complex.endCone v κ, (· + 1))) → a ∈ m '' E.complex.vertices →
      IsLinked (W.complex.link a).faces := by
    rintro E m κ h ⟨v, hv, rfl⟩
    obtain ⟨e, -⟩ := h v hv
    rw [← upTo_eq_faces]
    exact IsLinked.of_iso (upTo_eq_faces ▸ isLinked_endCone hv
      (nonempty_link (E.isModelled v hv) (by omega))) (W.frontier.link _) e
  by_cases hi : a ∈ W.inMap '' M.complex.vertices
  · exact hend M _ _ W.cone_in hi
  by_cases ho : a ∈ W.outMap '' N.complex.vertices
  · exact hend N _ _ W.cone_out ho
  exact StratifiedComplex.isLinked_link (W.isModelled a ha hi ho) W.frontier (by omega)

/-- After a subdivision of a bordism the stars of the simplices that meet a closed set lie in a
given neighbourhood. -/
theorem exists_stars_subset (W : DefectBordism M N) {F O : Set W.complex.Space} (hF : IsClosed F)
    (hO : IsOpen O) (hFO : F ⊆ O) :
    ∃ (M' N' : DefectObj D) (V : DefectBordism M' N') (e : Iso V.complex W.complex),
      (∀ a ∈ V.endVertices, ∀ x, V.complex.support x.1 = {a} → e.toHomeomorph x ∈ W.ends) ∧
      (∀ x, (V.complex.support x.1).card ≤ (W.complex.support (e.toHomeomorph x).1).card) ∧
      ∀ x y, e.toHomeomorph x ∈ F → (V.complex.support x.1 ∩ V.complex.support y.1).Nonempty →
        e.toHomeomorph y ∈ O := by
  obtain ⟨A, g, C, hC, hst⟩ := StratifiedComplex.exists_stars_subset hF hO hFO
  obtain ⟨e, he⟩ := FurtherTheory.PointDefects.exists_iso_of_isLinearChart hC
  obtain rfl : e.toHomeomorph = C := Homeomorph.ext he
  obtain ⟨M', N', V, a, b, rfl, -, hi, ho⟩ := FurtherTheory.exists_isSubdivision W hC
  refine ⟨M', N', V, e, ?_, fun x => ?_, hst⟩
  · have key : ∀ {E' E : DefectObj D} {m m' : ℕ → ℕ} {f : E'.complex.Space → E.complex.Space},
        FurtherTheory.RTDefect.Marks E'.complex V.complex m →
        FurtherTheory.RTDefect.Marks E.complex W.complex m' →
        FurtherTheory.RTDefect.IsAlong e m m' f → ∀ v ∈ E'.complex.vertices, ∀ x,
          V.complex.support x.1 = {m v} →
            ∃ s ∈ E.complex.faces, W.complex.support (e.toHomeomorph x).1 = s.image m' :=
      fun {E' E m m' f} hm hm' hf v hv x hx => by
        obtain ⟨y, hy⟩ := exists_support_eq hv
        obtain ⟨z, hz⟩ := hm.exists_point y
        obtain rfl : x = z := by
          have hz' := FurtherTheory.support_of_marks hm hz
          rw [hy, image_singleton] at hz'
          exact Subtype.ext ((eq_single_of_support_subset_singleton x hx.subset).trans
            (eq_single_of_support_subset_singleton z hz'.subset).symm)
        exact ⟨_, (f y).2.2.2.1, FurtherTheory.support_of_marks hm' (hf y x hz)⟩
    rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) x hx
    · exact .inl (key (FurtherTheory.RTDefect.marks_in V.hasEnds)
        (FurtherTheory.RTDefect.marks_in W.hasEnds) hi v hv x hx)
    · exact .inr (key (FurtherTheory.RTDefect.marks_out V.hasEnds)
        (FurtherTheory.RTDefect.marks_out W.hasEnds) ho v hv x hx)
  · rw [hC.support_apply]
    exact hC.card_le_imageSimplex x.2.2.2.1

/-- **A complex of surfaces with connected links**: let the open set `O` contain the points, the
bare lines, the ends and the vertices of a bordism of dimension three.  After a subdivision there is
a complex of surfaces that contains the ends and the walls, and otherwise only points of `O`. -/
theorem exists_isSurfaceComplex {D : DefectData.{u} 3} {M N : DefectObj D} (W : DefectBordism M N)
    {O : Set W.complex.Space} (hO : IsOpen O) (hbare : W.complex.bare ⊆ O) (hE : W.ends ⊆ O)
    (hv : ∀ x : W.complex.Space, (W.complex.support x.1).card = 1 → x ∈ O) :
    ∃ (P : StratifiedComplex D.Label 0) (e : Iso P W.complex) (A : Set (Finset ℕ)),
      P.IsSurfaceComplex A ∧
      (∀ x, e.toHomeomorph x ∈ W.complex.walls ∪ W.ends → P.support x.1 ∈ A) ∧
      (∀ s ∈ A, (∀ x : P.Space, P.support x.1 ⊆ s → e.toHomeomorph x ∈ W.complex.walls) ∨
        ∀ x : P.Space, P.support x.1 ⊆ s → e.toHomeomorph x ∈ O) ∧
      ∀ f ∈ P.faces, f.card = 3 → f ∉ A → P.HasTwoCofaces f := by
  -- points, bare lines, ends and vertices form a closed set
  let T : Set (Finset ℕ) := {s | (∃ y, W.complex.label s = some y ∧ ((y.1 : ℕ) = 0 ∨
      (y.1 : ℕ) = 1 ∧ ∀ t z, s ⊆ t → W.complex.label t = some z → (z.1 : ℕ) ≠ 2)) ∨
    ((∃ r ∈ M.complex.faces, s = r.image W.inMap) ∨ ∃ r ∈ N.complex.faces, s = r.image W.outMap) ∨
    s.card = 1}
  have hT : ∀ s ∈ T, ∀ t ⊆ s, t.Nonempty → t ∈ T := by
    intro s hs t hts ht
    have hts' := card_le_card hts
    have ht0 := ht.card_pos
    rcases hs with ⟨y, hy, h⟩ | (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | hs
    · have hsc := W.complex.card_le hy
      by_cases hc : t.card = s.card
      · rw [eq_of_subset_of_card_le hts hc.ge]
        exact .inl ⟨y, hy, h⟩
      · exact .inr (.inr (by omega))
    · obtain ⟨r', hr', rfl⟩ := subset_image_iff.1 hts
      exact .inr (.inl (.inl ⟨r', M.complex.isSome_of_subset hr hr' (image_nonempty.1 ht), rfl⟩))
    · obtain ⟨r', hr', rfl⟩ := subset_image_iff.1 hts
      exact .inr (.inl (.inr ⟨r', N.complex.isSome_of_subset hr hr' (image_nonempty.1 ht), rfl⟩))
    · exact .inr (.inr (by omega))
  set F : Set W.complex.Space := {x | W.complex.support x.1 ∈ T} with hFdef
  have hbF : W.complex.bare ⊆ F := fun x hx => .inl hx
  have hEF : W.ends ⊆ F := fun x hx => .inr (.inl hx)
  have hFO : F ⊆ O := by
    rintro x (hx | hx | hx)
    exacts [hbare hx, hE hx, hv x hx]
  obtain ⟨M', N', V, e, hend, hcard, hst⟩ := W.exists_stars_subset (isClosed_support_mem hT) hO hFO
  -- the vertices with their stars in `O`
  let Z : Set ℕ := {a | ∀ y : V.complex.Space, a ∈ V.complex.support y.1 → e.toHomeomorph y ∈ O}
  have hZ : ∀ x, e.toHomeomorph x ∈ F → ∀ a ∈ V.complex.support x.1, a ∈ Z := fun x hx a ha y hy =>
    hst x y hx ⟨a, mem_inter.2 ⟨ha, hy⟩⟩
  classical
  let X : ℕ → Set (Finset ℕ) := fun a => V.complex.upTo (if a ∈ Z then 3 else 2)
  have hXZ : ∀ a ∈ Z, X a = V.complex.faces := fun a ha => by
    simp only [X, if_pos ha]
    exact upTo_eq_faces
  have hXle : ∀ a, V.complex.upTo 2 ⊆ X a := fun a s ⟨x, hx, hx2⟩ => ⟨x, hx, by split_ifs <;> omega⟩
  have hlink : ∀ a, {a} ∈ X a → IsLinked (linkAt (X a) a) := by
    intro a ha
    have haf : {a} ∈ V.complex.faces := upTo_subset_faces ha
    simp only [X, linkAt_upTo] at ha ⊢
    by_cases haZ : a ∈ Z
    · rw [if_pos haZ, upTo_eq_faces]
      exact V.isLinked_link (by norm_num) haf
    rw [if_neg haZ] at ha ⊢
    obtain ⟨p, hp⟩ := exists_support_eq haf
    have hpF : e.toHomeomorph p ∉ F := fun h => haZ (hZ p h a (hp ▸ mem_singleton_self a))
    have haE : a ∉ V.endVertices := fun h => hpF (hEF (hend a h p hp))
    obtain ⟨x, hx, hx2⟩ := ha
    have hpx : W.complex.labelAt (e.toHomeomorph p) = some x := by
      rw [e.labelAt_eq, labelAt, hp, hx]
    refine isLinked_link_upTo (V.isModelled a haf (fun h => haE (.inl h)) fun h => haE (.inr h))
      V.frontier hx (Nat.pos_of_ne_zero fun h => hpF (hbF ⟨x, hpx, .inl h⟩)) hx2 fun h1 => ?_
    obtain ⟨t, z, ht, htz, hz⟩ : ∃ t z, W.complex.support (e.toHomeomorph p).1 ⊆ t ∧
        W.complex.label t = some z ∧ (z.1 : ℕ) = 2 := by
      by_contra! h
      exact hpF (hbF ⟨x, hpx, .inr ⟨h1, h⟩⟩)
    obtain ⟨s, hs, hsz⟩ := e.exists_label_eq_at ht htz
    refine ⟨s, ⟨z, hsz, hz.le⟩, hs (hp ▸ mem_singleton_self a), fun h => ?_⟩
    rw [hsz, Option.some_inj] at h
    rw [h] at hz
    omega
  have hdown : ∀ a, ∀ s ∈ X a, ∀ t ⊆ s, t.Nonempty → t ∈ X a := fun a s hs t hts ht =>
    V.frontier.mem_upTo hs hts ht
  have hnest : ∀ a b, X a ⊆ X b ∨ X b ⊆ X a := fun a b => by
    by_cases ha : a ∈ Z
    · exact .inr (hXZ a ha ▸ upTo_subset_faces)
    · refine .inl (.trans (Eq.subset ?_) (hXle b))
      simp only [X, if_neg ha]
  obtain ⟨R, σ, f, hσ, hR, hf⟩ := V.complex.exists_barycentricIso
  have hI : ∀ a, ∀ s ∈ X a, ∃ i ∈ R.vertices, σ i = s := fun a s hs =>
    hσ.surjOn (upTo_subset_faces hs)
  have hsub : ∀ x : R.Space, ∀ i ∈ R.support x.1,
      σ i ⊆ V.complex.support (f.toHomeomorph x).1 := fun x i hi => by
    obtain ⟨j, -, hj, hle⟩ := hf x
    exact hj ▸ hle i hi
  have hsF : ∀ x : R.Space, e.toHomeomorph (f.toHomeomorph x) ∈ F →
      ∀ i ∈ R.support x.1, ∀ a ∈ σ i, σ i ∈ X a := fun x hx i hi a ha => by
    rw [hXZ a (hZ _ hx a (hsub x i hi ha))]
    exact hσ.mapsTo (mem_vertices_of_mem x.2.2.2.1 hi)
  have hwall : ∀ x : V.complex.Space, e.toHomeomorph x ∈ W.complex.walls ↔
      V.complex.support x.1 ∈ V.complex.upTo 2 := fun x => by
    have hlab := e.labelAt_eq x
    refine exists_congr fun y => ?_
    rw [hlab, labelAt]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h h' => ?_⟩
    · have := Fin.val_lt_last h
      omega
    · rw [h', Fin.val_last] at h
      omega
  have hmem : ∀ x : R.Space, e.toHomeomorph (f.toHomeomorph x) ∈ W.complex.walls ∪ W.ends →
      R.support x.1 ∈ surfaceChains R.vertices σ X := fun x hx => by
    obtain ⟨hne, hsI, hch⟩ := (hR _).1 x.2.2.2.1
    have hc : (V.complex.support (f.toHomeomorph x).1).card ≤ 3 := by
      rcases hx with hx | hx
      · obtain ⟨y, hy, hy2⟩ := (hwall _).1 hx
        have := V.complex.card_le hy
        omega
      · refine (hcard _).trans ?_
        rcases hx with ⟨r, hr, h⟩ | ⟨r, hr, h⟩ <;> rw [h] <;> refine card_image_le.trans ?_ <;>
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hr)
        · have := M.complex.card_le hy
          have := y.1.is_le
          omega
        · have := N.complex.card_le hy
          have := y.1.is_le
          omega
    refine mem_surfaceChains_of_forall hσ.injOn hne hsI hch
      (fun i hi => nonempty_of_mem_faces (hσ.mapsTo (hsI i hi)))
      (fun i hi => (card_le_card (hsub x i hi)).trans hc) ?_
    rcases hx with hx | hx
    · exact fun i hi a ha => hXle a (V.frontier.mem_upTo ((hwall _).1 hx) (hsub x i hi) ⟨a, ha⟩)
    · exact hsF x (hEF hx)
  refine ⟨R, f.trans e, surfaceChains R.vertices σ X,
    ⟨fun s hs => (hR s).2 ⟨hs.1, hs.2.1, hs.2.2.1⟩,
      fun s hs t hts ht => mem_surfaceChains_of_subset hs hts ht,
      fun s hs => exists_card_eq_three hσ.injOn hI hdown hlink hs, fun s hs => hs.2.2.2.1,
      fun v a b ha hb hav hbv =>
        reflTransGen_linkStep hσ.injOn hI hdown hlink hnest hav hbv ha hb,
      fun x => ?_⟩, hmem, fun s hs => ?_, fun s hs hs3 hsA => ?_⟩
  · let h := f.toHomeomorph.trans e.toHomeomorph
    obtain ⟨v, hvx⟩ := nonempty_of_mem_faces (h x).2.2.2.1
    obtain ⟨p, hp⟩ := exists_support_eq (mem_vertices_of_mem (h x).2.2.2.1 hvx)
    have hpF : h (h.symm p) ∈ F := by
      rw [h.apply_symm_apply]
      exact .inr (.inr (hp ▸ card_singleton v))
    have hpx : h.symm p ∈ connectedComponent x := by
      have := h.symm.continuous.image_connectedComponent_subset (h x) (Set.mem_image_of_mem _
        (mem_connectedComponent_of_subset (hp ▸ singleton_subset_iff.2 hvx)))
      rwa [h.symm_apply_apply] at this
    obtain ⟨i, hi⟩ := nonempty_of_mem_faces (h.symm p).2.2.2.1
    have hiR := mem_vertices_of_mem (h.symm p).2.2.2.1 hi
    obtain ⟨y, hy⟩ := exists_support_eq hiR
    obtain ⟨a, ha⟩ := nonempty_of_mem_faces (hσ.mapsTo hiR)
    refine ⟨y, connectedComponent_eq hpx ▸ mem_connectedComponent_of_subset
      (hy ▸ singleton_subset_iff.2 hi), ?_⟩
    rw [hy]
    exact ⟨singleton_nonempty i, by simpa using hiR, by simp, by simp, a,
      by simpa using ⟨ha, hsF _ hpF i hi a ha⟩⟩
  · obtain ⟨-, -, -, -, a, ha⟩ := hs
    by_cases haZ : a ∈ Z
    · refine .inr fun x hx => ?_
      obtain ⟨i, hi⟩ := nonempty_of_mem_faces x.2.2.2.1
      exact haZ _ (hsub x i hi (ha i (hx hi)).1)
    · refine .inl fun x hx => (hwall _).2 ?_
      obtain ⟨i, hi, hxi, -⟩ := hf x
      have := (ha i (hx hi)).2
      simp only [X, if_neg haZ] at this
      exact hxi ▸ this
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hs)
    have hz3 : s.card = z.1 := by
      have h1 := R.card_le hz
      have h2 := z.1.is_le
      by_contra h
      obtain ⟨x, hx⟩ := exists_support_eq hs
      refine hsA (hx ▸ hmem x (.inl ⟨z, ?_, fun h' => h ?_⟩))
      · rw [← hz, ← hx]
        exact (f.trans e).labelAt_eq x
      · rw [h', hs3]
        rfl
    obtain ⟨a, ha, ⟨-, h⟩ | ⟨hc, h⟩⟩ := (f.trans e).exists_cofaces hz hz3
    · exact h
    · have hl := (f.trans e).labelAt_eq a
      rw [labelAt, labelAt, ha, hz] at hl
      refine h.hasTwoCofaces ((Prebordism.isDecorated_toPrebordism W).hasFacets.exists_two _
        (fun hE => hsA (ha ▸ hmem a (.inr ?_))) z hl (hc.trans hz3))
      rcases hE with ⟨r, hr, h⟩ | ⟨r, hr, h⟩
      exacts [.inl ⟨r, hr, h.symm⟩, .inr ⟨r, hr, h.symm⟩]

end DefectBordism

end DefectTQFT

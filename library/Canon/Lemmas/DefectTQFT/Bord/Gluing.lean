/-
Gluing prebordisms: ends, congruence, associativity and absorption of a cylinder.
-/
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Bord.CylinderComp

/-!
# The laws of gluing

* `DefectTQFT.Prebordism.HasEnds`: the two ends are embedded and disjoint.
* `IsoRelEnds.refl`, `symm`, `trans`, `comp`: gluing respects isomorphism relative to the ends.
* `isoRelEnds_comp_assoc`: gluing is associative.
* `isoRelEnds_absorb`: a cylinder between two glued bordisms is absorbed.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P P' Q Q' : StratifiedComplex L c}
  {B : Set (Finset ℕ)} {f g : ℕ → ℕ}

/-- Coordinates on a marked simplex give a point. -/
theorem markPoint_mem_points {s : Finset ℕ} (hs : s.image f ∈ P.faces) (hf : Set.InjOn f s)
    {w : ℕ → ℝ} (h0 : ∀ v, 0 ≤ w v) (h1 : ∑ v ∈ s, w v = 1) : markPoint f s w ∈ P.points := by
  refine mem_points_of_mem_faces hs (fun p => sum_nonneg fun v _ => h0 v)
    (fun p hp => sum_eq_zero fun v hv => (hp (mem_image.2
      ⟨v, (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩)).elim) ?_
  rw [sum_image hf, ← h1]
  refine sum_congr rfl fun v hv => ?_
  rw [markPoint, show s.filter (f · = f v) = {v} by
    ext x
    simp only [mem_filter, mem_singleton]
    refine ⟨fun h => hf h.1 hv h.2, ?_⟩
    rintro rfl
    exact ⟨hv, rfl⟩, sum_singleton]

/-- The coordinates depend on the marking at the vertices only. -/
theorem markPoint_congr {s : Finset ℕ} (h : ∀ v ∈ s, f v = g v) (w : ℕ → ℝ) :
    markPoint f s w = markPoint g s w := by
  funext p
  exact sum_congr (filter_congr fun v hv => by rw [h v hv]) fun _ _ => rfl

/-- Markings that agree on the vertices fix the same simplices. -/
theorem Iso.Fixes.congr {e : Iso P Q} {f' g' : ℕ → ℕ} (h : e.Fixes B f g)
    (hf : ∀ s ∈ B, ∀ v ∈ s, f v = f' v) (hg : ∀ s ∈ B, ∀ v ∈ s, g v = g' v) :
    e.Fixes B f' g' := fun s hs w h0 h1 => by
  obtain ⟨x, hx, hx'⟩ := h s hs w h0 h1
  exact ⟨x, hx.trans (markPoint_congr (hf s hs) w), hx'.trans (markPoint_congr (hg s hs) w)⟩

/-- Complexes without common vertices have no common simplex. -/
theorem not_mem_faces_of_disjoint (h : Disjoint P.vertices Q.vertices) {s : Finset ℕ}
    (hP : s ∈ P.faces) : s ∉ Q.faces := fun hQ =>
  have ⟨v, hv⟩ := nonempty_of_mem_faces hP
  Set.disjoint_left.1 h (mem_vertices_of_mem hP hv) (mem_vertices_of_mem hQ hv)

namespace MeetAlong

/-- Disjoint complexes meet along nothing. -/
theorem of_disjoint (h : Disjoint P.vertices Q.vertices) : MeetAlong P Q B f where
  exists_image _ hP hQ := absurd hQ (not_mem_faces_of_disjoint h hP)
  label_eq _ hP hQ := absurd hQ (not_mem_faces_of_disjoint h hP)
  orient_eq _ hP hQ := absurd hQ.mem_faces (not_mem_faces_of_disjoint h hP.mem_faces)

/-- Enlarging the second complex away from the first. -/
theorem union_right_of_disjoint (h : MeetAlong P Q B f) (hd : Disjoint P.vertices Q'.vertices) :
    MeetAlong P (Q.union Q') B f := by
  have hs : ∀ s ∈ P.faces, s ∈ (Q.union Q').faces → s ∈ Q.faces := fun s hP hU =>
    ((faces_union Q Q').subset hU).resolve_right (not_mem_faces_of_disjoint hd hP)
  refine ⟨fun s hP hU => h.exists_image s hP (hs s hP hU), fun s hP hU => ?_, fun s hP hU => ?_⟩
  · rw [(Sub.union_left Q Q').label_eq s (hs s hP hU)]
    exact h.label_eq s hP (hs s hP hU)
  · have hQ := ((Sub.union_left Q Q').isTop_iff (hs s hP.mem_faces hU.mem_faces)).1 hU
    rw [(Sub.union_left Q Q').orient_eq s hQ]
    exact h.orient_eq s hP hQ

/-- Enlarging the first complex on the left away from the second. -/
theorem union_left_of_disjoint (h : MeetAlong P Q B f) (hd : Disjoint P'.vertices Q.vertices)
    (hl : ∀ s ∈ P'.faces, s ∈ P.faces → P'.label s = P.label s)
    (ho : ∀ s, P'.IsTop s → P.IsTop s → P'.orient s = P.orient s) :
    MeetAlong (P'.union P) Q B f := by
  have hs : ∀ s ∈ (P'.union P).faces, s ∈ Q.faces → s ∈ P.faces := fun s hU hQ =>
    ((faces_union P' P).subset hU).resolve_left fun h => not_mem_faces_of_disjoint hd h hQ
  have hsub := Sub.union_right hl ho
  refine ⟨fun s hU hQ => h.exists_image s (hs s hU hQ) hQ, fun s hU hQ => ?_, fun s hU hQ => ?_⟩
  · rw [hsub.label_eq s (hs s hU hQ)]
    exact h.label_eq s (hs s hU hQ) hQ
  · have hP := (hsub.isTop_iff (hs s hU.mem_faces hQ.mem_faces)).1 hU
    rw [hsub.orient_eq s hP]
    exact h.orient_eq s hP hQ

/-- Renaming keeps the meeting. -/
theorem map {r : ℕ → ℕ} (h : MeetAlong P Q B f) (hr : Set.InjOn r (P.vertices ∪ Q.vertices)) :
    MeetAlong (P.map r) (Q.map r) B (r ∘ f) := by
  have hP := hr.mono Set.subset_union_left
  have hQ := hr.mono Set.subset_union_right
  have key : ∀ t ∈ (P.map r).faces, t ∈ (Q.map r).faces →
      ∃ s, s ∈ P.faces ∧ s ∈ Q.faces ∧ s.image r = t := by
    intro t htP htQ
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map htP
    obtain ⟨s', hs', he⟩ := exists_of_mem_faces_map htQ
    refine ⟨s, hs, ?_, rfl⟩
    rwa [← coe_inj.1
      ((hr.image_eq_image_iff ((coe_subset_vertices hs').trans Set.subset_union_right)
      ((coe_subset_vertices hs).trans Set.subset_union_left)).1 (by
        rw [← coe_image, ← coe_image, he]))]
  refine ⟨fun t htP htQ => ?_, fun t htP htQ => ?_, fun t htP htQ => ?_⟩
  · obtain ⟨s, hsP, hsQ, rfl⟩ := key t htP htQ
    obtain ⟨u, hu, hus, hinj⟩ := h.exists_image s hsP hsQ
    refine ⟨u, hu, by rw [← image_image, hus], (hP.comp hinj fun v hv => ?_)⟩
    exact mem_vertices_of_mem hsP (hus ▸ mem_image_of_mem f hv)
  · obtain ⟨s, hsP, hsQ, rfl⟩ := key t htP htQ
    rw [label_map_image hP (subset_vertexFinset hsP), label_map_image hQ (subset_vertexFinset hsQ)]
    exact h.label_eq s hsP hsQ
  · obtain ⟨s, hsP, hsQ, rfl⟩ := key t htP.mem_faces htQ.mem_faces
    obtain ⟨s₁, hs₁, hs₁V, he₁, -, ho₁⟩ := exists_of_isTop_map hP htP
    obtain ⟨s₂, hs₂, hs₂V, he₂, -, ho₂⟩ := exists_of_isTop_map hQ htQ
    obtain rfl : s₁ = s := by
      rw [← filter_image_of_injOn hP hs₁V, he₁, filter_image_of_injOn hP (subset_vertexFinset hsP)]
    obtain rfl : s₂ = s₁ := by
      rw [← filter_image_of_injOn hQ hs₂V, he₂, filter_image_of_injOn hQ (subset_vertexFinset hsQ)]
    rw [ho₁, ho₂, h.orient_eq _ hs₁ hs₂]

end MeetAlong

end StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M N K P Q : DefectObj D}

namespace Prebordism

/-- The two ends of a prebordism are embedded, with the labels, and disjoint. -/
structure HasEnds (W : Prebordism M N) : Prop where
  injOn_in : Set.InjOn W.inMap M.complex.vertices
  injOn_out : Set.InjOn W.outMap N.complex.vertices
  label_in : ∀ s ∈ M.complex.faces, W.complex.label (s.image W.inMap) = M.complex.label s
  label_out : ∀ s ∈ N.complex.faces, W.complex.label (s.image W.outMap) = N.complex.label s
  disjoint_ends : Disjoint (W.inMap '' M.complex.vertices) (W.outMap '' N.complex.vertices)

theorem image_in_mem_faces {W : Prebordism M N} (hW : W.HasEnds) {s : Finset ℕ}
    (hs : s ∈ M.complex.faces) : s.image W.inMap ∈ W.complex.faces := by
  rw [mem_faces, hW.label_in s hs]; exact hs

theorem image_out_mem_faces {W : Prebordism M N} (hW : W.HasEnds) {s : Finset ℕ}
    (hs : s ∈ N.complex.faces) : s.image W.outMap ∈ W.complex.faces := by
  rw [mem_faces, hW.label_out s hs]; exact hs

theorem inMap_mem_vertices {W : Prebordism M N} (hW : W.HasEnds) {v : ℕ}
    (hv : v ∈ M.complex.vertices) : W.inMap v ∈ W.complex.vertices :=
  mem_vertices_of_mem (image_in_mem_faces hW hv) (mem_image_of_mem _ (mem_singleton_self v))

theorem outMap_mem_vertices {W : Prebordism M N} (hW : W.HasEnds) {v : ℕ}
    (hv : v ∈ N.complex.vertices) : W.outMap v ∈ W.complex.vertices :=
  mem_vertices_of_mem (image_out_mem_faces hW hv) (mem_image_of_mem _ (mem_singleton_self v))

/-- The data of the boundary agree with any complex carrying them, being nowhere top. -/
theorem meetAlong_of_end {A C : StratifiedComplex D.Label 0} {f : ℕ → ℕ}
    (h : ∀ s ∈ A.faces, s ∈ C.faces → ∃ t ∈ N.complex.faces, t.image f = s ∧ Set.InjOn f t ∧
      A.label s = N.complex.label t ∧ C.label s = N.complex.label t) :
    MeetAlong A C N.complex.faces f where
  exists_image s hA hC := by
    obtain ⟨t, ht, hts, hinj, -⟩ := h s hA hC
    exact ⟨t, ht, hts, hinj⟩
  label_eq s hA hC := by
    obtain ⟨t, -, -, -, h1, h2⟩ := h s hA hC
    exact h1.trans h2.symm
  orient_eq s hA hC := by
    obtain ⟨t, ht, rfl, hinj, h1, -⟩ := h s hA.mem_faces hC.mem_faces
    obtain ⟨x, hx, hc⟩ := hA
    have h' := N.complex.card_le (h1.symm.trans hx)
    rw [card_image_of_injOn hinj] at hc
    omega

/-- The complex of a composite. -/
theorem comp_complex (W : Prebordism M N) (V : Prebordism N P) :
    (W.comp V).complex =
      ((W.complex.map (3 * ·)).union ((prism N.complex).map (collarMap W V))).union
      (V.complex.map (3 * · + 2)) :=
  rfl

theorem injOn_three (s : Set ℕ) : Set.InjOn (fun v => 3 * v) s := fun a _ b _ h => by
  simp only at h; omega

theorem injOn_three_add_two (s : Set ℕ) : Set.InjOn (fun v => 3 * v + 2) s := fun a _ b _ h => by
  simp only at h; omega

theorem collarMap_low (W : Prebordism M N) (V : Prebordism N P) {p : ℕ} (hp : p % 3 = 0) :
    collarMap W V p = 3 * W.outMap (p / 3) :=
  if_pos hp

theorem collarMap_mid (W : Prebordism M N) (V : Prebordism N P) {p : ℕ} (hp : p % 3 = 1) :
    collarMap W V p = p := by
  simp [collarMap, hp]

theorem collarMap_high (W : Prebordism M N) (V : Prebordism N P) {p : ℕ} (hp : p % 3 = 2) :
    collarMap W V p = 3 * V.inMap (p / 3) + 2 := by
  simp [collarMap, hp]

theorem collarMap_mod (W : Prebordism M N) (V : Prebordism N P) (p : ℕ) :
    collarMap W V p % 3 = p % 3 := by
  rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
  · rw [collarMap_low W V h]; omega
  · rw [collarMap_mid W V h]
  · rw [collarMap_high W V h]; omega

theorem injOn_collarMap {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds)
    (hV : V.HasEnds) : Set.InjOn (collarMap W V) (prism N.complex).vertices := by
  intro p hp q hq h
  have hm := congrArg (· % 3) h
  simp only [collarMap_mod] at hm
  rw [mem_vertices_prism] at hp hq
  rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h' | h' | h'
  · rw [collarMap_low W V h', collarMap_low W V (hm ▸ h')] at h
    have := hW.injOn_out hp hq (by omega)
    omega
  · rwa [collarMap_mid W V h', collarMap_mid W V (hm ▸ h')] at h
  · rw [collarMap_high W V h', collarMap_high W V (hm ▸ h')] at h
    have := hV.injOn_in hp hq (by omega)
    omega

/-- A simplex of the cylinder lying in one end level comes from the object. -/
theorem exists_of_level {q : Finset ℕ} (hq : q ∈ (prism N.complex).faces) {r : ℕ}
    (hr : ∀ p ∈ q, p % 3 = r) :
    q.image (· / 3) ∈ N.complex.faces ∧ (q.image (· / 3)).image (3 * · + r) = q ∧
      (prism N.complex).label q = N.complex.label (q.image (· / 3)) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hq
  obtain ⟨-, hl⟩ := label_prism hx
  refine ⟨by rw [mem_faces, hl]; rfl, ?_, hx.trans hl.symm⟩
  rw [image_image]
  refine (image_congr fun p hp => ?_).trans image_id
  show 3 * (p / 3) + r = p
  have := hr p hp
  omega

theorem mod_of_mem_map_three {W : StratifiedComplex D.Label 0} {p : ℕ}
    (hp : p ∈ (W.map (3 * ·)).vertices) : p % 3 = 0 := by
  rw [vertices_map (injOn_three _)] at hp
  obtain ⟨v, -, rfl⟩ := hp
  exact Nat.mul_mod_right 3 v

theorem mod_of_mem_map_three_add_two {W : StratifiedComplex D.Label 0} {p : ℕ}
    (hp : p ∈ (W.map (3 * · + 2)).vertices) : p % 3 = 2 := by
  rw [vertices_map (injOn_three_add_two _)] at hp
  obtain ⟨v, -, rfl⟩ := hp
  show (3 * v + 2) % 3 = 2
  omega

theorem disjoint_map_three (A B : StratifiedComplex D.Label 0) :
    Disjoint (A.map (3 * ·)).vertices (B.map (3 * · + 2)).vertices :=
  Set.disjoint_left.2 fun p hA hB => by
    have := mod_of_mem_map_three hA
    have := mod_of_mem_map_three_add_two hB
    omega

/-- In a composite the first bordism meets the cylinder along the common end. -/
theorem meet_left {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds) (hV : V.HasEnds) :
    MeetAlong (W.complex.map (3 * ·)) ((prism N.complex).map (collarMap W V)) N.complex.faces
      (fun v => 3 * W.outMap v) := by
  refine meetAlong_of_end fun s hA hC => ?_
  obtain ⟨q, hq, rfl⟩ := exists_of_mem_faces_map hC
  have hlev : ∀ p ∈ q, p % 3 = 0 := fun p hp => by
    rw [← collarMap_mod W V]
    exact mod_of_mem_map_three (mem_vertices_of_mem hA (mem_image_of_mem _ hp))
  obtain ⟨ht, htq, hl⟩ := exists_of_level hq hlev
  have himg : (q.image (· / 3)).image (fun v => 3 * W.outMap v) = q.image (collarMap W V) := by
    rw [image_image]
    exact image_congr fun p hp => (collarMap_low W V (hlev p hp)).symm
  refine ⟨_, ht, himg, ((injOn_three Set.univ).comp
    (hW.injOn_out.mono (coe_subset_vertices ht)) (Set.mapsTo_univ _ _)), ?_, ?_⟩
  · rw [← himg, show (q.image (· / 3)).image (fun v => 3 * W.outMap v) =
        ((q.image (· / 3)).image W.outMap).image (3 * ·) from image_image.symm,
      label_map_image (injOn_three _) (subset_vertexFinset (image_out_mem_faces hW ht))]
    exact hW.label_out _ ht
  · rw [label_map_image (injOn_collarMap hW hV) (subset_vertexFinset hq), hl]

/-- In a composite the second bordism meets the cylinder along the common end. -/
theorem meet_right' {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds) (hV : V.HasEnds) :
    MeetAlong ((prism N.complex).map (collarMap W V)) (V.complex.map (3 * · + 2)) N.complex.faces
      (fun v => 3 * V.inMap v + 2) := by
  refine meetAlong_of_end fun s hC hB => ?_
  obtain ⟨q, hq, rfl⟩ := exists_of_mem_faces_map hC
  have hlev : ∀ p ∈ q, p % 3 = 2 := fun p hp => by
    rw [← collarMap_mod W V]
    exact mod_of_mem_map_three_add_two (mem_vertices_of_mem hB (mem_image_of_mem _ hp))
  obtain ⟨ht, htq, hl⟩ := exists_of_level hq hlev
  have himg : (q.image (· / 3)).image (fun v => 3 * V.inMap v + 2) = q.image (collarMap W V) := by
    rw [image_image]
    exact image_congr fun p hp => (collarMap_high W V (hlev p hp)).symm
  refine ⟨_, ht, himg, ((injOn_three_add_two Set.univ).comp
    (hV.injOn_in.mono (coe_subset_vertices ht)) (Set.mapsTo_univ _ _)), ?_, ?_⟩
  · rw [label_map_image (injOn_collarMap hW hV) (subset_vertexFinset hq), hl]
  · rw [← himg, show (q.image (· / 3)).image (fun v => 3 * V.inMap v + 2) =
        ((q.image (· / 3)).image V.inMap).image (3 * · + 2) from by
          rw [image_image (s := q.image (· / 3))]; rfl,
      label_map_image (injOn_three_add_two _) (subset_vertexFinset (image_in_mem_faces hV ht))]
    exact hV.label_in _ ht

/-- In a composite the second bordism meets the rest along the common end. -/
theorem meet_right {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds) (hV : V.HasEnds) :
    MeetAlong ((W.complex.map (3 * ·)).union ((prism N.complex).map (collarMap W V)))
      (V.complex.map (3 * · + 2)) N.complex.faces (fun v => 3 * V.inMap v + 2) :=
  (meet_right' hW hV).union_left_of_disjoint (disjoint_map_three _ _) (meet_left hW hV).label_eq
    (meet_left hW hV).orient_eq

theorem hasEnds_cylinder (M : DefectObj D) : (cylinder M).HasEnds where
  injOn_in := injOn_three _
  injOn_out := injOn_three_add_two _
  label_in s _ := by
    show prismLabel M.complex (s.image (3 * ·)) = _
    rw [prismLabel, if_pos ⟨by simp, by simp⟩, image_image,
      show ((fun x => x / 3) ∘ fun x => 3 * x) = id from funext fun v => by
        show 3 * v / 3 = v; omega, image_id]
  label_out s _ := by
    show prismLabel M.complex (s.image (3 * · + 2)) = _
    rw [prismLabel, if_pos ⟨by simp, by simp⟩, image_image,
      show ((fun x => x / 3) ∘ fun x => 3 * x + 2) = id from funext fun v => by
        show (3 * v + 2) / 3 = v; omega, image_id]
  disjoint_ends := Set.disjoint_left.2 fun p ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by
    simp only [cylinder, Prebordism.inMap_mk, Prebordism.outMap_mk] at ha hb
    omega

theorem HasEnds.comp {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds)
    (hV : V.HasEnds) : (W.comp V).HasEnds where
  injOn_in := (injOn_three Set.univ).comp hW.injOn_in (Set.mapsTo_univ _ _)
  injOn_out := (injOn_three_add_two Set.univ).comp hV.injOn_out (Set.mapsTo_univ _ _)
  label_in s hs := by
    show ((((W.complex.map (3 * ·)).union ((prism N.complex).map (collarMap W V)))).union
      (V.complex.map (3 * · + 2))).label (s.image ((3 * ·) ∘ W.inMap)) = _
    rw [← image_image, (((Sub.union_left _ _).trans (Sub.union_left _ _))).label_eq _
      ((mem_faces_map (injOn_three _)).2 ⟨_, image_in_mem_faces hW hs, rfl⟩),
      label_map_image (injOn_three _) (subset_vertexFinset (image_in_mem_faces hW hs))]
    exact hW.label_in s hs
  label_out s hs := by
    show (((W.complex.map (3 * ·)).union _).union _).label
      (s.image ((3 * · + 2) ∘ V.outMap)) = _
    rw [← image_image, (Sub.union_right (meet_right hW hV).label_eq
      (meet_right hW hV).orient_eq).label_eq _
        ((mem_faces_map (injOn_three_add_two _)).2 ⟨_, image_out_mem_faces hV hs, rfl⟩),
      label_map_image (injOn_three_add_two _) (subset_vertexFinset (image_out_mem_faces hV hs))]
    exact hV.label_out s hs
  disjoint_ends := Set.disjoint_left.2 fun p ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by
    change 3 * W.inMap a = p at ha
    change 3 * V.outMap b + 2 = p at hb
    omega

/-- Isomorphism relative to the ends is reflexive. -/
theorem IsoRelEnds.refl {W : Prebordism M N} (hW : W.HasEnds) : W.IsoRelEnds W :=
  ⟨Iso.refl _, Iso.fixes_refl _ _ _ fun _ hs _ h0 h1 => markPoint_mem_points
      (image_in_mem_faces hW hs) (hW.injOn_in.mono (coe_subset_vertices hs)) h0 h1,
    Iso.fixes_refl _ _ _ fun _ hs _ h0 h1 => markPoint_mem_points
      (image_out_mem_faces hW hs) (hW.injOn_out.mono (coe_subset_vertices hs)) h0 h1⟩

/-- Isomorphism relative to the ends is symmetric. -/
theorem IsoRelEnds.symm {W W' : Prebordism M N} (h : W.IsoRelEnds W') : W'.IsoRelEnds W :=
  let ⟨e, h₁, h₂⟩ := h
  ⟨e.symm, h₁.symm, h₂.symm⟩

/-- Isomorphism relative to the ends is transitive. -/
theorem IsoRelEnds.trans {W W' W'' : Prebordism M N} (h : W.IsoRelEnds W')
    (h' : W'.IsoRelEnds W'') : W.IsoRelEnds W'' :=
  let ⟨e, h₁, h₂⟩ := h
  let ⟨e', h₁', h₂'⟩ := h'
  ⟨e.trans e', h₁.trans h₁', h₂.trans h₂'⟩

/-- Gluing respects isomorphism relative to the ends. -/
theorem IsoRelEnds.comp {W W' : Prebordism M N} {V V' : Prebordism N P} (hW : W.HasEnds)
    (hW' : W'.HasEnds) (hV : V.HasEnds) (hV' : V'.HasEnds) (h : W.IsoRelEnds W')
    (h' : V.IsoRelEnds V') : (W.comp V).IsoRelEnds (W'.comp V') := by
  obtain ⟨e, hi, ho⟩ := h
  obtain ⟨e', hi', ho'⟩ := h'
  obtain ⟨a, ha⟩ := exists_fixes_map e (injOn_three _) (injOn_three _)
  obtain ⟨b, hb⟩ := exists_fixes_map e' (injOn_three_add_two _) (injOn_three_add_two _)
  obtain ⟨ec, hci, hco⟩ := IsoRelEnds.refl (hasEnds_cylinder N)
  obtain ⟨m, hm⟩ := exists_fixes_map ec (injOn_collarMap hW hV) (injOn_collarMap hW' hV')
  have hlow : m.Fixes N.complex.faces (fun v => 3 * W.outMap v) fun v => 3 * W'.outMap v :=
    (hm _ _ _ hci).congr
      (fun _ _ v _ => by
        show collarMap W V (3 * v) = _
        rw [collarMap_low W V (by omega), show 3 * v / 3 = v by omega])
      fun _ _ v _ => by
        show collarMap W' V' (3 * v) = _
        rw [collarMap_low W' V' (by omega), show 3 * v / 3 = v by omega]
  have hhigh : m.Fixes N.complex.faces (fun v => 3 * V.inMap v + 2)
      fun v => 3 * V'.inMap v + 2 :=
    (hm _ _ _ hco).congr
      (fun _ _ v _ => by
        show collarMap W V (3 * v + 2) = _
        rw [collarMap_high W V (by omega), show (3 * v + 2) / 3 = v by omega])
      fun _ _ v _ => by
        show collarMap W' V' (3 * v + 2) = _
        rw [collarMap_high W' V' (by omega), show (3 * v + 2) / 3 = v by omega]
  obtain ⟨u, hu⟩ := exists_fixes_union (meet_left hW hV) (meet_left hW' hV') a m
    (ha _ _ _ ho) hlow
  obtain ⟨u', hu'⟩ := exists_fixes_union (meet_right hW hV) (meet_right hW' hV') u b
    (hu _ _ _ (Or.inr hhigh)) (hb _ _ _ hi')
  exact ⟨u', hu' _ _ _ (Or.inl (hu _ _ _ (Or.inl (ha _ _ _ hi)))),
    hu' _ _ _ (Or.inr (hb _ _ _ ho'))⟩

/-- A renumbering that carries the ends along is an isomorphism relative to them. -/
theorem isoRelEnds_of_map {W W' : Prebordism M N} (hW : W.HasEnds) {r : ℕ → ℕ}
    (hr : Set.InjOn r W.complex.vertices) (hc : W'.complex = W.complex.map r)
    (hin : ∀ v ∈ M.complex.vertices, W'.inMap v = r (W.inMap v))
    (hout : ∀ v ∈ N.complex.vertices, W'.outMap v = r (W.outMap v)) : W.IsoRelEnds W' := by
  obtain ⟨e, he₁, he₂⟩ := IsoRelEnds.refl hW
  have hid : Set.InjOn id W.complex.vertices := Set.injOn_id _
  have hex := exists_fixes_map e hid hr
  rw [map_id, ← hc] at hex
  obtain ⟨E, hE⟩ := hex
  exact ⟨E, (hE _ _ _ he₁).congr (fun _ _ _ _ => rfl)
      fun _ hs v hv => (hin v (mem_vertices_of_mem hs hv)).symm,
    (hE _ _ _ he₂).congr (fun _ _ _ _ => rfl)
      fun _ hs v hv => (hout v (mem_vertices_of_mem hs hv)).symm⟩

/-- The renumbering that reassociates a triple composite. -/
def assocMap (p : ℕ) : ℕ :=
  if p % 9 = 0 then p / 3 else if p % 9 = 3 then 3 * (p / 9) + 1
  else if p % 9 = 6 then p - 4 else 3 * p + 2

theorem injective_assocMap : Function.Injective assocMap := fun p q h => by
  simp only [assocMap] at h
  split_ifs at h <;> omega

/-- Gluing is associative. -/
theorem isoRelEnds_comp_assoc {W : Prebordism M N} {V : Prebordism N P} {U : Prebordism P Q}
    (hW : W.HasEnds) (hV : V.HasEnds) (hU : U.HasEnds) :
    ((W.comp V).comp U).IsoRelEnds (W.comp (V.comp U)) := by
  have r0 : ∀ x, assocMap (3 * (3 * x)) = 3 * x := fun x => by
    simp only [assocMap]; split_ifs <;> omega
  have r6 : ∀ x, assocMap (3 * (3 * x + 2)) = 3 * (3 * x) + 2 := fun x => by
    simp only [assocMap]; split_ifs <;> omega
  have r2 : ∀ x, assocMap (3 * x + 2) = 3 * (3 * x + 2) + 2 := fun x => by
    simp only [assocMap]; split_ifs <;> omega
  refine isoRelEnds_of_map ((hW.comp hV).comp hU) injective_assocMap.injOn ?_
    (fun v _ => (r0 _).symm) fun v _ => (r2 _).symm
  have h₁ : (assocMap ∘ (fun p => 3 * p)) ∘ (fun p => 3 * p) = fun p => 3 * p := funext r0
  have h₂ : (assocMap ∘ fun p => 3 * p) ∘ collarMap W V = collarMap W (V.comp U) :=
    funext fun p => by
      simp only [Function.comp_apply]
      rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
      · rw [collarMap_low W V h, collarMap_low W _ h, r0]
      · rw [collarMap_mid W V h, collarMap_mid W _ h]
        simp only [assocMap]; split_ifs <;> omega
      · rw [collarMap_high W V h, collarMap_high W _ h, r6]; rfl
  have h₃ : (assocMap ∘ fun p => 3 * p) ∘ (fun p => 3 * p + 2) =
      (fun p => 3 * p + 2) ∘ fun p => 3 * p := funext r6
  have h₄ : assocMap ∘ collarMap (W.comp V) U = (fun p => 3 * p + 2) ∘ collarMap V U :=
    funext fun p => by
      simp only [Function.comp_apply]
      rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
      · rw [collarMap_low _ U h, collarMap_low V U h]; exact r6 _
      · rw [collarMap_mid _ U h, collarMap_mid V U h]
        simp only [assocMap]; split_ifs <;> omega
      · rw [collarMap_high _ U h, collarMap_high V U h]; exact r2 _
  have h₅ : (assocMap ∘ fun p => 3 * p + 2) = (fun p => 3 * p + 2) ∘ fun p => 3 * p + 2 :=
    funext r2
  have hr : ∀ S, Set.InjOn assocMap S := fun S => injective_assocMap.injOn
  have hg : ∀ (f : ℕ → ℕ), Function.Injective f → ∀ S, Set.InjOn (assocMap ∘ f) S :=
    fun f hf S => (injective_assocMap.comp hf).injOn
  have i3 : Function.Injective fun p => 3 * p := fun a b h => by simp only at h; omega
  have i32 : Function.Injective fun p => 3 * p + 2 := fun a b h => by simp only at h; omega
  simp only [comp_complex]
  rw [StratifiedComplex.map_union (hr _), StratifiedComplex.map_union (hr _),
    StratifiedComplex.map_union i3.injOn, StratifiedComplex.map_union i3.injOn,
    StratifiedComplex.map_union (hr _), StratifiedComplex.map_union (hr _),
    map_map i3.injOn (hr _), map_map i3.injOn (hr _), map_map i3.injOn (hr _),
    map_map (injOn_three _) (hg _ i3 _), map_map (injOn_collarMap hW hV) (hg _ i3 _),
    map_map (injOn_three_add_two _) (hg _ i3 _), map_map (injOn_collarMap (hW.comp hV) hU) (hr _),
    map_map i32.injOn (hr _), StratifiedComplex.map_union i32.injOn,
    StratifiedComplex.map_union i32.injOn,
    map_map (injOn_three _) (injOn_three_add_two _),
    map_map (injOn_collarMap hV hU) (injOn_three_add_two _),
    map_map (injOn_three_add_two _) (injOn_three_add_two _), h₁, h₂, h₃, h₄, h₅]
  simp only [union_assoc]

/-- The renumbering of a double cylinder between two glued bordisms. -/
def absorbMap (W : Prebordism M N) (V : Prebordism N P) (x : ℕ) : ℕ :=
  if x % 3 = 0 then collarMap W ((cylinder N).comp V) (x / 3)
  else if x % 3 = 1 then 9 * x + 2 else 3 * collarMap (cylinder N) V (x / 3) + 2

theorem injOn_absorbMap {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds)
    (hV : V.HasEnds) :
    Set.InjOn (absorbMap W V) ((cylinder N).comp (cylinder N)).complex.vertices := by
  have hc := hasEnds_cylinder N
  have hmem : ∀ x ∈ ((cylinder N).comp (cylinder N)).complex.vertices,
      x % 3 = 1 ∨ x / 3 ∈ (prism N.complex).vertices := fun x hx => by
    simp only [Prebordism.comp, vertices_union, Set.mem_union, Prebordism.complex_mk] at hx
    rcases hx with (hx | hx) | hx
    · rw [vertices_map (injOn_three _)] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact Or.inr (by rwa [show 3 * v / 3 = v by omega])
    · rw [vertices_map (injOn_collarMap hc hc)] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rw [mem_vertices_prism] at hp
      rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
      · refine Or.inr ?_
        rw [collarMap_low _ _ h, mem_vertices_prism]
        simp only [cylinder, Prebordism.outMap_mk]
        rwa [show 3 * (3 * (p / 3) + 2) / 3 / 3 = p / 3 by omega]
      · exact Or.inl (by rw [collarMap_mid _ _ h]; exact h)
      · refine Or.inr ?_
        rw [collarMap_high _ _ h, mem_vertices_prism]
        simp only [cylinder, Prebordism.inMap_mk]
        rwa [show (3 * (3 * (p / 3)) + 2) / 3 / 3 = p / 3 by omega]
    · rw [vertices_map (injOn_three_add_two _)] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact Or.inr (by rwa [show (3 * v + 2) / 3 = v by omega])
  have hCV := hc.comp hV
  have h0 : ∀ x, x % 3 = 0 → absorbMap W V x % 3 ≠ 2 ∨ absorbMap W V x % 27 = 2 := fun x h => by
    rw [absorbMap, if_pos h]
    rcases (show x / 3 % 3 ≠ 2 ∨ x / 3 % 3 = 2 by omega) with h' | h'
    · exact Or.inl (by rwa [collarMap_mod])
    · refine Or.inr ?_
      rw [collarMap_high _ _ h']
      simp only [Prebordism.comp, cylinder, Prebordism.complex_mk, Prebordism.inMap_mk]
      omega
  have h1 : ∀ x, x % 3 = 1 → absorbMap W V x = 9 * x + 2 := fun x h => by
    simp [absorbMap, h]
  have h2 : ∀ x, x % 3 = 2 → absorbMap W V x % 27 = 20 ∨ absorbMap W V x % 9 = 5 ∨
      absorbMap W V x % 9 = 8 := fun x h => by
    rw [absorbMap, if_neg (by omega), if_neg (by omega)]
    rcases (show x / 3 % 3 = 0 ∨ x / 3 % 3 = 1 ∨ x / 3 % 3 = 2 by omega) with h' | h' | h'
    · rw [collarMap_low _ _ h']
      simp only [cylinder, Prebordism.outMap_mk]
      omega
    · rw [collarMap_mid _ _ h']
      omega
    · rw [collarMap_high _ _ h']
      omega
  intro x hx y hy h
  rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with ax | ax | ax <;>
    rcases (show y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 by omega) with ay | ay | ay
  · rw [absorbMap, if_pos ax, absorbMap, if_pos ay] at h
    have := injOn_collarMap hW hCV ((hmem x hx).resolve_left (by omega))
      ((hmem y hy).resolve_left (by omega)) h
    omega
  · have := h0 x ax; have := h1 y ay; omega
  · have := h0 x ax; have := h2 y ay; omega
  · have := h1 x ax; have := h0 y ay; omega
  · have := h1 x ax; have := h1 y ay; omega
  · have := h1 x ax; have := h2 y ay; omega
  · have := h2 x ax; have := h0 y ay; omega
  · have := h2 x ax; have := h1 y ay; omega
  · rw [absorbMap, if_neg (by omega), if_neg (by omega), absorbMap, if_neg (by omega),
      if_neg (by omega)] at h
    have := injOn_collarMap hc hV ((hmem x hx).resolve_left (by omega))
      ((hmem y hy).resolve_left (by omega)) (by omega)
    omega

/-- A cylinder between two glued bordisms is absorbed. -/
theorem isoRelEnds_absorb {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds)
    (hV : V.HasEnds) : (W.comp ((cylinder N).comp V)).IsoRelEnds (W.comp V) := by
  have hc := hasEnds_cylinder N
  have hCV := hc.comp hV
  obtain ⟨ecc, hcci, hcco⟩ := isoRelEnds_cylinder_comp_cylinder N
  obtain ⟨ew, hwi, hwo⟩ := IsoRelEnds.refl hW
  obtain ⟨ev, hvi, hvo⟩ := IsoRelEnds.refl hV
  let q := absorbMap W V
  have hq : Set.InjOn q ((cylinder N).comp (cylinder N)).complex.vertices := injOn_absorbMap hW hV
  have hex := exists_fixes_map ecc hq (injOn_collarMap hW hV)
  obtain ⟨a, ha⟩ := exists_fixes_map ew (injOn_three _) (injOn_three _)
  have hj : Set.InjOn (fun v => 3 * (3 * v + 2) + 2) V.complex.vertices := fun x _ y _ h => by
    simp only at h; omega
  have hexb := exists_fixes_map ev hj (injOn_three_add_two _)
  -- the three layers of cylinders
  set C₁ := (prism N.complex).map (collarMap W ((cylinder N).comp V))
  set C₂ := ((prism N.complex).map fun p => 3 * p).map fun p => 3 * p + 2
  set C₃ := ((prism N.complex).map (collarMap (cylinder N) V)).map fun p => 3 * p + 2
  have e1 : q ∘ (fun p => 3 * p) = collarMap W ((cylinder N).comp V) := funext fun p => by
    simp [q, absorbMap]
  have e3 : q ∘ (fun p => 3 * p + 2) = (fun p => 3 * p + 2) ∘ collarMap (cylinder N) V :=
    funext fun p => by
      simp [q, absorbMap, show (3 * p + 2) % 3 = 2 by omega, show (3 * p + 2) / 3 = p by omega]
  have e2 : q ∘ collarMap (cylinder N) (cylinder N) = (fun p => 3 * p + 2) ∘ fun p => 3 * p :=
    funext fun p => by
      simp only [Function.comp_apply, q, absorbMap, collarMap, cylinder, Prebordism.comp,
          Prebordism.complex_mk, Prebordism.inMap_mk, Prebordism.outMap_mk]
      split_ifs <;> omega
  have hX : ((cylinder N).comp (cylinder N)).complex.map q = C₁.union (C₂.union C₃) := by
    have hv := hq
    simp only [comp_complex, vertices_union, show (cylinder N).complex = prism N.complex from rfl]
      at hv
    rw [comp_complex, show (cylinder N).complex = prism N.complex from rfl,
      StratifiedComplex.map_union (by rwa [vertices_union]),
      StratifiedComplex.map_union (hv.mono Set.subset_union_left),
      map_map (injOn_three _) ((hv.mono (Set.subset_union_left.trans Set.subset_union_left)).mono
        (vertices_map (injOn_three _)).ge),
      map_map (injOn_collarMap hc hc) ((hv.mono (Set.subset_union_right.trans
        Set.subset_union_left)).mono (vertices_map (injOn_collarMap hc hc)).ge),
      map_map (injOn_three_add_two _) ((hv.mono Set.subset_union_right).mono
        (vertices_map (injOn_three_add_two _)).ge), e1, e2, e3,
      ← map_map (injOn_three _) (injOn_three_add_two _),
      ← map_map (injOn_collarMap hc hV) (injOn_three_add_two _), union_assoc]
  rw [hX] at hex
  obtain ⟨m, hm⟩ := hex
  have hVV : (V.complex.map fun v => 3 * v + 2).map (fun v => 3 * v + 2) =
      V.complex.map fun v => 3 * (3 * v + 2) + 2 :=
    map_map (injOn_three_add_two _) (injOn_three_add_two _)
  have hdA : ∀ S : StratifiedComplex D.Label 0,
      Disjoint (W.complex.map (3 * ·)).vertices (S.map fun p => 3 * p + 2).vertices :=
    fun S => disjoint_map_three _ _
  have hl : MeetAlong (W.complex.map (3 * ·)) (C₁.union (C₂.union C₃)) N.complex.faces
      (fun v => 3 * W.outMap v) := by
    refine (meet_left hW hCV).union_right_of_disjoint ?_
    rw [vertices_union, Set.disjoint_union_right]
    exact ⟨hdA _, hdA _⟩
  have hin : MeetAlong ((W.complex.map (3 * ·)).union (C₁.union (C₂.union C₃)))
      ((V.complex.map fun v => 3 * v + 2).map fun v => 3 * v + 2) N.complex.faces
      (fun v => 3 * (3 * V.inMap v + 2) + 2) := by
    have h3 := (meet_right' hc hV).map (injOn_three_add_two _)
    have h23 : MeetAlong (C₂.union C₃) ((V.complex.map fun v => 3 * v + 2).map fun v => 3 * v + 2)
        N.complex.faces (fun v => 3 * (3 * V.inMap v + 2) + 2) := by
      refine h3.union_left_of_disjoint ?_ ((meet_left hc hV).map (injOn_three_add_two _)).label_eq
        ((meet_left hc hV).map (injOn_three_add_two _)).orient_eq
      refine Set.disjoint_left.2 fun p hp hp' => ?_
      rw [vertices_map (injOn_three_add_two _)] at hp hp'
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨y, hy, he⟩ := hp'
      obtain rfl : y = x := by simp only at he; omega
      exact Set.disjoint_left.1 (disjoint_map_three _ _) hx hy
    have hm1 := meet_right' hW hCV
    simp only [Prebordism.comp, StratifiedComplex.map_union (injOn_three_add_two _),
        Prebordism.complex_mk, Prebordism.inMap_mk] at hm1
    have hd1 : Disjoint C₁.vertices
        ((V.complex.map fun v => 3 * v + 2).map fun v => 3 * v + 2).vertices := by
      refine Set.disjoint_left.2 fun p hp hp' => ?_
      rw [vertices_map (injOn_collarMap hW hCV)] at hp
      rw [vertices_map (injOn_three_add_two _), vertices_map (injOn_three_add_two _)] at hp'
      obtain ⟨x, -, rfl⟩ := hp
      obtain ⟨-, ⟨y, -, rfl⟩, he⟩ := hp'
      simp only [collarMap, Prebordism.comp, cylinder, Prebordism.complex_mk,
          Prebordism.inMap_mk] at he
      split_ifs at he <;> omega
    have h12 : MeetAlong C₁ (C₂.union C₃) N.complex.faces
        (fun v => 3 * (3 * (3 * v)) + 2) := by
      have h2 : MeetAlong C₁ (((C₂.union C₃)).union
          ((V.complex.map fun v => 3 * v + 2).map fun v => 3 * v + 2)) N.complex.faces
          (fun v => 3 * (3 * (3 * v)) + 2) := hm1
      exact ⟨fun s hs ht => h2.exists_image s hs ((faces_union _ _).ge (Or.inl ht)),
        fun s hs ht => (h2.label_eq s hs ((faces_union _ _).ge (Or.inl ht))).trans
          ((Sub.union_left _ _).label_eq s ht),
        fun s hs ht => (h2.orient_eq s hs ((Sub.union_left _ _).isTop ht)).trans
          ((Sub.union_left _ _).orient_eq s ht)⟩
    exact (h23.union_left_of_disjoint hd1 h12.label_eq h12.orient_eq).union_left_of_disjoint
      (hdA _) hl.label_eq hl.orient_eq
  have hlow : m.Fixes N.complex.faces (fun v => 3 * W.outMap v) fun v => 3 * W.outMap v :=
    (hm _ _ _ hcci).congr
      (fun _ _ v _ => by
        simp only [Function.comp_apply, q, absorbMap, collarMap, cylinder, Prebordism.comp,
            Prebordism.complex_mk, Prebordism.inMap_mk, Prebordism.outMap_mk]
        rw [show 3 * (3 * v) / 3 / 3 = v by omega]
        split_ifs <;> omega)
      fun _ _ v _ => by
        show collarMap W V (3 * v) = _
        rw [collarMap_low W V (by omega), show 3 * v / 3 = v by omega]
  have hhigh : m.Fixes N.complex.faces (fun v => 3 * (3 * V.inMap v + 2) + 2)
      fun v => 3 * V.inMap v + 2 :=
    (hm _ _ _ hcco).congr
      (fun _ _ v _ => by
        simp only [Function.comp_apply, q, absorbMap, collarMap, cylinder, Prebordism.comp,
            Prebordism.complex_mk, Prebordism.inMap_mk, Prebordism.outMap_mk]
        rw [show (3 * (3 * v + 2) + 2) / 3 / 3 = v by omega]
        split_ifs <;> omega)
      fun _ _ v _ => by
        show collarMap W V (3 * v + 2) = _
        rw [collarMap_high W V (by omega), show (3 * v + 2) / 3 = v by omega]
  obtain ⟨u, hu⟩ := exists_fixes_union hl (meet_left hW hV) a m (ha _ _ _ hwo) hlow
  rw [← hVV] at hexb
  obtain ⟨b, hb⟩ := hexb
  obtain ⟨u', hu'⟩ := exists_fixes_union hin (meet_right hW hV) u b
    (hu _ _ _ (Or.inr hhigh)) (hb _ _ _ hvi)
  have hcx : (W.comp ((cylinder N).comp V)).complex =
      ((W.complex.map (3 * ·)).union (C₁.union (C₂.union C₃))).union
        ((V.complex.map fun v => 3 * v + 2).map fun v => 3 * v + 2) := by
    simp only [comp_complex, show (cylinder N).complex = prism N.complex from rfl,
      StratifiedComplex.map_union (injOn_three_add_two _), StratifiedComplex.union_assoc, C₁, C₂,
      C₃]
  rw [IsoRelEnds, hcx]
  exact ⟨u', hu' _ _ _ (Or.inl (hu _ _ _ (Or.inl (ha _ _ _ hwi)))),
    hu' _ _ _ (Or.inr (hb _ _ _ hvo))⟩

end Prebordism

end DefectTQFT

end

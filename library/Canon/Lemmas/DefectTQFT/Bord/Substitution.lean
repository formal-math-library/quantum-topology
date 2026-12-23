/-
Replacing a piece of a decorated bordism.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.AttachCylinder

/-!
# Replacing a piece of a bordism

A piece `B` from the empty object to `E` that lies in a bordism `P` away from both ends factors
off: `P` is `B` beside the cylinder on the incoming end, followed by a bordism that depends only
on the rest.

* `DefectTQFT.DefectBordism.IsInsertion P B f R`: `P` is the union of `R` and of the piece `B`
  renamed by `f`, meeting along `E`, away from the ends.
* `IsInsertion.exists_toHom_eq`: the factorisation.
-/

open Finset CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M N E : DefectObj D}

namespace DefectBordism

/-- The bordism `P` consists of `R` and of the piece `B`, renamed by `f`, meeting along `E` away
from both ends. -/
structure IsInsertion (P : DefectBordism M N) (B : DefectBordism (DefectObj.empty D) E)
    (f : ℕ → ℕ) (R : StratifiedComplex D.Label 0) : Prop where
  outMap_eq : Set.EqOn B.outMap id E.complex.vertices
  injOn : Set.InjOn f B.complex.vertices
  complex_eq : P.complex = R.union (B.complex.map f)
  meet : MeetAlong R (B.complex.map f) E.complex.faces f
  image_mem : ∀ t ∈ E.complex.faces, t.image f ∈ R.faces
  disjoint_in : Disjoint (f '' B.complex.vertices) (P.inMap '' M.complex.vertices)
  disjoint_out : Disjoint (f '' B.complex.vertices) (P.outMap '' N.complex.vertices)

/-- The rest of a bordism around a piece, as a prebordism out of `M` and the boundary of the
piece. -/
def remainder (M N E : DefectObj D) (R : StratifiedComplex D.Label 0) (i f o : ℕ → ℕ) :
    Prebordism (M.tensor E) N :=
  Prebordism.mk R (fun u => if u % 2 = 0 then i (u / 2) else f (u / 2)) o

theorem remainder_inMap_two_mul (R : StratifiedComplex D.Label 0) (i f o : ℕ → ℕ) (a : ℕ) :
    (remainder M N E R i f o).inMap (2 * a) = i a := by
  simp [remainder]

theorem remainder_inMap_two_mul_add_one (R : StratifiedComplex D.Label 0) (i f o : ℕ → ℕ) (a : ℕ) :
    (remainder M N E R i f o).inMap (2 * a + 1) = f a := by
  simp [remainder, show (2 * a + 1) / 2 = a by omega]

namespace IsInsertion

variable {P : DefectBordism M N} {B : DefectBordism (DefectObj.empty D) E} {f : ℕ → ℕ}
  {R : StratifiedComplex D.Label 0}

theorem label_piece (h : IsInsertion P B f R) {t : Finset ℕ} (ht : t ∈ E.complex.faces) :
    t ∈ B.complex.faces ∧ B.complex.label t = E.complex.label t := by
  have e : t.image B.outMap = t :=
    (image_congr fun v hv => h.outMap_eq (mem_vertices_of_mem ht hv)).trans image_id
  have hl := B.label_out t ht
  have hm : t.image B.outMap ∈ B.complex.faces := Prebordism.image_out_mem_faces B.hasEnds ht
  rw [e] at hl hm
  exact ⟨hm, hl⟩

theorem vertices_boundary (h : IsInsertion P B f R) : E.complex.vertices ⊆ B.complex.vertices :=
  fun _ hv => (h.label_piece hv).1

theorem label_image (h : IsInsertion P B f R) {t : Finset ℕ} (ht : t ∈ E.complex.faces) :
    R.label (t.image f) = E.complex.label t := by
  obtain ⟨hB, hl⟩ := h.label_piece ht
  rw [h.meet.label_eq _ (h.image_mem t ht) ((mem_faces_map h.injOn).2 ⟨t, hB, rfl⟩),
    label_map_image h.injOn (subset_vertexFinset hB), hl]

theorem notMem_piece (h : IsInsertion P B f R) {x : ℕ} (hx : x ∉ f '' B.complex.vertices) :
    x ∉ (B.complex.map f).vertices := by
  rwa [vertices_map h.injOn]

theorem sub_remainder (h : IsInsertion P B f R) : Sub R P.complex :=
  h.complex_eq ▸ Sub.union_left _ _

theorem mem_rest (h : IsInsertion P B f R) {s : Finset ℕ} (hs : s ∈ P.complex.faces) {x : ℕ}
    (hx : x ∈ s) (hxB : x ∉ f '' B.complex.vertices) : s ∈ R.faces :=
  ((faces_union R _).subset (h.complex_eq ▸ hs)).resolve_right fun hs' =>
    h.notMem_piece hxB (mem_vertices_of_mem hs' hx)

theorem link_rest (h : IsInsertion P B f R) {x : ℕ} (hx : x ∉ f '' B.complex.vertices) :
    P.complex.link x = R.link x := by
  rw [h.complex_eq, link_union_left_of_notMem (h.notMem_piece hx)]

theorem notMem_in (h : IsInsertion P B f R) {v : ℕ} (hv : v ∈ M.complex.vertices) :
    P.inMap v ∉ f '' B.complex.vertices :=
  Set.disjoint_right.1 h.disjoint_in ⟨v, hv, rfl⟩

theorem notMem_out (h : IsInsertion P B f R) {v : ℕ} (hv : v ∈ N.complex.vertices) :
    P.outMap v ∉ f '' B.complex.vertices :=
  Set.disjoint_right.1 h.disjoint_out ⟨v, hv, rfl⟩

theorem label_image_in (h : IsInsertion P B f R) {s : Finset ℕ} (hs : s ∈ M.complex.faces) :
    R.label (s.image P.inMap) = M.complex.label s := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
  have hf : s.image P.inMap ∈ P.complex.faces := Prebordism.image_in_mem_faces P.hasEnds hs
  rw [← h.sub_remainder.label_eq _ (h.mem_rest hf
    (mem_image_of_mem _ hv) (h.notMem_in (mem_vertices_of_mem hs hv)))]
  exact P.label_in s hs

theorem label_image_out (h : IsInsertion P B f R) {s : Finset ℕ} (hs : s ∈ N.complex.faces) :
    R.label (s.image P.outMap) = N.complex.label s := by
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
  have hf : s.image P.outMap ∈ P.complex.faces := Prebordism.image_out_mem_faces P.hasEnds hs
  rw [← h.sub_remainder.label_eq _ (h.mem_rest hf
    (mem_image_of_mem _ hv) (h.notMem_out (mem_vertices_of_mem hs hv)))]
  exact P.label_out s hs

/-- The rest has embedded disjoint ends. -/
theorem hasEnds_remainder (h : IsInsertion P B f R) :
    (remainder M N E R P.inMap f P.outMap).HasEnds where
  injOn_in a ha b hb he := by
    rcases mem_vertices_tensor M E a ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      rcases mem_vertices_tensor M E b hb with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      simp only [remainder_inMap_two_mul, remainder_inMap_two_mul_add_one] at he
    · rw [P.injOn_in hx hy he]
    · exact absurd ⟨y, h.vertices_boundary hy, he.symm⟩ (h.notMem_in hx)
    · exact absurd ⟨x, h.vertices_boundary hx, he⟩ (h.notMem_in hy)
    · rw [h.injOn (h.vertices_boundary hx) (h.vertices_boundary hy) he]
  injOn_out := P.injOn_out
  label_in t ht := by
    rcases (faces_union (M.complex.map (2 * ·)) (E.complex.map (2 * · + 1))).subset ht with h' | h'
    · obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map h'
      rw [image_image, show s.image ((remainder M N E R P.inMap f P.outMap).inMap ∘ (2 * ·)) =
        s.image P.inMap from image_congr fun v _ => remainder_inMap_two_mul R _ _ _ v]
      refine (h.label_image_in hs).trans (Eq.symm ?_)
      exact ((Sub.union_left _ _).label_eq _ h').trans
        (label_map_image (injOn_two_mul _) (subset_vertexFinset hs))
    · obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map h'
      rw [image_image, show s.image ((remainder M N E R P.inMap f P.outMap).inMap ∘ (2 * · + 1)) =
        s.image f from image_congr fun v _ => remainder_inMap_two_mul_add_one R _ _ _ v]
      refine (h.label_image hs).trans (Eq.symm ?_)
      exact ((Sub.union_right_of_disjoint (disjoint_map_two _ _)).label_eq _ h').trans
        (label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset hs))
  label_out s hs := h.label_image_out hs
  disjoint_ends := Set.disjoint_left.2 fun p ⟨a, ha, hap⟩ hp => by
    rcases mem_vertices_tensor M E a ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
      simp only [remainder_inMap_two_mul, remainder_inMap_two_mul_add_one] at hap <;> subst hap
    · exact Set.disjoint_left.1 P.disjoint_ends ⟨x, hx, rfl⟩ hp
    · exact Set.disjoint_left.1 h.disjoint_out ⟨x, h.vertices_boundary hx, rfl⟩ hp

theorem isModelled_remainder (h : IsInsertion P B f R) {a : ℕ} (ha : a ∈ R.vertices)
    (hi : a ∉ (remainder M N E R P.inMap f P.outMap).inMap '' (M.tensor E).complex.vertices)
    (ho : a ∉ P.outMap '' N.complex.vertices) : IsModelledAt D.adjacency R a := by
  have haB : a ∉ f '' B.complex.vertices := by
    rintro ⟨b, hb, rfl⟩
    have hbm : {f b} ∈ (B.complex.map f).faces :=
      (vertices_map h.injOn).ge ⟨b, hb, rfl⟩
    obtain ⟨t, ht, hts, -⟩ := h.meet.exists_image _ ha hbm
    obtain ⟨x, hx, hxb⟩ := mem_image.1 (hts.symm ▸ mem_singleton_self (f b))
    refine hi ⟨2 * x + 1, ?_, (remainder_inMap_two_mul_add_one R _ _ _ x).trans hxb⟩
    exact vertices_union.ge (Or.inr ((vertices_map (injOn_two_mul_add_one _)).ge
      ⟨x, mem_vertices_of_mem ht hx, rfl⟩))
  have hiP : a ∉ P.inMap '' M.complex.vertices := fun ⟨v, hv, hva⟩ =>
    hi ⟨2 * v, vertices_union.ge (Or.inl ((vertices_map (injOn_two_mul _)).ge ⟨v, hv, rfl⟩)),
      (remainder_inMap_two_mul R _ _ _ v).trans hva⟩
  refine (P.isModelled a (h.sub_remainder.mem_faces ha) hiP ho).of_equivalent
    (h.sub_remainder.label_eq _ ha).symm
    (fun hT => (h.sub_remainder.orient_eq _ ((h.sub_remainder.isTop_iff ha).1 hT)).symm)
    ⟨h.link_rest haB ▸ Iso.refl _⟩

theorem isModelled_top_in (h : IsInsertion P B f R) {v : ℕ} (hv : v ∈ M.complex.vertices) :
    IsModelledAt D.adjacency (Prebordism.attach (remainder M N E R P.inMap f P.outMap)).complex
      (3 * P.inMap v + 2) := by
  set V := remainder M N E R P.inMap f P.outMap with hVdef
  have hV : V.HasEnds := h.hasEnds_remainder
  have hX := Prebordism.hasEnds_cylinder (M.tensor E)
  have hu : 2 * v ∈ (M.tensor E).complex.vertices :=
    vertices_union.ge (Or.inl ((vertices_map (injOn_two_mul _)).ge ⟨v, hv, rfl⟩))
  have hw : V.inMap (2 * v) = P.inMap v := remainder_inMap_two_mul R _ _ _ v
  have hne : 2 * v ∉ (E.complex.map (2 * · + 1)).vertices := fun h' => by
    rw [vertices_map (injOn_two_mul_add_one _)] at h'
    obtain ⟨b, -, hb⟩ := h'
    simp only at hb
    omega
  have hx : P.inMap v ∈ R.vertices := hw ▸ Prebordism.inMap_mem_vertices hV hu
  have hκ := Prebordism.injOn_collarMap hX hV
  have hm := Prebordism.meet_right' hX hV
  have sC : Sub ((Prebordism.prism (M.tensor E).complex).map
      (Prebordism.collarMap (Prebordism.cylinder (M.tensor E)) V)) (Prebordism.attach V).complex :=
    Sub.union_left _ _
  have sB : Sub (R.map (3 * · + 2)) (Prebordism.attach V).complex :=
    Sub.union_right hm.label_eq hm.orient_eq
  have e₁ := (P.cone_in v hv).transport (f := fun p => 2 * p) (g := fun p => 3 * p + 2)
    (injOn_two_mul _) hv (injOn_three_add_two_link P.complex _)
    (m' := fun p => 3 * V.inMap p + 2) fun w _ => by
      show 3 * V.inMap (2 * w) + 2 = _
      rw [remainder_inMap_two_mul]
  rw [h.link_rest (h.notMem_in hv), ← link_map (Prebordism.injOn_three_add_two _) hx,
    ← link_union_left_of_notMem hne,
    ← endCone_of_sub (Sub.union_left _ _) ((vertices_map (injOn_two_mul _)).ge ⟨v, hv, rfl⟩)
      (link_union_left_of_notMem hne)] at e₁
  have e₂ := (Prebordism.cone_out_cylinder (M.tensor E) hu).map
    (f := Prebordism.collarMap (Prebordism.cylinder (M.tensor E)) V) (hκ.mono vertices_link_subset)
  rw [← link_map hκ (mem_vertices_prism.2 (by rwa [show (3 * (2 * v) + 2) / 3 = 2 * v by omega])),
    show (Prebordism.collarMap (Prebordism.cylinder (M.tensor E)) V ∘ fun x => 3 * x + 2) =
      (fun p => 3 * V.inMap p + 2) from funext (Prebordism.collarMap_three_mul_add_two _ V),
    Prebordism.collarMap_three_mul_add_two, hw] at e₂
  refine isModelledAt_of_link_cones hu _ _ ?_ _ _ (sB.link _) (sC.link _) ?_ _
    (fun s hs₁ hs₂ => ?_) e₁ e₂
  · have hface : ({3 * P.inMap v + 2} : Finset ℕ) ∈ (R.map (3 * · + 2)).faces :=
      (vertices_map (Prebordism.injOn_three_add_two _)).ge ⟨_, hx, rfl⟩
    rw [sB.label_eq _ hface, ← image_singleton (f := (3 * · + 2)),
      label_map_image (Prebordism.injOn_three_add_two _)
        (singleton_subset_iff.2 (mem_vertexFinset.2 hx))]
    have h' := hV.label_in {2 * v} hu
    rw [image_singleton, hw] at h'
    exact h'
  · show ((Prebordism.attach V).complex.link _).faces ⊆ _
    rw [Prebordism.attach, link_union, faces_union, Set.union_comm]
    exact subset_rfl
  · refine Prebordism.exists_link_of_meet hm ((Prebordism.injOn_three_add_two Set.univ).comp
      hV.injOn_in (Set.mapsTo_univ _ _)) hu ?_ ?_ <;> simp only [hw]
    · exact hs₂
    · exact hs₁
where
  injOn_three_add_two_link (K : StratifiedComplex D.Label 0) (x : ℕ) :
      Set.InjOn (fun p => 3 * p + 2) (K.link x).vertices := Prebordism.injOn_three_add_two _

theorem isModelled_top_piece (h : IsInsertion P B f R) {v : ℕ} (hv : v ∈ E.complex.vertices) :
    IsModelledAt D.adjacency (Prebordism.attach (remainder M N E R P.inMap f P.outMap)).complex
      (3 * f v + 2) := by
  set V := remainder M N E R P.inMap f P.outMap
  have hV : V.HasEnds := h.hasEnds_remainder
  have hX := Prebordism.hasEnds_cylinder (M.tensor E)
  have hu : 2 * v + 1 ∈ (M.tensor E).complex.vertices :=
    vertices_union.ge (Or.inr ((vertices_map (injOn_two_mul_add_one _)).ge ⟨v, hv, rfl⟩))
  have hw : V.inMap (2 * v + 1) = f v := remainder_inMap_two_mul_add_one R _ _ _ v
  have hne : 2 * v + 1 ∉ (M.complex.map (2 * ·)).vertices := fun h' => by
    rw [vertices_map (injOn_two_mul _)] at h'
    obtain ⟨b, -, hb⟩ := h'
    simp only at hb
    omega
  have i3 := Prebordism.injOn_three_add_two
  have hx : f v ∈ R.vertices := hw ▸ Prebordism.inMap_mem_vertices hV hu
  have hvB : v ∈ B.complex.vertices := h.vertices_boundary hv
  have hκ := Prebordism.injOn_collarMap hX hV
  have hm := Prebordism.meet_right' hX hV
  have hg : Set.InjOn (fun p => 3 * V.inMap p + 2) (M.tensor E).complex.vertices :=
    (i3 Set.univ).comp hV.injOn_in (Set.mapsTo_univ _ _)
  have hgF : Set.InjOn (fun p => 3 * f p + 2) B.complex.vertices :=
    (i3 Set.univ).comp h.injOn (Set.mapsTo_univ _ _)
  have sB : Sub (R.map (3 * · + 2)) (Prebordism.attach V).complex :=
    Sub.union_right hm.label_eq hm.orient_eq
  have hP3 : P.complex.map (3 * · + 2) =
      (R.map (3 * · + 2)).union (B.complex.map fun p => 3 * f p + 2) := by
    rw [h.complex_eq, StratifiedComplex.map_union (i3 _), map_map h.injOn (i3 _)]
    rfl
  have hmE : MeetAlong (R.map (3 * · + 2)) (B.complex.map fun p => 3 * f p + 2) E.complex.faces
      (fun p => 3 * f p + 2) := by
    have h' := h.meet.map (r := fun p => 3 * p + 2) (i3 _)
    rw [map_map h.injOn (i3 _)] at h'
    exact h'
  have hB : ((M.tensor E).complex.link (2 * v + 1)).faces =
      (fun t => t.image (2 * · + 1)) '' (E.complex.link v).faces := by
    ext t
    rw [show (M.tensor E).complex.link (2 * v + 1) = _ from link_union_right_of_notMem hne,
      link_map (f := fun x => 2 * x + 1) (injOn_two_mul_add_one _) hv,
      mem_faces_map (injOn_two_mul_add_one _)]
    rfl
  have hgv : (fun p => 3 * V.inMap p + 2) ∘ (2 * · + 1) = fun p => 3 * f p + 2 :=
    funext fun p => by simp [V, remainder_inMap_two_mul_add_one]
  have hQ : MeetAlong ((B.complex.map fun p => 3 * f p + 2).link (3 * f v + 2))
      ((R.map (3 * · + 2)).link (3 * f v + 2)) ((M.tensor E).complex.link (2 * v + 1)).faces
      (fun p => 3 * V.inMap p + 2) := by
    rw [hB]
    refine MeetAlong.image ?_
    rw [hgv]
    exact (Prebordism.meetAlong_link hmE (hgF.mono h.vertices_boundary) hv).symm
  have hP : MeetAlong (((Prebordism.prism (M.tensor E).complex).map
      (Prebordism.collarMap (Prebordism.cylinder (M.tensor E)) V)).link (3 * f v + 2))
      ((R.map (3 * · + 2)).link (3 * f v + 2)) ((M.tensor E).complex.link (2 * v + 1)).faces
      (fun p => 3 * V.inMap p + 2) := by
    have h' := Prebordism.meetAlong_link hm hg hu
    simp only [hw] at h'
    exact h'
  have ha := (Prebordism.cone_out_cylinder (M.tensor E) hu).map
    (f := Prebordism.collarMap (Prebordism.cylinder (M.tensor E)) V) (hκ.mono vertices_link_subset)
  rw [← link_map hκ (mem_vertices_prism.2 (by
      rwa [show (3 * (2 * v + 1) + 2) / 3 = 2 * v + 1 by omega])),
    Prebordism.collarMap_three_mul_add_two, hw,
      show (Prebordism.collarMap (Prebordism.cylinder (M.tensor E)) V ∘ fun x => 3 * x + 2) =
      (fun p => 3 * V.inMap p + 2) from funext (Prebordism.collarMap_three_mul_add_two _ V)] at ha
  obtain ⟨a, ha⟩ := ha
  have hb := (B.cone_out v hv).transport (f := fun p => 2 * p + 1) (g := fun p => 3 * f p + 2)
    (injOn_two_mul_add_one _) hv (hgF.mono vertices_link_subset)
    (m' := fun p => 3 * V.inMap p + 2) fun w hw => by
      show 3 * V.inMap (2 * w + 1) + 2 = _
      rw [remainder_inMap_two_mul_add_one, h.outMap_eq hw]
      rfl
  rw [h.outMap_eq hv, id_eq, ← link_map hgF hvB, ← link_union_right_of_notMem hne,
    ← endCone_of_sub (Sub.union_right_of_disjoint (disjoint_map_two _ _))
      ((vertices_map (injOn_two_mul_add_one _)).ge ⟨v, hv, rfl⟩)
      (link_union_right_of_notMem hne)] at hb
  obtain ⟨b, hb⟩ := hb
  have hfix : ∀ t ∈ ((M.tensor E).complex.link (2 * v + 1)).faces,
      t.image (fun p => 3 * V.inMap p + 2) ∈ ((R.map (3 * · + 2)).link (3 * f v + 2)).faces := by
    intro t ht
    obtain ⟨hvt, hne', hins⟩ := mem_faces_link.1 ht
    have hf' := Prebordism.image_in_mem_faces hV hins
    refine mem_faces_link.2 ⟨fun hmem => ?_, hne'.image _, ?_⟩
    · obtain ⟨x, hxt, hxe⟩ := mem_image.1 hmem
      exact hvt (hg (mem_vertices_of_mem hins (mem_insert_of_mem hxt)) hu
        (by simp only [hxe, hw]) ▸ hxt)
    · refine (mem_faces_map (i3 _)).2 ⟨_, hf', ?_⟩
      rw [image_image, image_insert]
      simp only [Function.comp_apply, hw]
      rfl
  obtain ⟨u, -⟩ := exists_fixes_union hP hQ (a.trans b.symm) (Iso.refl _) (ha.trans hb.symm)
    (Iso.fixes_refl _ _ _ fun t ht w h0 h1 => markPoint_mem_points (hfix t ht)
      (hg.mono ((coe_subset_vertices ht).trans vertices_link_subset)) h0 h1)
  have hxP : f v ∈ P.complex.vertices := h.sub_remainder.mem_faces hx
  have hmod := (P.isModelled (f v) hxP (Set.disjoint_left.1 h.disjoint_in ⟨v, hvB, rfl⟩)
    (Set.disjoint_left.1 h.disjoint_out ⟨v, hvB, rfl⟩)).map (f := (3 * · + 2)) (i3 _) hxP
  rw [hP3] at hmod
  have hface : ({3 * f v + 2} : Finset ℕ) ∈ (R.map (3 * · + 2)).faces :=
    (vertices_map (i3 _)).ge ⟨_, hx, rfl⟩
  refine hmod.of_equivalent
    ((sB.label_eq _ hface).trans ((Sub.union_left _ _).label_eq _ hface).symm)
    (fun hT => ?_) ?_
  · have hT' := ((Sub.union_left _ _).isTop_iff hface).1 hT
    rw [sB.orient_eq _ hT', (Sub.union_left _ _).orient_eq _ hT']
  · rw [show (Prebordism.attach V).complex.link (3 * f v + 2) = _ from link_union, link_union,
      union_comm hQ.symm.label_eq hQ.symm.orient_eq]
    exact ⟨u⟩

/-- The rest with a cylinder on its incoming end is a decorated bordism. -/
theorem isDecorated_attach_remainder (h : IsInsertion P B f R) :
    (Prebordism.attach (remainder M N E R P.inMap f P.outMap)).IsDecorated := by
  refine Prebordism.isDecorated_attach h.hasEnds_remainder
    (fun a ha hi ho => h.isModelled_remainder ha hi ho) (fun v hv => ?_) fun u hu => ?_
  · show EquivalentRel _ (R.link (P.outMap v), P.outMap) _
    rw [← h.link_rest (h.notMem_out hv)]
    exact P.cone_out v hv
  · rcases mem_vertices_tensor M E u hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [remainder_inMap_two_mul]
      exact h.isModelled_top_in hv
    · rw [remainder_inMap_two_mul_add_one]
      exact h.isModelled_top_piece hv

/-- The renumbering of the piece and the cylinder on `M` into the bordism. -/
def partsMap (P : DefectBordism M N) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x % 2 = 0 then Prebordism.collarMap (Prebordism.cylinder M) P.toPrebordism (x / 2)
  else 3 * f (x / 2) + 2

theorem partsMap_two_mul (P : DefectBordism M N) (f : ℕ → ℕ) (a : ℕ) :
    partsMap P f (2 * a) =
      Prebordism.collarMap (Prebordism.cylinder M) P.toPrebordism a := by
  simp [partsMap]

theorem partsMap_two_mul_add_one (P : DefectBordism M N) (f : ℕ → ℕ) (a : ℕ) :
    partsMap P f (2 * a + 1) = 3 * f a + 2 := by
  simp [partsMap, show (2 * a + 1) / 2 = a by omega]

/-- The piece beside a cylinder, followed by the rest with its cylinder, is the bordism with a
cylinder before it. -/
theorem isoRelEnds_comp_attach (h : IsInsertion P B f R) {i f₀ o : ℕ → ℕ}
    (hi : Set.EqOn P.inMap i M.complex.vertices) (hf₀ : Set.EqOn f f₀ E.complex.vertices)
    (ho : Set.EqOn P.outMap o N.complex.vertices)
    (hV : (remainder M N E R i f₀ o).HasEnds)
    (habs : (B.toPrebordism.comp (Prebordism.cylinder E)).IsoRelEnds B.toPrebordism) :
    ((((Prebordism.cylinder M).tensor B.toPrebordism).comp
        (Prebordism.attach (remainder M N E R i f₀ o))).twistIn M (2 * ·)).IsoRelEnds
      ((Prebordism.cylinder M).comp P.toPrebordism) := by
  set V := remainder M N E R i f₀ o
  set T := (Prebordism.cylinder M).tensor B.toPrebordism
  have hM := Prebordism.hasEnds_cylinder M
  have hX := Prebordism.hasEnds_cylinder (M.tensor E)
  have hE := Prebordism.hasEnds_cylinder E
  have hB := B.hasEnds
  have hP := P.hasEnds
  have hPin : P.toPrebordism.inMap = P.inMap := rfl
  have hT : T.HasEnds := hM.tensor hB
  have hC := Prebordism.injOn_collarMap hM hP
  have i3 := Prebordism.injOn_three_add_two
  have hF : Set.InjOn (fun p => 3 * f p + 2) B.complex.vertices :=
    (i3 Set.univ).comp h.injOn (Set.mapsTo_univ _ _)
  have habsT : (T.comp (Prebordism.cylinder (M.tensor E))).IsoRelEnds T :=
    ((Prebordism.IsoRelEnds.comp hT hT hX (hM.tensor hE) (.refl hT)
      (Prebordism.isoRelEnds_tensor_cylinder M E)).trans
      (Prebordism.isoRelEnds_tensor_comp hM hM hB hE)).trans
      (Prebordism.IsoRelEnds.tensor (Prebordism.isoRelEnds_cylinder_comp_cylinder M) habs)
  have hsep : ∀ a ∈ (Prebordism.prism M.complex).vertices, ∀ b ∈ B.complex.vertices,
      Prebordism.collarMap (Prebordism.cylinder M) P.toPrebordism a ≠ 3 * f b + 2 := by
    intro a ha b hb he
    rcases (show a % 3 = 2 ∨ a % 3 ≠ 2 by omega) with h3 | h3
    · rw [Prebordism.collarMap_high _ _ h3, hPin] at he
      exact h.notMem_in (mem_vertices_prism.1 ha) ⟨b, hb, by omega⟩
    · have h' := Prebordism.collarMap_mod (Prebordism.cylinder M) P.toPrebordism a
      omega
  have hmem : ∀ x ∈ ((Prebordism.prism M.complex).map (2 * ·)).vertices ∪
      (B.complex.map (2 * · + 1)).vertices,
      (∃ a ∈ (Prebordism.prism M.complex).vertices, x = 2 * a) ∨
        ∃ b ∈ B.complex.vertices, x = 2 * b + 1 := by
    rintro x (hx | hx)
    · rw [vertices_map (injOn_two_mul _)] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact Or.inl ⟨a, ha, rfl⟩
    · rw [vertices_map (injOn_two_mul_add_one _)] at hx
      obtain ⟨b, hb, rfl⟩ := hx
      exact Or.inr ⟨b, hb, rfl⟩
  have hr' : Set.InjOn (partsMap P f) (((Prebordism.prism M.complex).map (2 * ·)).vertices ∪
      (B.complex.map (2 * · + 1)).vertices) := by
    intro x hx y hy he
    rcases hmem x hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases hmem y hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
      simp only [partsMap_two_mul, partsMap_two_mul_add_one] at he
    · rw [hC ha hb he]
    · exact absurd he (hsep a ha b hb)
    · exact absurd he.symm (hsep b hb a ha)
    · rw [hF ha hb he]
  have hr : Set.InjOn (partsMap P f) T.complex.vertices := hr'.mono vertices_union.le
  have hTmap : T.complex.map (partsMap P f) =
      ((Prebordism.prism M.complex).map
        (Prebordism.collarMap (Prebordism.cylinder M) P.toPrebordism)).union
        (B.complex.map fun p => 3 * f p + 2) := by
    refine (map_two_union hr').trans ?_
    rw [show partsMap P f ∘ (2 * ·) =
        Prebordism.collarMap (Prebordism.cylinder M) P.toPrebordism from
          funext (partsMap_two_mul P f),
      show partsMap P f ∘ (2 * · + 1) = fun p => 3 * f p + 2 from
          funext (partsMap_two_mul_add_one P f)]
  have hP3 : P.complex.map (3 * · + 2) =
      (R.map (3 * · + 2)).union (B.complex.map fun p => 3 * f p + 2) := by
    rw [h.complex_eq, StratifiedComplex.map_union (i3 _), map_map h.injOn (i3 _)]
    rfl
  have hmE : MeetAlong (R.map (3 * · + 2)) (B.complex.map fun p => 3 * f p + 2) E.complex.faces
      (fun p => 3 * f p + 2) := by
    have h' := h.meet.map (r := fun p => 3 * p + 2) (i3 _)
    rw [map_map h.injOn (i3 _)] at h'
    exact h'
  have hmid : ∀ u ∈ (M.tensor E).complex.vertices,
      partsMap P f (T.outMap u) = 3 * V.inMap u + 2 := by
    intro u hu
    rcases mem_vertices_tensor M E u hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [show T.outMap (2 * v) = 2 * (3 * v + 2) from ite_two_mul _ _ v, partsMap_two_mul,
        Prebordism.collarMap_three_mul_add_two, remainder_inMap_two_mul, hPin, hi hv]
    · rw [show T.outMap (2 * v + 1) = 2 * B.outMap v + 1 from ite_two_mul_add_one _ _ v,
        partsMap_two_mul_add_one, remainder_inMap_two_mul_add_one, h.outMap_eq hv, ← hf₀ hv]
      rfl
  -- the union of the piece, the cylinder and the rest
  let U : Prebordism (M.tensor (DefectObj.empty D)) N :=
    Prebordism.mk ((T.complex.map (partsMap P f)).union (R.map (3 * · + 2)))
      (fun u => partsMap P f (T.inMap u)) fun w => 3 * o w + 2
  have hU : U.IsoRelEnds (T.comp V) := by
    refine Prebordism.isoRelEnds_union hT hV habsT hr (i3 _) hmid (fun s hs hsR => ?_) rfl
      (fun _ _ => rfl) fun _ _ => rfl
    change s ∈ (R.map (3 * · + 2)).faces at hsR
    suffices ∃ t ∈ (M.tensor E).complex.faces, t.image (fun u => 3 * V.inMap u + 2) = s by
      obtain ⟨t, ht, hts⟩ := this
      exact ⟨t, ht, (image_congr fun u hu => hmid u (mem_vertices_of_mem ht hu)).trans hts⟩
    rw [hTmap, faces_union] at hs
    rcases hs with hs | hs
    · have hs' : s ∈ (P.complex.map (3 * · + 2)).faces := by
        rw [hP3, faces_union]
        exact Or.inl hsR
      obtain ⟨t, ht, hts, -⟩ := (Prebordism.meet_right' hM hP).exists_image s hs hs'
      refine ⟨t.image (2 * ·), (faces_union _ _).ge (Or.inl
        ((mem_faces_map (injOn_two_mul _)).2 ⟨t, ht, rfl⟩)), ?_⟩
      rw [image_image, ← hts]
      refine image_congr fun v hv => ?_
      show 3 * V.inMap (2 * v) + 2 = _
      rw [remainder_inMap_two_mul, hPin, hi (mem_vertices_of_mem ht hv)]
    · obtain ⟨t, ht, hts, -⟩ := hmE.exists_image s hsR hs
      refine ⟨t.image (2 * · + 1), (faces_union _ _).ge (Or.inr
        ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨t, ht, rfl⟩)), ?_⟩
      rw [image_image, ← hts]
      refine image_congr fun v hv => ?_
      show 3 * V.inMap (2 * v + 1) + 2 = _
      rw [remainder_inMap_two_mul_add_one, hf₀ (mem_vertices_of_mem ht hv)]
  have hTA : (T.comp (Prebordism.attach V)).IsoRelEnds U :=
    ((Prebordism.IsoRelEnds.comp hT hT hV.attach (hX.comp hV) (.refl hT)
      (Prebordism.isoRelEnds_attach hV)).trans (Prebordism.isoRelEnds_absorb hT hV)).trans hU.symm
  refine (Prebordism.IsoRelEnds.twistIn hTA (injOn_two_mul _)
    (DefectObj.complex_tensor_empty M)).trans ((Prebordism.isoRelEnds_of_eqOn
      (W' := U.twistIn M (2 * ·)) hP.attach ?_ ?_ ?_).symm.trans (Prebordism.isoRelEnds_attach hP))
  · show (T.complex.map (partsMap P f)).union (R.map (3 * · + 2)) =
      (Prebordism.attach P.toPrebordism).complex
    rw [hTmap, StratifiedComplex.union_assoc, ← union_comm hmE.label_eq hmE.orient_eq, ← hP3]
    rfl
  · intro v _
    show partsMap P f (T.inMap (2 * v)) = 3 * (3 * v + 2)
    rw [show T.inMap (2 * v) = 2 * (3 * v) from ite_two_mul _ _ v, partsMap_two_mul,
      Prebordism.collarMap_cylinder_low]
  · intro w hw
    show 3 * o w + 2 = 3 * P.outMap w + 2
    rw [ho hw]

/-- A bordism factors through each piece that lies in it away from the ends. -/
theorem exists_toHom_eq (h : IsInsertion P B f R) :
    ∃ Wout : M ⊗ E ⟶ N, ∀ {P' : DefectBordism M N} {B' : DefectBordism (DefectObj.empty D) E}
      {f' : ℕ → ℕ}, IsInsertion P' B' f' R → Set.EqOn P'.inMap P.inMap M.complex.vertices →
      Set.EqOn P'.outMap P.outMap N.complex.vertices → Set.EqOn f' f E.complex.vertices →
      (B'.toPrebordism.comp (Prebordism.cylinder E)).IsoRelEnds B'.toPrebordism →
        P'.toHom = (ρ_ M).inv ≫ (M ◁ B'.toHom) ≫ Wout := by
  set W := Prebordism.attach (remainder M N E R P.inMap f P.outMap)
  have hW : W.IsDecorated := h.isDecorated_attach_remainder
  let V : DefectBordism (M.tensor E) N :=
    { complex := W.complex
      inMap := W.inMap
      outMap := W.outMap
      injOn_in := hW.injOn_in
      injOn_out := hW.injOn_out
      label_in := hW.label_in
      label_out := hW.label_out
      disjoint_ends := hW.disjoint_ends
      isModelled := hW.isModelled
      cone_in := hW.cone_in
      cone_out := hW.cone_out }
  refine ⟨V.toHom, fun {P' B' f'} h' hi ho hf' habs => ?_⟩
  have hM := Prebordism.hasEnds_cylinder M
  have hV := h.hasEnds_remainder
  have hTA := (hM.tensor B'.hasEnds).comp hV.attach
  exact (Quotient.sound
    ((Prebordism.renumber_comp_collarEquiv hTA (injOn_two_mul _)
      (DefectObj.complex_tensor_empty M)).trans
      ((Prebordism.CollarEquiv.of_iso (hTA.twistIn (injOn_two_mul _)
        (DefectObj.complex_tensor_empty M)) (hM.comp P'.hasEnds)
        (h'.isoRelEnds_comp_attach hi hf' ho hV habs)).trans
        (Prebordism.cylinder_comp_collarEquiv P'.hasEnds)))).symm

end IsInsertion

end DefectBordism

end DefectTQFT

end

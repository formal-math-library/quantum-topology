/-
Cylinders, composites and disjoint unions of decorated bordisms are decorated bordisms.
-/
import Canon.DefectTQFT.Bord.Monoidal
import Canon.Lemmas.DefectTQFT.Bord.CylinderValid
import Canon.Lemmas.DefectTQFT.Bord.TensorEnds

/-!
# The local conditions of composites

* `DefectTQFT.Prebordism.IsDecorated W`: `W` has the properties required of a decorated bordism.
* `isDecorated_cylinder`, `IsDecorated.comp`, `IsDecorated.tensor`, `isDecorated_renumber`.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M M' N N' P : DefectObj D}

namespace Prebordism

/-- The properties required of a decorated bordism. -/
structure IsDecorated (W : Prebordism M N) : Prop extends W.HasEnds where
  isModelled : ∀ v ∈ W.complex.vertices, v ∉ W.inMap '' M.complex.vertices →
    v ∉ W.outMap '' N.complex.vertices → IsModelledAt D.adjacency W.complex v
  cone_in : ∀ v ∈ M.complex.vertices, EquivalentRel (M.complex.link v).faces
    (W.complex.link (W.inMap v), W.inMap) (M.complex.endCone v (-1), (· + 1))
  cone_out : ∀ v ∈ N.complex.vertices, EquivalentRel (N.complex.link v).faces
    (W.complex.link (W.outMap v), W.outMap) (N.complex.endCone v 1, (· + 1))

/-- The data of a decorated bordism have its properties. -/
theorem isDecorated_toPrebordism (W : DefectBordism M N) : W.toPrebordism.IsDecorated where
  injOn_in := W.injOn_in
  injOn_out := W.injOn_out
  label_in := W.label_in
  label_out := W.label_out
  disjoint_ends := W.disjoint_ends
  isModelled := W.isModelled
  cone_in := W.cone_in
  cone_out := W.cone_out

/-- The cylinder is a decorated bordism. -/
theorem isDecorated_cylinder (M : DefectObj D) : (cylinder M).IsDecorated where
  toHasEnds := hasEnds_cylinder M
  isModelled p hp hi ho := by
    have hp' : p / 3 ∈ M.complex.vertices := mem_vertices_prism.1 hp
    have h1 : p % 3 ≠ 0 := fun h => hi ⟨p / 3, hp', by show 3 * (p / 3) = p; omega⟩
    have h2 : p % 3 ≠ 2 := fun h => ho ⟨p / 3, hp', by show 3 * (p / 3) + 2 = p; omega⟩
    obtain ⟨w, rfl⟩ : ∃ w, p = 3 * w + 1 := ⟨p / 3, by omega⟩
    exact isModelledAt_cylinder M (by rwa [show (3 * w + 1) / 3 = w by omega] at hp')
  cone_in _ hv := cone_in_cylinder M hv
  cone_out _ hv := cone_out_cylinder M hv

/-- The parts of a composite are subcomplexes. -/
theorem subs_comp {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds) (hV : V.HasEnds) :
    Sub (W.complex.map (3 * ·)) (W.comp V).complex ∧
      Sub ((prism N.complex).map (collarMap W V)) (W.comp V).complex ∧
      Sub (V.complex.map (3 * · + 2)) (W.comp V).complex :=
  ⟨(Sub.union_left _ _).trans (Sub.union_left _ _),
    (Sub.union_right (meet_left hW hV).label_eq (meet_left hW hV).orient_eq).trans
      (Sub.union_left _ _),
    Sub.union_right (meet_right hW hV).label_eq (meet_right hW hV).orient_eq⟩

/-- The common simplices of two links at a vertex of the common end come from the link in it. -/
theorem exists_link_of_meet {A C : StratifiedComplex D.Label 0} {f : ℕ → ℕ} {v : ℕ}
    (h : MeetAlong A C N.complex.faces f) (hf : Set.InjOn f N.complex.vertices)
    (hv : v ∈ N.complex.vertices) {s : Finset ℕ} (hA : s ∈ (A.link (f v)).faces)
    (hC : s ∈ (C.link (f v)).faces) :
    ∃ t ∈ (N.complex.link v).faces, t.image f = s := by
  obtain ⟨hvs, hne, hA'⟩ := mem_faces_link.1 hA
  obtain ⟨t, ht, hts, -⟩ := h.exists_image _ hA' (mem_faces_link.1 hC).2.2
  obtain ⟨w, hw, hwv⟩ := mem_image.1 (hts.symm ▸ mem_insert_self (f v) s)
  obtain rfl : w = v := hf (mem_vertices_of_mem ht hw) hv hwv
  have himg : (t.erase w).image f = s := by
    refine subset_antisymm (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      obtain ⟨hxw, hxt⟩ := mem_erase.1 hx
      exact (mem_insert.1 (hts ▸ mem_image_of_mem f hxt)).resolve_left fun h =>
        hxw (hf (mem_vertices_of_mem ht hxt) hv h)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 (hts.symm ▸ mem_insert_of_mem hp)
      exact mem_image_of_mem f (mem_erase.2 ⟨fun h => hvs (h ▸ hp), hx⟩)
  exact ⟨_, mem_faces_link.2 ⟨notMem_erase w t, image_nonempty.1 (himg.symm ▸ hne),
    by rwa [insert_erase hw]⟩, himg⟩

theorem mem_vertices_collar {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds)
    (hV : V.HasEnds) {u : ℕ} (hu : u ∈ ((prism N.complex).map (collarMap W V)).vertices) :
    ∃ v ∈ N.complex.vertices,
      u = 3 * W.outMap v ∨ u = 3 * v + 1 ∨ u = 3 * V.inMap v + 2 := by
  rw [vertices_map (injOn_collarMap hW hV)] at hu
  obtain ⟨p, hp, rfl⟩ := hu
  refine ⟨p / 3, mem_vertices_prism.1 hp, ?_⟩
  rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
  · exact Or.inl (collarMap_low W V h)
  · exact Or.inr (Or.inl (by rw [collarMap_mid W V h]; omega))
  · exact Or.inr (Or.inr (collarMap_high W V h))

/-- The composite of decorated bordisms is one. -/
theorem IsDecorated.comp {W : Prebordism M N} {V : Prebordism N P} (hW : W.IsDecorated)
    (hV : V.IsDecorated) : (W.comp V).IsDecorated := by
  have hW' := hW.toHasEnds
  have hV' := hV.toHasEnds
  obtain ⟨sA, sC, sB⟩ := subs_comp hW' hV'
  set A := W.complex.map (3 * ·)
  set C := (prism N.complex).map (collarMap W V)
  set B := V.complex.map (3 * · + 2)
  have hAB := Set.disjoint_left.1 (disjoint_map_three W.complex V.complex)
  have hlink : ∀ u, (W.comp V).complex.link u = ((A.link u).union (C.link u)).union (B.link u) :=
    fun u => by rw [comp_complex, link_union, link_union]
  have hA : ∀ a, 3 * a ∉ B.vertices := fun a h => by
    have := mod_of_mem_map_three_add_two h; omega
  have hB : ∀ a, 3 * a + 2 ∉ A.vertices := fun a h => by
    have := mod_of_mem_map_three h; omega
  have hCA : ∀ a, a ∉ W.outMap '' N.complex.vertices → 3 * a ∉ C.vertices := fun a ha h => by
    obtain ⟨v, hv, he⟩ := mem_vertices_collar hW' hV' h
    rcases he with he | he | he <;> try omega
    exact ha ⟨v, hv, by omega⟩
  have hCB : ∀ a, a ∉ V.inMap '' N.complex.vertices → 3 * a + 2 ∉ C.vertices := fun a ha h => by
    obtain ⟨v, hv, he⟩ := mem_vertices_collar hW' hV' h
    rcases he with he | he | he <;> try omega
    exact ha ⟨v, hv, by omega⟩
  have lA : ∀ a, a ∈ W.complex.vertices → a ∉ W.outMap '' N.complex.vertices →
      (W.comp V).complex.link (3 * a) = (W.complex.link a).map (3 * ·) := fun a ha hao => by
    rw [hlink, link_eq_empty (hA a), link_eq_empty (hCA a hao), union_empty, union_empty]
    exact link_map (injOn_three _) ha
  have lB : ∀ a, a ∈ V.complex.vertices → a ∉ V.inMap '' N.complex.vertices →
      (W.comp V).complex.link (3 * a + 2) = (V.complex.link a).map (3 * · + 2) := fun a ha hai => by
    rw [hlink, link_eq_empty (hB a), link_eq_empty (hCB a hai), empty_union, empty_union]
    exact link_map (f := fun x => 3 * x + 2) (injOn_three_add_two _) ha
  refine { toHasEnds := hW'.comp hV', isModelled := fun u hu hui huo => ?_,
           cone_in := fun v hv => ?_, cone_out := fun v hv => ?_ }
  · have hcases : u ∈ A.vertices ∨ u ∈ C.vertices ∨ u ∈ B.vertices := by
      rw [comp_complex, vertices_union, vertices_union] at hu
      exact hu.elim (fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)) fun h => Or.inr (Or.inr h)
    have interfaceLow : ∀ v ∈ N.complex.vertices,
        IsModelledAt D.adjacency (W.comp V).complex (3 * W.outMap v) := fun v hv => by
      have hlab : (W.comp V).complex.label {3 * W.outMap v} = N.complex.label {v} := by
        have h := image_out_mem_faces hW' (s := {v}) hv
        rw [← image_singleton (f := (3 * ·)), ← image_singleton (f := W.outMap),
          sA.label_eq _ ((mem_faces_map (injOn_three _)).2 ⟨_, h, rfl⟩),
          label_map_image (injOn_three _) (subset_vertexFinset h)]
        exact hW'.label_out _ hv
      have e₂ := (hW.cone_out v hv).map (f := (3 * ·)) (injOn_three _)
      rw [← link_map (injOn_three _) (outMap_mem_vertices hW' hv)] at e₂
      have e₁ := ((isDecorated_cylinder N).cone_in v hv).map (f := collarMap W V)
        ((injOn_collarMap hW' hV').mono vertices_link_subset)
      rw [show (cylinder N).complex = prism N.complex from rfl, ← link_map (injOn_collarMap hW' hV')
        (inMap_mem_vertices (hasEnds_cylinder N) hv)] at e₁
      have hf : (collarMap W V ∘ (cylinder N).inMap) = fun x => 3 * W.outMap x := funext fun x => by
        show collarMap W V (3 * x) = _
        rw [collarMap_low W V (by omega), show 3 * x / 3 = x by omega]
      have hfv := congrFun hf v
      simp only [Function.comp_apply] at hfv
      rw [hf, hfv] at e₁
      refine isModelledAt_of_link_cones hv _ _ hlab _ _ (sC.link _) (sA.link _) ?_ _
        (fun s hs₁ hs₂ => exists_link_of_meet (meet_left hW' hV')
          ((injOn_three Set.univ).comp hW'.injOn_out (Set.mapsTo_univ _ _)) hv hs₂ hs₁) e₁ e₂
      rw [hlink, link_eq_empty (hA _), union_empty, faces_union, Set.union_comm]
    have interfaceHigh : ∀ v ∈ N.complex.vertices,
        IsModelledAt D.adjacency (W.comp V).complex (3 * V.inMap v + 2) := fun v hv => by
      have hlab : (W.comp V).complex.label {3 * V.inMap v + 2} = N.complex.label {v} := by
        have h := image_in_mem_faces hV' (s := {v}) hv
        rw [← image_singleton (f := (3 * · + 2)), ← image_singleton (f := V.inMap),
          sB.label_eq _ ((mem_faces_map (injOn_three_add_two _)).2 ⟨_, h, rfl⟩),
          label_map_image (injOn_three_add_two _) (subset_vertexFinset h)]
        exact hV'.label_in _ hv
      have e₁ := (hV.cone_in v hv).map (f := (3 * · + 2)) (injOn_three_add_two _)
      rw [← link_map (f := (3 * · + 2)) (injOn_three_add_two _)
        (inMap_mem_vertices hV' hv)] at e₁
      have e₂ := ((isDecorated_cylinder N).cone_out v hv).map (f := collarMap W V)
        ((injOn_collarMap hW' hV').mono vertices_link_subset)
      rw [show (cylinder N).complex = prism N.complex from rfl, ← link_map (injOn_collarMap hW' hV')
        (outMap_mem_vertices (hasEnds_cylinder N) hv)] at e₂
      have hf : (collarMap W V ∘ (cylinder N).outMap) = fun x => 3 * V.inMap x + 2 :=
        funext fun x => by
          show collarMap W V (3 * x + 2) = _
          rw [collarMap_high W V (by omega), show (3 * x + 2) / 3 = x by omega]
      have hfv := congrFun hf v
      simp only [Function.comp_apply] at hfv
      rw [hf, hfv] at e₂
      refine isModelledAt_of_link_cones hv _ _ hlab _ _ (sB.link _) (sC.link _) ?_ _
        (fun s hs₁ hs₂ => exists_link_of_meet (meet_right' hW' hV')
          ((injOn_three_add_two Set.univ).comp hV'.injOn_in (Set.mapsTo_univ _ _)) hv hs₂ hs₁) e₁ e₂
      rw [hlink, link_eq_empty (hB _), empty_union, faces_union, Set.union_comm]
    rcases hcases with h | h | h
    · rw [vertices_map (injOn_three _)] at h
      obtain ⟨a, ha, rfl⟩ := h
      by_cases hao : a ∈ W.outMap '' N.complex.vertices
      · obtain ⟨v, hv, rfl⟩ := hao
        exact interfaceLow v hv
      · have hm := (hW.isModelled a ha (fun ⟨v, hv, he⟩ => hui ⟨v, hv, by rw [← he]; rfl⟩) hao).map
          (injOn_three _) ha
        exact hm.of_sub sA ((vertices_map (injOn_three _)).ge ⟨a, ha, rfl⟩)
          ((lA a ha hao).trans (link_map (injOn_three _) ha).symm)
    · obtain ⟨v, hv, he⟩ := mem_vertices_collar hW' hV' h
      rcases he with rfl | rfl | rfl
      · exact interfaceLow v hv
      · have hmid : 3 * v + 1 ∈ (prism N.complex).vertices :=
          mem_vertices_prism.2 (by rwa [show (3 * v + 1) / 3 = v by omega])
        have hm := (isModelledAt_cylinder N hv).map (injOn_collarMap hW' hV') hmid
        rw [collarMap_mid W V (by omega)] at hm
        refine hm.of_sub sC h ?_
        have hA' : 3 * v + 1 ∉ A.vertices := fun h => by have := mod_of_mem_map_three h; omega
        have hB' : 3 * v + 1 ∉ B.vertices := fun h => by
          have := mod_of_mem_map_three_add_two h; omega
        rw [hlink, link_eq_empty hA', link_eq_empty hB', StratifiedComplex.empty_union, union_empty]
      · exact interfaceHigh v hv
    · rw [vertices_map (injOn_three_add_two _)] at h
      obtain ⟨a, ha, rfl⟩ := h
      by_cases hai : a ∈ V.inMap '' N.complex.vertices
      · obtain ⟨v, hv, rfl⟩ := hai
        exact interfaceHigh v hv
      · have hm := (hV.isModelled a ha hai (fun ⟨v, hv, he⟩ => huo ⟨v, hv, by rw [← he]; rfl⟩)).map
          (injOn_three_add_two _) ha
        exact hm.of_sub sB ((vertices_map (injOn_three_add_two _)).ge ⟨a, ha, rfl⟩)
          ((lB a ha hai).trans (link_map (f := fun x => 3 * x + 2) (injOn_three_add_two _) ha).symm)
  · have h := (hW.cone_in v hv).map (f := (3 * ·)) (injOn_three _)
    rw [← lA _ (inMap_mem_vertices hW' hv)
      (Set.disjoint_left.1 hW'.disjoint_ends ⟨v, hv, rfl⟩)] at h
    exact h
  · have h := (hV.cone_out v hv).map (f := (3 * · + 2)) (injOn_three_add_two _)
    rw [← lB _ (outMap_mem_vertices hV' hv)
      (Set.disjoint_right.1 hV'.disjoint_ends ⟨v, hv, rfl⟩)] at h
    exact h

/-- The disjoint union of decorated bordisms is one. -/
theorem IsDecorated.tensor {W : Prebordism M N} {V : Prebordism M' N'} (hW : W.IsDecorated)
    (hV : V.IsDecorated) : (W.tensor V).IsDecorated := by
  have hd := disjoint_map_two W.complex V.complex
  have sA : Sub (W.complex.map (2 * ·)) (W.tensor V).complex := Sub.union_left _ _
  have sB : Sub (V.complex.map (2 * · + 1)) (W.tensor V).complex := Sub.union_right_of_disjoint hd
  have i2 := injOn_two_mul
  have i21 := injOn_two_mul_add_one
  have hev : ∀ a, 2 * a ∉ (V.complex.map (2 * · + 1)).vertices := fun a h => by
    rw [vertices_map (i21 _)] at h
    obtain ⟨b, -, hb⟩ := h
    simp only at hb
    omega
  have hod : ∀ a, 2 * a + 1 ∉ (W.complex.map (2 * ·)).vertices := fun a h => by
    rw [vertices_map (i2 _)] at h
    obtain ⟨b, -, hb⟩ := h
    simp only at hb
    omega
  have lA : ∀ a ∈ W.complex.vertices, (W.tensor V).complex.link (2 * a) =
      (W.complex.link a).map (2 * ·) := fun a ha =>
    (link_union_left_of_notMem (hev a)).trans (link_map (i2 _) ha)
  have lB : ∀ a ∈ V.complex.vertices, (W.tensor V).complex.link (2 * a + 1) =
      (V.complex.link a).map (2 * · + 1) := fun a ha =>
    (link_union_right_of_notMem (hod a)).trans (link_map (f := fun x => 2 * x + 1) (i21 _) ha)
  -- the end cones
  have cones : ∀ {X Y : DefectObj D} (g h : ℕ → ℕ) (κ : ℤˣ),
      (∀ v ∈ X.complex.vertices, g v ∈ W.complex.vertices) →
      (∀ v ∈ Y.complex.vertices, h v ∈ V.complex.vertices) →
      (∀ v ∈ X.complex.vertices, EquivalentRel (X.complex.link v).faces
        (W.complex.link (g v), g) (X.complex.endCone v κ, (· + 1))) →
      (∀ v ∈ Y.complex.vertices, EquivalentRel (Y.complex.link v).faces
        (V.complex.link (h v), h) (Y.complex.endCone v κ, (· + 1))) →
      ∀ u ∈ (X.tensor Y).complex.vertices, EquivalentRel ((X.tensor Y).complex.link u).faces
        ((W.tensor V).complex.link (if u % 2 = 0 then 2 * g (u / 2) else 2 * h (u / 2) + 1),
          fun v => if v % 2 = 0 then 2 * g (v / 2) else 2 * h (v / 2) + 1)
        ((X.tensor Y).complex.endCone u κ, (· + 1)) := by
    intro X Y g h κ hgm hhm hg hh u hu
    rcases mem_vertices_tensor X Y u hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rw [ite_two_mul, lA _ (hgm v hv)]
      have hn : 2 * v ∉ (Y.complex.map (2 * · + 1)).vertices := fun h' => by
        rw [vertices_map (i21 _)] at h'
        obtain ⟨b, -, hb⟩ := h'
        simp only at hb
        omega
      simp only [DefectObj.tensor]
      rw [link_union_left_of_notMem hn,
        endCone_of_sub (Sub.union_left _ _) ((vertices_map (i2 _)).ge ⟨v, hv, rfl⟩)
          (link_union_left_of_notMem hn)]
      exact (hg v hv).transport (i2 _) hv (i2 _) fun w _ => ite_two_mul g h w
    · rw [ite_two_mul_add_one, lB _ (hhm v hv)]
      have hn : 2 * v + 1 ∉ (X.complex.map (2 * ·)).vertices := fun h' => by
        rw [vertices_map (i2 _)] at h'
        obtain ⟨b, -, hb⟩ := h'
        simp only at hb
        omega
      simp only [DefectObj.tensor]
      rw [link_union_right_of_notMem hn,
        endCone_of_sub (Sub.union_right_of_disjoint (disjoint_map_two _ _))
          ((vertices_map (i21 _)).ge ⟨v, hv, rfl⟩) (link_union_right_of_notMem hn)]
      exact (hh v hv).transport (f := fun x => 2 * x + 1) (g := fun x => 2 * x + 1) (i21 _) hv
        (i21 _) fun w _ => ite_two_mul_add_one g h w
  refine
    { toHasEnds := hW.toHasEnds.tensor hV.toHasEnds
      isModelled := ?_
      cone_in := cones _ _ _ (fun _ hv => inMap_mem_vertices hW.toHasEnds hv)
        (fun _ hv => inMap_mem_vertices hV.toHasEnds hv) hW.cone_in hV.cone_in
      cone_out := cones _ _ _ (fun _ hv => outMap_mem_vertices hW.toHasEnds hv)
        (fun _ hv => outMap_mem_vertices hV.toHasEnds hv) hW.cone_out hV.cone_out }
  intro u hu hi ho
  rcases (vertices_union (P := W.complex.map (2 * ·)) (Q := V.complex.map (2 * · + 1))).subset hu
    with h | h
  · have h' := h
    rw [vertices_map (i2 _)] at h
    obtain ⟨a, ha, rfl⟩ := h
    refine ((hW.isModelled a ha ?_ ?_).map (i2 _) ha).of_sub sA h'
      (link_union_left_of_notMem (hev a))
    · rintro ⟨v, hv, rfl⟩
      exact hi ⟨2 * v, vertices_union.ge (Or.inl ((vertices_map (i2 _)).ge ⟨v, hv, rfl⟩)),
        ite_two_mul W.inMap V.inMap v⟩
    · rintro ⟨v, hv, rfl⟩
      exact ho ⟨2 * v, vertices_union.ge (Or.inl ((vertices_map (i2 _)).ge ⟨v, hv, rfl⟩)),
        ite_two_mul W.outMap V.outMap v⟩
  · have h' := h
    rw [vertices_map (i21 _)] at h
    obtain ⟨a, ha, rfl⟩ := h
    refine ((hV.isModelled a ha ?_ ?_).map (i21 _) ha).of_sub sB h'
      (link_union_right_of_notMem (hod a))
    · rintro ⟨v, hv, rfl⟩
      exact hi ⟨2 * v + 1, vertices_union.ge (Or.inr ((vertices_map (i21 _)).ge ⟨v, hv, rfl⟩)),
        ite_two_mul_add_one W.inMap V.inMap v⟩
    · rintro ⟨v, hv, rfl⟩
      exact ho ⟨2 * v + 1, vertices_union.ge (Or.inr ((vertices_map (i21 _)).ge ⟨v, hv, rfl⟩)),
        ite_two_mul_add_one W.outMap V.outMap v⟩

/-- The cylinder read on a renumbering of the object is a decorated bordism to it. -/
theorem isDecorated_renumber {f : ℕ → ℕ} (hf : Set.InjOn f M.complex.vertices)
    (hN : N.complex = M.complex.map f) : (renumber M N f).IsDecorated := by
  have hinv : ∀ v ∈ M.complex.vertices,
      Function.invFunOn f M.complex.vertices (f v) = v := fun v hv => hf.leftInvOn_invFunOn hv
  have hvN : ∀ w ∈ N.complex.vertices, ∃ v ∈ M.complex.vertices, f v = w := fun w hw => by
    rw [hN, vertices_map hf] at hw
    exact hw
  have hc := hasEnds_cylinder M
  refine { injOn_in := hc.injOn_in, injOn_out := ?_, label_in := hc.label_in, label_out := ?_,
           disjoint_ends := ?_, isModelled := fun p hp hi ho => ?_,
           cone_in := (isDecorated_cylinder M).cone_in, cone_out := ?_ }
  · intro w hw w' hw' h
    obtain ⟨v, hv, rfl⟩ := hvN w hw
    obtain ⟨v', hv', rfl⟩ := hvN w' hw'
    simp only [renumber, hinv v hv, hinv v' hv', Prebordism.outMap_mk] at h
    rw [show v = v' by omega]
  · intro t ht
    rw [hN] at ht
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht
    rw [hN, label_map_image hf (subset_vertexFinset hs), image_image]
    refine Eq.trans (congrArg _ (image_congr fun v hv => ?_)) (hc.label_out s hs)
    show 3 * Function.invFunOn f M.complex.vertices (f v) + 2 = _
    rw [hinv v (mem_vertices_of_mem hs hv)]
    rfl
  · refine Set.disjoint_left.2 fun p ⟨a, _, ha⟩ ⟨b, _, hb⟩ => ?_
    simp only [renumber, Prebordism.inMap_mk, Prebordism.outMap_mk] at ha hb
    omega
  · refine (isDecorated_cylinder M).isModelled p hp hi ?_
    rintro ⟨v, hv, rfl⟩
    refine ho ⟨f v, ?_, ?_⟩
    · rw [hN, vertices_map hf]; exact ⟨v, hv, rfl⟩
    · show 3 * Function.invFunOn f M.complex.vertices (f v) + 2 = _
      rw [hinv v hv]
      rfl
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := hvN w hw
    rw [hN]
    show EquivalentRel _ ((prism M.complex).link
      (3 * Function.invFunOn f M.complex.vertices (f v) + 2), _) _
    rw [hinv v hv]
    have h := (cone_out_cylinder M hv).transport hf hv
      (Set.injOn_id ((prism M.complex).link (3 * v + 2)).vertices)
      (m' := fun w => 3 * Function.invFunOn f M.complex.vertices w + 2)
      (fun x hx => by simp only [id_eq, hinv x hx])
    rwa [map_id] at h

end Prebordism

end DefectTQFT

end

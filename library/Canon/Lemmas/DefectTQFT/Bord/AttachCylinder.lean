/-
Unions along a common end and cylinders attached to an incoming end.
-/
import Canon.Lemmas.DefectTQFT.Bord.Validity

/-!
# Unions along a common end

* `DefectTQFT.Prebordism.exists_iso_prism_stack`: two cylinders glued along an end are a cylinder.
* `DefectTQFT.Prebordism.isoRelEnds_union`: when a cylinder after `W` is absorbed, the union of
  `W` and `V` along their common end is isomorphic to their composite.
* `DefectTQFT.Prebordism.attach V`: `V` with one cylinder attached to its incoming end; it is
  decorated as soon as `V` is modelled away from that end and the attaching vertices are.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

open StratifiedComplex

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {A C : StratifiedComplex L c} {B : Set (Finset ℕ)}
  {g k : ℕ → ℕ}

/-- Marks composed with a renaming mark the images. -/
theorem MeetAlong.image (h : MeetAlong A C B (g ∘ k)) :
    MeetAlong A C ((fun t => t.image k) '' B) g := by
  refine ⟨fun s hA hC => ?_, h.label_eq, h.orient_eq⟩
  obtain ⟨t, ht, hts, hinj⟩ := h.exists_image s hA hC
  refine ⟨t.image k, ⟨t, ht, rfl⟩, image_image.trans hts, fun a ha b hb he => ?_⟩
  obtain ⟨a, ha', rfl⟩ := mem_image.1 (mem_coe.1 ha)
  obtain ⟨b, hb', rfl⟩ := mem_image.1 (mem_coe.1 hb)
  rw [hinj ha' hb' he]

end StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M N P : DefectObj D}

namespace Prebordism

/-- The links of complexes meeting along an object meet along the link in it. -/
theorem meetAlong_link {A C : StratifiedComplex D.Label 0} {g : ℕ → ℕ} {v : ℕ}
    (h : MeetAlong A C N.complex.faces g) (hg : Set.InjOn g N.complex.vertices)
    (hv : v ∈ N.complex.vertices) :
    MeetAlong (A.link (g v)) (C.link (g v)) (N.complex.link v).faces g where
  exists_image s hA hC := by
    obtain ⟨t, ht, hts⟩ := exists_link_of_meet h hg hv hA hC
    exact ⟨t, ht, hts, hg.mono ((coe_subset_vertices ht).trans vertices_link_subset)⟩
  label_eq s hA hC := by
    rw [label_link_of_mem hA, label_link_of_mem hC]
    exact h.label_eq _ (mem_faces_link.1 hA).2.2 (mem_faces_link.1 hC).2.2
  orient_eq s hA hC := by
    rw [orient_link hA, orient_link hC, h.orient_eq _ ((isTop_link hA.mem_faces).1 hA)
      ((isTop_link hC.mem_faces).1 hC)]

/-- The renumbering of the lower of two cylinders stacked on each other, the upper one being
renumbered by `3 * · + 2`. -/
def stackMap (p : ℕ) : ℕ := if p % 3 = 2 then 3 * (3 * (p / 3)) + 2 else p

theorem injective_stackMap : Function.Injective stackMap := fun p q h => by
  simp only [stackMap] at h
  split_ifs at h <;> omega

/-- Two cylinders glued along an end are a cylinder, relative to the outer ends. -/
theorem exists_iso_prism_stack (N : DefectObj D) :
    ∃ e : Iso (((prism N.complex).map stackMap).union ((prism N.complex).map (3 * · + 2)))
        (prism N.complex),
      e.Fixes N.complex.faces (fun v => 3 * v) (fun v => 3 * v) ∧
      e.Fixes N.complex.faces (fun v => 3 * (3 * v + 2) + 2) (fun v => 3 * v + 2) := by
  let g : ℕ → (ℕ → ℝ) × ℝ := fun x =>
    if x % 3 = 2 then prismPlace 1 2 (x / 3) else prismPlace 0 1 x
  have hg₁ : g ∘ stackMap = prismPlace 0 1 := funext fun p => by
    rcases (show p % 3 = 2 ∨ p % 3 ≠ 2 by omega) with h | h
    · simp [g, stackMap, h, prismPlace, show (3 * (3 * (p / 3)) + 2) % 3 = 2 by omega,
        show (3 * (3 * (p / 3)) + 2) / 3 = 3 * (p / 3) by omega]
    · simp [g, stackMap, h]
  have hg₂ : (g ∘ fun p => 3 * p + 2) = prismPlace 1 2 := funext fun p => by
    simp [g, show (3 * p + 2) % 3 = 2 by omega, show (3 * p + 2) / 3 = p by omega]
  have h₁ := IsProduct.map (f := stackMap) injective_stackMap.injOn
    (hg₁ ▸ isProduct_prism (M := N.complex) (a := 0) (b := 1) one_pos)
  have h₂ := IsProduct.map (f := fun p => 3 * p + 2) (injOn_three_add_two _)
    (hg₂ ▸ isProduct_prism (M := N.complex) (a := 1) (b := 2) one_lt_two)
  have e₁ : (stackMap ∘ fun v => 3 * v) = fun v => 3 * v :=
    funext fun v => by simp [stackMap]
  have e₂ : (stackMap ∘ fun v => 3 * v + 2) = (fun p => 3 * p + 2) ∘ fun v => 3 * v :=
    funext fun v => by
      simp [stackMap, show (3 * v + 2) % 3 = 2 by omega, show (3 * v + 2) / 3 = v by omega]
  rw [e₁, e₂] at h₁
  exact IsProduct.exists_iso zero_le_two (h₁.union one_pos one_lt_two h₂)
    (isProduct_prism (M := N.complex) zero_lt_two)

/-- When a cylinder after `W` is absorbed, a union of renamings of `W` and `V` along the common
end is isomorphic to the composite. -/
theorem isoRelEnds_union {W : Prebordism M N} {V : Prebordism N P} {U : Prebordism M P}
    (hW : W.HasEnds) (hV : V.HasEnds) (habs : (W.comp (cylinder N)).IsoRelEnds W) {r r' : ℕ → ℕ}
    (hr : Set.InjOn r W.complex.vertices) (hr' : Set.InjOn r' V.complex.vertices)
    (hmid : ∀ v ∈ N.complex.vertices, r (W.outMap v) = r' (V.inMap v))
    (hcap : ∀ s ∈ (W.complex.map r).faces, s ∈ (V.complex.map r').faces →
      ∃ t ∈ N.complex.faces, t.image (r ∘ W.outMap) = s)
    (hc : U.complex = (W.complex.map r).union (V.complex.map r'))
    (hi : ∀ v ∈ M.complex.vertices, U.inMap v = r (W.inMap v))
    (ho : ∀ v ∈ P.complex.vertices, U.outMap v = r' (V.outMap v)) :
    U.IsoRelEnds (W.comp V) := by
  have hN := hasEnds_cylinder N
  have hm : MeetAlong (W.complex.map r) (V.complex.map r') N.complex.faces (r ∘ W.outMap) :=
    meetAlong_of_end fun s hA hC => by
      obtain ⟨t, ht, rfl⟩ := hcap s hA hC
      have hout : ∀ v ∈ t, W.outMap v ∈ W.complex.vertices := fun v hv =>
        outMap_mem_vertices hW (mem_vertices_of_mem ht hv)
      refine ⟨t, ht, rfl, hr.comp (hW.injOn_out.mono (coe_subset_vertices ht)) hout, ?_, ?_⟩
      · rw [← image_image, label_map_image hr (subset_vertexFinset (image_out_mem_faces hW ht))]
        exact hW.label_out t ht
      · rw [show t.image (r ∘ W.outMap) = (t.image V.inMap).image r' by
            rw [image_image]
            exact image_congr fun v hv => hmid v (mem_vertices_of_mem ht hv),
          label_map_image hr' (subset_vertexFinset (image_in_mem_faces hV ht))]
        exact hV.label_in t ht
  -- the two cylinders after `W` become the one between `W` and `V`
  let q : ℕ → ℕ := fun x => if x % 3 = 0 then 3 * W.outMap (x / 3) else x
  have hq₁ : q ∘ stackMap = collarMap W (cylinder N) := funext fun p => by
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
    · simp [q, stackMap, h, collarMap_low]
    · simp [q, stackMap, h, collarMap_mid]
    · simp [q, stackMap, h, collarMap_high, cylinder]
  have hq₂ : (q ∘ fun p => 3 * p + 2) = fun p => 3 * p + 2 :=
    funext fun p => by simp [q, show (3 * p + 2) % 3 = 2 by omega]
  have hqi : Set.InjOn q (((prism N.complex).map stackMap).vertices ∪
      ((prism N.complex).map (3 * · + 2)).vertices) := by
    rintro x hx y hy he
    have key : ∀ z ∈ ((prism N.complex).map stackMap).vertices ∪
        ((prism N.complex).map (3 * · + 2)).vertices, z % 3 = 0 → z / 3 ∈ N.complex.vertices := by
      rintro z (hz | hz) h0
      · rw [vertices_map injective_stackMap.injOn] at hz
        obtain ⟨p, hp, rfl⟩ := hz
        rw [mem_vertices_prism] at hp
        simp only [stackMap] at h0 ⊢
        split_ifs at h0 ⊢ with h
        · omega
        · exact hp
      · have := mod_of_mem_map_three_add_two hz
        omega
    simp only [q] at he
    split_ifs at he with hx0 hy0 hy0
    · have := hW.injOn_out (key x hx hx0) (key y hy hy0) (by omega)
      omega
    · omega
    · omega
    · exact he
  obtain ⟨e₂, he₂i, he₂o⟩ := exists_iso_prism_stack N
  have hex := exists_fixes_map e₂ (f := q) (g := collarMap W V) (by rwa [vertices_union])
    (injOn_collarMap hW hV)
  rw [StratifiedComplex.map_union hqi,
    map_map injective_stackMap.injOn (hqi.mono (by
      rw [vertices_map injective_stackMap.injOn]; exact Set.subset_union_left)),
    map_map (injOn_three_add_two _) (hqi.mono (by
      rw [vertices_map (injOn_three_add_two _)]; exact Set.subset_union_right)), hq₁, hq₂] at hex
  obtain ⟨m, hm₂⟩ := hex
  obtain ⟨a, hai, hao⟩ := IsoRelEnds.refl hW
  obtain ⟨a', ha'⟩ := exists_fixes_map a (injOn_three _) (injOn_three _)
  have hmeet : MeetAlong (W.complex.map (3 * ·))
      (((prism N.complex).map (collarMap W (cylinder N))).union
        ((prism N.complex).map (3 * · + 2))) N.complex.faces (fun v => 3 * W.outMap v) :=
    (meet_left hW hN).union_right_of_disjoint (disjoint_map_three _ _)
  obtain ⟨u, hu⟩ := exists_fixes_union hmeet (meet_left hW hV) a' m (ha' _ _ _ hao)
    ((hm₂ _ _ _ he₂i).congr (fun _ _ v _ => by simp [q])
      fun _ _ v _ => by
        show collarMap W V (3 * v) = _
        rw [collarMap_low W V (by omega), show 3 * v / 3 = v by omega])
  have huo := hu _ _ _ (Or.inr ((hm₂ _ _ _ he₂o).congr
    (g' := fun v => 3 * V.inMap v + 2) (f' := fun v => 3 * (3 * v + 2) + 2)
    (fun _ _ v _ => by simp [q, show (3 * (3 * v + 2) + 2) % 3 = 2 by omega])
    fun _ _ v _ => by
      show collarMap W V (3 * v + 2) = _
      rw [collarMap_high W V (by omega), show (3 * v + 2) / 3 = v by omega]))
  have hui := hu _ _ _ (Or.inl (ha' _ _ _ hai))
  obtain ⟨e, hei, heo⟩ := habs
  have hc₀ : (W.comp (cylinder N)).complex = (W.complex.map (3 * ·)).union
      (((prism N.complex).map (collarMap W (cylinder N))).union
        ((prism N.complex).map (3 * · + 2))) := by
    rw [comp_complex, union_assoc]
    rfl
  obtain ⟨d, hdi, hdo⟩ : ∃ d : Iso W.complex
      ((W.complex.map (3 * ·)).union ((prism N.complex).map (collarMap W V))),
      d.Fixes M.complex.faces W.inMap (fun v => 3 * W.inMap v) ∧
      d.Fixes N.complex.faces W.outMap (fun v => 3 * V.inMap v + 2) := by
    revert e
    rw [hc₀]
    exact fun e hei heo => ⟨e.symm.trans u, hei.symm.trans hui, heo.symm.trans huo⟩
  have hex' := exists_fixes_map d (g := id) hr (Set.injOn_id _)
  rw [map_id] at hex'
  obtain ⟨d', hd'⟩ := hex'
  obtain ⟨b, hbi, hbo⟩ := IsoRelEnds.refl hV
  obtain ⟨b', hb'⟩ := exists_fixes_map b hr' (injOn_three_add_two _)
  obtain ⟨w, hw⟩ := exists_fixes_union hm (meet_right hW hV) d' b' (hd' _ _ _ hdo)
    ((hb' _ _ _ hbi).congr (fun s hs v hv => (hmid v (mem_vertices_of_mem hs hv)).symm)
      fun _ _ _ _ => rfl)
  have hwi := (hw _ _ _ (Or.inl (hd' _ _ _ hdi))).congr
    (fun s hs v hv => (hi v (mem_vertices_of_mem hs hv)).symm) (g' := (W.comp V).inMap)
    fun _ _ _ _ => rfl
  have hwo := (hw _ _ _ (Or.inr (hb' _ _ _ hbo))).congr
    (fun s hs v hv => (ho v (mem_vertices_of_mem hs hv)).symm) (g' := (W.comp V).outMap)
    fun _ _ _ _ => rfl
  unfold IsoRelEnds
  rw [hc, comp_complex]
  exact ⟨w, hwi, hwo⟩

/-- A bordism with one cylinder attached to its incoming end. -/
def attach (V : Prebordism N P) : Prebordism N P :=
  Prebordism.mk (((prism N.complex).map (collarMap (cylinder N) V)).union
    (V.complex.map (3 * · + 2))) (fun v => 3 * (3 * v + 2)) fun w => 3 * V.outMap w + 2

theorem collarMap_cylinder_low (V : Prebordism N P) (v : ℕ) :
    collarMap (cylinder N) V (3 * v) = 3 * (3 * v + 2) := by
  rw [collarMap_low _ V (by omega), show 3 * v / 3 = v by omega]
  rfl

theorem collarMap_three_mul_add_two (W : Prebordism M N) (V : Prebordism N P) (v : ℕ) :
    collarMap W V (3 * v + 2) = 3 * V.inMap v + 2 := by
  rw [collarMap_high W V (by omega), show (3 * v + 2) / 3 = v by omega]

theorem HasEnds.attach {V : Prebordism N P} (hV : V.HasEnds) : (attach V).HasEnds where
  injOn_in a _ b _ h := by
    simp only [Prebordism.attach, inMap_mk] at h
    omega
  injOn_out := (injOn_three_add_two Set.univ).comp hV.injOn_out (Set.mapsTo_univ _ _)
  label_in s hs := by
    have hN := hasEnds_cylinder N
    have hf := image_in_mem_faces hN hs
    rw [show s.image (Prebordism.attach V).inMap =
        (s.image (cylinder N).inMap).image (collarMap (cylinder N) V) by
      rw [image_image]
      exact image_congr fun v _ => (collarMap_cylinder_low V v).symm]
    exact ((Sub.union_left _ _).label_eq _
      ((mem_faces_map (injOn_collarMap hN hV)).2 ⟨_, hf, rfl⟩)).trans
      ((label_map_image (injOn_collarMap hN hV) (subset_vertexFinset hf)).trans (hN.label_in s hs))
  label_out s hs := by
    have hN := hasEnds_cylinder N
    have hf := image_out_mem_faces hV hs
    rw [show s.image (Prebordism.attach V).outMap = (s.image V.outMap).image (3 * · + 2) by
      rw [image_image]; rfl]
    exact ((Sub.union_right (meet_right' hN hV).label_eq (meet_right' hN hV).orient_eq).label_eq _
      ((mem_faces_map (injOn_three_add_two _)).2 ⟨_, hf, rfl⟩)).trans
      ((label_map_image (injOn_three_add_two _) (subset_vertexFinset hf)).trans (hV.label_out s hs))
  disjoint_ends := Set.disjoint_left.2 fun p ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by
    simp only [Prebordism.attach, inMap_mk, outMap_mk] at ha hb
    omega

/-- Attaching a cylinder is gluing one. -/
theorem isoRelEnds_attach {V : Prebordism N P} (hV : V.HasEnds) :
    (attach V).IsoRelEnds ((cylinder N).comp V) := by
  have hN := hasEnds_cylinder N
  refine isoRelEnds_union hN hV (isoRelEnds_cylinder_comp_cylinder N) (injOn_collarMap hN hV)
    (injOn_three_add_two _) (fun v _ => collarMap_three_mul_add_two _ V v) (fun s hA hC => ?_) rfl
    (fun v _ => (collarMap_cylinder_low V v).symm) fun _ _ => rfl
  obtain ⟨t, ht, hts, -⟩ := (meet_right' hN hV).exists_image s hA hC
  exact ⟨t, ht, (image_congr fun v _ => collarMap_three_mul_add_two _ V v).trans hts⟩

/-- A cylinder attached to the incoming end gives a decorated bordism if the complex is modelled
away from that end, has cones at the other, and the attaching vertices are modelled. -/
theorem isDecorated_attach {V : Prebordism N P} (hV : V.HasEnds)
    (hmod : ∀ a ∈ V.complex.vertices, a ∉ V.inMap '' N.complex.vertices →
      a ∉ V.outMap '' P.complex.vertices → IsModelledAt D.adjacency V.complex a)
    (hout : ∀ v ∈ P.complex.vertices, EquivalentRel (P.complex.link v).faces
      (V.complex.link (V.outMap v), V.outMap) (P.complex.endCone v 1, (· + 1)))
    (htop : ∀ v ∈ N.complex.vertices,
      IsModelledAt D.adjacency (attach V).complex (3 * V.inMap v + 2)) :
    (attach V).IsDecorated := by
  have hN := hasEnds_cylinder N
  have hκ := injOn_collarMap hN hV
  have hlink : ∀ u, (attach V).complex.link u =
      (((prism N.complex).map (collarMap (cylinder N) V)).link u).union
        ((V.complex.map (3 * · + 2)).link u) := fun u => link_union
  have sC : Sub ((prism N.complex).map (collarMap (cylinder N) V)) (attach V).complex :=
    Sub.union_left _ _
  have sB : Sub (V.complex.map (3 * · + 2)) (attach V).complex :=
    Sub.union_right (meet_right' hN hV).label_eq (meet_right' hN hV).orient_eq
  have hB : ∀ u, u % 3 ≠ 2 → u ∉ (V.complex.map (3 * · + 2)).vertices := fun u hu h =>
    hu (mod_of_mem_map_three_add_two h)
  have hC : ∀ a, a ∉ V.inMap '' N.complex.vertices →
      3 * a + 2 ∉ ((prism N.complex).map (collarMap (cylinder N) V)).vertices := fun a ha h => by
    obtain ⟨v, hv, he | he | he⟩ := mem_vertices_collar hN hV h
    · omega
    · omega
    · exact ha ⟨v, hv, by omega⟩
  have lB : ∀ a ∈ V.complex.vertices, a ∉ V.inMap '' N.complex.vertices →
      (attach V).complex.link (3 * a + 2) = (V.complex.link a).map (3 * · + 2) := fun a ha hai => by
    rw [hlink, link_eq_empty (hC a hai), StratifiedComplex.empty_union]
    exact link_map (f := fun x => 3 * x + 2) (injOn_three_add_two _) ha
  refine { toHasEnds := hV.attach, isModelled := fun u hu hui huo => ?_,
           cone_in := fun v hv => ?_, cone_out := fun v hv => ?_ }
  · rcases (vertices_union (P := (prism N.complex).map (collarMap (cylinder N) V))
      (Q := V.complex.map (3 * · + 2))).subset hu with h | h
    · obtain ⟨v, hv, rfl | rfl | rfl⟩ := mem_vertices_collar hN hV h
      · exact absurd ⟨v, hv, rfl⟩ hui
      · have hmid : 3 * v + 1 ∈ (prism N.complex).vertices :=
          mem_vertices_prism.2 (by rwa [show (3 * v + 1) / 3 = v by omega])
        have hm := (isModelledAt_cylinder N hv).map hκ hmid
        rw [collarMap_mid _ V (by omega)] at hm
        refine hm.of_sub sC h ?_
        rw [hlink, link_eq_empty (hB _ (by omega)), StratifiedComplex.union_empty]
      · exact htop v hv
    · have h' := h
      rw [vertices_map (injOn_three_add_two _)] at h
      obtain ⟨a, ha, rfl⟩ := h
      by_cases hai : a ∈ V.inMap '' N.complex.vertices
      · obtain ⟨v, hv, rfl⟩ := hai
        exact htop v hv
      · exact ((hmod a ha hai fun ⟨v, hv, he⟩ => huo ⟨v, hv, by rw [← he]; rfl⟩).map
          (injOn_three_add_two _) ha).of_sub sB h'
          ((lB a ha hai).trans (link_map (f := fun x => 3 * x + 2) (injOn_three_add_two _) ha).symm)
  · have h := (cone_in_cylinder N hv).map (f := collarMap (cylinder N) V)
      (hκ.mono vertices_link_subset)
    rw [← link_map hκ (mem_vertices_prism.2 (by rwa [show 3 * v / 3 = v by omega])),
      show (collarMap (cylinder N) V ∘ fun x => 3 * x) = (attach V).inMap from
        funext (collarMap_cylinder_low V),
      show collarMap (cylinder N) V (3 * v) = (attach V).inMap v from collarMap_cylinder_low V v]
      at h
    rw [show (attach V).complex.link ((attach V).inMap v) = _ from hlink _,
      link_eq_empty (hB _ (by show 3 * (3 * v + 2) % 3 ≠ 2; omega)),
      StratifiedComplex.union_empty]
    exact h
  · have h := (hout v hv).map (f := (3 * · + 2)) (injOn_three_add_two _)
    rw [← lB _ (outMap_mem_vertices hV hv)
      (Set.disjoint_right.1 hV.disjoint_ends ⟨v, hv, rfl⟩)] at h
    exact h

end Prebordism

end DefectTQFT

end

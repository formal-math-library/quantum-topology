/-
Tests of disjoint union.
-/
import Canon.DefectTQFT.Bord.Monoidal
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.Examples.Bordisms
import Canon.Lemmas.DefectTQFT.Bord.StructureMaps
import Canon.Lemmas.DefectTQFT.Bord.Validity
import Canon.Lemmas.FurtherTheory.DefectTQFT.DisjointUnion

/-!
# Tests of disjoint union of objects and of bordisms

* Both summands are kept with labels and signs and nothing joins them; union is commutative,
  associative and unital up to renaming vertices.
* The space of a union is the sum of the spaces, stratum by stratum, and up to isomorphism the
  union does not depend on the renamings of the vertices; points keep their signs, so that unions
  differing in one sign differ.
* On bordisms it gives a bordism between the unions with the given boundary, takes cylinders to
  cylinders, commutes with gluing, respects equivalence, and is the product of the morphisms that
  the bordisms represent; wall points keep their signs.
-/

noncomputable section

open Finset

namespace DefectTQFT.MonoidalSanity

open StratifiedComplex Witness

theorem tensor_point_summands :
    ((wallObj false 1).tensor (wallObj true (-1))).complex.label {0} = some (phase false) ∧
      ((wallObj false 1).tensor (wallObj true (-1))).complex.label {1} = some (phase true) := by
  have hd := disjoint_map_two (wallObj false 1).complex (wallObj true (-1)).complex
  have h0 : ({0} : Finset ℕ) ∈ (wallObj false 1).complex.faces := mem_vertices_wallObj.2 rfl
  have h1 : ({0} : Finset ℕ) ∈ (wallObj true (-1)).complex.faces := mem_vertices_wallObj.2 rfl
  constructor
  · exact (((Sub.union_left ((wallObj false 1).complex.map (2 * ·))
      ((wallObj true (-1)).complex.map (2 * · + 1))).label_eq _
        ((mem_faces_map (injOn_two_mul _)).2 ⟨_, h0, image_singleton _ _⟩))).trans
      ((label_map_image (injOn_two_mul _) (subset_vertexFinset h0)).trans rfl)
  · exact ((Sub.union_right_of_disjoint hd).label_eq _
      ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨_, h1, image_singleton _ _⟩)).trans
      ((label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset h1)).trans rfl)

theorem tensor_keeps_both : ∀ (n : ℕ) (D : DefectData.{0} n) (M N : DefectObj D) (s t : Finset ℕ),
    s ∈ M.complex.faces → t ∈ N.complex.faces →
    (M.tensor N).complex.label (s.image (2 * ·)) = M.complex.label s ∧
      (M.tensor N).complex.label (t.image (2 * · + 1)) = N.complex.label t ∧
      (M.complex.IsTop s →
        (M.tensor N).complex.orient (s.image (2 * ·)) = M.complex.orient s) := by
  intro n D M N s t hs ht
  have hA := Sub.union_left (M.complex.map (2 * ·)) (N.complex.map (2 * · + 1))
  have hmem : s.image (2 * ·) ∈ (M.complex.map (2 * ·)).faces :=
    (mem_faces_map (injOn_two_mul _)).2 ⟨s, hs, rfl⟩
  refine ⟨(hA.label_eq _ hmem).trans (label_map_image (injOn_two_mul _) (subset_vertexFinset hs)),
    ((Sub.union_right_of_disjoint (disjoint_map_two M.complex N.complex)).label_eq _
      ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨t, ht, rfl⟩)).trans
      (label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset ht)), fun htop => ?_⟩
  have hT : (M.complex.map (2 * ·)).IsTop (s.image (2 * ·)) := by
    obtain ⟨x, hx, hc⟩ := htop
    exact ⟨x, (label_map_image (injOn_two_mul _) (subset_vertexFinset hs)).trans hx, by
      rw [card_image_of_injOn (injOn_two_mul _)]; exact hc⟩
  refine ((hA.orient_eq _ hT).trans (orient_map_image (injOn_two_mul _) htop).2).trans ?_
  have hone : relabelSign (2 * ·) s = 1 := by
    rw [relabelSign, filter_false_of_mem, card_empty, pow_zero]
    rintro p - ⟨h, h'⟩
    omega
  rw [hone, mul_one]

theorem tensor_vertices : ∀ (n : ℕ) (D : DefectData.{0} n) (M N : DefectObj D) (u : ℕ),
    u ∈ (M.tensor N).complex.vertices ↔ (∃ v ∈ M.complex.vertices, u = 2 * v) ∨
      ∃ v ∈ N.complex.vertices, u = 2 * v + 1 := by
  refine fun n D M N u => ⟨mem_vertices_tensor M N u, ?_⟩
  rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
  · exact vertices_union.ge (Or.inl ((vertices_map (injOn_two_mul _)).ge ⟨v, hv, rfl⟩))
  · exact vertices_union.ge (Or.inr ((vertices_map (injOn_two_mul_add_one _)).ge ⟨v, hv, rfl⟩))

theorem tensor_joins_nothing : ∀ (n : ℕ) (D : DefectData.{0} n) (M N : DefectObj D) (a b : ℕ),
    ({2 * a, 2 * b + 1} : Finset ℕ) ∉ (M.tensor N).complex.faces := by
  intro n D M N a b h
  change ({2 * a, 2 * b + 1} : Finset ℕ) ∈
    ((M.complex.map (2 * ·)).union (N.complex.map (2 * · + 1))).faces at h
  rw [faces_union] at h
  rcases h with h | h <;> obtain ⟨r, -, hr⟩ := exists_of_mem_faces_map h
  · obtain ⟨c, -, hc⟩ := mem_image.1 (hr.symm ▸ mem_insert_of_mem
      (mem_singleton_self (2 * b + 1)) : 2 * b + 1 ∈ r.image (2 * ·))
    omega
  · obtain ⟨c, -, hc⟩ := mem_image.1 (hr.symm ▸ mem_insert_self (2 * a) _ :
      2 * a ∈ r.image (2 * · + 1))
    omega

theorem tensor_comm : ∀ (n : ℕ) (D : DefectData.{0} n) (M N : DefectObj D),
    (N.tensor M).complex = (M.tensor N).complex.map swapRename :=
  fun _ _ M N => DefectObj.complex_swap M N

theorem tensor_assoc : ∀ (n : ℕ) (D : DefectData.{0} n) (M N P : DefectObj D),
    (M.tensor (N.tensor P)).complex = ((M.tensor N).tensor P).complex.map assocRename :=
  fun _ _ M N P => DefectObj.complex_assoc M N P

theorem tensor_empty : ∀ (n : ℕ) (D : DefectData.{0} n) (M : DefectObj D),
    M.complex = (M.tensor (DefectObj.empty D)).complex.map (· / 2) ∧
      M.complex = ((DefectObj.empty D).tensor M).complex.map (· / 2) :=
  fun _ _ M => ⟨(map_half_right M.complex).symm, (map_half_left M.complex).symm⟩

theorem tensor_bordism_ends :
    Set.InjOn ((Prebordism.cylinder (wallObj false 1)).tensor
      (Prebordism.cylinder (wallObj true (-1)))).outMap ({0, 1} : Set ℕ) := by
  intro a ha b hb h
  have hT := (Prebordism.hasEnds_cylinder (wallObj false 1)).tensor
    (Prebordism.hasEnds_cylinder (wallObj true (-1)))
  refine hT.injOn_out ?_ ?_ h
  · rcases ha with rfl | rfl
    · exact (tensor_vertices 1 _ _ _ 0).2 (Or.inl ⟨0, mem_vertices_wallObj.2 rfl, rfl⟩)
    · exact (tensor_vertices 1 _ _ _ 1).2 (Or.inr ⟨0, mem_vertices_wallObj.2 rfl, rfl⟩)
  · rcases hb with rfl | rfl
    · exact (tensor_vertices 1 _ _ _ 0).2 (Or.inl ⟨0, mem_vertices_wallObj.2 rfl, rfl⟩)
    · exact (tensor_vertices 1 _ _ _ 1).2 (Or.inr ⟨0, mem_vertices_wallObj.2 rfl, rfl⟩)

theorem tensor_bordism_labels : ∀ M N : DefectObj wallData,
    M.complex = dots (n := 1) wallLabel {0, 1} (fun _ => wallPhase false) (fun _ => 1) →
    N.complex = dots (n := 1) wallLabel {0} (fun _ => wallPhase true) (fun _ => 1) →
    let T := (Prebordism.cylinder M).tensor (Prebordism.cylinder N)
    T.complex.label {T.inMap 2} = some (phase false) ∧
      T.complex.label {T.outMap 1} = some (phase true) := by
  intro M N hM hN T
  have hlM : ∀ p, p / 3 < 2 → (Prebordism.prism M.complex).label {p} = some (phase false) := by
    intro p hp
    change Prebordism.prismLabel M.complex _ = _
    rw [Prebordism.prismLabel, if_pos ⟨by simp, by simp⟩, image_singleton, hM,
      label_dots (by simp only [mem_insert, mem_singleton]; omega)]
  have hlN : (Prebordism.prism N.complex).label {2} = some (phase true) := by
    change Prebordism.prismLabel N.complex {2} = _
    rw [Prebordism.prismLabel, if_pos ⟨by simp, by simp⟩, image_singleton, hN,
      label_dots (by simp)]
  have hd := disjoint_map_two (Prebordism.prism M.complex) (Prebordism.prism N.complex)
  have h3 : ({3} : Finset ℕ) ∈ (Prebordism.prism M.complex).faces := by
    rw [mem_faces, hlM 3 (by omega)]; rfl
  have h2 : ({2} : Finset ℕ) ∈ (Prebordism.prism N.complex).faces := by
    rw [mem_faces, hlN]; rfl
  constructor
  · exact ((Sub.union_left ((Prebordism.prism M.complex).map (2 * ·))
      ((Prebordism.prism N.complex).map (2 * · + 1))).label_eq _
        ((mem_faces_map (injOn_two_mul _)).2 ⟨_, h3, image_singleton _ _⟩)).trans
      ((label_map_image (injOn_two_mul _) (subset_vertexFinset h3)).trans (hlM 3 (by omega)))
  · exact ((Sub.union_right_of_disjoint hd).label_eq _
      ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨_, h2, image_singleton _ _⟩)).trans
      ((label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset h2)).trans hlN)

theorem tensor_gives_bordism : ∀ (n : ℕ) (D : DefectData.{0} n) (M M' N N' : DefectObj D)
    (W : DefectBordism M N) (V : DefectBordism M' N'),
    ∃ U : DefectBordism (M.tensor M') (N.tensor N'),
      U.toPrebordism = W.toPrebordism.tensor V.toPrebordism := by
  intro n D M M' N N' W V
  have h := (Prebordism.isDecorated_toPrebordism W).tensor (Prebordism.isDecorated_toPrebordism V)
  exact ⟨⟨(W.toPrebordism.tensor V.toPrebordism).complex,
    (W.toPrebordism.tensor V.toPrebordism).inMap, (W.toPrebordism.tensor V.toPrebordism).outMap,
    h.injOn_in, h.injOn_out, h.label_in, h.label_out, h.disjoint_ends, h.isModelled, h.cone_in,
    h.cone_out⟩, rfl⟩

theorem tensor_cylinder : ∀ (n : ℕ) (D : DefectData.{0} n) (M N : DefectObj D),
    (Prebordism.cylinder (M.tensor N)).IsoRelEnds
      ((Prebordism.cylinder M).tensor (Prebordism.cylinder N)) :=
  fun _ _ M N => Prebordism.isoRelEnds_tensor_cylinder M N

theorem tensor_gluing : ∀ (n : ℕ) (D : DefectData.{0} n) (M M' N N' P P' : DefectObj D)
    (W : DefectBordism M N) (W' : DefectBordism M' N') (V : DefectBordism N P)
    (V' : DefectBordism N' P'),
    ((W.toPrebordism.tensor W'.toPrebordism).comp
      (V.toPrebordism.tensor V'.toPrebordism)).IsoRelEnds
        ((W.toPrebordism.comp V.toPrebordism).tensor (W'.toPrebordism.comp V'.toPrebordism)) :=
  fun _ _ _ _ _ _ _ _ W W' V V' => Prebordism.isoRelEnds_tensor_comp
    (Prebordism.isDecorated_toPrebordism W).toHasEnds
    (Prebordism.isDecorated_toPrebordism V).toHasEnds
    (Prebordism.isDecorated_toPrebordism W').toHasEnds
    (Prebordism.isDecorated_toPrebordism V').toHasEnds

/-- The space of a union of objects is the sum of their spaces, with their strata and labels. -/
theorem tensor_space : ∀ (n : ℕ) (D : DefectData.{0} n) (M N : DefectObj D),
    ∃ h : M.complex.Space ⊕ N.complex.Space ≃ₜ (M.tensor N).complex.Space,
      (∀ x, (M.tensor N).complex.labelAt (h (.inl x)) = M.complex.labelAt x) ∧
        ∀ y, (M.tensor N).complex.labelAt (h (.inr y)) = N.complex.labelAt y := by
  intro n D M N
  refine FurtherTheory.exists_sum_homeomorph (injOn_two_mul _) (injOn_two_mul_add_one _) ?_
  rw [← vertices_map (P := M.complex) (injOn_two_mul _),
    ← vertices_map (P := N.complex) (injOn_two_mul_add_one _)]
  exact disjoint_map_two _ _

/-- Any renamings with disjoint images give the same union up to isomorphism, labels and
orientations included. -/
theorem tensor_renamings : ∀ (n : ℕ) (D : DefectData.{0} n) (M N : DefectObj D) (f g : ℕ → ℕ),
    Set.InjOn f M.complex.vertices → Set.InjOn g N.complex.vertices →
    Disjoint (f '' M.complex.vertices) (g '' N.complex.vertices) →
    Equivalent (M.tensor N).complex ((M.complex.map f).union (N.complex.map g)) := by
  intro n D M N f g hf hg hd
  refine FurtherTheory.equivalent_union_map (injOn_two_mul _) (injOn_two_mul_add_one _) ?_ hf hg hd
  rw [← vertices_map (P := M.complex) (injOn_two_mul _),
    ← vertices_map (P := N.complex) (injOn_two_mul_add_one _)]
  exact disjoint_map_two _ _

/-- The signs in a union of two points. -/
theorem orient_point (b b' : Bool) (o o' : ℤˣ) :
    ((wallObj b o).tensor (wallObj b' o')).complex.orient {0} = o ∧
      ((wallObj b o).tensor (wallObj b' o')).complex.orient {1} = o' := by
  have h : ∀ (b : Bool) (o : ℤˣ), (wallObj b o).complex.label {0} = some (phase b) :=
    fun b o => label_dots (n := 1) (L := wallLabel) (s := {0}) (lab := fun _ => wallPhase b)
      (o := fun _ => o) (mem_singleton_self 0)
  have hd : Disjoint ((2 * ·) '' (wallObj b o).complex.vertices)
      ((2 * · + 1) '' (wallObj b' o').complex.vertices) := by
    rw [← vertices_map (injOn_two_mul _), ← vertices_map (injOn_two_mul_add_one _)]
    exact disjoint_map_two _ _
  have k := FurtherTheory.orient_union_map_singleton (injOn_two_mul _) (injOn_two_mul_add_one _) hd
  exact ⟨((k.1 0 _ (h b o) (index_eq_last (h b o)).2).2).trans (orient_dots (n := 1) (L := wallLabel) (s := {0}) (lab := fun _ => wallPhase b)
      (o := fun _ => o) (mem_singleton_self 0)),
    ((k.2 0 _ (h b' o') (index_eq_last (h b' o')).2).2).trans
      (orient_dots (n := 1) (L := wallLabel) (s := {0}) (lab := fun _ => wallPhase b')
        (o := fun _ => o') (mem_singleton_self 0))⟩

/-- The union of a positive and a negative point has exactly these two signed points. -/
theorem tensor_signed_points :
    let T := ((wallObj false 1).tensor (wallObj true (-1))).complex
    ∃ v w, v ≠ w ∧ (T.label {v} = some (phase false) ∧ T.orient {v} = 1) ∧
      (T.label {w} = some (phase true) ∧ T.orient {w} = -1) ∧
      ∀ u ∈ T.vertices, u = v ∨ u = w := by
  intro T
  refine ⟨0, 1, by decide, ⟨tensor_point_summands.1, ?_⟩, ⟨tensor_point_summands.2, ?_⟩,
    fun u hu => ?_⟩
  · exact (orient_point false true 1 (-1)).1
  · exact (orient_point false true 1 (-1)).2
  · rcases DefectTQFT.mem_vertices_tensor _ _ u hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rw [mem_vertices_wallObj.1 ha] <;> simp

/-- Changing the sign of one summand changes the union. -/
theorem tensor_sign_matters :
    ¬ Equivalent ((wallObj false 1).tensor (wallObj true (-1))).complex
      ((wallObj false 1).tensor (wallObj true 1)).complex := by
  intro h
  obtain ⟨v, w, -, -, ⟨hw, hwo⟩, -⟩ := tensor_signed_points
  obtain ⟨u, hu, huo⟩ := exists_of_equivalent h hw
  rw [hwo] at huo
  rcases DefectTQFT.mem_vertices_tensor _ _ u (show ({u} : Finset ℕ) ∈ _ by
      rw [mem_faces, hu]; rfl) with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    rw [mem_vertices_wallObj.1 ha] at huo <;> simp only [Nat.mul_zero, Nat.zero_add] at huo
  · rw [(orient_point false true 1 1).1] at huo; exact absurd huo (by decide)
  · rw [(orient_point false true 1 1).2] at huo; exact absurd huo (by decide)

/-- The ends of a union of bordisms carry the labels of the unions of their ends. -/
theorem tensor_bordism_boundary : ∀ (n : ℕ) (D : DefectData.{0} n) (M M' N N' : DefectObj D)
    (W : DefectBordism M N) (V : DefectBordism M' N'),
    let T := W.toPrebordism.tensor V.toPrebordism
    (∀ s ∈ (M.tensor M').complex.faces,
        T.complex.label (s.image T.inMap) = (M.tensor M').complex.label s) ∧
      ∀ s ∈ (N.tensor N').complex.faces,
        T.complex.label (s.image T.outMap) = (N.tensor N').complex.label s :=
  fun _ _ _ _ _ _ W V =>
    have h := (Prebordism.isDecorated_toPrebordism W).toHasEnds.tensor
      (Prebordism.isDecorated_toPrebordism V).toHasEnds
    ⟨h.label_in, h.label_out⟩

/-- A positive and a negative wall side by side keep their signs. -/
theorem tensor_bordism_walls :
    let T := (crossingBordism.toPrebordism.tensor backBordism.toPrebordism).complex
    (∃ v, T.label {v} = some wall ∧ T.orient {v} = 1) ∧
      ∃ w, T.label {w} = some wall ∧ T.orient {w} = -1 := by
  intro T
  have hd : Disjoint ((2 * ·) '' crossingBordism.toPrebordism.complex.vertices)
      ((2 * · + 1) '' backBordism.toPrebordism.complex.vertices) := by
    rw [← vertices_map (injOn_two_mul _), ← vertices_map (injOn_two_mul_add_one _)]
    exact disjoint_map_two _ _
  have k := FurtherTheory.orient_union_map_singleton (injOn_two_mul _) (injOn_two_mul_add_one _) hd
  have ht : ∀ (p q : Bool) (ε : ℤˣ),
      (crossing p q ε).IsTop {2} ∧ (crossing p q ε).orient {2} = ε := fun p q ε =>
    have h : (segment p q wall ε).IsTop {2} := ⟨wall, rfl, rfl⟩
    ⟨h, (orient_segment h).trans (if_pos rfl)⟩
  obtain ⟨a, a'⟩ := k.1 2 wall rfl (ht false true 1).1
  obtain ⟨b, b'⟩ := k.2 2 wall rfl (ht true false (-1)).1
  exact ⟨⟨_, a, a'.trans (ht false true 1).2⟩, ⟨_, b, b'.trans (ht true false (-1)).2⟩⟩

/-- The space of a union of bordisms is the sum of their spaces, with their strata and labels. -/
theorem tensor_bordism_space : ∀ (n : ℕ) (D : DefectData.{0} n) (M M' N N' : DefectObj D)
    (W : DefectBordism M N) (V : DefectBordism M' N'),
    let T := (W.toPrebordism.tensor V.toPrebordism).complex
    ∃ h : W.complex.Space ⊕ V.complex.Space ≃ₜ T.Space,
      (∀ x, T.labelAt (h (.inl x)) = W.complex.labelAt x) ∧
        ∀ y, T.labelAt (h (.inr y)) = V.complex.labelAt y := by
  intro n D M M' N N' W V
  refine FurtherTheory.exists_sum_homeomorph (injOn_two_mul _) (injOn_two_mul_add_one _) ?_
  rw [← vertices_map (P := W.complex) (injOn_two_mul _),
    ← vertices_map (P := V.complex) (injOn_two_mul_add_one _)]
  exact disjoint_map_two _ _

/-- Any renamings with disjoint images give the same union of bordisms up to isomorphism. -/
theorem tensor_bordism_renamings : ∀ (n : ℕ) (D : DefectData.{0} n) (M M' N N' : DefectObj D)
    (W : DefectBordism M N) (V : DefectBordism M' N') (f g : ℕ → ℕ),
    Set.InjOn f W.complex.vertices → Set.InjOn g V.complex.vertices →
    Disjoint (f '' W.complex.vertices) (g '' V.complex.vertices) →
    Equivalent (W.toPrebordism.tensor V.toPrebordism).complex
      ((W.complex.map f).union (V.complex.map g)) := by
  intro n D M M' N N' W V f g hf hg hd
  refine FurtherTheory.equivalent_union_map (injOn_two_mul _) (injOn_two_mul_add_one _) ?_ hf hg hd
  rw [← vertices_map (P := W.toPrebordism.complex) (injOn_two_mul _),
    ← vertices_map (P := V.toPrebordism.complex) (injOn_two_mul_add_one _)]
  exact disjoint_map_two _ _

/-- Union of representatives respects equivalence of bordisms. -/
theorem tensor_respects_equivalence : ∀ (n : ℕ) (D : DefectData.{0} n) (M M' N N' : DefectObj D)
    (W W' : DefectBordism M N) (V V' : DefectBordism M' N'), W.Equivalent W' → V.Equivalent V' →
    (W.toPrebordism.tensor V.toPrebordism).collared.IsoRelEnds
      (W'.toPrebordism.tensor V'.toPrebordism).collared :=
  fun _ _ _ _ _ _ W W' V V' hW hV =>
    Prebordism.CollarEquiv.tensor W.hasEnds W'.hasEnds V.hasEnds V'.hasEnds hW hV

/-- The product of the morphisms of two bordisms is represented by the union of their data. -/
theorem tensor_represents : ∀ (n : ℕ) (D : DefectData.{0} n) (M M' N N' : DefectObj D)
    (W : DefectBordism M N) (V : DefectBordism M' N'),
    ∃ U : DefectBordism (M.tensor M') (N.tensor N'),
      U.toPrebordism = W.toPrebordism.tensor V.toPrebordism ∧
        U.toHom = CategoryTheory.MonoidalCategoryStruct.tensorHom W.toHom V.toHom :=
  fun _ _ _ _ _ _ W V => ⟨W.tensor V, rfl, rfl⟩

end DefectTQFT.MonoidalSanity

end

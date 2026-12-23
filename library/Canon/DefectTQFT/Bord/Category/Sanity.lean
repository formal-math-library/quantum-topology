/-
Tests of the category of decorated defect bordisms.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.Examples.Bordisms
import Canon.Lemmas.DefectTQFT.Bord.Bisect
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.Bord.Renaming
import Canon.Lemmas.DefectTQFT.SmoothBord.Gray.Realisation
import Canon.Lemmas.DefectTQFT.SmoothBord.Gray.Value
import Canon.Lemmas.FurtherTheory.DefectBord.ClosedBordism
import Canon.Lemmas.FurtherTheory.DefectBord.LineBordism
import Canon.Lemmas.FurtherTheory.DefectBord.MarkedCircle
import Canon.Lemmas.FurtherTheory.DefectBord.SeparatedRenamings
import Canon.Lemmas.FurtherTheory.DefectBord.SphereObject
import Canon.Lemmas.FurtherTheory.DefectBord.UnionPresentation

/-!
# Tests of gluing, disjoint union and the category they form

The special cases that the source spells out are recovered: the morphisms from the empty manifold
to itself are the closed decorated manifolds up to homeomorphism; in dimension one, without
decorations, the morphisms are the stratified one-manifolds with parametrised boundary; with the
data of plain manifolds only links that are plain spheres are allowed; and in dimension three a
two-sphere with four signed points is an object.  Disjoint union is pinned in every presentation.
The category is compared with that of the bordisms with smooth strata, on which theories give linear
Gray categories as well.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe v u

namespace DefectTQFT.CategorySanity

open StratifiedComplex Witness

variable {n : ℕ} {D : DefectData.{u} n} {M M' N N' P Q : DefectObj D}

theorem orient_wallObj (b : Bool) (o : ℤˣ) : (wallObj b o).complex.orient {0} = o :=
  orient_dots (n := 1) (L := wallLabel) (s := {0}) (lab := fun _ => wallPhase b)
    (o := fun _ => o) (Finset.mem_singleton_self 0)

/-! ### The cylinder -/

theorem mem_vertices_cylinder (M : DefectObj D) (p : ℕ) :
    p ∈ (DefectBordism.cylinder M).complex.vertices ↔ p / 3 ∈ M.complex.vertices :=
  DefectTQFT.mem_vertices_prism

theorem cylinder_ends (M : DefectObj D) {v : ℕ} (hv : v ∈ M.complex.vertices) :
    (DefectBordism.cylinder M).inMap v ≠ (DefectBordism.cylinder M).outMap v ∧
      (DefectBordism.cylinder M).inMap v ∈ (DefectBordism.cylinder M).complex.vertices := by
  refine ⟨fun h => Set.disjoint_left.1 (DefectBordism.cylinder M).disjoint_ends ⟨v, hv, rfl⟩
    ⟨v, hv, h.symm⟩, ?_⟩
  exact Prebordism.inMap_mem_vertices (DefectBordism.cylinder M).hasEnds hv

theorem cylinder_point_faces (b : Bool) (o : ℤˣ) :
    (DefectBordism.cylinder (wallObj b o)).complex.label {0, 1} = some (phase b) ∧
      (DefectBordism.cylinder (wallObj b o)).complex.label {1, 2} = some (phase b) ∧
      (DefectBordism.cylinder (wallObj b o)).complex.label {0, 2} = none :=
  ⟨rfl, rfl, rfl⟩

theorem cylinder_point_orient (b : Bool) (o : ℤˣ) :
    (DefectBordism.cylinder (wallObj b o)).complex.orient {0, 1} = o ∧
      (DefectBordism.cylinder (wallObj b o)).complex.orient {1, 2} = o := by
  constructor
  · refine (Prebordism.orient_prism (K := (wallObj b o).complex) ⟨phase b, rfl, rfl⟩).trans ?_
    rw [show ({0, 1} : Finset ℕ).image (· / 3) = {0} by decide, orient_wallObj,
      show (({0, 1} : Finset ℕ).filter fun p => ∃ q ∈ ({0, 1} : Finset ℕ), q % 3 < p % 3).card = 1
        by decide]
    simp
  · refine (Prebordism.orient_prism (K := (wallObj b o).complex) ⟨phase b, rfl, rfl⟩).trans ?_
    rw [show ({1, 2} : Finset ℕ).image (· / 3) = {0} by decide, orient_wallObj,
      show (({1, 2} : Finset ℕ).filter fun p => ∃ q ∈ ({1, 2} : Finset ℕ), q % 3 < p % 3).card = 1
        by decide]
    simp

theorem cylinder_comp_equivalent (W : DefectBordism M N) :
    ((DefectBordism.cylinder M).comp W).Equivalent W :=
  Prebordism.cylinder_comp_collarEquiv W.hasEnds

theorem comp_cylinder_equivalent (W : DefectBordism M N) :
    (W.comp (DefectBordism.cylinder N)).Equivalent W :=
  Prebordism.comp_cylinder_collarEquiv W.hasEnds

/-! ### Gluing -/

theorem comp_contains_both (W : DefectBordism M N) (V : DefectBordism N P) {s t : Finset ℕ}
    (hs : s ∈ W.complex.faces) (ht : t ∈ V.complex.faces) :
    (W.comp V).complex.label (s.image (3 * ·)) = W.complex.label s ∧
      (W.comp V).complex.label (t.image (3 * · + 2)) = V.complex.label t :=
  ⟨Prebordism.label_comp_left W.hasEnds V.hasEnds hs,
    Prebordism.label_comp_right W.hasEnds V.hasEnds ht⟩

theorem comp_labels (W : DefectBordism M N) (V : DefectBordism N P) {s : Finset ℕ}
    {x : Σ i, D.Label i} (hs : (W.comp V).complex.label s = some x) :
    (∃ t, W.complex.label t = some x) ∨ (∃ t, N.complex.label t = some x) ∨
      ∃ t, V.complex.label t = some x :=
  Prebordism.exists_label_of_comp W.hasEnds V.hasEnds hs

theorem comp_ends (W : DefectBordism M N) (V : DefectBordism N P) {v : ℕ}
    (hv : v ∈ M.complex.vertices) {w : ℕ} (hw : w ∈ P.complex.vertices) :
    (W.comp V).inMap v = 3 * W.inMap v ∧ (W.comp V).outMap w = 3 * V.outMap w + 2 ∧
      (W.comp V).inMap v ∈ (W.comp V).complex.vertices ∧
      (W.comp V).outMap w ∈ (W.comp V).complex.vertices :=
  ⟨rfl, rfl, Prebordism.inMap_mem_vertices (W.comp V).hasEnds hv,
    Prebordism.outMap_mem_vertices (W.comp V).hasEnds hw⟩

theorem comp_glues_point (b : Bool) (o : ℤˣ) :
    ((DefectBordism.cylinder (wallObj b o)).comp
        (DefectBordism.cylinder (wallObj b o))).complex.label {1, 6} = some (phase b) ∧
      ((DefectBordism.cylinder (wallObj b o)).comp
        (DefectBordism.cylinder (wallObj b o))).complex.label {1, 2} = some (phase b) := by
  have h := (Prebordism.subs_comp (Prebordism.hasEnds_cylinder (wallObj b o))
    (Prebordism.hasEnds_cylinder (wallObj b o))).2.1
  have key : ∀ s : Finset ℕ, (Prebordism.prism (wallObj b o).complex).label s = some (phase b) →
      ((Prebordism.cylinder (wallObj b o)).comp
        (Prebordism.cylinder (wallObj b o))).complex.label (s.image (Prebordism.collarMap
          (Prebordism.cylinder (wallObj b o)) (Prebordism.cylinder (wallObj b o)))) =
        some (phase b) := fun s hs => by
    have hf : s ∈ (Prebordism.prism (wallObj b o).complex).faces := by rw [mem_faces, hs]; rfl
    have hi := Prebordism.injOn_collarMap (Prebordism.hasEnds_cylinder (wallObj b o))
      (Prebordism.hasEnds_cylinder (wallObj b o))
    rw [h.label_eq _ ((mem_faces_map hi).2 ⟨s, hf, rfl⟩),
      label_map_image hi (subset_vertexFinset hf), hs]
  exact ⟨key {1, 0} rfl, key {1, 2} rfl⟩

theorem comp_assoc_equivalent (W : DefectBordism M N) (V : DefectBordism N P)
    (U : DefectBordism P Q) : ((W.comp V).comp U).Equivalent (W.comp (V.comp U)) :=
  DefectBordism.toHom_eq_toHom_iff.1 (Category.assoc W.toHom V.toHom U.toHom)

/-! ### Disjoint union -/

theorem tensor_contains_both (W : DefectBordism M N) (V : DefectBordism M' N') {s t : Finset ℕ}
    (hs : s ∈ W.complex.faces) (ht : t ∈ V.complex.faces) :
    (W.tensor V).complex.label (s.image (2 * ·)) = W.complex.label s ∧
      (W.tensor V).complex.label (t.image (2 * · + 1)) = V.complex.label t := by
  have hd := disjoint_map_two W.complex V.complex
  constructor
  · exact ((Sub.union_left (W.complex.map (2 * ·)) (V.complex.map (2 * · + 1))).label_eq _
      ((mem_faces_map (injOn_two_mul _)).2 ⟨s, hs, rfl⟩)).trans
      (label_map_image (injOn_two_mul _) (subset_vertexFinset hs))
  · exact ((Sub.union_right_of_disjoint hd).label_eq _
      ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨t, ht, rfl⟩)).trans
      (label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset ht))

theorem tensor_joins_nothing (W : DefectBordism M N) (V : DefectBordism M' N') (a b : ℕ) :
    ({2 * a, 2 * b + 1} : Finset ℕ) ∉ (W.tensor V).complex.faces := by
  intro h
  change ({2 * a, 2 * b + 1} : Finset ℕ) ∈
    ((W.complex.map (2 * ·)).union (V.complex.map (2 * · + 1))).faces at h
  rw [faces_union] at h
  rcases h with h | h <;> obtain ⟨r, -, hr⟩ := exists_of_mem_faces_map h
  · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (hr.symm ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self (2 * b + 1)) : 2 * b + 1 ∈ r.image (2 * ·))
    omega
  · obtain ⟨c, -, hc⟩ := Finset.mem_image.1 (hr.symm ▸ Finset.mem_insert_self (2 * a) _ :
      2 * a ∈ r.image (2 * · + 1))
    omega

theorem tensor_cylinder_equivalent (M N : DefectObj D) :
    ((DefectBordism.cylinder M).tensor (DefectBordism.cylinder N)).Equivalent
      (DefectBordism.cylinder (M.tensor N)) :=
  DefectBordism.toHom_eq_toHom_iff.1 (id_tensorHom_id M N)

theorem tensor_comp_equivalent (W : DefectBordism M N) (V : DefectBordism N P)
    (W' : DefectBordism M' N') (V' : DefectBordism N' Q) :
    ((W.tensor W').comp (V.tensor V')).Equivalent ((W.comp V).tensor (W'.comp V')) :=
  DefectBordism.toHom_eq_toHom_iff.1
    (tensorHom_comp_tensorHom W.toHom W'.toHom V.toHom V'.toHom)

/-! ### The category -/

theorem toHom_surjective (φ : M ⟶ N) : ∃ W : DefectBordism M N, W.toHom = φ :=
  DefectBordism.exists_toHom_eq φ

theorem toHom_eq_iff (W V : DefectBordism M N) : W.toHom = V.toHom ↔ W.Equivalent V :=
  DefectBordism.toHom_eq_toHom_iff

theorem id_eq_cylinder (M : DefectObj D) : 𝟙 M = (DefectBordism.cylinder M).toHom :=
  rfl

theorem toHom_comp (W : DefectBordism M N) (V : DefectBordism N P) :
    W.toHom ≫ V.toHom = (W.comp V).toHom :=
  rfl

theorem new_label_survives (W V : DefectBordism M N) {s : Finset ℕ} {x : Σ i, D.Label i}
    (h : W.toHom = V.toHom) (hs : W.complex.label s = some x)
    (hM : ∀ t, M.complex.label t ≠ some x) (hN : ∀ t, N.complex.label t ≠ some x) :
    ∃ t, V.complex.label t = some x := by
  rcases Prebordism.exists_label_of_collarEquiv W.hasEnds V.hasEnds
    (DefectBordism.toHom_eq_toHom_iff.1 h) hs with h | ⟨t, ht⟩ | ⟨t, ht⟩
  exacts [h, absurd ht (hM t), absurd ht (hN t)]

theorem toHom_eq_of_triangulation (W V : DefectBordism M N) (e : Iso W.complex V.complex)
    (hi : e.Fixes M.complex.faces W.inMap V.inMap)
    (ho : e.Fixes N.complex.faces W.outMap V.outMap) : W.toHom = V.toHom :=
  DefectBordism.toHom_eq_of_isoRelEnds ⟨e, hi, ho⟩

theorem fixes_end_of_bisection {K : StratifiedComplex D.Label 1}
    {P Q : StratifiedComplex D.Label 0} {a b x : ℕ} (h : IsBisection P Q a b x) {e : Iso P Q}
    (he : e.Fixes {s | s ∈ P.faces ∧ x ∉ s} id id) {f : ℕ → ℕ}
    (hf : Set.InjOn f K.vertices) (hQ : ∀ s ∈ K.faces, s.image f ∈ Q.faces)
    (hedge : ∀ s ∈ K.faces, ¬(a ∈ s.image f ∧ b ∈ s.image f)) : e.Fixes K.faces f f := by
  refine Iso.Fixes.comp_image (m := id) (m' := id) hf fun t ht => he t ?_
  obtain ⟨s, hs, rfl⟩ := (mem_faces_map hf).1 ht
  have hx : x ∉ s.image f := fun hx => h.notMem (mem_vertices_of_mem (hQ s hs) hx)
  exact ⟨(h.mem_faces _).2 ⟨hedge s hs, Or.inl ⟨hx, hQ s hs⟩⟩, hx⟩

/-- Cutting any edge that lies in neither end, with all the simplices around it, at a new vertex
gives another triangulation of the bordism and the same morphism. -/
theorem toHom_eq_of_bisection (W V : DefectBordism M N) {a b x : ℕ}
    (h : IsBisection V.complex W.complex a b x)
    (hi : ∀ v ∈ M.complex.vertices, V.inMap v = W.inMap v)
    (ho : ∀ v ∈ N.complex.vertices, V.outMap v = W.outMap v)
    (ha : ∀ s ∈ M.complex.faces, ¬(a ∈ s.image W.inMap ∧ b ∈ s.image W.inMap))
    (hb : ∀ s ∈ N.complex.faces, ¬(a ∈ s.image W.outMap ∧ b ∈ s.image W.outMap)) :
    V.toHom = W.toHom := by
  obtain ⟨e, he⟩ := h.exists_iso
  have hWi : ∀ s ∈ M.complex.faces, s.image W.inMap ∈ W.complex.faces := fun s hs => by
    rw [mem_faces, W.label_in s hs]
    exact hs
  have hWo : ∀ s ∈ N.complex.faces, s.image W.outMap ∈ W.complex.faces := fun s hs => by
    rw [mem_faces, W.label_out s hs]
    exact hs
  exact toHom_eq_of_triangulation V W e
    ((fixes_end_of_bisection h he W.injOn_in hWi ha).congr
      (fun s hs v hv => (hi v (mem_vertices_of_mem hs hv)).symm) fun _ _ _ _ => rfl)
    ((fixes_end_of_bisection h he W.injOn_out hWo hb).congr
      (fun s hs v hv => (ho v (mem_vertices_of_mem hs hv)).symm) fun _ _ _ _ => rfl)

theorem crossing_two_triangulations :
    ∃ V : DefectBordism (wallObj false 1) (wallObj true 1), V.toHom = crossingBordism.toHom ∧
      V.complex.vertexFinset.card ≠ crossingBordism.complex.vertexFinset.card := by
  refine ⟨crossingBordism.comp (DefectBordism.cylinder (wallObj true 1)), ?_, ?_⟩
  · rw [← DefectBordism.toHom_comp, DefectBordism.toHom_cylinder, Category.comp_id]
  · have hmem : ∀ {v}, v ∈ crossingBordism.complex.vertices → 3 * v ∈
        (crossingBordism.comp (DefectBordism.cylinder (wallObj true 1))).complex.vertices :=
      fun {v} hv => by
        have h : (crossingBordism.comp (DefectBordism.cylinder (wallObj true 1))).complex.label
            (({v} : Finset ℕ).image (3 * ·)) = crossingBordism.complex.label {v} :=
          Prebordism.label_comp_left crossingBordism.hasEnds
            (DefectBordism.cylinder (wallObj true 1)).hasEnds hv
        rw [Finset.image_singleton] at h
        change (_ : Option _).isSome
        rw [h]
        exact hv
    have hlast := Prebordism.outMap_mem_vertices
      (crossingBordism.comp (DefectBordism.cylinder (wallObj true 1))).hasEnds
      (mem_vertices_wallObj.2 (rfl : (0 : ℕ) = 0))
    have hsub : ({3, 6, 9, 8} : Finset ℕ) ⊆
        (crossingBordism.comp (DefectBordism.cylinder (wallObj true 1))).complex.vertexFinset := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rw [mem_vertexFinset]
      rcases hv with rfl | rfl | rfl | rfl
      · exact hmem (v := 1) (mem_vertices_segment.2 (Or.inl rfl))
      · exact hmem (v := 2) (mem_vertices_segment.2 (Or.inr (Or.inl rfl)))
      · exact hmem (v := 3) (mem_vertices_segment.2 (Or.inr (Or.inr rfl)))
      · exact hlast
    have hle : crossingBordism.complex.vertexFinset ⊆ {1, 2, 3} := fun v hv => by
      simpa using mem_vertices_segment.1 (mem_vertexFinset.1 hv)
    have h4 := Finset.card_le_card hsub
    have h3 := Finset.card_le_card hle
    simp at h4 h3
    omega

theorem crossing_there_and_back_ne_id :
    crossingBordism.toHom ≫ backBordism.toHom ≠ 𝟙 (wallObj false 1) := by
  rw [DefectBordism.toHom_comp, ← DefectBordism.toHom_cylinder]
  intro h
  have hwall : ({2} : Finset ℕ) ∈ crossingBordism.complex.faces :=
    mem_vertices_segment.2 (Or.inr (Or.inl rfl))
  have hs := (comp_contains_both crossingBordism backBordism hwall
    (t := {2}) (mem_vertices_segment.2 (Or.inr (Or.inl rfl)))).1
  have hM : ∀ t, (wallObj false 1).complex.label t ≠ some wall := fun t ht => by
    obtain ⟨v, rfl⟩ := exists_eq_singleton (n := 1) (u := t)
      (show ((wallObj false 1).complex.label t).isSome by rw [ht]; rfl)
    have := congrArg Fin.val (index_eq_last ht).1
    simp at this
  obtain ⟨t, ht⟩ := new_label_survives _ _ h hs hM hM
  have h' : ((DefectBordism.cylinder (wallObj false 1)).complex.label t) = some wall := ht
  change (if _ then (wallObj false 1).complex.label (t.image (· / 3)) else none) = some wall at h'
  split_ifs at h'
  exact hM _ h'

/-! ### The monoidal and symmetric structure -/

theorem vertices_tensorObj (M N : DefectObj D) (u : ℕ) :
    u ∈ (M ⊗ N).complex.vertices ↔ (∃ v ∈ M.complex.vertices, u = 2 * v) ∨
      ∃ v ∈ N.complex.vertices, u = 2 * v + 1 := by
  refine ⟨mem_vertices_tensor M N u, ?_⟩
  rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
  · exact vertices_union.ge (Or.inl ((vertices_map (injOn_two_mul _)).ge ⟨v, hv, rfl⟩))
  · exact vertices_union.ge (Or.inr ((vertices_map (injOn_two_mul_add_one _)).ge ⟨v, hv, rfl⟩))

theorem tensorObj_point_label :
    (wallObj false 1 ⊗ wallObj true 1).complex.label {0} = some (phase false) := by
  have hv : ({0} : Finset ℕ) ∈ (wallObj false 1).complex.faces := mem_vertices_wallObj.2 rfl
  exact ((Sub.union_left ((wallObj false 1).complex.map (2 * ·))
    ((wallObj true 1).complex.map (2 * · + 1))).label_eq _
      ((mem_faces_map (injOn_two_mul _)).2 ⟨_, hv, Finset.image_singleton _ _⟩)).trans
    ((label_map_image (injOn_two_mul _) (subset_vertexFinset hv)).trans rfl)

theorem unit_faces : (𝟙_ (DefectObj D)).complex.faces = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun s hs => by
    change ((StratifiedComplex.empty D.Label 1).label s).isSome at hs
    simp [StratifiedComplex.empty] at hs

theorem tensorHom_toHom (W : DefectBordism M N) (V : DefectBordism M' N') :
    W.toHom ⊗ₘ V.toHom = (W.tensor V).toHom :=
  rfl

theorem whiskers_toHom (W : DefectBordism M N) (P : DefectObj D) :
    W.toHom ▷ P = (W.tensor (DefectBordism.cylinder P)).toHom ∧
      P ◁ W.toHom = ((DefectBordism.cylinder P).tensor W).toHom :=
  ⟨rfl, rfl⟩

theorem assoc_changes_object :
    ((wallObj true 1 ⊗ wallObj true 1) ⊗ wallObj true 1) ≠
      wallObj true 1 ⊗ (wallObj true 1 ⊗ wallObj true 1) := by
  intro h
  have hv : (3 : ℕ) ∈
      (wallObj true 1 ⊗ (wallObj true 1 ⊗ wallObj true 1)).complex.vertices := by
    exact (vertices_tensorObj _ _ 3).2 (Or.inr ⟨1, (vertices_tensorObj _ _ 1).2 (Or.inr
      ⟨0, mem_vertices_wallObj.2 rfl, rfl⟩), rfl⟩)
  rw [← h] at hv
  rcases (vertices_tensorObj _ _ 3).1 hv with ⟨v, -, h3⟩ | ⟨v, hv', h3⟩
  · omega
  · have := mem_vertices_wallObj.1 hv'
    omega

theorem braiding_hom_ne_id {v : ℕ} (hv : v ∈ M.complex.vertices) :
    (β_ M M).hom ≠ 𝟙 (M ⊗ M) :=
  fun h => by
  change DefectObj.renameHom swapRename injective_swapRename.injOn
    (DefectObj.complex_swap M M) = 𝟙 (M.tensor M) at h
  rw [← DefectBordism.toHom_cylinder] at h
  exact Prebordism.not_collarEquiv_renumber_swap hv (Quotient.exact h)

theorem braiding_points_ne_id : (β_ (wallObj false 1) (wallObj false 1)).hom ≠ 𝟙 _ :=
  braiding_hom_ne_id (mem_vertices_wallObj.2 rfl)

theorem two_endomorphisms : ∃ (X : DefectObj wallData) (φ ψ : X ⟶ X), φ ≠ ψ :=
  ⟨_, _, _, braiding_points_ne_id⟩

theorem braiding_natural (W : DefectBordism M N) (V : DefectBordism M' N') :
    (W.tensor V).toHom ≫ (β_ N N').hom = (β_ M M').hom ≫ (V.tensor W).toHom := by
  rw [← tensorHom_toHom, ← tensorHom_toHom, BraidedCategory.braiding_naturality]

theorem braiding_involutive (M N : DefectObj D) : (β_ M N).hom ≫ (β_ N M).hom = 𝟙 _ :=
  SymmetricCategory.symmetry M N

/-! ### Closed manifolds -/

open _root_.DefectTQFT.FurtherTheory

theorem closed_manifolds_are_unit_endomorphisms (n : ℕ) (D : DefectData.{0} n) :
    ∃ e : ClosedClass D ≃ (𝟙_ (DefectObj D) ⟶ 𝟙_ (DefectObj D)),
      ∀ K, e (Quot.mk _ K) = (closedBordism K).toHom :=
  ⟨closedHomEquiv, fun _ => rfl⟩

theorem closed_manifolds_equal_iff (K L : ClosedDecorated D) :
    (closedBordism K).toHom = (closedBordism L).toHom ↔
      StratifiedComplex.Equivalent K.1 L.1 :=
  toHom_eq_iff_of_empty (closedBordism K) (closedBordism L)

theorem closed_composite_is_union (K L : ClosedDecorated D) {r r' : ℕ → ℕ}
    (hr : Set.InjOn r K.1.vertices) (hr' : Set.InjOn r' L.1.vertices)
    (hd : Disjoint (r '' K.1.vertices) (r' '' L.1.vertices)) :
    (closedBordism K).toHom ≫ (closedBordism L).toHom =
      (closedBordism (closedUnion K L hr hr' hd)).toHom :=
  closedBordism_comp K L hr hr' hd

/-! ### Dimension one -/

theorem points_are_objects (D : DefectData.{0} 1) (s : Finset ℕ)
    (p : s → D.Label (Fin.last 1) × ℤˣ) :
    ∃! M : DefectObj D, (∀ v, v ∈ M.complex.vertices ↔ v ∈ s) ∧ ∀ v : s,
      M.complex.label {v.1} = some ⟨Fin.last 1, (p v).1⟩ ∧ M.complex.orient {v.1} = (p v).2 :=
  existsUnique_pointObj s p

theorem plain_line_vertex_iff (K : StratifiedComplex plainLine.Label 0) (v : ℕ) :
    IsModelledAt plainLine.adjacency K v ↔
      v ∈ K.vertices ∧ (K.link v).HasTwoPoints interval :=
  isModelledAt_plainLine_iff

theorem plain_line_homs_are_stratified_manifolds (M N : DefectObj plainLine) :
    (∀ W : DefectBordism M N, IsLineBordism W.toPrebordism) ∧
      ∃ e : Quot (fun W V : {W : Prebordism M N // IsLineBordism W} => W.1.IsoRelEnds V.1) ≃
          (M ⟶ N), ∀ W, e (Quot.mk _ W) = W.2.toBordism.toHom :=
  ⟨isLineBordism_toPrebordism, lineHomEquiv M N, fun _ => rfl⟩

theorem point_signs_told_apart :
    (closedBordism (circleClosed (some 1))).toHom ≠
      (closedBordism (circleClosed (some (-1)))).toHom := fun h => by
  simpa using equivalent_circleWith_iff.1 (equivalent_of_closedHom_eq h)

theorem strata_told_apart :
    (closedBordism (circleClosed (some 1))).toHom ≠ (closedBordism (circleClosed none)).toHom :=
  fun h => by simpa using equivalent_circleWith_iff.1 (equivalent_of_closedHom_eq h)

theorem circle_ne_id :
    (closedBordism (circleClosed none)).toHom ≠ 𝟙 (DefectObj.empty plainLine) := fun h => by
  obtain ⟨e⟩ := (toHom_eq_iff_of_empty (closedBordism (circleClosed none))
    (DefectBordism.cylinder _)).1 h
  obtain ⟨t, ht⟩ := e.exists_label_eq
    (show (circleWith none).label {1} = some interval from rfl)
  change (Prebordism.prism (DefectObj.empty plainLine).complex).label t = _ at ht
  rw [Prebordism.prism_empty] at ht
  simp [StratifiedComplex.empty] at ht

theorem empty_is_unit_up_to_iso {M : DefectObj D} (h : M.complex.vertices = ∅) :
    Nonempty (M ≅ 𝟙_ (DefectObj D)) := by
  have hM : M.complex = StratifiedComplex.empty D.Label 1 := by
    have hnone : ∀ s, M.complex.label s = none := fun s =>
      Option.not_isSome_iff_eq_none.1 fun hs => by
        obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
        have := mem_vertices_of_mem hs hv
        rw [h] at this
        exact this
    exact ext_of_isTop hnone fun s hs => by
      obtain ⟨x, hx, -⟩ := hs
      rw [hnone] at hx
      cases hx
  exact ⟨eqToIso (by obtain ⟨K, hK⟩ := M; subst hM; rfl)⟩

/-! ### Plain manifolds -/

theorem closed_data_vertex_iff {c : ℕ} (P : StratifiedComplex (DefectData.closed.{0} n).Label c)
    (v : ℕ) :
    IsModelledAt (DefectData.closed.{0} n).adjacency P v ↔
      v ∈ P.vertices ∧ c ≤ n ∧ ∃ o : ℤˣ, (n = c → o = P.orient {v}) ∧
        StratifiedComplex.Equivalent (P.link v) (joinSphere (c + 1) ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o
          (StratifiedComplex.empty (bulkLabels.{0} n) (n + 1))) := by
  constructor
  · rintro ⟨x, o, hx, hc, ⟨-, ho, he⟩ | ⟨i, y, -⟩⟩
    · obtain ⟨j, ⟨⟨⟩, hj⟩⟩ := x
      subst hj
      exact ⟨show (P.label {v}).isSome by rw [hx]; rfl, by simpa using hc, o,
        fun h => ho (by simpa using h), he⟩
    · exact isEmptyElim (α := bulkLabels.{0} n i.castSucc) y
  · rintro ⟨hv, hc, o, ho, he⟩
    obtain ⟨⟨j, ⟨⟨⟩, hj⟩⟩, hy⟩ := Option.isSome_iff_exists.1 (show (P.label {v}).isSome from hv)
    subst hj
    exact ⟨_, o, hy, by simpa using hc, Or.inl ⟨rfl, fun h => ho (by simpa using h), he⟩⟩

/-! ### Dimension three -/

theorem sphere_with_four_points_is_object :
    (∀ v, sphereObj.complex.label {v} = some ⟨1, PUnit.unit⟩ ↔
      v = 7 ∨ v = 11 ∨ v = 13 ∨ v = 14) ∧
    sphereObj.complex.orient {11} = sphereObj.complex.orient {14} ∧
    sphereObj.complex.orient {7} = -sphereObj.complex.orient {14} ∧
    sphereObj.complex.label {3} = some ⟨2, PUnit.unit⟩ ∧
    sphereObj.complex.label {1} = some ⟨3, PUnit.unit⟩ :=
  ⟨sphereObj_points.1, sphereObj_points.2.1, sphereObj_points.2.2.2,
    sphereObj_labels.2.1 3 (by decide), sphereObj_labels.2.2 1 (by decide)⟩

theorem two_spheres :
    (∀ v ∈ ({7, 11, 13, 14} : Finset ℕ),
      (sphereObj ⊗ sphereObj).complex.label {2 * v} = some ⟨1, PUnit.unit⟩ ∧
      (sphereObj ⊗ sphereObj).complex.label {2 * v + 1} = some ⟨1, PUnit.unit⟩) ∧
    (β_ sphereObj sphereObj).hom ≠ 𝟙 (sphereObj ⊗ sphereObj) := by
  refine ⟨fun v hv => ?_, braiding_hom_ne_id (v := 7)
    (show (sphereObj.complex.label {7}).isSome by rw [sphereObj_labels.1 7 (by decide)]; rfl)⟩
  have hl := sphereObj_labels.1 v hv
  have hf : ({v} : Finset ℕ) ∈ sphereObj.complex.faces := by rw [mem_faces, hl]; rfl
  constructor
  · exact ((Sub.union_left _ (sphereObj.complex.map (2 * · + 1))).label_eq _
      ((mem_faces_map (injOn_two_mul _)).2 ⟨_, hf, Finset.image_singleton _ _⟩)).trans
      (((congrArg _ (Finset.image_singleton _ _)).symm.trans
        (label_map_image (injOn_two_mul _) (subset_vertexFinset hf))).trans hl)
  · exact ((Sub.union_right_of_disjoint (disjoint_map_two _ _)).label_eq _
      ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨_, hf, Finset.image_singleton _ _⟩)).trans
      (((congrArg _ (Finset.image_singleton _ _)).symm.trans
        (label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset hf))).trans hl)

/-! ### Disjoint union in any presentation -/

theorem union_is_product {P : DefectObj D} {r r' : ℕ → ℕ}
    (hr : Set.InjOn r M.complex.vertices) (hr' : Set.InjOn r' N.complex.vertices)
    (hd : Disjoint (r '' M.complex.vertices) (r' '' N.complex.vertices))
    (hP : P.complex = (M.complex.map r).union (N.complex.map r')) : Nonempty (M ⊗ N ≅ P) :=
  ⟨unionIso hr hr' hd hP⟩

theorem union_bordism_is_product {A B : DefectObj D} {r r' s s' q q' : ℕ → ℕ}
    {hr : Set.InjOn r M.complex.vertices} {hr' : Set.InjOn r' M'.complex.vertices}
    {hd : Disjoint (r '' M.complex.vertices) (r' '' M'.complex.vertices)}
    {hA : A.complex = (M.complex.map r).union (M'.complex.map r')}
    {hs : Set.InjOn s N.complex.vertices} {hs' : Set.InjOn s' N'.complex.vertices}
    {hds : Disjoint (s '' N.complex.vertices) (s' '' N'.complex.vertices)}
    {hB : B.complex = (N.complex.map s).union (N'.complex.map s')}
    (W : DefectBordism M N) (W' : DefectBordism M' N') (U : DefectBordism A B)
    (hq : Set.InjOn q W.complex.vertices) (hq' : Set.InjOn q' W'.complex.vertices)
    (hdq : Disjoint (q '' W.complex.vertices) (q' '' W'.complex.vertices))
    (hU : U.complex = (W.complex.map q).union (W'.complex.map q'))
    (hi : ∀ v ∈ M.complex.vertices, U.inMap (r v) = q (W.inMap v))
    (hi' : ∀ v ∈ M'.complex.vertices, U.inMap (r' v) = q' (W'.inMap v))
    (ho : ∀ v ∈ N.complex.vertices, U.outMap (s v) = q (W.outMap v))
    (ho' : ∀ v ∈ N'.complex.vertices, U.outMap (s' v) = q' (W'.outMap v)) :
    (unionIso hr hr' hd hA).inv ≫ (W.toHom ⊗ₘ W'.toHom) ≫ (unionIso hs hs' hds hB).hom =
      U.toHom := by
  rw [Iso.inv_comp_eq]
  exact (unionIso_naturality hr hr' hd hA hs hs' hds hB hq hq' hdq hU hi hi' ho ho').symm

theorem product_of_closed_is_union (K L : ClosedDecorated D) {r r' : ℕ → ℕ}
    (hr : Set.InjOn r K.1.vertices) (hr' : Set.InjOn r' L.1.vertices)
    (hd : Disjoint (r '' K.1.vertices) (r' '' L.1.vertices)) :
    (λ_ (𝟙_ (DefectObj D))).inv ≫ ((closedBordism K).toHom ⊗ₘ (closedBordism L).toHom) ≫
        (λ_ (𝟙_ (DefectObj D))).hom =
      (closedBordism (closedUnion K L hr hr' hd)).toHom := by
  have key : ∀ φ ψ : 𝟙_ (DefectObj D) ⟶ 𝟙_ (DefectObj D),
      (λ_ (𝟙_ (DefectObj D))).inv ≫ (φ ⊗ₘ ψ) ≫ (λ_ (𝟙_ (DefectObj D))).hom = φ ≫ ψ :=
    fun φ ψ => by
      rw [MonoidalCategory.tensorHom_def, Category.assoc,
        MonoidalCategory.leftUnitor_naturality, unitors_equal,
        MonoidalCategory.rightUnitor_naturality_assoc, ← unitors_equal, Iso.inv_hom_id_assoc]
  exact (key _ _).trans (closedBordism_comp K L hr hr' hd)

/-- Two circles with a positive point on each are not one of them. -/
theorem two_circles_ne_circle :
    (λ_ (𝟙_ (DefectObj plainLine))).inv ≫
        ((closedBordism (circleClosed (some 1))).toHom ⊗ₘ
          (closedBordism (circleClosed (some 1))).toHom) ≫
        (λ_ (𝟙_ (DefectObj plainLine))).hom ≠ (closedBordism (circleClosed (some 1))).toHom := by
  have hv : ({0} : Finset ℕ) ∈ (circleWith (some 1)).faces := rfl
  have hone : (circleWith (some 1)).HasOnePoint marked := by
    refine ⟨0, fun b => ⟨fun hb => ?_, by rintro rfl; rfl⟩⟩
    change circleWithLabel (some 1) {b} = _ at hb
    unfold circleWithLabel at hb
    split_ifs at hb with h h0
    · exact Finset.singleton_injective h0.2
    · exact absurd (congrArg (fun z => (z.1 : ℕ)) (Option.some_inj.1 hb)) (by simp)
  have hd : Disjoint ((2 * ·) '' (circleClosed (some 1)).1.vertices)
      ((2 * · + 1) '' (circleClosed (some 1)).1.vertices) := by
    rw [← vertices_map (injOn_two_mul _), ← vertices_map (injOn_two_mul_add_one _)]
    exact disjoint_map_two _ _
  rw [product_of_closed_is_union _ _ (injOn_two_mul _) (injOn_two_mul_add_one _) hd]
  intro h
  obtain ⟨e⟩ := (closed_manifolds_equal_iff _ _).1 h
  obtain ⟨a, ha⟩ := HasOnePoint.of_iso hone e rfl
  have h0 := (ha 0).1 (((Sub.union_left _ ((circleWith (some 1)).map (2 * · + 1))).label_eq _
    ((mem_faces_map (injOn_two_mul _)).2 ⟨_, hv, rfl⟩)).trans
      (label_map_image (injOn_two_mul _) (subset_vertexFinset hv)))
  have h1 := (ha 1).1 (((Sub.union_right_of_disjoint (disjoint_map_two _ _)).label_eq _
    ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨_, hv, rfl⟩)).trans
      (label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset hv)))
  omega

/-! ### Bordisms with smooth strata

`DecoratedClosed F` is the category of the source: its bordisms are topological manifolds with
decorated smooth strata, up to stratified diffeomorphism.  In dimensions up to three,
`DefectTQFT.triangulationsMatch` proves the hypothesis `TriangulationsMatch D F` of the tests for
the adjacency maps `F` that the defect data `D` triangulate.
-/

theorem smooth_bordisms_form_equivalent_category {D : DefectData.{u} (n + 1)}
    {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label} (H : TriangulationsMatch D F) :
    ∃ (G : DefectObj D ⥤ DecoratedClosed F) (_ : G.Braided) (a : ∀ M, Triangulation M (G.obj M)),
      G.IsEquivalence ∧ ∀ {M N : DefectObj D} (f : M ⟶ N), Triangulates (a M) (a N) f (G.map f) :=
  H.exists_equivalence

/-- Every theory on the bordisms with smooth strata gives a linear Gray category and one with
duals, which are defined by its values on spheres and balls with smooth strata. -/
theorem smooth_theories_give_gray_categories {D : DefectData.{u} 3}
    {F : (adjacencyLevel.{u} 3).Maps D.Label} (H : TriangulationsMatch D F) {k : Type v} [Field k]
    (Z : DecoratedClosed F ⥤ ModuleCat.{v} k) [Z.Braided] (A : AdjacencyReading D) (O : Set ℤˣ) :
    (smoothOperations (A := A) H Z (LineLabel.isLineOrFold_glyphOn O)).IsLinearGrayCategory ∧
      (smoothDualOperations H Z).IsLinearGrayCategoryWithDuals :=
  ⟨isLinearGrayCategory_smoothOperations H Z _,
    isLinearGrayCategoryWithDuals_smoothDualOperations H Z⟩

/-- The 3-morphisms between two diagrams are the vectors of the theory on any sphere with smooth
strata between them. -/
theorem smooth_spheres_give_three_morphisms {D : DefectData.{u} 3}
    {F : (adjacencyLevel.{u} 3).Maps D.Label} (H : TriangulationsMatch D F) {k : Type v} [Field k]
    (Z : DecoratedClosed F ⥤ ModuleCat.{v} k) [Z.Braided] {a b : D.reading.data.D3}
    {f g : SurfaceWord D.reading.data a b} {X X' : (smoothDualOperations H Z).Hom₂ f g}
    (S : SmoothSphere F FoldedLabel.glyph X X') :
    Function.Bijective fun φ : (smoothDualOperations H Z).Hom₃ X X' => φ.1 S :=
  smoothThreeMorphisms_bijective_apply H Z S

end DefectTQFT.CategorySanity

namespace DefectTQFT.MonoidalStructureSanity

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

theorem faces_tensor_parity {s : Finset ℕ} (hs : s ∈ (M.tensor N).complex.faces) :
    (∀ p ∈ s, p % 2 = 0) ∨ ∀ p ∈ s, p % 2 = 1 := by
  change s ∈ ((M.complex.map (2 * ·)).union (N.complex.map (2 * · + 1))).faces at hs
  rw [faces_union] at hs
  rcases hs with hs | hs <;> obtain ⟨r, -, rfl⟩ := exists_of_mem_faces_map hs
  · exact Or.inl fun p hp => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp; omega
  · exact Or.inr fun p hp => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp; omega

theorem faces_triple_parity {s : Finset ℕ} (hs : s ∈ ((M.tensor M).tensor M).complex.faces) :
    (∀ p ∈ s, p % 4 = 0) ∨ ∀ p ∈ s, ¬ p % 4 = 0 := by
  change s ∈ (((M.tensor M).complex.map (2 * ·)).union (M.complex.map (2 * · + 1))).faces at hs
  rw [faces_union] at hs
  rcases hs with hs | hs <;> obtain ⟨r, hr, rfl⟩ := exists_of_mem_faces_map hs
  · refine (faces_tensor_parity hr).imp (fun h p hp => ?_) fun h p hp => ?_ <;>
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp <;> have := h a ha <;> omega
  · exact Or.inr fun p hp => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp; omega

theorem four_mul_mem_triple {v : ℕ} (hv : v ∈ M.complex.vertices) :
    4 * v ∈ ((M.tensor M).tensor M).complex.vertices :=
  (CategorySanity.vertices_tensorObj (M ⊗ M) M _).2 (Or.inl ⟨2 * v,
    (CategorySanity.vertices_tensorObj M M _).2 (Or.inl ⟨v, hv, rfl⟩), by omega⟩)

theorem exchange_whiskered_ne_id {v : ℕ} (hv : v ∈ M.complex.vertices) :
    (β_ M M).hom ▷ M ≠ 𝟙 ((M ⊗ M) ⊗ M) := by
  change DefectObj.tensorMor (DefectObj.swapIso M M).hom (𝟙 M) ≠ 𝟙 ((M.tensor M).tensor M)
  simp only [DefectObj.swapIso, DefectObj.renameIso]
  rw [DefectObj.id_eq_renameHom M, DefectObj.tensorMor_renameHom]
  refine FurtherTheory.DefectBord.renameHom_ne_id _ _ (C := {p | p % 4 = 0})
    (fun s hs => faces_triple_parity hs) (four_mul_mem_triple hv)
    (show 4 * v % 4 = 0 by omega) ?_
  show ¬ pairMap swapRename id (4 * v) % 4 = 0
  rw [show 4 * v = 2 * (2 * v) by omega, pairMap_two_mul, swapRename_two_mul]
  omega

/-- The associator of three copies is not the one that exchanges the first two on the way. -/
theorem exchange_comp_associator_ne {v : ℕ} (hv : v ∈ M.complex.vertices) :
    (β_ M M).hom ▷ M ≫ (α_ M M M).hom ≠ (α_ M M M).hom := fun h =>
  exchange_whiskered_ne_id hv ((cancel_mono (α_ M M M).hom).1 (h.trans (Category.id_comp _).symm))

/-- Exchanging the first two of three copies and then, after rebracketing, the last two moves
the first copy to the third place: the associator does not undo or merge exchanges. -/
theorem two_exchanges_ne_id {v : ℕ} (hv : v ∈ M.complex.vertices) :
    (β_ M M).hom ▷ M ≫ (α_ M M M).hom ≫ M ◁ (β_ M M).hom ≫ (α_ M M M).inv ≠
      𝟙 ((M ⊗ M) ⊗ M) := by
  change DefectObj.tensorMor (DefectObj.swapIso M M).hom (𝟙 M) ≫
      (DefectObj.assocIso M M M).hom ≫ DefectObj.tensorMor (𝟙 M) (DefectObj.swapIso M M).hom ≫
      (DefectObj.assocIso M M M).inv ≠ 𝟙 ((M.tensor M).tensor M)
  simp only [DefectObj.swapIso, DefectObj.assocIso, DefectObj.renameIso]
  rw [DefectObj.id_eq_renameHom M, DefectObj.tensorMor_renameHom, DefectObj.tensorMor_renameHom,
    DefectObj.renameHom_comp, DefectObj.renameHom_comp, DefectObj.renameHom_comp]
  refine FurtherTheory.DefectBord.renameHom_ne_id _ _ (C := {p | p % 4 = 0})
    (fun s hs => faces_triple_parity hs) (four_mul_mem_triple hv)
    (show 4 * v % 4 = 0 by omega) ?_
  show ¬ assocRenameInv (pairMap id swapRename (assocRename (pairMap swapRename id (4 * v)))) % 4 = 0
  rw [show 4 * v = 2 * (2 * v) by omega, pairMap_two_mul, swapRename_two_mul,
    show assocRename (2 * (2 * v + 1)) = 2 * (2 * v) + 1 by
      simp only [assocRename]; split_ifs <;> omega,
    pairMap_two_mul_add_one, swapRename_two_mul,
    show assocRenameInv (2 * (2 * v + 1) + 1) = 2 * v + 1 by
      simp only [assocRenameInv]; split_ifs <;> omega]
  omega

theorem sphere_exchange_comp_associator_ne :
    (β_ FurtherTheory.sphereObj FurtherTheory.sphereObj).hom ▷ FurtherTheory.sphereObj ≫
        (α_ FurtherTheory.sphereObj FurtherTheory.sphereObj FurtherTheory.sphereObj).hom ≠
      (α_ FurtherTheory.sphereObj FurtherTheory.sphereObj FurtherTheory.sphereObj).hom :=
  exchange_comp_associator_ne (v := 7) (show (FurtherTheory.sphereObj.complex.label {7}).isSome by
    rw [FurtherTheory.sphereObj_labels.1 7 (by decide)]; rfl)

theorem sphere_exchanges :
    (β_ FurtherTheory.sphereObj FurtherTheory.sphereObj).hom ▷ FurtherTheory.sphereObj ≫
        (α_ _ _ _).hom ≫
        FurtherTheory.sphereObj ◁ (β_ FurtherTheory.sphereObj FurtherTheory.sphereObj).hom ≫
        (α_ _ _ _).inv ≠ 𝟙 _ :=
  two_exchanges_ne_id (v := 7) (show (FurtherTheory.sphereObj.complex.label {7}).isSome by
    rw [FurtherTheory.sphereObj_labels.1 7 (by decide)]; rfl)

end DefectTQFT.MonoidalStructureSanity

end

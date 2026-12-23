/-
Functions of labels that are constant along incidences.
-/
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallVertices
import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Functions of labels that are constant along incidences

A function of the labels of strata that takes one value on every wall and on its two regions is
constant along the incidences of simplices of a decorated surface or bordism without strata below
the walls, so it is locally constant on the triangulated manifold.

## Main definitions and results

* `FieldTheoryResults.RTDefect.IsSideConstant`: the function takes one value on a wall and its regions.
* `FieldTheoryResults.RTDefect.agreesOnFaces_obj`, `FieldTheoryResults.RTDefect.agreesOnFaces_collared`: it is
  constant along incidences.
* `FieldTheoryResults.RTDefect.surfaceValue`, `FieldTheoryResults.RTDefect.cobordismValue`: the locally constant
  functions on the manifolds.
-/

open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe w u

namespace FieldTheoryResults.RTDefect

variable {β : Type w} {L : Fin 4 → Type u} {c : ℕ}

/-- The function takes one value on the strata of incident simplices. -/
def AgreesOnFaces (g : (Σ i, L i) → β) (K : StratifiedComplex L c) : Prop :=
  ∀ ⦃s t⦄, s ∈ K.faces → t ∈ K.faces → s ⊆ t → (K.label s).map g = (K.label t).map g

/-- On the space of a complex such a function is locally constant. -/
theorem isLocallyConstant_labelAt {g : (Σ i, L i) → β} {K : StratifiedComplex L c}
    (h : AgreesOnFaces g K) :
    IsLocallyConstant fun x : K.Space => (K.labelAt x).map g := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [eventually_support_subset x] with w hw
  exact (h x.2.2.2.1 w.2.2.2.1 hw).symm

variable {D : DefectData.{u} 3}

/-- The function takes one value on every wall of the complex and on its two regions. -/
def IsSideConstant (g : (Σ i, D.Label i) → β) (K : StratifiedComplex D.Label c) : Prop :=
  ∀ s y, K.label s = some ⟨2, y⟩ → ∃ la lb,
    D.adjacency 2 y 1 = Class.mk (twoPointSphere la lb) ∧ g ⟨3, la⟩ = g ⟨2, y⟩ ∧
      g ⟨3, lb⟩ = g ⟨2, y⟩

/-- The two cases in which a function has one value on incident simplices without asking more. -/
theorem map_label_eq_or {g : (Σ i, D.Label i) → β} {K : StratifiedComplex D.Label c}
    (hF : K.Frontier) (hlow : ∀ s x, K.label s = some x → (2 : Fin 4) ≤ x.1)
    {s t : Finset ℕ} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊆ t) :
    (K.label s).map g = (K.label t).map g ∨
      ∃ y r, K.label s = some ⟨2, y⟩ ∧ K.label t = some ⟨3, r⟩ := by
  obtain ⟨⟨i, y⟩, hy⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hs)
  obtain ⟨⟨j, r⟩, hr⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ht)
  rcases hF hr hst hy with h | h
  · exact Or.inl (by rw [hy, hr, h])
  · right
    have hi : (2 : Fin 4) ≤ i := hlow _ _ hy
    have h₁ : (2 : ℕ) ≤ (i : ℕ) := hi
    have h₂ : (i : ℕ) < (j : ℕ) := h
    have h₃ : (j : ℕ) < 4 := j.isLt
    obtain rfl : i = 2 := Fin.ext (show (i : ℕ) = 2 by omega)
    obtain rfl : j = 3 := Fin.ext (show (j : ℕ) = 3 by omega)
    exact ⟨y, r, hy, hr⟩

/-- At a vertex that is modelled on the data a side constant function has one value on a wall and
the regions next to it. -/
theorem value_eq_of_isModelledAt {g : (Σ i, D.Label i) → β} {K : StratifiedComplex D.Label c}
    (hc : c ≤ 2) (hF : K.Frontier) (hlow : ∀ s x, K.label s = some x → (2 : Fin 4) ≤ x.1)
    (hg : IsSideConstant g K) {v : ℕ} (hv : IsModelledAt D.adjacency K v) {s t : Finset ℕ}
    {y : D.Label 2} {r : D.Label 3} (hs : K.label s = some ⟨2, y⟩) (hvs : v ∈ s) (hst : s ⊆ t)
    (ht : K.label t = some ⟨3, r⟩) : g ⟨2, y⟩ = g ⟨3, r⟩ := by
  obtain ⟨x, hx⟩ : ∃ x, K.label {v} = some x :=
    Option.isSome_iff_exists.1 (mem_vertices_of_mem (mem_faces.2 (by rw [hs]; rfl)) hvs)
  rcases hF hs (Finset.singleton_subset_iff.2 hvs) hx with rfl | hlt
  · obtain ⟨la, lb, hadj, ha, hb⟩ := hg s y hs
    obtain ⟨M⟩ := exists_wallModel hv hx hadj hc
    obtain ⟨w, hw⟩ := exists_support_eq (mem_faces.2 (by rw [ht]; rfl) : t ∈ K.faces)
    have hwv : 0 < w.1 v :=
      (w.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support w v).2 (hw ▸ hst hvs))
    have hlab : K.labelAt w = some ⟨3, r⟩ := by rw [labelAt, hw, ht]
    rcases M.labelAt_coord w hwv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hlab] at h <;>
      have e := Option.some.inj h
    · exact absurd (congrArg Sigma.fst e) (show (3 : Fin 4) ≠ 2 by decide)
    · rw [e, ha]
    · rw [e, hb]
  · exact absurd hlt (not_lt.2 (hlow _ _ hx))

/-- A side constant function is constant along the incidences of a decorated surface. -/
theorem agreesOnFaces_obj {g : (Σ i, D.Label i) → β} (M : DefectObj D)
    (hlow : ∀ s x, M.complex.label s = some x → (2 : Fin 4) ≤ x.1)
    (hg : IsSideConstant g M.complex) : AgreesOnFaces g M.complex := by
  intro s t hs ht hst
  rcases map_label_eq_or M.frontier hlow hs ht hst with h | ⟨y, r, hy, hr⟩
  · exact h
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
  rw [hy, hr, Option.map_some, Option.map_some, value_eq_of_isModelledAt one_le_two M.frontier
    hlow hg (M.isModelled v (mem_vertices_of_mem hs hv)) hy hv hst hr]

variable {M N : DefectObj D}

/-- A simplex of a collared bordism with a vertex of the incoming end has the label of a simplex
of that end. -/
theorem label_collaredBordism_in (W : DefectBordism M N) {t : Finset ℕ} {x : Σ i, D.Label i}
    (ht : W.collaredBordism.complex.label t = some x) {a : ℕ} (ha : 27 * a ∈ t) :
    M.complex.label (t.image (· / 27)) = some x := by
  have hM := Prebordism.hasEnds_cylinder M
  have hN := Prebordism.hasEnds_cylinder N
  have hW := W.hasEnds
  set Q := (Prebordism.cylinder M).comp W.toPrebordism
  have ht' : (Q.comp (Prebordism.cylinder N)).complex.label t = some x := ht
  rcases exists_label_of_union ht' with h | h
  swap
  · have := Prebordism.mod_of_mem_map_three_add_two
      (mem_vertices_of_mem (mem_faces.2 (by rw [h]; rfl)) ha)
    omega
  rcases exists_label_of_union h with h | h
  swap
  · obtain ⟨b, -, hb⟩ := Prebordism.mem_vertices_collar (hM.comp hW) hN
      (mem_vertices_of_mem (mem_faces.2 (by rw [h]; rfl)) ha)
    simp only [Prebordism.comp, Prebordism.cylinder, Prebordism.inMap_mk,
      Prebordism.outMap_mk] at hb
    omega
  obtain ⟨r, hr, rfl⟩ := exists_of_mem_faces_map (mem_faces.2 (by rw [h]; rfl))
  rw [label_map_image (Prebordism.injOn_three _) (subset_vertexFinset hr)] at h
  have ha' : 9 * a ∈ r := by
    obtain ⟨q, hq, e⟩ := Finset.mem_image.1 ha
    have : q = 9 * a := by omega
    rwa [← this]
  rcases exists_label_of_union h with h' | h'
  swap
  · have := Prebordism.mod_of_mem_map_three_add_two
      (mem_vertices_of_mem (mem_faces.2 (by rw [h']; rfl)) ha')
    omega
  rcases exists_label_of_union h' with h' | h'
  swap
  · obtain ⟨b, -, hb⟩ := Prebordism.mem_vertices_collar hM hW
      (mem_vertices_of_mem (mem_faces.2 (by rw [h']; rfl)) ha')
    simp only [Prebordism.cylinder, Prebordism.outMap_mk] at hb
    omega
  obtain ⟨r', hr', rfl⟩ := exists_of_mem_faces_map (mem_faces.2 (by rw [h']; rfl))
  rw [label_map_image (Prebordism.injOn_three _) (subset_vertexFinset hr')] at h'
  refine (congrArg M.complex.label ?_).trans (DefectTQFT.label_prism (M := M.complex) h').2
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun p _ => by simp only [Function.comp_apply]; omega

/-- A simplex of a collared bordism with a vertex of the outgoing end has the label of a simplex
of that end. -/
theorem label_collaredBordism_out (W : DefectBordism M N) {t : Finset ℕ} {x : Σ i, D.Label i}
    (ht : W.collaredBordism.complex.label t = some x) {a : ℕ} (ha : 9 * a + 8 ∈ t) :
    N.complex.label (t.image (· / 9)) = some x := by
  have hM := Prebordism.hasEnds_cylinder M
  have hN := Prebordism.hasEnds_cylinder N
  have hW := W.hasEnds
  set Q := (Prebordism.cylinder M).comp W.toPrebordism
  have ht' : (Q.comp (Prebordism.cylinder N)).complex.label t = some x := ht
  rcases exists_label_of_union ht' with h | h
  · exfalso
    rcases exists_label_of_union h with h | h
    · have := Prebordism.mod_of_mem_map_three
        (mem_vertices_of_mem (mem_faces.2 (by rw [h]; rfl)) ha)
      omega
    · obtain ⟨b, -, hb⟩ := Prebordism.mem_vertices_collar (hM.comp hW) hN
        (mem_vertices_of_mem (mem_faces.2 (by rw [h]; rfl)) ha)
      simp only [Prebordism.cylinder, Prebordism.inMap_mk] at hb
      omega
  obtain ⟨r, hr, rfl⟩ := exists_of_mem_faces_map (mem_faces.2 (by rw [h]; rfl))
  rw [label_map_image (Prebordism.injOn_three_add_two _) (subset_vertexFinset hr)] at h
  refine (congrArg N.complex.label ?_).trans (DefectTQFT.label_prism (M := N.complex) h).2
  rw [Finset.image_image]
  exact Finset.image_congr fun p _ => by simp only [Function.comp_apply]; omega

/-- A side constant function is constant along the incidences of a collared bordism. -/
theorem agreesOnFaces_collared {g : (Σ i, D.Label i) → β} (W : DefectBordism M N)
    (hM : AgreesOnFaces g M.complex) (hN : AgreesOnFaces g N.complex)
    (hlow : ∀ s x, W.collaredBordism.complex.label s = some x → (2 : Fin 4) ≤ x.1)
    (hg : IsSideConstant g W.collaredBordism.complex) :
    AgreesOnFaces g W.collaredBordism.complex := by
  intro s t hs ht hst
  rcases map_label_eq_or W.collaredBordism.frontier hlow hs ht hst with h | ⟨y, r, hy, hr⟩
  · exact h
  by_cases h : ∃ v ∈ s, v ∉ W.collaredBordism.inMap '' M.complex.vertices ∧
      v ∉ W.collaredBordism.outMap '' N.complex.vertices
  · obtain ⟨v, hv, hi, ho⟩ := h
    rw [hy, hr, Option.map_some, Option.map_some,
      value_eq_of_isModelledAt (Nat.zero_le _) W.collaredBordism.frontier hlow hg
        (W.collaredBordism.isModelled v (mem_vertices_of_mem hs hv) hi ho) hy hv hst hr]
  push Not at h
  have hends : ∀ p ∈ s, p ∈ W.collaredBordism.inMap '' M.complex.vertices ∪
      W.collaredBordism.outMap '' N.complex.vertices := fun p hp =>
    (em _).imp_right (h p hp)
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
  rcases hends v hv with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩
  · rw [inMap_collaredBordism] at hv
    have e₁ := label_collaredBordism_in W hy hv
    have e₂ := label_collaredBordism_in W hr (hst hv)
    rw [hy, hr, ← e₁, ← e₂]
    exact hM (mem_faces.2 (by rw [e₁]; rfl)) (mem_faces.2 (by rw [e₂]; rfl))
      (Finset.image_subset_image hst)
  · rw [outMap_collaredBordism] at hv
    have e₁ := label_collaredBordism_out W hy hv
    have e₂ := label_collaredBordism_out W hr (hst hv)
    rw [hy, hr, ← e₁, ← e₂]
    exact hN (mem_faces.2 (by rw [e₁]; rfl)) (mem_faces.2 (by rw [e₂]; rfl))
      (Finset.image_subset_image hst)

variable {S S' : DefectSurface D}

/-- The value of a function of labels at a point of a defect surface, locally constant. -/
def surfaceValue (S : DefectSurface D) {g : (Σ i, D.Label i) → β}
    (h : AgreesOnFaces g S.shape.complex) :
    LocallyConstant S.toExtendedSurface.surface.carrier (Option β) where
  toFun x := (S.shape.complex.labelAt ((surfaceSpace S).symm x)).map g
  isLocallyConstant :=
    (isLocallyConstant_labelAt h).comp_continuous (surfaceSpace S).symm.continuous

/-- The value of a function of labels at a point of a defect cobordism, locally constant. -/
def cobordismValue (W : DefectCobordism S S') {g : (Σ i, D.Label i) → β}
    (h : AgreesOnFaces g W.shape.collaredBordism.complex) :
    LocallyConstant W.toExtendedBordismB.toBordismB.carrier (Option β) where
  toFun x := (W.shape.complex.labelAt ((bordismSpace W).symm x)).map g
  isLocallyConstant := by
    obtain ⟨e, -⟩ := DefectBordism.isoRelEnds_collared W.shape
    have hc := (isLocallyConstant_labelAt h).comp_continuous
      (e.toHomeomorph.symm.continuous.comp (bordismSpace W).symm.continuous)
    convert hc using 1
    funext x
    show _ = Option.map g (W.shape.collaredBordism.complex.labelAt
      (e.toHomeomorph.symm ((bordismSpace W).symm x)))
    exact congrArg (Option.map g) ((congrArg W.shape.complex.labelAt
      (e.toHomeomorph.apply_symm_apply ((bordismSpace W).symm x)).symm).trans (e.labelAt_eq _))

variable (W : DefectCobordism S S') {g : (Σ i, D.Label i) → β}
  (h : AgreesOnFaces g W.shape.collaredBordism.complex)

/-- The labels of a point and of its image along a marking agree. -/
theorem labelAt_markedPoint {L' : Fin 4 → Type u} {c' : ℕ} {P : StratifiedComplex L' c}
    {Q : StratifiedComplex L' c'} {f : ℕ → ℕ} (hf : Set.InjOn f P.vertices)
    (hfs : ∀ s ∈ P.faces, Q.label (s.image f) = P.label s)
    (hfs' : ∀ s ∈ P.faces, s.image f ∈ Q.faces) (z : P.Space) :
    Q.labelAt (markedPoint hf hfs' z) = P.labelAt z := by
  have hsupp : Q.support (markedPoint hf hfs' z).1 = (P.support z.1).image f := by
    ext p
    rw [← ne_zero_iff_mem_support (markedPoint hf hfs' z) p, Finset.mem_image]
    constructor
    · intro hp
      by_contra hne
      push Not at hne
      refine hp (Finset.sum_eq_zero fun v hv => ?_)
      by_contra hv0
      exact hne v ((ne_zero_iff_mem_support z v).1 hv0) (Finset.mem_filter.1 hv).2
    · rintro ⟨v, hv, rfl⟩
      rw [markedPoint_apply hf hfs' z (mem_vertices_of_mem z.2.2.2.1 hv)]
      exact (ne_zero_iff_mem_support z v).2 hv
  rw [labelAt, hsupp, hfs _ z.2.2.2.1]
  rfl

/-- On the incoming end the values are those of the surface. -/
theorem cobordismValue_inEnd (hS : AgreesOnFaces g S.shape.complex)
    (x : S.toExtendedSurface.surface.carrier) :
    cobordismValue W h (W.toExtendedBordismB.toBordismB.inEnd x) = surfaceValue S hS x := by
  obtain ⟨z, rfl⟩ := (surfaceSpace S).surjective x
  show Option.map g _ = Option.map g _
  rw [← bordismSpace_inPoint, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  exact congrArg (Option.map g)
    (labelAt_markedPoint W.shape.injOn_in W.shape.label_in _ z)

/-- On the outgoing end the values are those of the surface. -/
theorem cobordismValue_outEnd (hS : AgreesOnFaces g S'.shape.complex)
    (x : S'.toExtendedSurface.surface.carrier) :
    cobordismValue W h (W.toExtendedBordismB.toBordismB.outEnd x) = surfaceValue S' hS x := by
  obtain ⟨z, rfl⟩ := (surfaceSpace S').surjective x
  show Option.map g _ = Option.map g _
  rw [← bordismSpace_outPoint, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  exact congrArg (Option.map g)
    (labelAt_markedPoint W.shape.injOn_out W.shape.label_out _ z)

end FieldTheoryResults.RTDefect

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Labels.Named
import Canon.Lemmas.Triangulation.SimplexLocalHomology
import Mathlib.Analysis.Convex.Contractible

/-!
# The star of an exchange and the simplices outside it

An exchange of named triangulations changes only the star of the exchanged face, which is
contractible. The simplices outside it are the same singular simplices, with the same order of
vertices.

## Main definitions

* `DefectTQFT.NamedTriangulation.star`: the star of a face.
* `DefectTQFT.NamedTriangulation.AgreeOff`: triangulations equal outside the star of a face.

## Main results

* `DefectTQFT.NamedTriangulation.contractibleSpace_star`: it is contractible.
* `DefectTQFT.NamedTriangulation.IsExchangeOf.toSingular_mem_star`: new simplices lie in it.
* `DefectTQFT.NamedTriangulation.IsExchangeOf.exists_simplex_eq`: the others are old ones.
* `DefectTQFT.NamedTriangulation.IsExchangeOf.agreeOff`: exchanges agree outside the star.
-/

open Set Function
open DefectTQFT.Away (InFaces transfer)
open Canon.Stellar (baseFaces)

noncomputable section

namespace DefectTQFT.NamedTriangulation

variable {W : Type*} [TopologicalSpace W] {V : Type*} (p : NamedTriangulation W V) {d : ℕ}

/-- The coordinates of a point of a simplex at its vertices. -/
theorem coord_map_vertex (s : p.T.Simplex d) (b : stdSimplex ℝ (Fin (d + 1)))
    (h : (stdSimplex.map s.vertex b : Fin p.T.numVertices → ℝ) ∈ p.T.complex.stdRealization)
    (i : Fin (d + 1)) :
    p.coord ⟨stdSimplex.map s.vertex b, h⟩ (p.name (s.vertex i)) = b i :=
  (p.coord_name _ _).trans (s.map_vertex_apply b i)

variable [DecidableEq V]

/-- A simplex is a face. -/
theorem image_name_mem_faces (s : p.T.Simplex d) : s.1.image p.name ∈ p.faces :=
  ⟨s.1, Or.inr s.2.1, rfl⟩

/-- A point of a simplex has no coordinate outside it. -/
theorem coord_map_of_notMem (s : p.T.Simplex d) (b : stdSimplex ℝ (Fin (d + 1)))
    (h : (stdSimplex.map s.vertex b : Fin p.T.numVertices → ℝ) ∈ p.T.complex.stdRealization)
    {v : V} (hv : v ∉ s.1.image p.name) : p.coord ⟨stdSimplex.map s.vertex b, h⟩ v = 0 := by
  by_cases hx : ∃ i, p.name i = v
  · obtain ⟨i, rfl⟩ := hx
    rw [p.coord_name]
    exact (AbstractSimplicialComplex.map_mem_closedFace s.vertex
      (fun j => Finset.orderEmbOfFin_mem s.1 s.2.2 j) b).2 i
        fun hi => hv (Finset.mem_image_of_mem _ hi)
  · exact Function.extend_apply' _ _ _ hx

/-- The points of a simplex are points of its face. -/
theorem inFaces_coord_map (s : p.T.Simplex d) (b : stdSimplex ℝ (Fin (d + 1)))
    (h : (stdSimplex.map s.vertex b : Fin p.T.numVertices → ℝ) ∈ p.T.complex.stdRealization)
    {L : Set (Finset V)} {t : Finset V} (ht : t ∈ L) (hst : s.1.image p.name ⊆ t) :
    InFaces L (p.coord ⟨stdSimplex.map s.vertex b, h⟩) := by
  obtain ⟨u, -, h0, hsupp, hsum⟩ := p.inFaces_coord ⟨stdSimplex.map s.vertex b, h⟩
  refine ⟨t, ht, h0, fun v hv => p.coord_map_of_notMem s b h fun hv' => hv (hst hv'), ?_⟩
  refine Eq.trans ?_ hsum
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := u)) fun v _ hv =>
      p.coord_map_of_notMem s b h fun hv' => hv (hst hv'),
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := t)) fun v _ hv => hsupp v hv]

/-- The closed star of a face. -/
def star (A : Finset V) : Set W :=
  p.T.toHomeomorph '' {w | InFaces {t | t ∈ p.faces ∧ A ⊆ t} (p.coord w)}

/-- The singular simplex of a simplex that contains the face lies in its star. -/
theorem toSingular_mem_star (s : p.T.Simplex d) (b : stdSimplex ℝ (Fin (d + 1))) {A : Finset V}
    (hA : A ⊆ s.1.image p.name) : s.toSingular b ∈ p.star A :=
  ⟨_, p.inFaces_coord_map s b _ ⟨p.image_name_mem_faces s, hA⟩ subset_rfl, rfl⟩

/-- The closed star of a face is contractible: its coordinates are star-shaped about the
barycentre of the face. -/
theorem contractibleSpace_star [T2Space W] {A : Finset V} (hA : A.Nonempty)
    (hAp : A ∈ p.faces) : ContractibleSpace (p.star A) := by
  set Z : Set (V → ℝ) := {x | InFaces {t | t ∈ p.faces ∧ A ⊆ t} x} with hZ
  set c : V → ℝ := fun v => if v ∈ A then (A.card : ℝ)⁻¹ else 0 with hc
  have hcA : ∑ v ∈ A, c v = 1 := by
    have h : ∀ v ∈ A, c v = (A.card : ℝ)⁻¹ := fun v hv => if_pos hv
    rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hA.card_pos.ne')]
  have hc0 : ∀ v, 0 ≤ c v := fun v => by
    simp only [hc]
    split_ifs <;> positivity
  have hcZ : c ∈ Z := ⟨A, ⟨hAp, subset_rfl⟩, hc0, fun v hv => if_neg hv, hcA⟩
  have hstar : StarConvex ℝ c Z := by
    rintro x ⟨t, ⟨ht, hAt⟩, h0, hsupp, hsum⟩ a b ha hb hab
    refine ⟨t, ⟨ht, hAt⟩, fun v => ?_, fun v hv => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hc0 v)) (mul_nonneg hb (h0 v))
    · simp [hsupp v hv, show c v = 0 from if_neg fun h => hv (hAt h)]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum,
        ← Finset.sum_subset hAt fun v _ hv => if_neg hv, hcA, mul_one, mul_one, hab]
  have : ContractibleSpace Z := hstar.contractibleSpace ⟨c, hcZ⟩
  have hemb : Topology.IsEmbedding p.coord :=
    (p.continuous_coord.isClosedEmbedding p.coord_injective).isEmbedding
  set S : Set p.T.complex.stdRealization := {w | p.coord w ∈ Z}
  have himg : p.coord '' S = Z := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw => hw) fun x hx => ?_
    obtain ⟨t, ⟨ht, -⟩, hrest⟩ := id hx
    obtain ⟨w, rfl⟩ := p.exists_coord_eq (x := x) ⟨t, ht, hrest⟩
    exact ⟨w, hx, rfl⟩
  have : ContractibleSpace S :=
    ((hemb.homeomorphImage S).trans (Homeomorph.setCongr himg)).contractibleSpace
  exact (p.T.toHomeomorph.image S).symm.contractibleSpace

/-- Two named triangulations agree outside the star of `A` in the first when their simplices
without `A`, and without `Q` in the second, are the same, with the same order of vertices, and
the others of the second lie in that star. -/
structure AgreeOff (p q : NamedTriangulation W V) (A Q : Finset V) : Prop where
  exists_simplex_eq : ∀ {d : ℕ} (s : q.T.Simplex d), ¬Q ⊆ s.1.image q.name →
    ∃ s' : p.T.Simplex d, ¬A ⊆ s'.1.image p.name ∧ q.name ∘ s.vertex = p.name ∘ s'.vertex ∧
      s.toSingular = s'.toSingular
  exists_simplex_eq' : ∀ {d : ℕ} (s : p.T.Simplex d), ¬A ⊆ s.1.image p.name →
    ∃ s' : q.T.Simplex d, ¬Q ⊆ s'.1.image q.name ∧ q.name ∘ s'.vertex = p.name ∘ s.vertex ∧
      s'.toSingular = s.toSingular
  mem_star : ∀ {d : ℕ} (s : q.T.Simplex d) (b : stdSimplex ℝ (Fin (d + 1))),
    Q ⊆ s.1.image q.name → s.toSingular b ∈ p.star A

/-- The vertices of a simplex are its names. -/
theorem image_name_vertex (s : p.T.Simplex d) :
    Finset.univ.image (p.name ∘ s.vertex) = s.1.image p.name := by
  rw [← Finset.image_image,
    show Finset.univ.image s.vertex = s.1 from Finset.image_orderEmbOfFin_univ s.1 s.2.2]

/-- Simplices with the same names in the same order are one. -/
theorem eq_of_name_comp_eq {s s' : p.T.Simplex d} (h : p.name ∘ s.vertex = p.name ∘ s'.vertex) :
    s = s' :=
  Subtype.ext <| Finset.image_injective p.name.injective <| by
    rw [← p.image_name_vertex, h, p.image_name_vertex]

variable {p} in
/-- A simplex of the second of two coinciding triangulations on a face of the first, with the
vertices in the same order, is a simplex of the first. -/
theorem Coincide.exists_simplex_eq {q : NamedTriangulation W V} (hco : Coincide p q)
    (s : q.T.Simplex d) (hs : s.1.image q.name ∈ p.faces)
    (hlt : ∀ i j i' j', i' ∈ s.1 → j' ∈ s.1 → p.name i = q.name i' → p.name j = q.name j' →
      i < j → i' < j') :
    ∃ s' : p.T.Simplex d, q.name ∘ s.vertex = p.name ∘ s'.vertex ∧
      s.toSingular = s'.toSingular := by
  obtain ⟨u, hu, hue⟩ := hs
  have hue' : u.image p.name = s.1.image q.name := hue
  have hcard : u.card = d + 1 := by
    rw [← Finset.card_image_of_injective u p.name.injective, hue',
      Finset.card_image_of_injective _ q.name.injective, s.2.2]
  have hmem : u ∈ p.T.faces := hu.resolve_left fun e => by simp [e] at hcard
  choose f hfu hf using fun i => Finset.mem_image.1
    (hue'.symm ▸ Finset.mem_image_of_mem q.name (Finset.orderEmbOfFin_mem s.1 s.2.2 i))
  have hmono : StrictMono f := fun i j hij => by
    rcases lt_trichotomy (f i) (f j) with hlt' | he | hgt
    · exact hlt'
    · have := congrArg p.name he
      rw [hf i, hf j] at this
      exact absurd (s.vertex.injective (q.name.injective this)) hij.ne
    · exact absurd (hlt _ _ _ _ (Finset.orderEmbOfFin_mem _ _ _) (Finset.orderEmbOfFin_mem _ _ _)
        (hf j) (hf i) hgt) (s.vertex.strictMono hij).not_gt
  let s' : p.T.Simplex d := ⟨u, hmem, hcard⟩
  have hv : f = s'.vertex := Finset.orderEmbOfFin_unique hcard hfu hmono
  have hcomp : q.name ∘ s.vertex = p.name ∘ s'.vertex := funext fun i => by
    rw [← hv]
    exact (hf i).symm
  refine ⟨s', hcomp, ContinuousMap.ext fun b => ?_⟩
  refine (hco ⟨stdSimplex.map s'.vertex b,
    p.T.complex.map_mem_realization s'.vertex s'.2.1 (Finset.orderEmbOfFin_mem _ _) b⟩
    ⟨stdSimplex.map s.vertex b, q.T.complex.map_mem_realization s.vertex s.2.1
      (Finset.orderEmbOfFin_mem _ _) b⟩ (funext fun v => ?_)).symm
  by_cases hv : v ∈ u.image p.name
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨i, rfl⟩ : x ∈ Set.range s'.vertex := by
      show x ∈ Set.range (u.orderEmbOfFin hcard)
      rw [Finset.range_orderEmbOfFin]
      exact hx
    rw [p.coord_map_vertex, show p.name (s'.vertex i) = q.name (s.vertex i) from
      (congrFun hcomp i).symm, q.coord_map_vertex]
  · rw [p.coord_map_of_notMem s' b _ hv, q.coord_map_of_notMem s b _ (hue' ▸ hv)]

variable {p} in
/-- A simplex of the first on a face of the second, with the vertices in the same order, is a
simplex of the second. -/
theorem Coincide.exists_simplex_eq' {q : NamedTriangulation W V} (hco : Coincide p q)
    (s : p.T.Simplex d) (hs : s.1.image p.name ∈ q.faces)
    (hlt : ∀ i j i' j', i ∈ s.1 → j ∈ s.1 → p.name i = q.name i' → p.name j = q.name j' →
      i < j → i' < j') :
    ∃ s' : q.T.Simplex d, q.name ∘ s'.vertex = p.name ∘ s.vertex ∧
      s'.toSingular = s.toSingular := by
  obtain ⟨t, hv, hT⟩ := hco.symm.exists_simplex_eq s hs fun i' j' i j hi hj ei ej hij => by
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · subst h
      exact absurd (q.name.injective (ei.trans ej.symm)) hij.ne
    · exact absurd (hlt j i j' i' hj hi ej.symm ei.symm h) hij.not_gt
  exact ⟨t, hv.symm, hT.symm⟩

namespace IsExchangeOf

variable {p} {q : NamedTriangulation W V} {A Q : Finset V} (h : p.IsExchangeOf q A Q)
include h

/-- A simplex with the new face lies in the star of the old. -/
theorem toSingular_mem_star (s : q.T.Simplex d) (b : stdSimplex ℝ (Fin (d + 1)))
    (hQ : Q ⊆ s.1.image q.name) : s.toSingular b ∈ p.star A := by
  set hm := q.T.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) b
  obtain ⟨w, hw⟩ := p.T.toHomeomorph.surjective (s.toSingular b)
  obtain ⟨z, hz, hzw⟩ := h.apply_transfer w
  obtain rfl : z = ⟨stdSimplex.map s.vertex b, hm⟩ :=
    q.T.toHomeomorph.injective (hzw.trans hw)
  refine ⟨w, ?_, hw⟩
  have hK := p.isFiniteComplex_faces
  have hwv : p.coord w = transfer Q A h.exchange.nonempty_right
      (q.coord ⟨stdSimplex.map s.vertex b, hm⟩) := by
    rw [hz, Away.transfer_transfer h.exchange hK (p.inFaces_coord w)]
  obtain ⟨u, hu, husupp, h0, hsum⟩ := (p.inFaces_coord w).exists_support hK
  have hsK : A ∪ s.1.image q.name \ Q ∈ p.faces :=
    (h.faces_eq ▸ q.image_name_mem_faces s).2.resolve_left fun hm =>
      h.exchange.not_subset hK hm hQ
  have husub : u ⊆ A ∪ s.1.image q.name := fun v hv => by
    by_contra hn
    rw [Finset.mem_union, not_or] at hn
    refine (husupp v).1 hv ?_
    rw [hwv, transfer, q.coord_map_of_notMem s b hm hn.2, if_neg hn.1,
      if_neg fun hvQ => hn.2 (hQ hvQ)]
    simp
  have hmem : A ∪ u ∈ p.faces := by
    refine h.exchange.union_mem' (h.exchange.not_subset hK hu)
      (hK.mem_of_subset hsK (Finset.union_subset Finset.subset_union_left fun v hv => ?_))
    obtain ⟨hv, hvQ⟩ := Finset.mem_sdiff.1 hv
    exact (Finset.mem_union.1 (husub hv)).elim (Finset.mem_union_left _)
      fun hs => Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hs, hvQ⟩)
  refine ⟨A ∪ u, ⟨hmem, Finset.subset_union_left⟩, h0,
    fun v hv => not_not.1 (mt (husupp v).2 fun hvu => hv (Finset.mem_union_right _ hvu)), ?_⟩
  rw [← hsum]
  exact (Finset.sum_subset Finset.subset_union_right fun v _ hv =>
    not_not.1 (mt (husupp v).2 hv)).symm

/-- A face outside the new one is an old face. -/
theorem mem_faces_of_not_subset {t : Finset V} (ht : t ∈ q.faces) (hQ : ¬Q ⊆ t) :
    t ∈ p.faces ∧ ¬A ⊆ t := by
  rw [h.faces_eq] at ht
  refine ⟨ht.2.elim id fun hm => ?_, ht.1⟩
  exact p.isFiniteComplex_faces.mem_of_subset (h.exchange.union_mem' hQ hm)
    Finset.subset_union_right

/-- A simplex that misses the new face is an old simplex, with the same order of vertices and the
same singular simplex. -/
theorem exists_simplex_eq (s : q.T.Simplex d) (hQ : ¬Q ⊆ s.1.image q.name) :
    ∃ s' : p.T.Simplex d, q.name ∘ s.vertex = p.name ∘ s'.vertex ∧
      s.toSingular = s'.toSingular :=
  h.coincide.exists_simplex_eq s (h.mem_faces_of_not_subset (q.image_name_mem_faces s) hQ).1
    fun i j i' j' _ _ => h.lt_of_lt i j i' j'

/-- A simplex that misses the old face is a new simplex. -/
theorem exists_simplex_eq' (s : p.T.Simplex d) (hA : ¬A ⊆ s.1.image p.name) :
    ∃ s' : q.T.Simplex d, q.name ∘ s'.vertex = p.name ∘ s.vertex ∧
      s'.toSingular = s.toSingular :=
  h.coincide.exists_simplex_eq' s (h.faces_eq ▸ ⟨hA, Or.inl (p.image_name_mem_faces s)⟩)
    fun i j i' j' _ _ => h.lt_of_lt i j i' j'

/-- An exchange agrees outside the star. -/
theorem agreeOff : AgreeOff p q A Q where
  exists_simplex_eq s hQ := by
    obtain ⟨s', hv, hT⟩ := h.exists_simplex_eq s hQ
    refine ⟨s', fun hA => ?_, hv, hT⟩
    rw [← p.image_name_vertex, ← hv, q.image_name_vertex] at hA
    exact (h.mem_faces_of_not_subset (q.image_name_mem_faces s) hQ).2 hA
  exists_simplex_eq' s hA := by
    obtain ⟨s', hv, hT⟩ := h.exists_simplex_eq' s hA
    refine ⟨s', fun hQ => ?_, hv, hT⟩
    rw [← q.image_name_vertex, hv, p.image_name_vertex] at hQ
    exact h.exchange.not_subset p.isFiniteComplex_faces (p.image_name_mem_faces s) hQ
  mem_star s b hQ := h.toSingular_mem_star s b hQ

end IsExchangeOf

end DefectTQFT.NamedTriangulation

end

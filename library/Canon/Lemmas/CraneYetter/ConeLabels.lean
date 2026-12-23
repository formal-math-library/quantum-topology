/-
Counting balanced labellings of a complex with a cone vertex.
-/
import Canon.Lemmas.CraneYetter.SpherePrismLabels

/-!
# Balanced labellings of a complex with a cone vertex

When a least vertex `z` forms a simplex with every simplex of at most three vertices, a balanced
labelling of the triangles is given freely on the triangles `zxy`, that is on the edges `xy`
away from `z`.

* `CraneYetter.natCard_balanced_cone`: the number of balanced labellings.
* `CraneYetter.natCard_ordEdge_cone`: the edges are those away from `z` and one for each other
  vertex.
* `CraneYetter.natCard_balanced_sphere_prism`: the numbers for the boundary of the 4-simplex and
  for the prism over it.
-/

open PreAbstractSimplicialComplex

namespace CraneYetter

section Cone

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (z : V)

/-- The balanced labellings correspond to the labellings of the edges away from a cone vertex. -/
theorem natCard_balanced_cone {G : Type*} [AddCommGroup G] [Finite G] [Finite V]
    (hz : ∀ x, z ≤ x) (hcone : ∀ s ∈ K.faces, s.card ≤ 3 → insert z s ∈ K.faces) :
    Nat.card {g : K.OrdTriangle → G //
        ∀ τ : K.OrdTetrahedron, g τ.face3 + g τ.face1 = g τ.face2 + g τ.face0} =
      Nat.card G ^ Nat.card {e : K.OrdEdge // z < e.1.1} := by
  classical
  have : Finite K.OrdEdge := Subtype.finite
  rw [← Nat.card_fun]
  let spoke (e : {e : K.OrdEdge // z < e.1.1}) : K.OrdTriangle :=
    ⟨(z, e.1.1.1, e.1.1.2), e.2, e.1.2.1, hcone _ e.1.2.2 (Finset.card_le_two.trans (by omega))⟩
  let m (f : {e : K.OrdEdge // z < e.1.1} → G) (x y : V) : G :=
    if h : z < x ∧ x < y ∧ ({x, y} : Finset V) ∈ K.faces then f ⟨⟨(x, y), h.2⟩, h.1⟩ else 0
  refine Nat.card_congr
    { toFun := fun g e => g.1 (spoke e)
      invFun := fun f => ⟨fun t => edgeSum (m f) t.1.1 t.1.2.1 t.1.2.2,
        fun _ => edgeSum_balanced _ _ _ _ _⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨g, hg⟩
    refine Subtype.ext (funext fun ⟨⟨a, b, c⟩, hab, hbc, hf⟩ => ?_)
    have h2 : ∀ x y, x ∈ ({a, b, c} : Finset V) → y ∈ ({a, b, c} : Finset V) →
        ({x, y} : Finset V) ∈ K.faces := fun x y hx hy =>
      mem_faces_of_subset hf (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hy))
        (Finset.insert_nonempty _ _)
    have hb : z < b := (hz a).trans_lt hab
    simp only [edgeSum, m]
    by_cases ha : z < a
    · rw [dif_pos ⟨ha, hab, h2 a b (by simp) (by simp)⟩,
        dif_pos ⟨hb, hbc, h2 b c (by simp) (by simp)⟩,
        dif_pos ⟨ha, hab.trans hbc, h2 a c (by simp) (by simp)⟩]
      exact sub_eq_of_eq_add' (hg ⟨(z, a, b, c), ha, hab, hbc, hcone _ hf Finset.card_le_three⟩)
    · obtain rfl : a = z := le_antisymm (not_lt.1 ha) (hz a)
      rw [dif_neg fun h => ha h.1, dif_pos ⟨hb, hbc, h2 b c (by simp) (by simp)⟩,
        dif_neg fun h => ha h.1, zero_add, sub_zero]
  · intro f
    funext e
    obtain ⟨⟨⟨x, y⟩, hxy, hf⟩, hx⟩ := e
    simp only [edgeSum, m, spoke]
    rw [dif_neg fun h => lt_irrefl z h.1, dif_pos ⟨hx, hxy, hf⟩,
      dif_neg fun h => lt_irrefl z h.1, zero_add, sub_zero]

/-- The edges at a cone vertex are as many as the other vertices. -/
theorem natCard_ordEdge_cone [Finite V] (hz : ∀ x, z ≤ x)
    (hcone : ∀ x, z < x → ({z, x} : Finset V) ∈ K.faces) :
    Nat.card K.OrdEdge + 1 = Nat.card {e : K.OrdEdge // z < e.1.1} + Nat.card V := by
  classical
  have : Finite K.OrdEdge := Subtype.finite
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite K.OrdEdge
  have h : Fintype.card {e : K.OrdEdge // ¬z < e.1.1} = Fintype.card {x : V // x ≠ z} :=
    Fintype.card_congr
    { toFun := fun e => ⟨e.1.1.2, ne_of_gt ((hz _).trans_lt e.1.2.1)⟩
      invFun := fun x =>
        ⟨⟨(z, x.1), lt_of_le_of_ne (hz x) x.2.symm, hcone _ (lt_of_le_of_ne (hz x) x.2.symm)⟩,
          lt_irrefl z⟩
      left_inv := fun e => Subtype.ext (Subtype.ext (Prod.ext
        (le_antisymm (hz _) (not_lt.1 e.2)) rfl))
      right_inv := fun _ => rfl }
  have hp : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨z⟩
  have hsub := Fintype.card_subtype_compl fun e : K.OrdEdge => z < e.1.1
  have hle := Fintype.card_subtype_le fun e : K.OrdEdge => z < e.1.1
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h
  simp only [Nat.card_eq_fintype_card]
  omega

end Cone

section Sphere

open TriangulationB

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- The boundary of the 4-simplex has ten edges and `|G| ^ 6` balanced labellings, and the prism
over it, with `E ≥ 9` edges, has `|G| ^ (E - 9)`. -/
theorem natCard_balanced_sphere_prism :
    Nat.card {g : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTriangle → G //
        ∀ τ : (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
          g τ.face3 + g τ.face1 = g τ.face2 + g τ.face0} = Nat.card G ^ 6 ∧
    Nat.card {g : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle
          → G //
        ∀ τ : (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
          g τ.face3 + g τ.face1 = g τ.face2 + g τ.face0} =
      Nat.card G ^ (Nat.card
        (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge
          - 9) ∧
    9 ≤ Nat.card
        (simplexBoundaryB 3).prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge ∧
    Nat.card (simplexBoundaryB 3).complex.toPreAbstractSimplicialComplex.OrdEdge = 10 := by
  classical
  let T := simplexBoundaryB 3
  let Z := T.prism
  have hzT : ∀ x : Fin T.numVertices, sphereBase ≤ x := fun x => Nat.zero_le x.1
  have hzZ : ∀ x : Fin Z.toTriangulationB.numVertices, Fin.castAdd _ sphereBase ≤ x :=
    fun x => Nat.zero_le x.1
  have hconeT : ∀ s ∈ T.faces, s.card ≤ 3 → insert sphereBase s ∈ T.faces := fun _ _ hc =>
    mem_faces_sphere (Finset.insert_nonempty _ _)
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc))
  have hconeZ : ∀ s : Finset (Fin Z.toTriangulationB.numVertices),
      (∀ i j, Fin.natAdd T.numVertices i ∈ s → Fin.castAdd T.numVertices j ∈ s → j ≤ i) →
      s.card ≤ 3 → insert (Fin.castAdd _ sphereBase) s ∈ Z.toTriangulationB.faces := by
    intro s hs hc
    refine T.mem_prism_faces_iff.2 ⟨?_, fun i j hi hj => ?_⟩
    · exact mem_faces_sphere ((Finset.insert_nonempty _ _).image _)
        (Finset.card_image_le.trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ hc)))
    · rcases Finset.mem_insert.1 hi with hi | hi
      · exact absurd hi.symm (castAdd_ne_natAdd sphereBase i)
      · rcases Finset.mem_insert.1 hj with hj | hj
        · rw [Fin.castAdd_inj.1 hj]
          exact Nat.zero_le i.1
        · exact hs i j hi hj
  have eT : Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge = 10 := by
    have e : T.complex.toPreAbstractSimplicialComplex.OrdEdge ≃
        {p : Fin 5 × Fin 5 // p.1 < p.2} :=
      { toFun := fun e => ⟨e.1, e.2.1⟩
        invFun := fun p => ⟨p.1, p.2, mem_faces_sphere (Finset.insert_nonempty _ _)
          (Finset.card_le_two.trans (by omega))⟩ }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  have eT' := natCard_ordEdge_cone (K := T.complex.toPreAbstractSimplicialComplex) sphereBase hzT
    fun x _ => mem_faces_sphere (Finset.insert_nonempty _ _) (Finset.card_le_two.trans (by omega))
  have eZ := natCard_ordEdge_cone (K := Z.toTriangulationB.complex.toPreAbstractSimplicialComplex)
    (Fin.castAdd _ sphereBase) hzZ fun x _ => hconeZ {x} (fun i j hi hj => absurd
      ((Finset.mem_singleton.1 hj).trans (Finset.mem_singleton.1 hi).symm)
      (castAdd_ne_natAdd j i)) (by simp)
  simp only [Nat.card_fin] at eT' eZ
  have hv : Z.toTriangulationB.numVertices = 10 := rfl
  rw [eT] at eT'
  refine ⟨?_, ?_, ?_, eT⟩
  · exact (natCard_balanced_cone sphereBase hzT hconeT).trans
      (congrArg _ (Nat.add_right_cancel (m := 5) eT'.symm))
  · exact (natCard_balanced_cone (Fin.castAdd _ sphereBase) hzZ fun s hs =>
      hconeZ s (T.mem_prism_faces_iff.1 hs).2).trans
        (congrArg _ (Nat.eq_sub_of_add_eq (Nat.add_right_cancel (m := 1) eZ.symm)))
  · simp only [T, Z] at eZ hv ⊢; omega

end Sphere

end CraneYetter

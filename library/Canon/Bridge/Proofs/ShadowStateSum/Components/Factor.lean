/-
The vertex-and-edge factor of a triangulated shadow in two pieces.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Components.Split
import Canon.Bridge.Proofs.ShadowStateSum.GermMap

/-!
# The vertex-and-edge factor is multiplicative over the pieces

The triangles round a point lie in one piece, so a triangulated polyhedron in two pieces has the
singular edges, nodes, orientations and frames of its pieces.  Dual families at the edges of the
whole are dual families in the pieces, and the factor is the product of the two factors.

## Main definitions

* `Canon.ShadowRow.restrictRegions`, `Canon.ShadowRow.restrictFrame`: the data of a piece.

## Main results

* `Canon.ShadowRow.IsSplit.isGermMap`: a piece maps its germs into the whole.
* `Canon.ShadowRow.IsSplit.vertexEdgeFactor_mul`: the product.
-/

open Set Geometry Geometry.SimplicialComplex Canon.GluingSpines
open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork

noncomputable section

namespace Canon.ShadowRow

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {A B : Set E}

section Data

omit [DecidableEq E] in
/-- A singular edge starts in a piece when it is singular there. -/
theorem mem_of_isSingularEdge {w x : E}
    (hs : (restrict T A).IsSingularEdge w x) : w ∈ A ∧ x ∈ A := by
  obtain ⟨t, ht, -, hw, hx⟩ := Set.encard_ne_zero.1
    (fun h0 => absurd (h0 ▸ hs.2) (by norm_num))
  exact ⟨ht.2 hw, ht.2 hx⟩

omit [DecidableEq E] in
/-- The singular edges of a piece. -/
theorem IsSplit.isSingularEdge_iff (h : IsSplit T.space A B) {w x : E} :
    (restrict T A).IsSingularEdge w x ↔ T.IsSingularEdge w x ∧ w ∈ A := by
  have key : w ∈ A → {t | t ∈ (restrict T A).faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t} =
      {t | t ∈ T.faces ∧ t.card = 3 ∧ w ∈ t ∧ x ∈ t} := fun hw => Set.ext fun t =>
    ⟨fun ht => ⟨ht.1.1, ht.2⟩, fun ht => ⟨h.mem_left ht.1 ht.2.2.1 hw, ht.2⟩⟩
  exact ⟨fun hs => ⟨⟨hs.1, key (mem_of_isSingularEdge hs).1 ▸ hs.2⟩, (mem_of_isSingularEdge hs).1⟩,
    fun hs => ⟨hs.1.1, (key hs.2).symm ▸ hs.1.2⟩⟩

omit [DecidableEq E] in
/-- The branches at a point of a piece. -/
theorem IsSplit.branches_eq (h : IsSplit T.space A B) {w : E} (hw : w ∈ A) :
    (restrict T A).branches w = T.branches w :=
  Set.ext fun _ => ⟨fun hs => (h.isSingularEdge_iff.1 hs).1,
    fun hs => h.isSingularEdge_iff.2 ⟨hs, hw⟩⟩

omit [DecidableEq E] in
/-- A point of positive valence in a piece is in it. -/
theorem IsSplit.mem_of_ncard_branches (h : IsSplit T.space A B) {w : E}
    (hw : ((restrict T A).branches w).ncard ≠ 0) : w ∈ A :=
  (h.isSingularEdge_iff.1 (Set.nonempty_of_ncard_ne_zero hw).choose_spec).2

/-- The corners of a piece. -/
theorem IsSplit.sameCorner (h : IsSplit T.space A B) {w : E} (hw : w ∈ A) {s t : Finset E}
    (hst : T.SameCorner w s t) : (restrict T A).SameCorner w s t := by
  induction hst with
  | refl => exact .refl
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hc, hb3, hc3, z, hz, hwz, hns⟩ := hbc
    have hmem : w ∈ b ∩ c := hz ▸ Finset.mem_insert_self w {z}
    exact ih.tail ⟨h.mem_left hb (Finset.mem_inter.1 hmem).1 hw,
      h.mem_left hc (Finset.mem_inter.1 hmem).2 hw, hb3, hc3, z, hz, hwz,
      fun hs => hns (h.isSingularEdge_iff.1 hs).1⟩

/-- The orientations of the regions of a piece. -/
def restrictRegions (h : IsSplit T.space A B) (ε : T.RegionOrientation) :
    (restrict T A).RegionOrientation where
  toFun v := open Classical in if (restrict T A).IsOrderedFace v then ε.toFun v else 0
  toFun_eq_zero v hv := if_neg hv
  toFun_eq_one_or v hv := by rw [if_pos hv]; exact ε.toFun_eq_one_or v ⟨hv.1, hv.2.1⟩
  toFun_comp_perm v π := by
    have hface : (restrict T A).IsOrderedFace (v ∘ π) ↔ (restrict T A).IsOrderedFace v :=
      and_congr ⟨fun h => (π.injective_comp v).1 h, fun h => h.comp π.injective⟩ (by
        rw [← Finset.image_image, Finset.image_univ_equiv])
    by_cases hv : (restrict T A).IsOrderedFace v
    · rw [if_pos hv, if_pos (hface.2 hv), ε.toFun_comp_perm]
    · rw [if_neg hv, if_neg (hface.not.2 hv), mul_zero]
  opposite a b x y hab hns ha hb := by
    rw [if_pos ha, if_pos hb]
    refine ε.opposite a b x y hab (fun hs => hns (h.isSingularEdge_iff.2 ⟨hs, ?_⟩))
      ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩
    exact ha.2.2 (by simp)

/-- The frame of a piece. -/
def restrictFrame (h : IsSplit T.space A B) (F : T.GermFrame) : (restrict T A).GermFrame where
  side := F.side
  isFirst := F.isFirst
  pairNumbering := F.pairNumbering
  quadNumbering := F.quadNumbering
  side_spec w x hs := by
    obtain ⟨hs', hw⟩ := h.isSingularEdge_iff.1 hs
    exact ⟨(F.side_spec w x hs').1, fun y =>
      ⟨fun hy => ((F.side_spec w x hs').2 y).1 ⟨hy.1, hy.2.1⟩, fun hy => by
        have hy' := ((F.side_spec w x hs').2 y).2 hy
        exact ⟨hy'.1, h.mem_left hy'.2 (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) hw⟩⟩⟩
  isFirst_spec w x hs := F.isFirst_spec w x (h.isSingularEdge_iff.1 hs).1
  pair_spec w hw := by
    have hwA := h.mem_of_ncard_branches (w := w) (by omega)
    obtain ⟨h1, h2⟩ := F.pair_spec w (h.branches_eq hwA ▸ hw)
    exact ⟨h1.trans (h.branches_eq hwA).symm, fun j => h.sameCorner hwA (h2 j)⟩
  quad_spec w hw := by
    have hwA := h.mem_of_ncard_branches (w := w) (by omega)
    obtain ⟨h1, h2⟩ := F.quad_spec w (h.branches_eq hwA ▸ hw)
    exact ⟨h1.trans (h.branches_eq hwA).symm,
      fun p q i j hi hj => h.sameCorner hwA (h2 p q i j hi hj)⟩

/-- The germs of a piece are germs of the whole. -/
theorem IsSplit.isGermMap (h : IsSplit T.space A B) (ε : T.RegionOrientation) (F : T.GermFrame) :
    IsGermMap id (restrictRegions h ε) (restrictFrame h F) ε F where
  injective := Function.injective_id
  isOrderedFace v hv := ⟨hv.1, hv.2.1⟩
  sign v hv := if_pos hv
  branches_eq w hw := by
    obtain ⟨x, hx⟩ := hw
    rw [id_eq, image_id]
    exact (h.branches_eq (h.isSingularEdge_iff.1 hx).2).symm
  side_eq _ _ _ _ := rfl
  isFirst_iff _ _ _ := Iff.rfl
  pair_eq _ _ _ := rfl
  quad_eq _ _ _ := rfl

/-- The edges of the whole are those of the pieces. -/
theorem IsSplit.bijective_edgeMap (h : IsSplit T.space A B) (ε : T.RegionOrientation)
    (F : T.GermFrame) :
    Function.Bijective (Sum.elim (h.isGermMap ε F).edgeMap (h.symm.isGermMap ε F).edgeMap) := by
  constructor
  · refine (h.isGermMap ε F).edgeMap_injective.sumElim (h.symm.isGermMap ε F).edgeMap_injective
      fun e e' he => ?_
    have e1 : e.1.1 = e'.1.1 := congrArg Prod.fst (congrArg Subtype.val he :)
    exact h.disjoint.notMem_of_mem_left (h.isSingularEdge_iff.1 e.2.1).2
      (e1 ▸ (h.symm.isSingularEdge_iff.1 e'.2.1).2)
  · rintro ⟨⟨w, x⟩, hs, hF⟩
    obtain ⟨t, ht, hwt⟩ := (exists_face_of_isSingularEdge hs).1
    rcases h.mem_or_mem ht with hA | hB
    · exact ⟨.inl ⟨(w, x), h.isSingularEdge_iff.2 ⟨hs, hA.2 hwt⟩, hF⟩, rfl⟩
    · exact ⟨.inr ⟨(w, x), h.symm.isSingularEdge_iff.2 ⟨hs, hB.2 hwt⟩, hF⟩, rfl⟩

omit [DecidableEq E] in
/-- A node of a piece is in it. -/
theorem IsSplit.nodePoint_mem (h : IsSplit T.space A B) (n : Nodes (restrict T A)) :
    nodePoint n ∈ A := by
  rcases n with ⟨w, hw⟩ | ⟨w, hw⟩ <;>
    exact h.mem_of_ncard_branches (w := w) (by omega)

/-- The nodes of the whole are those of the pieces. -/
theorem IsSplit.bijective_nodeMap (h : IsSplit T.space A B) (ε : T.RegionOrientation)
    (F : T.GermFrame) :
    Function.Bijective (Sum.elim (h.isGermMap ε F).nodeMap (h.symm.isGermMap ε F).nodeMap) := by
  constructor
  · refine (h.isGermMap ε F).nodeMap_injective.sumElim (h.symm.isGermMap ε F).nodeMap_injective
      fun n n' e => ?_
    have e' := congrArg nodePoint e
    rw [IsGermMap.nodePoint_nodeMap, IsGermMap.nodePoint_nodeMap, id_eq, id_eq] at e'
    exact h.disjoint.notMem_of_mem_left (h.nodePoint_mem n) (e' ▸ h.symm.nodePoint_mem n')
  · intro n
    have hmem : ∀ {w : E}, (T.branches w).ncard ≠ 0 → w ∈ A ∨ w ∈ B := fun hw => by
      obtain ⟨t, ht, hwt⟩ :=
        (exists_face_of_isSingularEdge (Set.nonempty_of_ncard_ne_zero hw).choose_spec).1
      exact (h.mem_or_mem ht).imp (fun h' => h'.2 hwt) fun h' => h'.2 hwt
    rcases n with ⟨w, hw⟩ | ⟨w, hw⟩ <;> rcases hmem (w := w) (by omega) with hA | hB
    · exact ⟨.inl (.inl ⟨w, (h.branches_eq hA).symm ▸ hw⟩), rfl⟩
    · exact ⟨.inr (.inl ⟨w, (h.symm.branches_eq hB).symm ▸ hw⟩), rfl⟩
    · exact ⟨.inl (.inr ⟨w, (h.branches_eq hA).symm ▸ hw⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨w, (h.symm.branches_eq hB).symm ▸ hw⟩), rfl⟩

end Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {θ : 𝟭 C ≅ 𝟭 C}

/-- **The factor is multiplicative over the pieces.** -/
theorem IsSplit.vertexEdgeFactor_mul (h : IsSplit T.space A B) (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (ε : T.RegionOrientation) (F : T.GermFrame) {col colA colB : Finset E → ι}
    (hA : ∀ t ∈ (restrict T A).faces, t.card = 3 → colA t = col t)
    (hB : ∀ t ∈ (restrict T B).faces, t.card = 3 → colB t = col t) :
    vertexEdgeFactor k θ V r ε F col =
      vertexEdgeFactor k θ V r (restrictRegions h ε) (restrictFrame h F) colA *
        vertexEdgeFactor k θ V r (restrictRegions h.symm ε) (restrictFrame h.symm F) colB := by
  have hvalA : ∀ {A B : Set E}, IsSplit T.space A B → ∀ w x, (restrict T A).IsSingularEdge w x →
      ((restrict T A).branches w).ncard = 2 ∨ ((restrict T A).branches w).ncard = 4 :=
    fun h w x hs => by
      obtain ⟨hs', hw⟩ := h.isSingularEdge_iff.1 hs
      rw [h.branches_eq hw]
      exact hval w x hs'
  exact vertexEdgeFactor_mul_of_germMaps (h.isGermMap ε F)
    (fun t ht htc => by rw [Finset.image_id]; exact hA t ht htc) (h.symm.isGermMap ε F)
    (fun t ht htc => by rw [Finset.image_id]; exact hB t ht htc) (h.bijective_edgeMap ε F)
    (h.bijective_nodeMap ε F) (hT.subset fun _ hs => hs.1) (hT.subset fun _ hs => hs.1) hT
    (hvalA h) (hvalA h.symm) hval

end Canon.ShadowRow

end

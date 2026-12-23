/-
The vertex-and-edge factor along maps of germs.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Contraction.FrameIndependence

/-!
# Maps of germs

An injective map of points that carries the triangles, orientations, singular edges and frame of a
triangulated polyhedron into those of another carries dual families at its edges to dual families
and keeps the values at its vertices.  So the vertex-and-edge factor of a target is that of a
source that covers it, and the product of those of two sources that share it out.

## Main definitions

* `Canon.ShadowRow.IsGermMap`: maps of germs.
* `Canon.ShadowRow.IsGermMap.edgeMap`, `Canon.ShadowRow.IsGermMap.nodeMap`: the edges and nodes.

## Main results

* `Canon.ShadowRow.vertexEdgeFactor_eq_of_germMap`: one source.
* `Canon.ShadowRow.vertexEdgeFactor_mul_of_germMaps`: two sources.
-/

open Set Geometry Geometry.SimplicialComplex CategoryTheory MonoidalCategory TensorCat
  TensorCat.Shadow TensorNetwork

noncomputable section

namespace Canon.ShadowRow

universe w v u

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] [AddCommGroup F]
  [Module ℝ F] [DecidableEq F] {T : SimplicialComplex ℝ E} {S : SimplicialComplex ℝ F}

/-- The injective map `f` carries the oriented triangles and the frame of `S` to those of `T`,
with all germs at the singular vertices of `S`. -/
structure IsGermMap (f : F → E) (εS : S.RegionOrientation) (GS : S.GermFrame)
    (ε : T.RegionOrientation) (G : T.GermFrame) : Prop where
  /-- The map is injective. -/
  injective : Function.Injective f
  /-- Triangles go to triangles. -/
  isOrderedFace : ∀ v : Fin 3 → F, S.IsOrderedFace v → T.IsOrderedFace (f ∘ v)
  /-- The orientations agree. -/
  sign : ∀ v, S.IsOrderedFace v → εS.toFun v = ε.toFun (f ∘ v)
  /-- The singular edges at the image of a singular vertex are the images of those at it. -/
  branches_eq : ∀ w, (S.branches w).Nonempty → T.branches (f w) = f '' S.branches w
  /-- The listings agree. -/
  side_eq : ∀ w x, S.IsSingularEdge w x → ∀ i, f (GS.side w x i) = G.side (f w) (f x) i
  /-- The first ends agree. -/
  isFirst_iff : ∀ w x, S.IsSingularEdge w x → (GS.isFirst w x ↔ G.isFirst (f w) (f x))
  /-- The numberings at vertices of valence two agree. -/
  pair_eq : ∀ w, (S.branches w).ncard = 2 →
    ∀ i, f (GS.pairNumbering w i) = G.pairNumbering (f w) i
  /-- The numberings at true vertices agree. -/
  quad_eq : ∀ w, (S.branches w).ncard = 4 →
    ∀ i, f (GS.quadNumbering w i) = G.quadNumbering (f w) i

variable {f : F → E} {εS : S.RegionOrientation} {GS : S.GermFrame} {ε : T.RegionOrientation}
  {G : T.GermFrame}

/-- Singular edges go to singular edges. -/
theorem IsGermMap.isSingularEdge (h : IsGermMap f εS GS ε G) {w x : F}
    (hs : S.IsSingularEdge w x) : T.IsSingularEdge (f w) (f x) :=
  (h.branches_eq w ⟨x, hs⟩).superset ⟨x, hs, rfl⟩

/-- Valences are kept. -/
theorem IsGermMap.ncard_branches (h : IsGermMap f εS GS ε G) {w : F} {n : ℕ}
    (hw : (S.branches w).ncard = n) (hn : n ≠ 0) : (T.branches (f w)).ncard = n := by
  rw [h.branches_eq w (Set.nonempty_of_ncard_ne_zero (hw ▸ hn)),
    Set.ncard_image_of_injective _ h.injective, hw]

/-- An edge of the source as one of the target. -/
def IsGermMap.edgeMap (h : IsGermMap f εS GS ε G) (e : FirstEnds GS) : FirstEnds G :=
  ⟨(f e.1.1, f e.1.2), h.isSingularEdge e.2.1, (h.isFirst_iff _ _ e.2.1).1 e.2.2⟩

/-- A node of the source as one of the target. -/
def IsGermMap.nodeMap (h : IsGermMap f εS GS ε G) : Nodes S → Nodes T
  | .inl w => .inl ⟨f w.1, h.ncard_branches w.2 two_ne_zero⟩
  | .inr w => .inr ⟨f w.1, h.ncard_branches w.2 four_ne_zero⟩

/-- The edges go injectively. -/
theorem IsGermMap.edgeMap_injective (h : IsGermMap f εS GS ε G) :
    Function.Injective h.edgeMap := fun e e' he => by
  have he' := congrArg Subtype.val he
  exact Subtype.ext (Prod.ext (h.injective (congrArg Prod.fst he' :))
    (h.injective (congrArg Prod.snd he' :)))

/-- The point of the image of a node. -/
theorem IsGermMap.nodePoint_nodeMap (h : IsGermMap f εS GS ε G) (n : Nodes S) :
    nodePoint (h.nodeMap n) = f (nodePoint n) := by
  rcases n with w | w <;> rfl

/-- The nodes go injectively. -/
theorem IsGermMap.nodeMap_injective (h : IsGermMap f εS GS ε G) :
    Function.Injective h.nodeMap := fun n n' e => nodePoint_injective (h.injective (by
  rw [← h.nodePoint_nodeMap, ← h.nodePoint_nodeMap, e]))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  {ι : Type*} {V : ι → C} {r : ι → k} {θ : 𝟭 C ≅ 𝟭 C}

/-- Vectors moved to equal legs keep their pairing. -/
theorem multiplicityPairing_recast {x y z x' y' z' : ι × Bool} (hx : x = x') (hy : y = y')
    (hz : z = z') (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V (recast V f : multiplicitySpace V x' y' z') (recast V g) =
      multiplicityPairing k θ V f g := by
  subst hx hy hz
  simp [recast_self]

/-- Vectors of two germs moved to equal legs keep their value at a vertex of valence two. -/
theorem pairing_recast {x y z x' y' z' a b c a' b' c' : ι × Bool} (hx : x = x') (hy : y = y')
    (hz : z = z') (ha : a = a') (hb : b = b') (hc : c = c') (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V a b c) :
    multiplicityPairing k θ V (recast V f : multiplicitySpace V x' y' z')
        (recast V (recast V g : multiplicitySpace V a' b' c')) =
      multiplicityPairing k θ V f (recast V g) := by
  subst hx hy hz ha hb hc
  simp [recast_self]

/-- Vectors of four germs moved to equal legs keep their 6j-symbol. -/
theorem sixJ_recast {lg lg' : Fin 4 → Fin 3 → ι × Bool} (e : ∀ p i, lg p i = lg' p i)
    (v : ∀ p, multiplicitySpace V (lg p 0) (lg p 1) (lg p 2))
    (v' : ∀ p, multiplicitySpace V (lg' p 0) (lg' p 1) (lg' p 2))
    (hv : ∀ p, v' p = recast V (v p)) :
    normalisedSixJ k θ V (a := lg' 0 0) (b := lg' 0 1) (c := lg' 0 2) (d := lg' 1 1)
        (e := lg' 1 2) (f := lg' 2 1) (v' 0) (recast V (v' 1)) (recast V (v' 2))
        (recast V (v' 3)) =
      normalisedSixJ k θ V (a := lg 0 0) (b := lg 0 1) (c := lg 0 2) (d := lg 1 1) (e := lg 1 2)
        (f := lg 2 1) (v 0) (recast V (v 1)) (recast V (v 2)) (recast V (v 3)) := by
  obtain rfl : lg = lg' := funext fun p => funext (e p)
  simp [hv, recast_self]

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  (h : IsGermMap f εS GS ε G) {colS : Finset F → ι} {col : Finset E → ι}
  (hcol : ∀ t ∈ S.faces, t.card = 3 → colS t = col (t.image f))

/-- A vector at the first end of an edge of the target as one of the source. -/
def IsGermMap.edgeFirst (e : FirstEnds GS) :
    firstSpace V ε G col (h.edgeMap e) →ₗ[k] firstSpace V εS GS colS e :=
  (isLinearMap_recast V).mk'

/-- A vector at the second end of an edge of the target as one of the source. -/
def IsGermMap.edgeSecond (e : FirstEnds GS) :
    secondSpace V ε G col (h.edgeMap e) →ₗ[k] secondSpace V εS GS colS e :=
  (isLinearMap_recast V).mk'

include h hcol

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] in
/-- The legs of the source. -/
theorem IsGermMap.germLeg_map {w x y : F} (hy : S.IsOrderedFace ![w, x, y]) :
    germLeg εS colS w x y = germLeg ε col (f w) (f x) (f y) := by
  obtain ⟨hwx, hwy, hxy, hf⟩ := isOrderedFace_triple.1 hy
  have hv : f ∘ ![w, x, y] = ![f w, f x, f y] := by ext i; fin_cases i <;> rfl
  simp only [germLeg, h.sign _ hy, hv]
  rw [hcol _ hf (Finset.card_eq_three.2 ⟨w, x, y, hwx, hwy, hxy, rfl⟩)]
  simp [Finset.image_insert]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] in
/-- The legs at the germs of the source. -/
theorem IsGermMap.germLeg_side {w x : F} (hs : S.IsSingularEdge w x) {w' x' : E}
    (hw : f w = w') (hx : f x = x') (i : Fin 3) :
    germLeg εS colS w x (GS.side w x i) = germLeg ε col w' x' (G.side w' x' i) := by
  subst hw hx
  rw [h.germLeg_map hcol (GS.isOrderedFace_side hs i), h.side_eq w x hs i]

/-- Dual families of the target are dual families of the source. -/
theorem IsGermMap.isDualPair_edge (e : FirstEnds GS) {κ : Type*} [Fintype κ]
    {b : κ → firstSpace V ε G col (h.edgeMap e)}
    {b' : κ → secondSpace V ε G col (h.edgeMap e)}
    (hb : IsDualPair (edgeForm k θ V ε G col (h.edgeMap e)) b b') :
    IsDualPair (edgeForm k θ V εS GS colS e)
      (fun i => h.edgeFirst (k := k) (colS := colS) e (b i))
      fun i => h.edgeSecond (k := k) (colS := colS) e (b' i) := by
  have hl := fun i => (h.germLeg_side hcol e.2.1 rfl rfl i).symm
  have hn := fun i => congrArg negLeg (hl i)
  refine isDualPair_of_surjective hb _ _ ?_ ?_ fun f g => ?_
  · intro y
    refine ⟨recast V y, ?_⟩
    exact (recast_recast (hl 0).symm (hl 1).symm (hl 2).symm y).trans (recast_self V y)
  · intro y
    refine ⟨recast V y, ?_⟩
    exact (recast_recast (hn 2).symm (hn 1).symm (hn 0).symm y).trans (recast_self V y)
  · simp only [edgeForm, ← multiplicityPairing_eq_pairForm, edgeFirst, edgeSecond,
      IsLinearMap.mk'_apply]
    exact multiplicityPairing_recast (hl 0) (hl 1) (hl 2) f g

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- The vectors at the germs of the source. -/
theorem IsGermMap.germVectorOf_edge (u : ∀ e, firstSpace V ε G col e)
    (u' : ∀ e, secondSpace V ε G col e) {w x : F} (hs : S.IsSingularEdge w x) {w' x' : E}
    (hw : f w = w') (hx : f x = x') :
    germVectorOf k V r εS GS colS (fun e => h.edgeFirst (k := k) e (u (h.edgeMap e)))
        (fun e => h.edgeSecond (k := k) e (u' (h.edgeMap e))) w x =
      recast V (germVectorOf k V r ε G col u u' w' x') := by
  classical
  subst hw hx
  have hs' := h.isSingularEdge hs
  have hl := fun i => (h.germLeg_side hcol hs rfl rfl i).symm
  by_cases hF : GS.isFirst w x
  · simp only [germVectorOf]
    rw [dif_pos ⟨hs, hF⟩, dif_pos ⟨hs', (h.isFirst_iff w x hs).1 hF⟩]
    rfl
  · have hG : ¬G.isFirst (f w) (f x) := fun hc => hF ((h.isFirst_iff w x hs).2 hc)
    have hF' : GS.isFirst x w := by
      by_contra hc
      exact hF ((GS.isFirst_spec _ _ hs).2 hc)
    simp only [germVectorOf]
    rw [dif_neg (fun hh => hF hh.2), dif_pos ⟨hs.symm, hF'⟩, dif_neg (fun hh => hG hh.2),
      dif_pos ⟨hs'.symm, (h.isFirst_iff x w hs.symm).1 hF'⟩]
    have hrev : ![G.side (f x) (f w) 2, G.side (f x) (f w) 1, G.side (f x) (f w) 0] =
        f ∘ ![GS.side x w 2, GS.side x w 1, GS.side x w 0] := by
      ext i; fin_cases i <;> simp [h.side_eq x w hs.symm]
    have hside : G.side (f w) (f x) = f ∘ GS.side w x := funext fun i => (h.side_eq w x hs i).symm
    have hlx : ∀ i, germLeg εS colS w x (GS.side x w i) =
        germLeg ε col (f w) (f x) (G.side (f x) (f w) i) := fun i => by
      rw [h.germLeg_map hcol, h.side_eq x w hs.symm]
      exact ((GS.side_spec w x hs).2 _).2 (GS.side_mem_swap GS hs.symm i)
    have hsw : ∀ i, negLeg (germLeg ε col (f x) (f w) (G.side (f x) (f w) i)) =
        germLeg ε col (f w) (f x) (G.side (f x) (f w) i) := fun i =>
      (germLeg_swap ε col (G.isOrderedFace_side hs'.symm i)).symm
    have hsS : ∀ i, negLeg (germLeg ε col (f x) (f w) (G.side (f x) (f w) i)) =
        negLeg (germLeg εS colS x w (GS.side x w i)) := fun i =>
      congrArg negLeg (h.germLeg_side hcol hs.symm rfl rfl i).symm
    have hmap : ∀ i, germLeg ε col (f w) (f x) (G.side (f x) (f w) i) =
        (germLeg ε col (f w) (f x) ∘ f) (GS.side x w i) := fun i => by
      simp [h.side_eq x w hs.symm]
    rw [relist_names h.injective (germLeg ε col (f w) (f x)) hrev hside]
    refine Eq.trans ?_ (recast_recast
      (congrArg (germLeg ε col (f w) (f x)) (h.side_eq w x hs 0))
      (congrArg (germLeg ε col (f w) (f x)) (h.side_eq w x hs 1))
      (congrArg (germLeg ε col (f w) (f x)) (h.side_eq w x hs 2)) _).symm
    refine Eq.trans ?_ (relist_recast (leg := germLeg ε col (f w) (f x) ∘ f)
      (leg' := germLeg εS colS w x) (fun i => ?_)
      (injective_revListing (GS.side_spec x w hs.symm).1) (GS.side_spec w x hs).1
      (fun i => by rw [range_revListing]; exact GS.side_mem_swap GS hs i) _)
    · refine congrArg (relist k V r _ _ _) ?_
      simp only [edgeSecond, IsLinearMap.mk'_apply]
      refine (recast_recast (hsS 2) (hsS 1) (hsS 0) _).trans ?_
      refine Eq.trans ?_ (congrArg (recast V) (recast_recast (hsw 2) (hsw 1) (hsw 0) _)).symm
      exact (recast_recast ((hsw 2).trans (hmap 2)) ((hsw 1).trans (hmap 1))
        ((hsw 0).trans (hmap 0)) _).symm
    · fin_cases i <;> simp [hlx, h.side_eq x w hs.symm]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- The values at the vertices of the source. -/
theorem IsGermMap.nodeValue_edge (u : ∀ e, firstSpace V ε G col e)
    (u' : ∀ e, secondSpace V ε G col e) (n : Nodes S) :
    nodeValue k θ V εS GS colS
        (germVectorOf k V r εS GS colS (fun e => h.edgeFirst (k := k) e (u (h.edgeMap e)))
          fun e => h.edgeSecond (k := k) e (u' (h.edgeMap e))) n =
      nodeValue k θ V ε G col (germVectorOf k V r ε G col u u') (h.nodeMap n) := by
  rcases n with ⟨w, hw⟩ | ⟨w, hw⟩
  · have hs : ∀ i, S.IsSingularEdge w (GS.pairNumbering w i) := fun i =>
      (GS.pair_spec w hw).1.subset ⟨i, rfl⟩
    simp only [nodeValue, IsGermMap.nodeMap, pairValueOf]
    have hl := fun p i => (h.germLeg_side hcol (hs p) rfl (h.pair_eq w hw p) i).symm
    erw [h.germVectorOf_edge hcol u u' (hs 0) rfl (h.pair_eq w hw 0),
      h.germVectorOf_edge hcol u u' (hs 1) rfl (h.pair_eq w hw 1)]
    exact pairing_recast (hl 0 0) (hl 0 1) (hl 0 2) (hl 1 0) (hl 1 1) (hl 1 2) _ _
  · have hs : ∀ p, S.IsSingularEdge w (GS.quadNumbering w p) := fun p =>
      (GS.quad_spec w hw).1.subset ⟨p, rfl⟩
    exact sixJ_recast (fun p i => (h.germLeg_side hcol (hs p) rfl (h.quad_eq w hw p) i).symm) _ _
      fun p => h.germVectorOf_edge hcol u u' (hs p) rfl (h.quad_eq w hw p)

/-- **The factor of a target that one source covers.** -/
theorem vertexEdgeFactor_eq_of_germMap (hE : Function.Surjective h.edgeMap)
    (hN : Function.Surjective h.nodeMap) (hS : S.faces.Finite) (hT : T.faces.Finite)
    (hvalS : ∀ w x, S.IsSingularEdge w x → (S.branches w).ncard = 2 ∨ (S.branches w).ncard = 4)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4) :
    vertexEdgeFactor k θ V r ε G col = vertexEdgeFactor k θ V r εS GS colS := by
  classical
  have := finite_nodes hT
  have := finite_nodes hS
  have := finite_firstEnds hT G
  have := finite_firstEnds hS GS
  let _ := Fintype.ofFinite (Nodes T)
  let _ := Fintype.ofFinite (Nodes S)
  let _ := Fintype.ofFinite (FirstEnds G)
  let _ := Fintype.ofFinite (FirstEnds GS)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  choose b' hb hdual using fun e : FirstEnds G =>
    exists_dual_multiplicityPairing V k θ (Module.Free.chooseBasis k (firstSpace V ε G col e))
  let b := fun e : FirstEnds G => Module.Free.chooseBasis k (firstSpace V ε G col e)
  rw [vertexEdgeFactor_eq_sum hval (fun e => b e) b' hb,
    vertexEdgeFactor_eq_sum hvalS (fun e i => h.edgeFirst (k := k) e (b (h.edgeMap e) i))
      (fun e i => h.edgeSecond (k := k) e (b' (h.edgeMap e) i))
      (fun e => h.isDualPair_edge hcol e (hb _))]
  let κ := fun e : FirstEnds G => Module.Free.ChooseBasisIndex k (firstSpace V ε G col e)
  refine Fintype.sum_equiv
    (Equiv.piCongrLeft κ (Equiv.ofBijective _ ⟨h.edgeMap_injective, hE⟩)).symm _ _ fun p => ?_
  exact (Fintype.prod_bijective _ ⟨h.nodeMap_injective, hN⟩ _ _ fun n =>
    h.nodeValue_edge hcol (fun e => b e (p e)) (fun e => b' e (p e)) n).symm

/-- **The factor of a target that two sources share out** is the product of theirs. -/
theorem vertexEdgeFactor_mul_of_germMaps {F' : Type*} [AddCommGroup F'] [Module ℝ F']
    [DecidableEq F'] {S' : SimplicialComplex ℝ F'} {f' : F' → E} {εS' : S'.RegionOrientation}
    {GS' : S'.GermFrame} (h' : IsGermMap f' εS' GS' ε G) {colS' : Finset F' → ι}
    (hcol' : ∀ t ∈ S'.faces, t.card = 3 → colS' t = col (t.image f'))
    (hE : Function.Bijective (Sum.elim h.edgeMap h'.edgeMap))
    (hN : Function.Bijective (Sum.elim h.nodeMap h'.nodeMap))
    (hS : S.faces.Finite) (hS' : S'.faces.Finite) (hT : T.faces.Finite)
    (hvalS : ∀ w x, S.IsSingularEdge w x → (S.branches w).ncard = 2 ∨ (S.branches w).ncard = 4)
    (hvalS' : ∀ w x, S'.IsSingularEdge w x →
      (S'.branches w).ncard = 2 ∨ (S'.branches w).ncard = 4)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4) :
    vertexEdgeFactor k θ V r ε G col =
      vertexEdgeFactor k θ V r εS GS colS * vertexEdgeFactor k θ V r εS' GS' colS' := by
  classical
  have := finite_nodes hT
  have := finite_nodes hS
  have := finite_nodes hS'
  have := finite_firstEnds hT G
  have := finite_firstEnds hS GS
  have := finite_firstEnds hS' GS'
  let _ := Fintype.ofFinite (Nodes T)
  let _ := Fintype.ofFinite (Nodes S)
  let _ := Fintype.ofFinite (Nodes S')
  let _ := Fintype.ofFinite (FirstEnds G)
  let _ := Fintype.ofFinite (FirstEnds GS)
  let _ := Fintype.ofFinite (FirstEnds GS')
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  choose b' hb hdual using fun e : FirstEnds G =>
    exists_dual_multiplicityPairing V k θ (Module.Free.chooseBasis k (firstSpace V ε G col e))
  let b := fun e : FirstEnds G => Module.Free.chooseBasis k (firstSpace V ε G col e)
  rw [vertexEdgeFactor_eq_sum hval (fun e => b e) b' hb,
    vertexEdgeFactor_eq_sum hvalS (fun e i => h.edgeFirst (k := k) e (b (h.edgeMap e) i))
      (fun e i => h.edgeSecond (k := k) e (b' (h.edgeMap e) i))
      (fun e => h.isDualPair_edge hcol e (hb _)),
    vertexEdgeFactor_eq_sum hvalS' (fun e i => h'.edgeFirst (k := k) e (b (h'.edgeMap e) i))
      (fun e i => h'.edgeSecond (k := k) e (b' (h'.edgeMap e) i))
      (fun e => h'.isDualPair_edge hcol' e (hb _)),
    Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  let κ := fun e : FirstEnds G => Module.Free.ChooseBasisIndex k (firstSpace V ε G col e)
  refine Fintype.sum_equiv ((Equiv.piCongrLeft κ (Equiv.ofBijective _ hE)).symm.trans
    (Equiv.sumPiEquivProdPi fun s => κ (Sum.elim h.edgeMap h'.edgeMap s))) _ _ fun p => ?_
  rw [← Fintype.prod_bijective _ hN _ _ fun n => rfl, Fintype.prod_sum_type]
  congr 1 <;> refine Finset.prod_congr rfl fun n _ => ?_
  · exact (h.nodeValue_edge hcol (fun e => b e (p e)) (fun e => b' e (p e)) n).symm
  · exact (h'.nodeValue_edge hcol' (fun e => b e (p e)) (fun e => b' e (p e)) n).symm

end Canon.ShadowRow

end

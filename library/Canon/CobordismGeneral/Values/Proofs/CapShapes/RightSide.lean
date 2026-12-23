import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Sides
import Canon.CobordismGeneral.Values.Proofs.CapShapes.Sides
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.UpperEdge

/-!
# The cube of the sides

The cube of the sides lies on the edge right of the middle of the row and on top, with its label
kept.  So the map of the sides given by a vertex empty at the ends is, on the cube of the sides,
given by the reindexing of that vertex along the edge.

## Main results

* `CobordismGeneral.Values.lastFace_cubeEdgeFace`: the cube of the sides lies on the edge.
* `CobordismGeneral.Values.cubeEdgeFace_cubeSidesAt`: the cube of the sides of any vertex.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat CobordismLow
open CobordismLow.Local (part part_mono face pairCorner cornerSides cornerSides_le cornerLeft
  cornerLeft_le)
open CobordismLow.Slices (edgeIndex edgeVertices)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismGeneral.Slices (forgetLast slicedType)
open CobordismGeneral.Generation (prefixIndex prefixVertices cubeWith cubeWith_mono cubePairIndex
  cubeIndex lastFace)

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- The face of the cube of the sides lies on the edge. -/
theorem lastFace_cubeEdgeFace {d : Local.Index (n + 2)} {l : SimplexCategoryᵒᵖ}
    (z : ((forgetLast (n + 1) ⋙
      Local.corep (Local.Index.mk 1 (cubeIndex (n + 1)))).obj d).obj l) (i : Fin 2) :
    (lastFace n (face ((((cubeEdgeFace n).app d).app l z).1 :
      Local.Index.mk 1 (cubePairIndex n) ⟶ d))).1 i ⊆
        Finset.univ.map (edgeVertices i).toEmbedding := by
  obtain ⟨g, -, e⟩ := exists_cubeEdge_app (l := l) z
  have h : (((cubeEdgeFace n).app d).app l z).1 =
      Local.faceHom (prefixVertices n edgeVertices) (Function.Embedding.refl (Fin 1)) ≫ g := e
  rw [h, Local.face_faceHom_comp, Generation.lastFace_embFace]
  exact Finset.map_subset_map.2 (Finset.subset_univ _)

/-- The label is kept in the cube of the sides. -/
theorem toFun_cubeClip_faceHom :
    (Bridge.toCanonGamma.map (cubeClip n ≫
      Local.faceHom (prefixVertices n edgeVertices) (Function.Embedding.refl (Fin 1))).1).toFun =
        some := funext fun γ ↦ by
  obtain rfl : γ = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  change finSuccEquiv 1 (Function.extend (fun i ↦ ((Function.Embedding.refl (Fin 1)) i).succ)
    Fin.succ (fun _ ↦ (0 : Fin 2)) (Fin.succ (0 : Fin 1))) = _
  exact (congrArg (finSuccEquiv 1) ((Fin.succ_injective 1).extend_apply Fin.succ
    (fun _ ↦ (0 : Fin 2)) (0 : Fin 1))).trans (finSuccEquiv_succ (0 : Fin 1))

/-- The vertices of the cube of the sides on the cut are those above the middle. -/
theorem prefixMap_prefixVertices (n : ℕ) : ∀ (i : Fin (n + 1))
    (x : Fin ((prefixIndex n edgeIndex i.castSucc).len + 1)),
    ((prefixMap (fun i ↦ CobordismLow.Slices.clipTop.2.unop i) n i.castSucc).toOrderHom
        (prefixVertices n edgeVertices i.castSucc x) : ℕ) =
      (cubeCutIndex n i.castSucc).len - 1 + x := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro i
    induction i using Fin.cases with
    | zero =>
      intro x
      change (x : ℕ) = 1 - 1 + x
      omega
    | succ i => exact ih i

/-- The other entries are read with the same vertices and labels. -/
theorem initRead_spec {m r : ℕ} {k : Fin (m + 1) → SimplexCategory}
    {k₀ : Fin m → SimplexCategory} (h : (fun i : Fin m ↦ k i.castSucc) = k₀) :
    (Bridge.toCanonGamma.map (initRead (r := r) h).1).toFun = some ∧
      ∀ i x, ((((initRead (r := r) h).2.unop i).toOrderHom x : Fin _) : ℕ) = x := by
  subst h
  exact ⟨funext fun γ ↦ congrArg (fun u ↦ u.toFun γ) (Bridge.toCanonGamma.map_id _),
    fun _ _ ↦ rfl⟩

/-- Read as the edge times the cube, the cube of the sides is the face of that edge. -/
theorem cubeEdgeFace_cubeEdgeCorep_app {d : Local.Index (n + 2)} {l : SimplexCategoryᵒᵖ}
    (z : Local.Index.mk 1 (prefixIndex n edgeIndex) ⟶ d) :
    (((cubeEdgeFace n).app d).app l (((cubeEdgeCorep n).app d).app l z)).1 =
      (Local.faceHom (prefixVertices n edgeVertices) (Function.Embedding.refl (Fin 1)) ≫ z :) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (IsIso.hom_inv_id_assoc (cubeEdgeCorep n) (Local.faceMap (prefixVertices n edgeVertices)
      (Function.Embedding.refl (Fin 1)))) d) l) z
  exact h

/-- **The cube of the sides carries the part above the middle of the row.**  The map of the
sides given by a vertex empty at the ends is, on the cube of the sides, given by the reindexing of
that vertex along the edge. -/
theorem cubeEdgeFace_cubeSidesAt {F : Local.Diagram (n + 1)}
    {x : ((forgetLast (n + 1) ⋙ F).obj (Local.Index.mk 1 (cubeCutIndex n))) _⦋0⦌}
    (hx : IsEmptyAtEnds (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _))
    {y : (F.obj (cubeCell n)) _⦋0⦌}
    (h : ((forgetLast (n + 1) ⋙ F).map (cubeClip n ≫ Local.faceHom (prefixVertices n edgeVertices)
        (Function.Embedding.refl (Fin 1)))).app (op ⦋0⦌) x =
      (F.map (initRead (r := 1) (prefixIndex_edgeIndex_castSucc n))).app (op ⦋0⦌) y) :
    cubeEdgeFace n ≫ Local.Sub.homOfLE (part_mono (cubeWith_mono n cornerSides_le)) ≫
        cubeSidesAt hx =
      Functor.whiskerLeft (forgetLast (n + 1)) (CobordismLow.Slices.elementMap y) := by
  refine (cancel_epi (cubeEdgeCorep n)).1 (Local.corep_hom_ext ?_)
  let d := Local.Index.mk 1 (prefixIndex n edgeIndex)
  let s := ((cubeEdgeFace n).app d).app (op ⦋0⦌) (((cubeEdgeCorep n).app d).app (op ⦋0⦌) (𝟙 d))
  have hz : s.1 = Local.faceHom (prefixVertices n edgeVertices)
      (Function.Embedding.refl (Fin 1)) ≫ 𝟙 d :=
    cubeEdgeFace_cubeEdgeCorep_app (𝟙 d)
  have htop : IsTopFace n (face (s.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d)) := fun w hw ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 (lastFace_cubeEdgeFace _ 1 hw)
    exact (by decide : ∀ x : Fin 1, (![1] : Fin 1 → Fin 3) x = 1) x
  have hc : cubeClip n ≫ (s.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d) = cubeClip n ≫
      Local.faceHom (prefixVertices n edgeVertices) (Function.Embedding.refl (Fin 1)) :=
    congrArg (cubeClip n ≫ ·) (hz.trans (Category.comp_id _))
  refine ((cubeSidesAt_app hx
    (⟨s.1, cubeWith_mono n cornerSides_le s.2⟩ :
      ((part (Generation.cubeCornerBoundary n)).toDiagram.obj d).obj (op ⦋0⦌))).trans ?_ :
    ((cubeSidesAt hx).app d).app (op ⦋0⦌) _ = _)
  have hR : initRead (prefixIndex_edgeIndex_castSucc n) ≫ (forgetLast (n + 1)).map (𝟙 d) =
      initRead (r := 1) (prefixIndex_edgeIndex_castSucc n) := by
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  unfold cubeSidesValue
  rw [if_pos htop, hc]
  have hpt : ∀ (X : SSet.{0}) (x : X _⦋0⦌),
      X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := fun X x ↦ by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id]
    exact CategoryTheory.Functor.map_id_apply X _ x
  refine (congrArg (((forgetLast (n + 1) ⋙ F).map _).app (op ⦋0⦌)) (hpt _ _)).trans (h.trans ?_)
  refine (congrArg (fun g : cubeCell n ⟶ (forgetLast (n + 1)).obj d ↦
    (F.map g).app (op ⦋0⦌) y) hR.symm).trans ?_
  exact congrArg ((F.map _).app (op ⦋0⦌)) (hpt _ _).symm

end CobordismGeneral.Values

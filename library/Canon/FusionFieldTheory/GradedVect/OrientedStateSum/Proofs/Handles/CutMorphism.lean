/-
The morphisms of cut cells and the invertibility of outer parts.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutLegs
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.EdgePath
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.MovingEnds

/-!
# Cut cells as morphisms

A vertex of the triangles on three legs given by a cell and points of the legs over its vertices
has as sides the vertices given by the faces.  An edge of a multisimplicial space has objects as
its ends, and when it is joined by a path of edges to a degenerate one its morphism is invertible,
which is how the parts outside a slab of a step are carried along.

## Main results

* `FusionFieldTheory.Handles.legsFirst_vertex`, `FusionFieldTheory.Handles.legsSecond_vertex`,
  `FusionFieldTheory.Handles.legsComposite_vertex`: the sides of a cut cell.
* `FusionFieldTheory.Handles.isIso_objLevel`: the objects are the vertices of the edges.
* `FusionFieldTheory.Handles.isIso_homOfEdge_of_path`: **an outer part is invertible.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {W : NUpleSimplicialSpace.{0} (n + 1)}
  {F G H : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (f : F ⟶ W.curry _⦋0⦌) (g : G ⟶ W.curry _⦋0⦌) (h : H ⟶ W.curry _⦋0⦌)
  (K : Fin n → SimplexCategory) (t : ((W.curry _⦋2⦌).obj (op K)) _⦋0⦌)
  (v : (F.obj (op K)) _⦋0⦌) (w : (G.obj (op K)) _⦋0⦌) (z : (H.obj (op K)) _⦋0⦌)
  (ht : ((triangleCorners W).app (op K)).app (op ⦋0⦌) t =
    ((f ⊗ₘ (g ⊗ₘ h)).app (op K)).app (op ⦋0⦌) (v, (w, z)))

/-- The first side of a cut cell. -/
theorem legsFirst_vertex
    (h' : (W.ends.app (op K)).app (op ⦋0⦌) (((W.curry.δ 2).app (op K)).app (op ⦋0⦌) t) =
      ((f ⊗ₘ g).app (op K)).app (op ⦋0⦌) (v, w)) :
    ((legsFirst f g h).app (op K)).app (op ⦋0⦌)
        (hoPullback.vertex (f := (triangleCorners W).app (op K))
          (g := (f ⊗ₘ (g ⊗ₘ h)).app (op K)) t (v, (w, z)) ht) =
      hoPullback.vertex (f := W.ends.app (op K)) (g := (f ⊗ₘ g).app (op K))
        (((W.curry.δ 2).app (op K)).app (op ⦋0⦌) t) (v, w) h' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [legsFirst, legsSecond, legsComposite, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  exact hoPullback.lift_congr _ (SSet.const_comp _ _) (SSet.const_comp _ _)

/-- The second side of a cut cell. -/
theorem legsSecond_vertex
    (h' : (W.ends.app (op K)).app (op ⦋0⦌) (((W.curry.δ 0).app (op K)).app (op ⦋0⦌) t) =
      ((g ⊗ₘ h).app (op K)).app (op ⦋0⦌) (w, z)) :
    ((legsSecond f g h).app (op K)).app (op ⦋0⦌)
        (hoPullback.vertex (f := (triangleCorners W).app (op K))
          (g := (f ⊗ₘ (g ⊗ₘ h)).app (op K)) t (v, (w, z)) ht) =
      hoPullback.vertex (f := W.ends.app (op K)) (g := (g ⊗ₘ h).app (op K))
        (((W.curry.δ 0).app (op K)).app (op ⦋0⦌) t) (w, z) h' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [legsFirst, legsSecond, legsComposite, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  exact hoPullback.lift_congr _ (SSet.const_comp _ _) (SSet.const_comp _ _)

/-- The long side of a cut cell. -/
theorem legsComposite_vertex
    (h' : (W.ends.app (op K)).app (op ⦋0⦌) (((W.curry.δ 1).app (op K)).app (op ⦋0⦌) t) =
      ((f ⊗ₘ h).app (op K)).app (op ⦋0⦌) (v, z)) :
    ((legsComposite f g h).app (op K)).app (op ⦋0⦌)
        (hoPullback.vertex (f := (triangleCorners W).app (op K))
          (g := (f ⊗ₘ (g ⊗ₘ h)).app (op K)) t (v, (w, z)) ht) =
      hoPullback.vertex (f := W.ends.app (op K)) (g := (f ⊗ₘ h).app (op K))
        (((W.curry.δ 1).app (op K)).app (op ⦋0⦌) t) (v, z) h' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [legsFirst, legsSecond, legsComposite, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  exact hoPullback.lift_congr _ (SSet.const_comp _ _) (SSet.const_comp _ _)

variable {X : NUpleSimplicialSpace.{0} (n + 1)}

/-- The objects are the vertices of the edges. -/
theorem isIso_objLevel (X : NUpleSimplicialSpace.{0} (n + 1)) : IsIso (objLevel X) := by
  have h : IsIso (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))) := by
    refine ⟨⟨fun i => Fin.cases (𝟙 ⦋0⦌) (fun _ => 𝟙 ⦋0⦌) i, ?_, hom_zeroIndex_ext _ _⟩⟩
    funext i
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    induction i using Fin.cases with
    | zero => exact Subsingleton.elim (α := Fin 1) _ _
    | succ i => exact Subsingleton.elim (α := Fin 1) _ _
  have := h
  exact inferInstanceAs (IsIso (X.map _))

/-- An edge has objects as its ends. -/
theorem exists_edgeEnds (e : (X.zeroSlice _⦋1⦌) _⦋0⦌) :
    ∃ x y : X.Obj, edgeSource X.zeroSlice e = X.objZero x ∧
      edgeTarget X.zeroSlice e = X.objZero y := by
  have := isIso_objLevel X
  refine ⟨(inv (objLevel X)).app (op ⦋0⦌) (edgeSource X.zeroSlice e),
    (inv (objLevel X)).app (op ⦋0⦌) (edgeTarget X.zeroSlice e), ?_, ?_⟩
  · exact (congrArg (fun t => t.app (op ⦋0⦌) (edgeSource X.zeroSlice e))
      (IsIso.inv_hom_id (objLevel X))).symm
  · exact (congrArg (fun t => t.app (op ⦋0⦌) (edgeTarget X.zeroSlice e))
      (IsIso.inv_hom_id (objLevel X))).symm

/-- **An outer part is invertible**: the morphism of an edge joined by a path of edges to a
degenerate edge is an isomorphism. -/
theorem isIso_homOfEdge_of_path {e : (X.zeroSlice _⦋1⦌) _⦋0⦌} {c : (X.zeroSlice _⦋0⦌) _⦋0⦌}
    (γ : Δ[1] ⟶ X.zeroSlice _⦋1⦌) (hγ₀ : intervalVertex 0 ≫ γ = SSet.const e)
    (hγ₁ : intervalVertex 1 ≫ γ = SSet.const ((X.zeroSlice.σ 0).app (op ⦋0⦌) c))
    {x y : X.Obj} (hs : edgeSource X.zeroSlice e = X.objZero x)
    (ht : edgeTarget X.zeroSlice e = X.objZero y) :
    IsIso (hoCat.homOfEdge e hs ht) := by
  have := isIso_objLevel X
  let z : X.Obj := (inv (objLevel X)).app (op ⦋0⦌) c
  have hz : X.objZero z = c :=
    congrArg (fun t => t.app (op ⦋0⦌) c) (IsIso.inv_hom_id (objLevel X))
  let π : Fin 2 → (Δ[1] ⟶ X.obj (op (zeroIndex (n + 1)))) := fun j =>
    (γ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op) ≫ inv (objLevel X)
  have hπ : ∀ (i j : Fin 2) {a : (X.zeroSlice _⦋1⦌) _⦋0⦌} {u : X.Obj},
      intervalVertex i ≫ γ = SSet.const a →
      (X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) a = X.objZero u →
      intervalVertex i ≫ π j = SSet.const u := by
    intro i j a u ha hu
    simp only [π, ← Category.assoc, ha, SSet.const_comp, hu]
    exact congrArg SSet.const
      (congrArg (fun t => t.app (op ⦋0⦌) u) (IsIso.hom_inv_id (objLevel X)))
  have hl : ∀ j, γ ≫ X.zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op = π j ≫ objLevel X :=
    fun j => ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (IsIso.inv_hom_id (objLevel X))).trans
      (Category.comp_id _))).symm
  have hs' : edgeSource X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) c) = X.objZero z :=
    (mapSpace.edgeSource_σ _ _).trans hz.symm
  have ht' : edgeTarget X.zeroSlice ((X.zeroSlice.σ 0).app (op ⦋0⦌) c) = X.objZero z :=
    (mapSpace.edgeTarget_σ _ _).trans hz.symm
  have h := homOfEdge_comp_pathHom γ hγ₀ hγ₁ (π 0) (π 1) (hπ 0 0 hγ₀ hs) (hπ 1 0 hγ₁ hs')
    (hπ 0 1 hγ₀ ht) (hπ 1 1 hγ₁ ht') (hl 0) (hl 1) hs ht hs' ht'
  rw [hoCat.homOfEdge_σ X z c hs' ht', Category.comp_id] at h
  have := isIso_pathHom (π 0) (hπ 0 0 hγ₀ hs) (hπ 1 0 hγ₁ hs')
  have := isIso_pathHom (π 1) (hπ 0 1 hγ₀ ht) (hπ 1 1 hγ₁ ht')
  exact IsIso.of_isIso_fac_right h

end FusionFieldTheory.Handles

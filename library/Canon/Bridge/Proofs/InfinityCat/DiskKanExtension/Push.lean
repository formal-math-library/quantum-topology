/-
Pushing the slices on part of a coCartesian fibration along edges.
-/
import Canon.Bridge.Proofs.InfinityCat.Rectification.SliceValues
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Edge
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.Existence

/-!
# Pushing slices along edges

Let `π : X ⟶ N(Fin_*)` be a coCartesian fibration and `P` a property of vertices that some
coCartesian lifts keep.  The simplices on vertices with `P` over the identity in the slice over
the source of an edge lift to the slice over the edge, so map to the slice over its target, and
there a cylinder with coCartesian edges pushes them to the simplices over the identity.

See more: Lurie, *Higher topos theory*, Propositions 2.4.3.1 and 2.4.3.2.

## Main definitions and results

* `InfinityCat.DiskKanExtension.IsPush`
* `InfinityCat.DiskKanExtension.exists_push`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.overVertex (forget collapse idVertex)
open InfinityCat.Rectification (idPart)
open Canon.RelativeExtension

noncomputable section

namespace InfinityCat.DiskKanExtension

variable {X : SSet.{u}} (π : X ⟶ NFin.{u}) (P : X _⦋0⦌ → Prop)

/-- Restriction of the slice over an edge to the slice over its source is a trivial fibration. -/
theorem rlp_toSlice_zero [Quasicategory X] (e : X _⦋1⦌) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toSlice P e 0) := by
  have h : toSlice P e 0 = toFirst P e ≫ (sliceIso P (firstVertex e)).inv := rfl
  rw [h]
  exact MorphismProperty.comp_mem _ _ _ (rlp_toFirst P e)
    (fun _ _ _ _ ↦ inferInstance)

/-- The map `r` between the simplices over the identities in the slices over the ends of the edge
`e` *is a push along* `e`: some lift to the slice over `e` is joined to it by a cylinder in the
slice over the target whose edges at the vertices lie over coCartesian edges. -/
def IsPush (e : X _⦋1⦌)
    (r : (idPart π P (X.map (vertexMap (0 : Fin 2)).op e) : SSet.{u}) ⟶
      (idPart π P (X.map (vertexMap (1 : Fin 2)).op e) : SSet.{u})) : Prop :=
  ∃ (τ : (idPart π P (X.map (vertexMap (0 : Fin 2)).op e) : SSet.{u}) ⟶ overSimplex P e)
    (H : (idPart π P (X.map (vertexMap (0 : Fin 2)).op e) : SSet.{u}) ⊗ Δ[1] ⟶
      (slice P (X.map (vertexMap (1 : Fin 2)).op e) : SSet.{u})),
    τ ≫ toSlice P e 0 = (idPart π P (X.map (vertexMap (0 : Fin 2)).op e)).ι ∧
      ι₀ ≫ H = τ ≫ toSlice P e 1 ∧
      ι₁ ≫ H = r ≫ (idPart π P (X.map (vertexMap (1 : Fin 2)).op e)).ι ∧
      ∀ a, IsCoCartesianEdge π ((SSet.overVertex.forget _).app _ (H.app (op ⦋1⦌)
        ((idPart π P (X.map (vertexMap (0 : Fin 2)).op e) : SSet.{u}).σ 0 a,
          stdSimplex.objMk₁ 1)).1)

variable {π P}

/-- A simplex of a simplicial set on one vertex. -/
theorem map_const_map {Y : SSet.{u}} {m : SimplexCategoryᵒᵖ} {i : Fin (m.unop.len + 1)}
    (z : Y.obj m) (k : Y _⦋0⦌) (hz : z = Y.map (SimplexCategory.const m.unop ⦋0⦌ 0).op k) :
    Y.map (SimplexCategory.const ⦋0⦌ m.unop i).op z = k := by
  subst hz
  rw [← Y.map_comp_apply]
  exact (congrArg (fun θ ↦ Y.map θ k)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans (Y.map_id_apply _ k)

/-- An edge of the slice of the base out of the image of a vertex of the slice lifts to an edge
out of it over a coCartesian edge. -/
theorem exists_slice_lift
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    {y : X _⦋0⦌} (w : (slice P y : SSet.{u}) _⦋0⦌)
    (φ : (overVertex (π.app _ y)) _⦋1⦌)
    (hφ : (overVertex (π.app _ y)).δ 1 φ = (slicePart π y P).app _ w) :
    ∃ ε : (slice P y : SSet.{u}) _⦋1⦌, (slice P y : SSet.{u}).δ 1 ε = w ∧
      (slicePart π y P).app _ ε = φ ∧ IsCoCartesianEdge π ((SSet.overVertex.forget y).app _ ε.1) := by
  have hw : P ((SSet.overVertex.forget y).app _ w.1) := (congrArg P (congrArg ((SSet.overVertex.forget y).app _) (((overVertex y).map_id_apply _ w.1)))).mp
      ((congrArg (fun θ : ⦋0⦌ ⟶ ⦋0⦌ ↦ P ((SSet.overVertex.forget y).app _ ((overVertex y).map θ.op w.1)))
        (SimplexCategory.isTerminalZero.hom_ext _ _)).mp (w.2 0))
  obtain ⟨e, he₁, he₂, he, heP⟩ := hP ((SSet.overVertex.forget y).app _ w.1) ((SSet.overVertex.forget _).app _ φ)
    (((δ_naturality_apply (SSet.overVertex.forget (π.app _ y)) (1 : Fin 2) φ).symm.trans
      (congrArg ((SSet.overVertex.forget _).app _) hφ)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.overVertex.mapTo_forget π y) _) w.1))
    hw
  have hs : X.δ 1 w.1.1 = X.δ 1 e := by
    rw [he₁, SSet.overVertex.forget_app_eq_δ]
    rfl
  obtain ⟨t, ht₂, ht₁, htp⟩ := he.exists_two_simplex w.1.1 hs φ.1
    ((SSet.overVertex.forget_app_eq_δ φ).symm.trans he₂.symm)
    (((SSet.overVertex.δ_val (1 : Fin 2) φ).symm.trans (congrArg Subtype.val hφ)).trans rfl)
  let ε : (overVertex y) _⦋1⦌ := ⟨t, by
    rw [show SimplexCategory.const ⦋0⦌ ⦋2⦌ (Fin.last _) =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last _) ≫ SimplexCategory.δ 1 by
      ext k : 3; rfl, op_comp, Functor.map_comp_apply]
    exact (congrArg _ ht₁).trans w.1.2⟩
  have hε : (SSet.overVertex.forget y).app _ ε = e := (SSet.overVertex.forget_app_eq_δ ε).trans ht₂
  have hv : ∀ k : Fin 2,
      P ((SSet.overVertex.forget y).app _ ((overVertex y).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op ε)) := by
    intro k
    rw [NatTrans.naturality_apply (SSet.overVertex.forget y), hε]
    fin_cases k
    · refine (congrArg P ?_).mp (he₁.symm ▸ hw : P (X.δ 1 e))
      exact congrArg (fun θ ↦ X.map θ e) (Quiver.Hom.unop_inj (by ext l : 3; fin_cases l; rfl))
    · refine (congrArg P ?_).mp heP
      exact congrArg (fun θ ↦ X.map θ e) (Quiver.Hom.unop_inj (by ext l : 3; fin_cases l; rfl))
  exact ⟨⟨ε, hv⟩, Subtype.ext (Subtype.ext ((SSet.overVertex.δ_val (1 : Fin 2) ε).trans ht₁)),
    Subtype.ext htp, (congrArg (IsCoCartesianEdge π) hε).mpr he⟩

/-- An extension of a cylinder on a part has its values at the degenerate edges of the part. -/
theorem extension_app_σ {K Y : SSet.{u}} (A : K.Subcomplex) {G : K ⊗ Δ[1] ⟶ Y}
    {g : (A : SSet.{u}) ⊗ Δ[1] ⟶ Y} (h : A.ι ▷ Δ[1] ≫ G = g) (k : (A : SSet.{u}) _⦋0⦌)
    (t : (Δ[1] : SSet.{u}) _⦋1⦌) :
    G.app (op ⦋1⦌) (K.σ 0 k.1, t) = g.app (op ⦋1⦌) ((A : SSet.{u}).σ 0 k, t) := by
  subst h
  rfl

/-- The contraction of a slice starts at the identity. -/
theorem ι₀_comp_collapse {S : SSet.{u}} (s : S _⦋0⦌) : ι₀ ≫ collapse s = 𝟙 _ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
  refine (congrArg (fun θ ↦ S.map (Quiver.Hom.op θ) z.1) ?_).trans (S.map_id_apply _ _)
  ext k : 3
  induction k using Fin.lastCases with
  | last => exact SSet.overVertex.collapseExtend_last _
  | cast k =>
    show (SSet.overVertex.collapseExtend _).toOrderHom k.castSucc = k.castSucc
    rw [SSet.overVertex.collapseExtend_castSucc]
    exact if_pos rfl

/-- A push exists along every edge. -/
theorem exists_push [Quasicategory X] (hπ : IsCoCartesianFibration π)
    (hP : ∀ (v : X _⦋0⦌) (f : NFin.{u} _⦋1⦌), NFin.δ 1 f = π.app _ v → P v →
      ∃ e : X _⦋1⦌, X.δ 1 e = v ∧ π.app _ e = f ∧ IsCoCartesianEdge π e ∧ P (X.δ 0 e))
    (e : X _⦋1⦌) : ∃ r, IsPush π P e r := by
  let x₀ := X.map (vertexMap (0 : Fin 2)).op e
  let y := X.map (vertexMap (1 : Fin 2)).op e
  let K : SSet.{u} := idPart π P x₀
  have := rlp_toSlice_zero P e (initial.to K) (inferInstanceAs (Mono _))
  have sq : CommSq (initial.to _) (initial.to K) (toSlice P e 0) (idPart π P x₀).ι :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let a : K ⟶ (slice P y : SSet.{u}) := sq.lift ≫ toSlice P e 1
  let H₀ : K ⊗ Δ[1] ⟶ overVertex (π.app _ y) :=
    (a ≫ slicePart π y P) ▷ Δ[1] ≫ collapse (π.app _ y)
  have hH₀ : ι₀ ≫ H₀ = a ≫ slicePart π y P := by
    rw [ι₀_comp_assoc, ι₀_comp_collapse, Category.comp_id]
  let gen : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objMk₁ 1
  have hgen : stdSimplex.objEquiv gen = 𝟙 ⦋1⦌ := by
    ext i : 3
    fin_cases i <;> rfl
  choose ε hε₁ hε₂ hε using fun k : K _⦋0⦌ ↦ exists_slice_lift hP (a.app _ k)
    (H₀.app _ (K.σ 0 k, gen)) (by
      refine (δ_naturality_apply H₀ (1 : Fin 2) _).symm.trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ _) k)
      refine congrArg (H₀.app _) (Prod.ext ?_ ?_)
      · exact map_const_map (Y := K) (i := 0) _ k rfl
      · exact SSet.stdSimplex.ext _ _ fun l ↦ by fin_cases l; rfl)
  -- the simplices on one vertex
  let A : K.Subcomplex :=
    { obj := fun m ↦ {z | ∃ k, z = K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op k}
      map := fun {m m'} θ z ⟨k, hk⟩ ↦ ⟨k, by
        subst hk
        rw [← K.map_comp_apply]
        exact congrArg (fun θ' ↦ K.map θ' k)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))⟩ }
  let kA : ∀ {m : SimplexCategoryᵒᵖ}, (A : SSet.{u}).obj m → K _⦋0⦌ := fun {m} z ↦
    K.map (SimplexCategory.const ⦋0⦌ m.unop 0).op z.1
  have hkA : ∀ {m : SimplexCategoryᵒᵖ} (z : (A : SSet.{u}).obj m),
      z.1 = K.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (kA z) := fun {m} ⟨z, k, hk⟩ ↦
    hk.trans (congrArg _ (map_const_map z k hk).symm)
  let g : (A : SSet.{u}) ⊗ Δ[1] ⟶ (slice P y : SSet.{u}) :=
    { app := fun m ↦ ↾fun w ↦ (slice P y : SSet.{u}).map (stdSimplex.objEquiv w.2).op (ε (kA w.1))
      naturality := fun m m' θ ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
        show (slice P y : SSet.{u}).map (θ.unop ≫ stdSimplex.objEquiv w.2).op
            (ε (kA ((A : SSet.{u}).map θ w.1))) =
          (slice P y : SSet.{u}).map θ ((slice P y : SSet.{u}).map _ (ε (kA w.1)))
        rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply]
        refine congrArg (fun k ↦ (slice P y : SSet.{u}).map θ
          ((slice P y : SSet.{u}).map (stdSimplex.objEquiv w.2).op (ε k))) ?_
        refine map_const_map _ _ ?_
        show K.map θ w.1.1 = _
        rw [hkA w.1, ← K.map_comp_apply]
        exact congrArg (fun θ' ↦ K.map θ' (kA w.1))
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) }
  have hg : g ≫ slicePart π y P = A.ι ▷ Δ[1] ≫ H₀ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    refine (NatTrans.naturality_apply (slicePart π y P) _ _).trans ?_
    refine (congrArg _ (hε₂ _)).trans ?_
    refine (NatTrans.naturality_apply H₀ _ _).symm.trans ?_
    refine congrArg (H₀.app m) (Prod.ext ?_ ?_)
    · show K.map (stdSimplex.objEquiv w.2).op (K.map (SimplexCategory.σ 0).op (kA w.1)) = w.1.1
      rw [hkA w.1, ← K.map_comp_apply]
      exact congrArg (fun θ' ↦ K.map θ' (kA w.1))
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    · show (Δ[1] : SSet.{u}).map (stdSimplex.objEquiv w.2).op gen = w.2
      refine stdSimplex.objEquiv.injective ?_
      show stdSimplex.objEquiv w.2 ≫ stdSimplex.objEquiv gen = _
      rw [hgen, Category.comp_id]
  have hedge : ∀ (k : (A : SSet.{u}) _⦋0⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌),
      stdSimplex.objEquiv t = 𝟙 _ → g.app (op ⦋1⦌) ((A : SSet.{u}).σ 0 k, t) = ε k.1 :=
    fun k t ht ↦ by
      show (slice P y : SSet.{u}).map (stdSimplex.objEquiv t).op (ε _) = _
      rw [ht, op_id, Functor.map_id_apply]
      exact congrArg ε (map_const_map (Y := K) (i := 0) _ k.1 rfl)
  obtain ⟨G, hG, hGA, hG₀, -⟩ :=
    (isCoCartesianFibration_slicePart hπ hP).exists_coCartesian_homotopy_of_mono
      A.ι a H₀ g hH₀ hg (by
        refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
        show (slice P y : SSet.{u}).map _ (ε (kA z)) = a.app m z.1
        rw [hkA z, NatTrans.naturality_apply a, ← hε₁]
        refine Eq.trans ?_ ((slice P y : SSet.{u}).map_comp_apply _ _ _)
        refine congrArg (fun θ ↦ (slice P y : SSet.{u}).map θ (ε (kA z))) (Quiver.Hom.unop_inj ?_)
        ext l : 3
        rfl)
      (fun k ↦ by
        refine (congrArg (IsCoCartesianEdge _) ?_).mp (isCoCartesianEdge_slicePart (hε k.1))
        refine (hedge k (stdSimplex.objEquiv.symm (𝟙 _)) (Equiv.apply_symm_apply _ _)).symm.trans ?_
        rw [yonedaEquiv_comp]
        exact congrArg (g.app _) (Prod.ext (congrArg (fun θ ↦ (A : SSet.{u}).map θ k)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))) rfl))
  refine ⟨Subcomplex.lift (ι₁ ≫ G) ?_, sq.lift, G, sq.fac_right, hG₀,
    (Subfunctor.lift_ι _ _).symm, fun k ↦ ?_⟩
  · rintro m - ⟨z, rfl⟩
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const m.unop ⦋0⦌ 0, ?_⟩
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hG m)
      ((ι₁ : K ⟶ K ⊗ Δ[1]).app m z)).symm
    refine (SSet.overVertex.collapse_app_one (π.app _ y) ((a ≫ slicePart π y P).app m z) _
      fun _ ↦ rfl).symm
  · refine (congrArg (fun w : (slice P y : SSet.{u}) _⦋1⦌ ↦
      IsCoCartesianEdge π ((SSet.overVertex.forget y).app _ w.1)) ?_).mpr (hε k)
    have hk : k ∈ A.obj (op ⦋0⦌) := ⟨k, ((congrArg (fun θ ↦ K.map θ k)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
        (K.map_id_apply _ k)).symm⟩
    exact (extension_app_σ A hGA ⟨k, hk⟩ gen).trans (hedge ⟨k, hk⟩ gen hgen)

end InfinityCat.DiskKanExtension

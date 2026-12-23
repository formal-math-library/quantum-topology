import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Edges
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.EdgeSplit
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.UnderComplete
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.VerticalArrows
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full

/-!
# Horizontal edges over the base of the undercategory

In the undercategory at the unit an edge with invertible vertical side is horizontal. Every edge
over the long side of a triangle of the base begins, up to homotopy, with a horizontal one,
because the rows of the décalage are left fibred over the base. A triangle with horizontal first
edge has horizontal long edge exactly when its second edge is horizontal, and two horizontal
edges with the same source and the same image in the base differ by an invertible edge.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_triangle_over`
* `FusionFieldTheory.CosliceTwo.isHorizontalEdge_iff`
* `FusionFieldTheory.CosliceTwo.exists_triangle_of_horizontal`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HomotopicalAlgebra
open HigherCat hiding decalage
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Face Index part corep corepMap IsTarget model faceHom faceMap embFace
  topFace vertexMap vertexIndex Sub)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r : ℕ}

/-- The faces of the rectangle on a triangle's base and an interval on its last point: the base
and the side at the last point. -/
def cornerFaces (r : ℕ) : LowerSet (Face r (pairIndex ⦋2⦌ ⦋1⦌)) where
  carrier := {G | ∀ a ∈ G.1 1, ∀ b ∈ G.1 0, a.val = 0 ∨ b.val = 2}
  lower' _ _ hle h a ha b hb := h a (hle.1 1 ha) b (hle.1 0 hb)

/-- The embedding of the base. -/
def baseVertices :
    ∀ i, Fin ((pairIndex ⦋2⦌ ⦋0⦌ i).len + 1) ↪o Fin ((pairIndex ⦋2⦌ ⦋1⦌ i).len + 1) :=
  fun i ↦ match i with
  | 0 => (OrderIso.refl _).toOrderEmbedding
  | 1 => oneVertex (n := 1) 0

/-- The embedding of the side at the last point. -/
def lastVertices :
    ∀ i, Fin ((pairIndex ⦋0⦌ ⦋1⦌ i).len + 1) ↪o Fin ((pairIndex ⦋2⦌ ⦋1⦌ i).len + 1) :=
  fun i ↦ match i with
  | 0 => oneVertex (n := 2) 2
  | 1 => (OrderIso.refl _).toOrderEmbedding

/-- A row of two steps and a column at its end agreeing at the corner are restrictions of one
point of the maps out of their union. -/
theorem exists_cornerPoint (W : (level C r ⦋2⦌ ⦋0⦌) _⦋0⦌) (V : (level C r ⦋0⦌ ⦋1⦌) _⦋0⦌)
    (h : (levMap C r (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 ⦋0⦌)).app (op ⦋0⦌) W =
      (levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) V) :
    ∃ (p : (Canon.mapSpace (part (cornerFaces r)).toDiagram (model C)) _⦋0⦌)
      (jb : corep (Index.mk r (pairIndex ⦋2⦌ ⦋0⦌)) ⟶ (part (cornerFaces r)).toDiagram)
      (js : corep (Index.mk r (pairIndex ⦋0⦌ ⦋1⦌)) ⟶ (part (cornerFaces r)).toDiagram),
      jb ≫ (part (cornerFaces r)).ι =
        corepMap (vertexIndex r (pairHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) ∧
      js ≫ (part (cornerFaces r)).ι =
        corepMap (vertexIndex r (pairHom (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 ⦋1⦌))) ∧
      (Canon.mapSpace.precomp jb (model C) ≫
        (CobordismLow.Local.evalModel C _).hom).app (op ⦋0⦌) p = W ∧
      (Canon.mapSpace.precomp js (model C) ≫
        (CobordismLow.Local.evalModel C _).hom).app (op ⦋0⦌) p = V := by
  let id' := Function.Embedding.refl (Fin r)
  let bot : LowerSet (Face r (pairIndex ⦋2⦌ ⦋1⦌)) :=
    ⟨{G | ∀ x ∈ G.1 1, x.val = 0}, fun _ _ hle h x hx ↦ h x (hle.1 1 hx)⟩
  have hbot : bot ≤ cornerFaces r := fun _ h a ha _ _ ↦ Or.inl (h a ha)
  let φ := faceMap lastVertices id'
  let U := part bot
  let L := part (cornerFaces r)
  have hφ : ∀ {d : Index 2} {l} (z : ((corep (Index.mk r (pairIndex ⦋0⦌ ⦋1⦌))).obj d).obj l),
      L.Mem ((φ.app d).app l z) := fun {d _} z ↦ by
    refine (congrArg (· ∈ cornerFaces r)
      (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)).mpr fun x _ y hy ↦ Or.inr ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hy
    rfl
  let j := Sub.lift (faceMap baseVertices id') U fun {d _} z ↦ by
    refine (congrArg (· ∈ bot) (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)).mpr ?_
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    rfl
  have : IsIso j := Sub.isIso_lift _ _ _
    (fun {d _} _ _ e ↦ CobordismLow.Local.faceHom_comp_injective (d := d) _ id' e)
    fun {d _} z hz ↦ CobordismLow.Local.exists_faceHom_comp (d := d) _ id'
      ((le_embFace_top_iff _ _).2 fun i x hx ↦ by
        fin_cases i
        · exact ⟨x, rfl⟩
        · exact ⟨(0 : Fin 1), Fin.ext (hz x hx).symm⟩)
  let o := Sub.lift (faceMap cornerVertices id') (Sub.preimage φ U) fun {d _} z ↦ by
    refine (congrArg (· ∈ bot) (CobordismLow.Local.face_faceHom_comp (d := d) _ id' _)).mpr ?_
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hx
    rw [show (CobordismLow.Local.face (d := d)
      ((faceMap cornerVertices id').app d |>.app _ z)).1 = _ from
      congrArg Prod.fst (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)] at hb
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hb
    rfl
  have : IsIso o := Sub.isIso_lift _ _ _
    (fun {d _} _ _ e ↦ CobordismLow.Local.faceHom_comp_injective (d := d) _ id' e)
    fun {d _} z hz ↦ CobordismLow.Local.exists_faceHom_comp (d := d) _ id' <| by
      refine (le_embFace_top_iff _ _).2 fun i x hx ↦ ?_
      have h : ∀ y ∈ (embFace lastVertices id' (CobordismLow.Local.face (d := d) z)).1 1,
          y.val = 0 :=
        (show bot.carrier _ from (congrArg (· ∈ bot)
          (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)).mp hz)
      fin_cases i
      · exact ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩
      · exact ⟨(0 : Fin 1), Fin.ext (h _ (Finset.mem_map_of_mem _ hx)).symm⟩
  have sq := Sub.isPushout_attach φ (CobordismLow.Local.part_mono hbot) hφ
    (fun {d _} z hz ↦ by
      by_cases h : ∀ x ∈ (CobordismLow.Local.face (d := d) z).1 1, x.val = 0
      · exact Or.inl h
      push Not at h
      obtain ⟨x, hx, hx0⟩ := h
      refine Or.inr (CobordismLow.Local.exists_faceHom_comp (d := d) _ id'
        ((le_embFace_top_iff _ _).2 fun i y hy ↦ ?_))
      fin_cases i
      · refine ⟨(0 : Fin 1), Fin.ext ?_⟩
        exact (((hz x hx y hy).resolve_left hx0)).symm
      · exact ⟨y, rfl⟩)
    (fun {d _} _ _ _ _ e ↦ CobordismLow.Local.faceHom_comp_injective (d := d) _ id' e)
  let Z := model C
  have e : ∀ {k' k : Fin 2 → SimplexCategory} (v : ∀ i, Fin ((k' i).len + 1) ↪o Fin ((k i).len + 1))
      (g : k' ⟶ k), (∀ i x, (g i).toOrderHom x = v i x) →
      faceMap v id' = corepMap (vertexIndex r g) := fun v g h ↦
    congrArg corepMap (CobordismLow.Local.faceHom_refl v g h)
  have eb := e baseVertices (pairHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    fun i x ↦ by fin_cases i <;> rfl
  have es := e lastVertices (pairHom (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 ⦋1⦌))
    fun i x ↦ by fin_cases i <;> rfl
  have ec := e cornerVertices (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    fun i x ↦ by
      fin_cases i
      · exact Subsingleton.elim (α := Fin 1) _ _
      · rfl
  have hj : o ≫ Sub.lift ((Sub.preimage φ U).ι ≫ φ) U (fun z ↦ z.2) =
      corepMap (vertexIndex r (pairHom (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 ⦋0⦌))) ≫ j := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc]
    change faceMap cornerVertices id' ≫ faceMap lastVertices id' =
      _ ≫ faceMap baseVertices id'
    rw [ec, eb, es, CobordismLow.Local.corepMap_comp, CobordismLow.Local.corepMap_comp,
      CobordismLow.Local.vertexIndex_comp, CobordismLow.Local.vertexIndex_comp]
    refine congrArg (fun g ↦ corepMap (vertexIndex r g)) (funext fun i ↦ ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y ↦ ?_))
    fin_cases i <;> rfl
  have ho : o ≫ (Sub.preimage φ U).ι =
      corepMap (vertexIndex r (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) := ec
  let ev := CobordismLow.Local.evalModel C
  let W' := (Canon.mapSpace.precomp (inv j) Z).app (op ⦋0⦌) ((ev _).inv.app (op ⦋0⦌) W)
  let V' := (ev (Index.mk r (pairIndex ⦋0⦌ ⦋1⦌))).inv.app (op ⦋0⦌) V
  have : Mono (Canon.mapSpace.precomp o Z) := by
    refine ⟨fun {K} g g' hg ↦ ?_⟩
    have := congrArg (· ≫ Canon.mapSpace.precomp (inv o) Z) hg
    simpa [← Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_id] using this
  have hj' : Canon.mapSpace.precomp (inv j) Z ≫ Canon.mapSpace.precomp j Z = 𝟙 _ := by
    rw [← Canon.mapSpace.precomp_comp, IsIso.hom_inv_id, Canon.mapSpace.precomp_id]
  have w : (SSet.const W' : Δ[0] ⟶ _) ≫
      Canon.mapSpace.precomp (Sub.lift ((Sub.preimage φ U).ι ≫ φ) U (fun z ↦ z.2)) Z =
      SSet.const V' ≫ Canon.mapSpace.precomp (Sub.preimage φ U).ι Z := by
    rw [← cancel_mono (Canon.mapSpace.precomp o Z), Category.assoc, Category.assoc,
      ← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, hj, ho,
      ← cancel_mono (ev _).hom, Category.assoc, Category.assoc, Canon.mapSpace.precomp_comp,
      Category.assoc, CobordismLow.Local.precomp_evalModel,
      CobordismLow.Local.precomp_evalModel]
    simp only [W', V', ← Category.assoc, SSet.const_comp, ← NatTrans.comp_app_apply]
    refine congrArg SSet.const ?_
    simp only [ev, Category.assoc, reassoc_of% hj', Iso.inv_hom_id_assoc]
    exact h
  have pb := Canon.mapSpace.isPullback_precomp sq Z
  have hb : j ≫ Sub.homOfLE (CobordismLow.Local.part_mono hbot) ≫ L.ι =
      corepMap (vertexIndex r (pairHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) := eb
  refine ⟨SSet.yonedaEquiv (pb.lift _ _ w),
    j ≫ Sub.homOfLE (CobordismLow.Local.part_mono hbot), Sub.lift φ L hφ,
    (Category.assoc _ _ _).trans hb, es, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, Canon.mapSpace.precomp_comp, Category.assoc,
      ← Category.assoc, pb.lift_fst, SSet.const_comp, SSet.yonedaEquiv_const]
    simp only [W', ev, Z, ← NatTrans.comp_app_apply, Category.assoc, reassoc_of% hj',
      Iso.inv_hom_id]
    rfl
  · rw [← SSet.yonedaEquiv_comp, ← Category.assoc, pb.lift_snd, SSet.const_comp,
      SSet.yonedaEquiv_const]
    simp only [V', ev, ← NatTrans.comp_app_apply, Iso.inv_hom_id]
    rfl


/-- The map of a triangle to the base and last side. -/
def cornerHom : plane ⦋2⦌ ⟶ pairIndex ⦋2⦌ ⦋1⦌ :=
  fun i ↦ match i with
  | 0 => 𝟙 ⦋2⦌
  | 1 => SimplexCategory.σ (0 : Fin 2)

/-- The map of triangles to the union of the base and the last side. -/
def cornerShape (r : ℕ) :
    (part (triangle r ⦋2⦌)).toDiagram ⟶ (part (cornerFaces r)).toDiagram :=
  Sub.lift ((part (triangle r ⦋2⦌)).ι ≫ corepMap (vertexIndex r cornerHom))
    (part (cornerFaces r)) fun {d _} z ↦ by
      intro a ha b hb
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hb
      have hxy := (mem_triangle_iff (d := d) z.1).1 z.2 x y
      have key : ∀ u v : Fin 3, u.val ≤ v.val →
          ((SimplexCategory.σ (0 : Fin 2)).toOrderHom u).val = 0 ∨ v.val = 2 := by decide
      exact key _ _ hxy

/-- **A triangle with given row and given last side.** Its first edge has degenerate vertical
side. -/
theorem exists_triangle_of_row_side (W : (level C r ⦋2⦌ ⦋0⦌) _⦋0⦌)
    (V : (level C r ⦋0⦌ ⦋1⦌) _⦋0⦌)
    (h : (levMap C r (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 ⦋0⦌)).app (op ⦋0⦌) W =
      (levMap C r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) V) :
    ∃ T : ((total C r) _⦋2⦌) _⦋0⦌,
      (restrict C r (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (isBelow_const_zero _ _)).app
          (op ⦋0⦌) T = W ∧
      (horEdge C r).app (op ⦋0⦌) (((total C r).δ (1 : Fin 3)).app (op ⦋0⦌) T) =
        (levMap C r (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋0⦌)).app (op ⦋0⦌) W ∧
      (verEdge C r).app (op ⦋0⦌) (((total C r).δ (1 : Fin 3)).app (op ⦋0⦌) T) = V ∧
      (verEdge C r).app (op ⦋0⦌) (((total C r).δ (2 : Fin 3)).app (op ⦋0⦌) T) =
        (levMap C r (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).app (op ⦋0⦌) W := by
  obtain ⟨p, jb, js, hb, hs, hW, hV⟩ := exists_cornerPoint W V h
  let Z := model C
  let K := Canon.mapSpace.precomp (cornerShape r) Z
  have key : ∀ {a b a' b' : SimplexCategory} {f : a ⟶ ⦋2⦌} {g : b ⟶ ⦋2⦌} (hfg : IsBelow f g)
      {x : a' ⟶ ⦋2⦌} {y : b' ⟶ ⦋1⦌}
      (j : corep (Index.mk r (pairIndex a' b')) ⟶ (part (cornerFaces r)).toDiagram)
      (hj : j ≫ (part (cornerFaces r)).ι = corepMap (vertexIndex r (pairHom x y)))
      (u : a ⟶ a') (v : b ⟶ b'), u ≫ x = f → v ≫ y = g ≫ SimplexCategory.σ (0 : Fin 2) →
      (restrict C r f g hfg).app (op ⦋0⦌) (K.app (op ⦋0⦌) p) =
        (levMap C r u v).app (op ⦋0⦌) ((Canon.mapSpace.precomp j Z ≫
          (CobordismLow.Local.evalModel C _).hom).app (op ⦋0⦌) p) := by
    intro a b a' b' f g hfg x y j hj u v hu hv
    have e : boxLift r f g hfg ≫ cornerShape r = corepMap (vertexIndex r (pairHom u v)) ≫ j := by
      refine (cancel_mono (part (cornerFaces r)).ι).1 ?_
      rw [Category.assoc, Category.assoc, hj, CobordismLow.Local.corepMap_comp,
        CobordismLow.Local.vertexIndex_comp, pairHom_comp, hu, hv]
      change boxLift r f g hfg ≫ (part (triangle r ⦋2⦌)).ι ≫
        corepMap (vertexIndex r cornerHom) = _
      rw [← Category.assoc, boxLift_ι f g hfg, CobordismLow.Local.corepMap_comp,
        CobordismLow.Local.vertexIndex_comp]
      congr 2
      funext i; fin_cases i
      · exact Category.comp_id f
      · rfl
    refine ConcreteCategory.congr_hom (NatTrans.congr_app (?_ : K ≫ restrict C r f g hfg =
      (Canon.mapSpace.precomp j Z ≫ (CobordismLow.Local.evalModel C _).hom) ≫
        levMap C r u v) (op ⦋0⦌)) p
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (((Canon.mapSpace.precomp_comp _ _ _).symm.trans
        (congrArg (Canon.mapSpace.precomp · Z) e)).trans
        (Canon.mapSpace.precomp_comp _ _ _))).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (CobordismLow.Local.precomp_evalModel _)
  refine ⟨K.app (op ⦋0⦌) p, ?_, ?_, ?_, ?_⟩
  · refine (key _ jb hb (𝟙 _) (𝟙 _) (Category.id_comp _) (by decide)).trans ?_
    rw [hW]
    exact levMap_self rfl W
  · refine (restrict_map_app _ _ _ _ _).trans ?_
    refine (key _ jb hb (SimplexCategory.δ (1 : Fin 3)) (𝟙 _) (by simp) (by decide)).trans ?_
    rw [hW]
  · refine (restrict_map_app _ _ _ _ _).trans ?_
    refine (key _ js hs (𝟙 _) (𝟙 _) (by decide) (by decide)).trans ?_
    rw [hV]
    exact levMap_self rfl V
  · refine (restrict_map_app _ _ _ _ _).trans ?_
    refine (key _ jb hb (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (by decide) (by decide)).trans ?_
    rw [hW]


section Natural

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : C ⟶ D)

/-- The map of replacements at one label of a map of functors. -/
abbrev levelsHom (r : ℕ) : levels C r ⟶ levels D r :=
  (Functor.curry.map (modelMap α)).app (r : SegalGamma)

/-- The map of total simplicial spaces at one label of a map of functors. -/
abbrev totalHom (r : ℕ) : total C r ⟶ total D r :=
  Functor.whiskerLeft lineFunctor.op ((map α).app (r : SegalGamma))

/-- Restriction to a rectangle is natural in the functor. -/
theorem totalHom_restrict {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n) (h : IsBelow f g) :
    (totalHom α r).app (op n) ≫ restrict D r f g h =
      restrict C r f g h ≫ (levelsHom α r).app (op (pairIndex a b)) := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine (congrArg (· ≫ _) (show _ = Canon.mapSpace.precomp (boxLift r f g h) (model C) ≫
    Canon.mapSpace.postcomp _ (modelMap α) from rfl)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact Canon.mapSpace.postcomp_evalCorep _ _

/-- The maps to the replacements are natural in the functor. -/
theorem toLevels_levelsHom (d : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (α.app (r : SegalGamma)).app d ≫ (toLevels D r).app d =
      (toLevels C r).app d ≫ (levelsHom α r).app d :=
  (NatTrans.congr_app (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map α))
    ((r : SegalGamma), d)).symm

end Natural

/-- The base of the undercategory. -/
abbrev base (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} 2 :=
  constantColumns (rowCells C)

section Fibration

variable (hC : IsTarget C)

include hC in
/-- The first rows of a target, constant in a second direction, form a target. -/
theorem isTarget_base : IsTarget (base C) :=
  isTarget_constantColumns ⟨fun r ↦ (NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff
      (horIndex.op ⋙ C.obj r)).2
        (IsSegalSpace.of_iso (Functor.isoWhiskerRight (NatIso.op horIndexIso) (C.obj r))
          (hC.segal r 0 (zeroIndex 2))),
    fun m k ↦ hC.special m (rowPlace.op.obj k)⟩

include hC in
/-- In the replacements the rows of the décalage are left fibred over the base: a row is its
first point and its row in the base. -/
theorem isHomotopyPullback_level_vertex (a : ℕ) :
    IsHomotopyPullback (levMap (decalage C) r (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0) (𝟙 ⦋0⦌))
      ((levelsHom (decalageProj C) r).app (op (pairIndex ⦋a⦌ ⦋0⦌)))
      ((levelsHom (decalageProj C) r).app (op (pairIndex ⦋0⦌ ⦋0⦌)))
      (levMap (base C) r (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0) (𝟙 ⦋0⦌)) := by
  let q := pairIndex ⦋a⦌ ⦋0⦌
  have h1 : vertexHom (colVertices q) = pairHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0) (𝟙 ⦋0⦌) := by
    funext i; fin_cases i <;> rfl
  have h := isHomotopyPullback_decalageProj hC r q
  simp only [cellsAt_map_vertexIndex] at h
  have hm : (hoPullbackFunctor (decalageLeg C) (unitLeg C)).map
      (vertexIndex r (vertexHom (colVertices q))) =
      ((decalage C).obj (r : SegalGamma)).map (vertexHom (colVertices q)).op := rfl
  rw [hm, h1] at h
  have hp : ∀ x : (Fin 2 → SimplexCategory)ᵒᵖ,
      ((decalageProj C).app (r : SegalGamma)).app x =
        (decalageProjDiagram C).app (Index.mk r x.unop) := fun _ ↦ Category.comp_id _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence
    (ω := (toLevels (decalage C) r).app (op q))
    (α := (toLevels (decalage C) r).app (op (pairIndex ⦋0⦌ ⦋0⦌)))
    (β := (toLevels (base C) r).app (op q))
    (γ := (toLevels (base C) r).app (op (pairIndex ⦋0⦌ ⦋0⦌)))
    (isWeakEquivalence_toLevels _ r _) (isWeakEquivalence_toLevels _ r _)
    (isWeakEquivalence_toLevels _ r _) (isWeakEquivalence_toLevels _ r _)
    ((toLevels (decalage C) r).naturality _) ?_ ?_ ((toLevels (base C) r).naturality _) h.w
    ((levelsHom (decalageProj C) r).naturality _)).1 h
  · rw [← hp (op q)]
    exact toLevels_levelsHom _ _
  · exact (congrArg (· ≫ _) (hp (op (pairIndex ⦋0⦌ ⦋0⦌))).symm).trans (toLevels_levelsHom _ _)

include hC in
/-- In the replacements a row of two steps of the décalage is its long step and its row in the
base. -/
theorem isHomotopyPullback_level_long :
    IsHomotopyPullback (levMap (decalage C) r (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋0⦌))
      ((levelsHom (decalageProj C) r).app (op (pairIndex ⦋2⦌ ⦋0⦌)))
      ((levelsHom (decalageProj C) r).app (op (pairIndex ⦋1⦌ ⦋0⦌)))
      (levMap (base C) r (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋0⦌)) := by
  have hK := fun a b ↦ kanComplex_level (r := r) (isTarget_decalage hC) (op (pairIndex a b))
  have hK' := fun a b ↦ kanComplex_level (r := r) (isTarget_base hC) (op (pairIndex a b))
  have := hK ⦋1⦌ ⦋0⦌; have := hK ⦋0⦌ ⦋0⦌
  have := hK' ⦋2⦌ ⦋0⦌; have := hK' ⦋1⦌ ⦋0⦌; have := hK' ⦋0⦌ ⦋0⦌
  have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (1 : Fin 3) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 := by decide
  have w : levMap (decalage C) r (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋0⦌) ≫
      (levelsHom (decalageProj C) r).app (op (pairIndex ⦋1⦌ ⦋0⦌)) =
      (levelsHom (decalageProj C) r).app (op (pairIndex ⦋2⦌ ⦋0⦌)) ≫
        levMap (base C) r (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋0⦌) :=
    (levelsHom (decalageProj C) r).naturality
      (pairHom (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋0⦌)).op
  refine (isHomotopyPullback_flip_iff _ _ _ _).1 ((IsHomotopyPullback.paste_iff
    ((isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_level_vertex hC 1)) w.symm).1 ?_)
  rw [levMap_comp, levMap_comp, Category.id_comp, e]
  exact (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_level_vertex hC 2)

include hC in
/-- The horizontal edge of a base arrow determines it up to homotopy. -/
theorem isWeakEquivalence_horEdge_base : IsWeakEquivalence (horEdge (base C) r) := by
  have hB := isTarget_base hC
  have hK := fun a b ↦ kanComplex_level (r := r) hB (op (pairIndex a b))
  have := hK ⦋0⦌ ⦋0⦌; have := hK ⦋0⦌ ⦋1⦌; have := hK ⦋1⦌ ⦋0⦌
  have := fibration_levMap_column (r := r) hB 0
  refine isWeakEquivalence_of_isPullback_fibration (isPullback_edge (base C) r).flip ?_
  have hi : IsIso ((initFunctor 1).map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))) :=
    (isIso_pi_iff _).2 fun j ↦ by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact inferInstanceAs (IsIso (𝟙 _))
  have hn : ((base C).obj (r : SegalGamma)).map
      (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op ≫ (toLevels (base C) r).app _ =
      (toLevels (base C) r).app _ ≫ levMap (base C) r (𝟙 ⦋0⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) := (toLevels (base C) r).naturality _
  exact IsWeakEquivalence.of_comp_left (isWeakEquivalence_toLevels (base C) r _) (hn ▸
    (@isWeakEquivalence_of_isIso _ _ _ (Functor.map_isIso ((rowCells C).obj (r : SegalGamma))
      ((initFunctor 1).map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).op)).comp
        (isWeakEquivalence_toLevels (base C) r _))

include hC in
/-- The row of a base triangle determines it up to homotopy. -/
theorem isWeakEquivalence_row_base :
    IsWeakEquivalence (restrict (base C) r (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
      (isBelow_const_zero _ _)) := by
  let B := rowCells C
  have hB : IsSymmetricMonoidal B := ⟨fun r ↦
    (NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff (horIndex.op ⋙ C.obj r)).2
      (IsSegalSpace.of_iso (Functor.isoWhiskerRight (NatIso.op horIndexIso) (C.obj r))
        (hC.segal r 0 (zeroIndex 2))), fun m k ↦ hC.special m (rowPlace.op.obj k)⟩
  let R := restrict (base C) r (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (isBelow_const_zero _ _)
  let u := ((squaresIso B).hom.app (r : SegalGamma)).app (op (lineFunctor.obj ⦋2⦌))
  let v := planeHom (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
  have hi : IsIso ((initFunctor 1).map v) := (isIso_pi_iff _).2 fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact inferInstanceAs (IsIso (𝟙 _))
  have e : ((baseUnit B).app (r : SegalGamma)).app (op (lineFunctor.obj ⦋2⦌)) ≫ R =
      u ≫ ((base C).obj (r : SegalGamma)).map v.op ≫ (toLevels (base C) r).app _ :=
    (Category.assoc _ _ _).trans (congrArg (u ≫ ·) (ofSquares_restrict (base C) r _ _ _))
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_baseUnit hB r (op (lineFunctor.obj ⦋2⦌))) (e ▸ ?_)
  exact (isWeakEquivalence_of_isIso u).comp ((@isWeakEquivalence_of_isIso _ _ _
    (Functor.map_isIso (B.obj (r : SegalGamma)) ((initFunctor 1).map v).op)).comp
      (isWeakEquivalence_toLevels (base C) r _))

omit hC in
/-- Components of a homotopy fibre product through a homotopy pullback square below a Kan
fibration: a point is given by a point of the square and a point of the fibration over it. -/
theorem exists_points_of_square {X₂ X₁ L₂ L₁ B₂ B₁ C₂ C₁ : SSet.{0}} [SSet.KanComplex X₁]
    [SSet.KanComplex L₁] [SSet.KanComplex B₂] [SSet.KanComplex B₁] [SSet.KanComplex C₂]
    [SSet.KanComplex C₁] {δX : X₂ ⟶ X₁} {π₁ : X₁ ⟶ B₁} {π₂ : X₂ ⟶ B₂} {δB : B₂ ⟶ B₁}
    {δL : L₂ ⟶ L₁} {p₁ : L₁ ⟶ C₁} {p₂ : L₂ ⟶ C₂} {d : C₂ ⟶ C₁} {hor : X₁ ⟶ L₁} [Fibration hor]
    {row : X₂ ⟶ L₂} {horB : B₁ ⟶ C₁} {rowB : B₂ ⟶ C₂} (w : δX ≫ π₁ = π₂ ≫ δB)
    (hp : π₁ ≫ horB = hor ≫ p₁) (hrow : π₂ ≫ rowB = row ≫ p₂) (hd : δB ≫ horB = rowB ≫ d)
    (hdX : δX ≫ hor = row ≫ δL) (hh : IsWeakEquivalence horB) (hr : IsWeakEquivalence rowB)
    (hM : IsHomotopyPullback δL p₂ p₁ d) (q : (hoPullback π₁ δB) _⦋0⦌) :
    ∃ (W : L₂ _⦋0⦌) (e : X₁ _⦋0⦌), hor.app (op ⦋0⦌) e = δL.app (op ⦋0⦌) W ∧
      ∀ T, δX.app (op ⦋0⦌) T = e → row.app (op ⦋0⦌) T = W →
        SSet.π₀.mk ((hoPullback.lift w).app (op ⦋0⦌) T) = SSet.π₀.mk q := by
  have := kanComplex_hoPullback (hor ≫ p₁) d
  have := kanComplex_hoPullback p₁ d
  have := kanComplex_hoPullback π₁ δB
  let J : hoPullback π₁ δB ⟶ hoPullback (hor ≫ p₁) d :=
    hoPullback.map (𝟙 _) rowB horB (hp.trans (Category.id_comp _).symm) hd
  have hJ : IsWeakEquivalence J :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _) hr hh _ _
  let N : hoPullback (hor ≫ p₁) d ⟶ hoPullback p₁ d :=
    hoPullback.map hor (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hN := isPullback_hoPullback_map_fst hor p₁ d
  have : Fibration N := fibration_of_isPullback hN.flip
  let M := hoPullback.lift hM.w
  obtain ⟨c, hc⟩ := hM.isWeakEquivalence_lift.bijective_mapπ₀.2
    (SSet.π₀.mk (N.app (op ⦋0⦌) (J.app (op ⦋0⦌) q)))
  obtain ⟨W, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨x, hx, hx'⟩ := exists_app_eq_π₀_mk_eq N (J.app (op ⦋0⦌) q) (M.app (op ⦋0⦌) W)
    ((SSet.mapπ₀_mk _ _).symm.trans hc).symm
  refine ⟨W, (hoPullback.fst (hor ≫ p₁) d).app (op ⦋0⦌) x, ?_, fun T hT hT' ↦
    hJ.bijective_mapπ₀.1 ((SSet.mapπ₀_mk J _).trans
      ((Eq.trans ?_ hx').trans (SSet.mapπ₀_mk J q).symm))⟩
  · have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hN.w (op ⦋0⦌)) x
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (hoPullback.lift_fst hM.w)
      (op ⦋0⦌)) W
    exact h₁.symm.trans ((congrArg ((hoPullback.fst p₁ d).app (op ⦋0⦌)) hx).trans h₂)
  · refine congrArg SSet.π₀.mk (eq_of_const_eq (hN.hom_ext ?_ ?_))
    · rw [SSet.const_comp, SSet.const_comp, hx, ← hT']
      refine congrArg SSet.const ?_
      refine ConcreteCategory.congr_hom (NatTrans.congr_app (?_ :
        (hoPullback.lift w ≫ J) ≫ N = row ≫ M) (op ⦋0⦌)) T
      rw [hoPullback.lift_map, hoPullback.lift_map, hoPullback.comp_lift]
      refine hoPullback.lift_congr _ ?_ ?_
      · rw [Category.comp_id]; exact hdX
      · rw [Category.comp_id]; exact hrow
    · rw [SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (?_ :
        (hoPullback.lift w ≫ J) ≫ hoPullback.fst (hor ≫ p₁) d = δX) (op ⦋0⦌)) T).trans hT
      rw [hoPullback.lift_map, hoPullback.lift_fst, Category.comp_id]

end Fibration

end FusionFieldTheory.Codiagonal

namespace FusionFieldTheory

/-- Two arrows of a Segal space that continue one arrow by invertible ones differ by an
invertible arrow. -/
theorem exists_triangle_quotient {Y : SimplicialObject SSet.{0}} (h : IsSegalSpace Y)
    (S S' : (Y _⦋2⦌) _⦋0⦌)
    (ha : (Y.δ (2 : Fin 3)).app (op ⦋0⦌) S = (Y.δ (2 : Fin 3)).app (op ⦋0⦌) S')
    (hb : IsInvertible Y ((Y.δ (0 : Fin 3)).app (op ⦋0⦌) S))
    (hb' : IsInvertible Y ((Y.δ (0 : Fin 3)).app (op ⦋0⦌) S')) :
    ∃ t : (Y _⦋2⦌) _⦋0⦌,
      SSet.π₀.mk ((Y.δ (2 : Fin 3)).app (op ⦋0⦌) t) =
        SSet.π₀.mk ((Y.δ (1 : Fin 3)).app (op ⦋0⦌) S) ∧
      SSet.π₀.mk ((Y.δ (1 : Fin 3)).app (op ⦋0⦌) t) =
        SSet.π₀.mk ((Y.δ (1 : Fin 3)).app (op ⦋0⦌) S') ∧
      IsInvertible Y ((Y.δ (0 : Fin 3)).app (op ⦋0⦌) t) := by
  let V := fun i ↦ (⟨triangleVertex Y S i⟩ : SegalPoint h)
  let z' : SegalPoint h := ⟨triangleVertex Y S' 2⟩
  have h₀ : triangleVertex Y S' 0 = triangleVertex Y S 0 :=
    (edgeSource_δ Y S' 2).symm.trans ((congrArg _ ha).symm.trans (edgeSource_δ Y S 2))
  have h₁ : triangleVertex Y S' 1 = triangleVertex Y S 1 :=
    (edgeTarget_δ Y S' 2).symm.trans ((congrArg _ ha).symm.trans (edgeTarget_δ Y S 2))
  have key : ∀ {T : (Y _⦋2⦌) _⦋0⦌} {x y z : SegalPoint h} (hx : triangleVertex Y T 0 = x.pt)
      (hy : triangleVertex Y T 1 = y.pt) (hz : triangleVertex Y T 2 = z.pt),
      SegalPoint.arrowOf h ((Y.δ 2).app (op ⦋0⦌) T) ((edgeSource_δ Y T 2).trans hx)
          ((edgeTarget_δ Y T 2).trans hy) ≫
        SegalPoint.arrowOf h ((Y.δ 0).app (op ⦋0⦌) T) ((edgeSource_δ Y T 0).trans hy)
          ((edgeTarget_δ Y T 0).trans hz) =
        SegalPoint.arrowOf h ((Y.δ 1).app (op ⦋0⦌) T) ((edgeSource_δ Y T 1).trans hx)
          ((edgeTarget_δ Y T 1).trans hz) := by
    rintro T ⟨x⟩ ⟨y⟩ ⟨z⟩ hx hy hz
    change triangleVertex Y T 0 = x at hx
    change triangleVertex Y T 1 = y at hy
    change triangleVertex Y T 2 = z at hz
    subst hx hy hz
    exact SegalPoint.arrowOf_comp h T
  let A := SegalPoint.arrowOf h (x := V 0) (y := V 1) _ (edgeSource_δ Y S 2) (edgeTarget_δ Y S 2)
  let B := SegalPoint.arrowOf h (x := V 1) (y := V 2) _ (edgeSource_δ Y S 0) (edgeTarget_δ Y S 0)
  let B' := SegalPoint.arrowOf h (x := V 1) (y := z') _ ((edgeSource_δ Y S' 0).trans h₁)
    (edgeTarget_δ Y S' 0)
  have : IsIso B := (SegalPoint.isIso_arrowOf_iff h _ _ _).2 hb
  have : IsIso B' := (SegalPoint.isIso_arrowOf_iff h _ _ _).2 hb'
  let u : V 2 ⟶ z' := inv B ≫ B'
  have hS := key (T := S) (x := V 0) (y := V 1) (z := V 2) rfl rfl rfl
  have hS' := key (T := S') (x := V 0) (y := V 1) (z := z') h₀ h₁ rfl
  have congr : ∀ {e e' : (Y _⦋1⦌) _⦋0⦌} {x y : SegalPoint h} (he : e = e')
      (hx : edgeSource Y e = x.pt) (hy : edgeTarget Y e = y.pt),
      SegalPoint.arrowOf h e hx hy = SegalPoint.arrowOf h e' (he ▸ hx) (he ▸ hy) := by
    intro e e' x y he hx hy
    subst he
    rfl
  have e : (A ≫ B) ≫ u = A ≫ B' := by simp [u]
  rw [show A ≫ B = _ from hS,
    show A ≫ B' = _ from (congrArg (· ≫ B') (congr ha _ _)).trans hS',
    SegalPoint.comp_eq_iff] at e
  obtain ⟨τ, hτ₂, hτ₀, hτ₁⟩ := e
  have hf : ∀ {x y : (Y _⦋0⦌) _⦋0⦌} (e : (Y _⦋1⦌) _⦋0⦌) (hx : edgeSource Y e = x)
      (hy : edgeTarget Y e = y),
      (hoPullback.fst _ _).app (op ⦋0⦌) (mapSpace.point Y e hx hy) = e := fun _ _ _ ↦
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (hoPullback.lift_fst _)).trans (SSet.yonedaEquiv_const _))
  refine ⟨(hoPullback.fst _ _).app (op ⦋0⦌) τ,
    (congrArg SSet.π₀.mk (fst_first τ)).symm.trans ((congrArg
      (SSet.mapπ₀ (hoPullback.fst _ _)) hτ₂).trans (congrArg SSet.π₀.mk (hf _ _ _))),
    (congrArg SSet.π₀.mk (fst_long τ)).symm.trans ((congrArg
      (SSet.mapπ₀ (hoPullback.fst _ _)) hτ₁).trans (congrArg SSet.π₀.mk (hf _ _ _))),
    fst_last τ ▸ CobordismLow.DimensionTwo.DualPart.isInvertible_of_isIso_arrow h.1 _ ?_⟩
  rw [hτ₀]
  exact ⟨⟨⟨_, _, inv u⟩, _, _, _, u, inv u, _,
      (SegalPoint.comp_eq_iff _ _ _).1 (IsIso.hom_inv_id u), rfl, rfl, rfl⟩,
    ⟨⟨_, _, inv u⟩, _, _, _, inv u, u, _,
      (SegalPoint.comp_eq_iff _ _ _).1 (IsIso.inv_hom_id u), rfl, rfl, rfl⟩⟩

namespace CosliceTwo

open Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {r : ℕ}

/-- **Arrows over a composite factor.** A point of an arrow of the undercategory over the long
side of a triangle of the base lies in the component of a triangle whose first side has
invertible vertical side. -/
theorem exists_triangle_over (hC : IsSymmetricMonoidalComplete C)
    (q : (hoPullback ((chainProj C r).app (op ⦋1⦌))
      ((total (base C) r).δ (1 : Fin 3))) _⦋0⦌) :
    ∃ T : ((total (decalage C) r) _⦋2⦌) _⦋0⦌,
      IsHorizontalEdge C r (((total (decalage C) r).δ (2 : Fin 3)).app (op ⦋0⦌) T) ∧
      SSet.π₀.mk ((hoPullback.lift (δ_chainProj (C := C) (r := r) (1 : Fin 3))).app
          (op ⦋0⦌) T) = SSet.π₀.mk q := by
  have hT' := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hD := isTarget_decalage hT'
  have hB := isTarget_base hT'
  have hK := fun a b ↦ kanComplex_level (r := r) hD (op (pairIndex a b))
  have hK' := fun a b ↦ kanComplex_level (r := r) hB (op (pairIndex a b))
  have := hK ⦋1⦌ ⦋0⦌; have := hK' ⦋2⦌ ⦋0⦌; have := hK' ⦋1⦌ ⦋0⦌
  have : SSet.KanComplex ((total (decalage C) r) _⦋1⦌) := kanComplex_obj hD (lineIndex r ⦋1⦌)
  have : SSet.KanComplex ((total (base C) r) _⦋2⦌) := kanComplex_obj hB (lineIndex r ⦋2⦌)
  have : SSet.KanComplex ((total (base C) r) _⦋1⦌) := kanComplex_obj hB (lineIndex r ⦋1⦌)
  have : Fibration (horEdge (decalage C) r) :=
    have := fibration_levMap_column (r := r) hD 0
    fibration_of_isPullback (isPullback_edge (decalage C) r).flip
  obtain ⟨W, e, he, hTe⟩ := exists_points_of_square (δ_chainProj (C := C) (r := r) (1 : Fin 3))
    (row := restrict (decalage C) r (𝟙 ⦋2⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
      (isBelow_const_zero _ _))
    (totalHom_restrict (decalageProj C) _ _ _) (totalHom_restrict (decalageProj C) _ _ _)
    ((map_restrict _ _ _ _).trans (Eq.trans (restrict_congr (by decide) (by decide) _)
      (restrict_levMap _ _ _ _ _).symm))
    ((map_restrict _ _ _ _).trans (Eq.trans (restrict_congr (by decide) (by decide) _)
      (restrict_levMap _ _ _ _ _).symm))
    (isWeakEquivalence_horEdge_base hT') (isWeakEquivalence_row_base hT')
    (isHomotopyPullback_level_long hT') q
  obtain ⟨T, hT, hTh, hTv, hT₂⟩ := exists_triangle_of_row_side W
    ((verEdge (decalage C) r).app (op ⦋0⦌) e) (by
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
        (isPullback_edge (decalage C) r).w (op ⦋0⦌)) e)
      refine Eq.trans ?_ (congrArg ((levMap (decalage C) r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (𝟙 ⦋0⦌)).app (op ⦋0⦌)) he).symm
      exact (levMap_app_congr (by decide) (by simp) _).trans (levMap_app _ _ _ _ _).symm)
  refine ⟨T, ?_, hTe T (edge_ext (hTh.trans he.symm) hTv) hT⟩
  unfold IsHorizontalEdge
  rw [hT₂]
  refine (congrArg (IsInvertible (vertical (decalage C) r)) ?_).mp (isInvertible_degenerate _
    ((levMap (decalage C) r (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (𝟙 ⦋0⦌)).app (op ⦋0⦌) W))
  exact (levMap_app (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1)) _ _ _).trans
    (levMap_app_congr (by simp) (Subsingleton.elim _ _) _)

/-- A composite of edges whose first is horizontal is horizontal exactly when the second is. -/
theorem isHorizontalEdge_iff (hC : IsSymmetricMonoidalComplete C)
    (t : ((total (decalage C) r) _⦋2⦌) _⦋0⦌)
    (h₂ : IsHorizontalEdge C r (((total (decalage C) r).δ (2 : Fin 3)).app (op ⦋0⦌) t)) :
    IsHorizontalEdge C r (((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) t) ↔
      IsHorizontalEdge C r (((total (decalage C) r).δ (0 : Fin 3)).app (op ⦋0⦌) t) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hV := isCompleteSegalSpace_vertical (r := r) (isTarget_decalage hT)
    (isCompleteSegalSpace_decalage_column hC r)
  let T := (restrict (decalage C) r (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (𝟙 ⦋2⦌)
    (isBelow_const_last _ _)).app (op ⦋0⦌) t
  let S := (restrict (decalage C) r (SimplexCategory.δ (0 : Fin 3))
    (SimplexCategory.δ (2 : Fin 3))
    (by intro x y; fin_cases x <;> fin_cases y <;> decide)).app (op ⦋0⦌) t
  have hside : ∀ j : Fin 3, j.succAbove (1 : Fin 2) = 2 →
      (verEdge (decalage C) r).app (op ⦋0⦌) (((total (decalage C) r).δ j).app (op ⦋0⦌) t) =
        ((vertical (decalage C) r).δ j).app (op ⦋0⦌) T := fun j hj ↦ by
    refine (restrict_map_app (SimplexCategory.δ j) _ _ _ t).trans
      (Eq.trans ?_ (restrict_app _ _ _ (𝟙 ⦋0⦌) (SimplexCategory.δ j) t).symm)
    exact restrict_app_congr
      ((SimplexCategory.const_comp _ _ _).trans (congrArg (SimplexCategory.const _ _) hj))
      (by simp) _
  have hT₂ : IsInvertible (vertical (decalage C) r)
      (((vertical (decalage C) r).δ (2 : Fin 3)).app (op ⦋0⦌) T) := by
    have hS := isInvertible_right (isTarget_decalage hT) (isCartesian_decalage hT) hV S
      ((congrArg (IsInvertible (vertical (decalage C) r))
        ((restrict_map_app (SimplexCategory.δ (2 : Fin 3)) _ _ _ t).trans
          ((restrict_app_congr (by decide) (by simp) _).trans
            (restrict_app _ _ _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋1⦌) t).symm))).mp h₂)
    refine (congrArg (IsInvertible (vertical (decalage C) r)) ?_).mp hS
    exact (restrict_app _ _ _ _ _ t).trans ((restrict_app_congr (by decide) (by simp) _).trans
      (restrict_app _ _ _ (𝟙 ⦋0⦌) (SimplexCategory.δ (2 : Fin 3)) t).symm)
  unfold IsHorizontalEdge
  rw [hside 1 rfl, hside 0 rfl]
  exact ⟨isInvertible_δ_zero_of_triangle hV.1 T hT₂, isInvertible_δ_one_of_triangle hV.1 T hT₂⟩

/-- **Horizontal edges over one arrow of the base.** Two horizontal edges with the same source
and the same image in the base differ by an invertible edge. -/
theorem exists_triangle_of_horizontal (hC : IsSymmetricMonoidalComplete C)
    {e e' : ((total (decalage C) r) _⦋1⦌) _⦋0⦌}
    (he : IsHorizontalEdge C r e) (he' : IsHorizontalEdge C r e')
    (h : SSet.π₀.mk ((hoPullback.lift (δ_chainProj (C := C) (r := r) (n := 0) (1 : Fin 2))).app
        (op ⦋0⦌) e) =
      SSet.π₀.mk ((hoPullback.lift (δ_chainProj (C := C) (r := r) (n := 0) (1 : Fin 2))).app
        (op ⦋0⦌) e')) :
    ∃ t : ((total (decalage C) r) _⦋2⦌) _⦋0⦌,
      SSet.π₀.mk (((total (decalage C) r).δ (2 : Fin 3)).app (op ⦋0⦌) t) = SSet.π₀.mk e ∧
      SSet.π₀.mk (((total (decalage C) r).δ (1 : Fin 3)).app (op ⦋0⦌) t) = SSet.π₀.mk e' ∧
      IsInvertible (total (decalage C) r)
        (((total (decalage C) r).δ (0 : Fin 3)).app (op ⦋0⦌) t) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hD := isTarget_decalage hT
  have hH := isCompleteSegalSpace_horizontal (r := r) hD (isCompleteSegalSpace_decalage_row hC r)
  have hV := isCompleteSegalSpace_vertical (r := r) hD
    (isCompleteSegalSpace_decalage_column hC r)
  have hL : IsSegalSpace (total (decalage C) r) := isSegalSpace_total hD (isCartesian_decalage hT)
  have hK := fun a b ↦ kanComplex_level (r := r) hD (op (pairIndex a b))
  have := hK ⦋0⦌ ⦋0⦌; have := hK ⦋0⦌ ⦋1⦌; have := hK ⦋1⦌ ⦋0⦌
  have hh : SSet.π₀.mk ((horEdge (decalage C) r).app (op ⦋0⦌) e) =
      SSet.π₀.mk ((horEdge (decalage C) r).app (op ⦋0⦌) e') := by
    have hK' := fun a b ↦ kanComplex_level (r := r) (isTarget_base hT) (op (pairIndex a b))
    have := hK' ⦋0⦌ ⦋0⦌; have := hK' ⦋1⦌ ⦋0⦌
    refine (isHomotopyPullback_level_vertex (r := r) hT 1).isWeakEquivalence_lift.bijective_mapπ₀.1
      ?_
    let pt := restrict (decalage C) r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _)
    let M := hoPullback.map (f := (chainProj C r).app (op ⦋0⦌))
      (g := (total (base C) r).δ (1 : Fin 2))
      (g' := levMap (base C) r (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)) pt (horEdge (base C) r)
      (restrict (base C) r (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_point _ _))
      (totalHom_restrict (decalageProj C) _ _ _)
      ((map_restrict _ _ _ _).trans (Eq.trans (restrict_congr (by decide) (by decide) _)
        (restrict_levMap _ _ _ _ _).symm))
    have key : hoPullback.lift (δ_chainProj (C := C) (r := r) (n := 0) (1 : Fin 2)) ≫ M =
        horEdge (decalage C) r ≫
          hoPullback.lift (isHomotopyPullback_level_vertex (r := r) hT 1).w := by
      refine (hoPullback.lift_map _ _ _ _ _ _).trans (Eq.trans ?_ (hoPullback.comp_lift _ _).symm)
      refine hoPullback.lift_congr _ ?_ (totalHom_restrict (decalageProj C) _ _ _)
      exact (map_restrict _ _ _ _).trans (Eq.trans (restrict_congr (by decide) (by decide) _)
        (restrict_levMap _ _ _ _ _).symm)
    refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ M) h).trans ?_)
    · exact congrArg SSet.π₀.mk
        (ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋0⦌)) e).symm
    · exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app key (op ⦋0⦌)) e')
  have : Fibration (horEdge (decalage C) r) :=
    have := fibration_levMap_column (r := r) hD 0
    fibration_of_isPullback (isPullback_edge (decalage C) r).flip
  have : SSet.KanComplex ((total (decalage C) r) _⦋1⦌) := kanComplex_obj hD (lineIndex r ⦋1⦌)
  obtain ⟨e₁, hhor, he₁⟩ := exists_app_eq_π₀_mk_eq (horEdge (decalage C) r) e'
    ((horEdge (decalage C) r).app (op ⦋0⦌) e) hh.symm
  have hv₁ : IsHorizontalEdge C r e₁ := (isInvertible_congr_of_π₀_mk_eq hV.1.1
    (congrArg (SSet.mapπ₀ (verEdge (decalage C) r)) he₁)).2 he'
  obtain ⟨S, hS₁, hS₂h, hS₂v, hS₀h, hS₀v⟩ := exists_edge_split r (decalage C) e
  obtain ⟨S', hS'₁, hS'₂h, hS'₂v, hS'₀h, hS'₀v⟩ := exists_edge_split r (decalage C) e₁
  have hinv : ∀ {E b : ((total (decalage C) r) _⦋1⦌) _⦋0⦌},
      (horEdge (decalage C) r).app (op ⦋0⦌) b =
        (levMap (decalage C) r (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌)
            ((verEdge (decalage C) r).app (op ⦋0⦌) E) →
      (verEdge (decalage C) r).app (op ⦋0⦌) b = (verEdge (decalage C) r).app (op ⦋0⦌) E →
      IsHorizontalEdge C r E → IsInvertible (total (decalage C) r) b := by
    intro E b hb hb' hE
    refine (isInvertible_total_iff hD (isCartesian_decalage hT) hH hV hL b).2
      ⟨(congrArg (IsInvertible (horizontal (decalage C) r)) (Eq.trans ?_ hb.symm)).mp
        (isInvertible_degenerate _ ((levMap (decalage C) r (𝟙 ⦋0⦌)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌)
            ((verEdge (decalage C) r).app (op ⦋0⦌) E))), hb' ▸ hE⟩
    exact (levMap_app (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) _ _ _).trans
      (levMap_app_congr (Subsingleton.elim _ _) (by simp) _)
  obtain ⟨t, ht₂, ht₁, ht₀⟩ := exists_triangle_quotient hL S S'
    (edge_ext (hS₂h.trans (hhor.symm.trans hS'₂h.symm))
      (hS₂v.trans ((congrArg _ hhor.symm).trans hS'₂v.symm)))
    (hinv hS₀h hS₀v he) (hinv hS'₀h hS'₀v hv₁)
  exact ⟨t, ht₂.trans (congrArg SSet.π₀.mk hS₁),
    ht₁.trans ((congrArg SSet.π₀.mk hS'₁).trans he₁), ht₀⟩

end CosliceTwo

end FusionFieldTheory

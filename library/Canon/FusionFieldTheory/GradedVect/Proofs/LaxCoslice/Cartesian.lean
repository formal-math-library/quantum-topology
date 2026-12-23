import Canon.CobordismLow.Structured.Proofs.Local.Corepresentable
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Cartesian bisimplicial spaces and the corner of a rectangle

A target is cartesian when a rectangle is determined up to equivalence by its first column and
its last row. Restriction to the union of this column and this row is then a weak equivalence.

## Main definitions

* `FusionFieldTheory.Codiagonal.IsCartesian C`: the cartesian condition.

## Main results

* `FusionFieldTheory.Codiagonal.isWeakEquivalence_precomp_corner`.
-/

open CategoryTheory Simplicial Opposite HigherCat Limits HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Face Index part part_mono corep corepMap IsTarget model levelMap
  faceHom faceMap embFace topFace face vertexIndex Sub)

noncomputable section

namespace FusionFieldTheory.Codiagonal

/-- The multi-index of a column of a rectangle. -/
abbrev colIndex (q : Fin 2 → SimplexCategory) : Fin 2 → SimplexCategory := ![⦋0⦌, q 1]

/-- The multi-index of a row of a rectangle. -/
abbrev rowIndex (q : Fin 2 → SimplexCategory) : Fin 2 → SimplexCategory := ![q 0, ⦋0⦌]

/-- The multi-index of a point of a rectangle. -/
abbrev pointIndex : Fin 2 → SimplexCategory := ![⦋0⦌, ⦋0⦌]

/-- The embedding of one vertex. -/
def oneVertex {n : ℕ} (x : Fin (n + 1)) : Fin ((⦋0⦌ : SimplexCategory).len + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun _ ↦ x) fun a b h ↦
    absurd h ((Subsingleton.elim (α := Fin 1) a b) ▸ lt_irrefl _)

/-- The first column of a rectangle. -/
def colVertices (q : Fin 2 → SimplexCategory) :
    ∀ i, Fin ((colIndex q i).len + 1) ↪o Fin ((q i).len + 1)
  | 0 => oneVertex 0
  | 1 => (OrderIso.refl _).toOrderEmbedding

/-- The last row of a rectangle. -/
def rowVertices (q : Fin 2 → SimplexCategory) :
    ∀ i, Fin ((rowIndex q i).len + 1) ↪o Fin ((q i).len + 1)
  | 0 => (OrderIso.refl _).toOrderEmbedding
  | 1 => oneVertex (Fin.last _)

/-- The last point of the first column. -/
def pointColVertices (q : Fin 2 → SimplexCategory) :
    ∀ i, Fin ((pointIndex i).len + 1) ↪o Fin ((colIndex q i).len + 1)
  | 0 => oneVertex (n := (⦋0⦌ : SimplexCategory).len) 0
  | 1 => oneVertex (n := (q 1).len) (Fin.last _)

/-- The first point of the last row. -/
def pointRowVertices (q : Fin 2 → SimplexCategory) :
    ∀ i, Fin ((pointIndex i).len + 1) ↪o Fin ((rowIndex q i).len + 1)
  | 0 => oneVertex (n := (q 0).len) 0
  | 1 => oneVertex (n := (⦋0⦌ : SimplexCategory).len) 0

/-- The map of multi-indices of an embedding of the vertices. -/
abbrev vertexHom {k' k : Fin 2 → SimplexCategory}
    (v : ∀ i, Fin ((k' i).len + 1) ↪o Fin ((k i).len + 1)) : k' ⟶ k :=
  fun i ↦ SimplexCategory.Hom.mk (v i).toOrderHom

/-- A functor to bisimplicial spaces is cartesian when each rectangle is the homotopy pullback of
its first column and its last row over their common point. -/
def IsCartesian (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) : Prop :=
  ∀ (r : ℕ) (q : Fin 2 → SimplexCategory), IsHomotopyPullback
    ((Functor.uncurry.obj C).map (vertexIndex r (vertexHom (colVertices q))))
    ((Functor.uncurry.obj C).map (vertexIndex r (vertexHom (rowVertices q))))
    ((Functor.uncurry.obj C).map (vertexIndex r (vertexHom (pointColVertices q))))
    ((Functor.uncurry.obj C).map (vertexIndex r (vertexHom (pointRowVertices q))))

/-- The faces in the first column or in the last row. -/
def corner (r : ℕ) (q : Fin 2 → SimplexCategory) : LowerSet (Face r q) where
  carrier := {G | (∀ x ∈ G.1 0, x.val = 0) ∨ ∀ x ∈ G.1 1, x.val = (q 1).len}
  lower' _ _ hle h := h.imp (fun h x hx ↦ h x (hle.1 0 hx)) fun h x hx ↦ h x (hle.1 1 hx)

/-- Below an image of the face of everything. -/
theorem le_embFace_top_iff {r : ℕ} {k k' : Fin 2 → SimplexCategory}
    (v : ∀ i, Fin ((k' i).len + 1) ↪o Fin ((k i).len + 1)) (G : Face r k) :
    G ≤ embFace v (Function.Embedding.refl (Fin r)) (topFace r k') ↔
      ∀ i, ∀ x ∈ G.1 i, ∃ y, v i y = x := by
  refine ⟨fun h i x hx ↦ ?_, fun h ↦ Prod.le_def.2 ⟨fun i x hx ↦ ?_, fun β _ ↦
    Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩⟩
  · obtain ⟨y, -, hy⟩ := Finset.mem_map.1 (h.1 i hx)
    exact ⟨y, hy⟩
  · obtain ⟨y, hy⟩ := h i x hx
    exact Finset.mem_map.2 ⟨y, Finset.mem_univ _, hy⟩

/-- In a cartesian target restriction to the first column and the last row is a weak
equivalence. -/
theorem isWeakEquivalence_precomp_corner {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsTarget C) (hcart : IsCartesian C) (r : ℕ) (q : Fin 2 → SimplexCategory) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (part (corner r q)).ι (model C)) := by
  let id' := Function.Embedding.refl (Fin r)
  let row : LowerSet (Face r q) :=
    ⟨{G | ∀ x ∈ G.1 1, x.val = (q 1).len}, fun _ _ hle h x hx ↦ h x (hle.1 1 hx)⟩
  have hrow : row ≤ corner r q := fun _ h ↦ Or.inr h
  let φ := faceMap (colVertices q) id'
  let V := part row
  let W := part (corner r q)
  let j := Sub.lift (faceMap (rowVertices q) id') V fun {d _} z ↦ by
    refine (congrArg (· ∈ row) (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)).mpr ?_
    intro x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    rfl
  have hrowmem : ∀ G : Face r q, G ∈ row →
      G ≤ embFace (rowVertices q) id' (topFace r (rowIndex q)) := fun G hG ↦
    (le_embFace_top_iff _ G).2 fun i x hx ↦ by
      fin_cases i
      · exact ⟨x, rfl⟩
      · exact ⟨(0 : Fin 1), Fin.ext (hG x hx).symm⟩
  have : IsIso j := Sub.isIso_lift _ _ _
    (fun {d _} _ _ e ↦ CobordismLow.Local.faceHom_comp_injective (d := d) _ id' e)
    fun {d _} z hz ↦ CobordismLow.Local.exists_faceHom_comp (d := d) _ id' (hrowmem _ hz)
  let o := Sub.lift (faceMap (pointColVertices q) id') (Sub.preimage φ V) fun {d _} z ↦ by
    refine (congrArg (· ∈ row) (CobordismLow.Local.face_faceHom_comp (d := d) _ id' _)).mpr ?_
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hx
    rw [show (face (d := d) ((faceMap (pointColVertices q) id').app d |>.app _ z)).1 = _ from
      congrArg Prod.fst (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)] at hb
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hb
    rfl
  have : IsIso o := Sub.isIso_lift _ _ _
    (fun {d _} _ _ e ↦ CobordismLow.Local.faceHom_comp_injective (d := d) _ id' e)
    fun {d _} z hz ↦ CobordismLow.Local.exists_faceHom_comp (d := d) _ id' <| by
      refine (le_embFace_top_iff _ _).2 fun i x hx ↦ ?_
      have h : ∀ y ∈ (embFace (colVertices q) id' (face (d := d) z)).1 1, y.val = (q 1).len :=
        (show row.carrier _ from (congrArg (· ∈ row)
          (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)).mp hz)
      fin_cases i
      · exact ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩
      · exact ⟨(0 : Fin 1), Fin.ext (h _ (Finset.mem_map_of_mem _ hx)).symm⟩
  have hφ : ∀ {d : Index 2} {l} (z : ((corep (Index.mk r (colIndex q))).obj d).obj l),
      W.Mem ((φ.app d).app l z) := fun {d _} z ↦ by
    refine (congrArg (· ∈ corner r q)
      (CobordismLow.Local.face_faceHom_comp (d := d) _ id' z)).mpr (Or.inl fun x hx ↦ ?_)
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hx
    rfl
  have sq := Sub.isPushout_attach φ (part_mono hrow) hφ
    (fun {d _} z hz ↦ hz.symm.imp id fun h ↦
      CobordismLow.Local.exists_faceHom_comp (d := d) _ id' ((le_embFace_top_iff _ _).2
        fun i x hx ↦ by
          fin_cases i
          · exact ⟨(0 : Fin 1), Fin.ext (h x hx).symm⟩
          · exact ⟨x, rfl⟩))
    (fun {d _} _ _ _ _ e ↦ CobordismLow.Local.faceHom_comp_injective (d := d) _ id' e)
  let Z := model C
  let lm := levelMap C
  have hlm (d : Index 2) : HigherCat.IsWeakEquivalence (lm d) :=
    (Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_levelMap C d)
  have hcomm {d d' : Index 2} (u : d ⟶ d') :
      lm d ≫ Canon.mapSpace.precomp (corepMap u) Z = (Functor.uncurry.obj C).map u ≫ lm d' :=
    CobordismLow.Local.levelMap_naturality u
  have hj : inv j ≫ faceMap (rowVertices q) id' = V.ι := by rw [IsIso.inv_comp_eq]; rfl
  have ho : inv o ≫ faceMap (pointColVertices q) id' = (Sub.preimage φ V).ι := by
    rw [IsIso.inv_comp_eq]; rfl
  have e : ∀ {k' k : Fin 2 → SimplexCategory}
      (v : ∀ i, Fin ((k' i).len + 1) ↪o Fin ((k i).len + 1)),
      faceMap v id' = corepMap (vertexIndex r (vertexHom v)) := fun v ↦
    congrArg corepMap (CobordismLow.Local.faceHom_refl v _ fun _ _ ↦ rfl)
  have ha : Sub.lift ((Sub.preimage φ V).ι ≫ φ) V (fun z ↦ z.2) =
      inv o ≫ corepMap (vertexIndex r (vertexHom (pointRowVertices q))) ≫ j := by
    rw [← cancel_mono V.ι]
    refine (Sub.lift_ι _ _ _).trans ?_
    rw [Category.assoc, Category.assoc,
      show j ≫ V.ι = faceMap (rowVertices q) id' from rfl, ← ho, Category.assoc]
    refine congrArg (inv o ≫ ·) ?_
    change faceMap (pointColVertices q) id' ≫ faceMap (colVertices q) id' = _
    rw [e, e, e, CobordismLow.Local.corepMap_comp, CobordismLow.Local.corepMap_comp,
      CobordismLow.Local.vertexIndex_comp, CobordismLow.Local.vertexIndex_comp]
    refine congrArg (fun g ↦ corepMap (vertexIndex r g)) (funext fun i ↦ ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y ↦ ?_))
    fin_cases i <;> rfl
  have : Fibration (Canon.mapSpace.precomp (Sub.preimage φ V).ι Z) :=
    CobordismLow.Local.fibration_precomp_model _ hC
  have := CobordismLow.Local.kanComplex_mapSpace_model hC (Sub.preimage φ V).toDiagram
  have := CobordismLow.Local.kanComplex_mapSpace_model hC (corep (Index.mk r (colIndex q)))
  have := CobordismLow.Local.kanComplex_mapSpace_model hC V.toDiagram
  have pb := (Canon.mapSpace.isPullback_precomp sq Z).flip
  have hl := isWeakEquivalence_hoPullback_lift_of_fibration_fst pb
  have hwhole : IsHomotopyPullback (Canon.mapSpace.precomp (Sub.lift φ W hφ ≫ W.ι) Z)
      (Canon.mapSpace.precomp (Sub.homOfLE (part_mono hrow) ≫ W.ι) Z)
      (Canon.mapSpace.precomp (Sub.preimage φ V).ι Z)
      (Canon.mapSpace.precomp (Sub.lift ((Sub.preimage φ V).ι ≫ φ) V (fun z ↦ z.2)) Z) := by
    refine (isHomotopyPullback_iff_of_isWeakEquivalence
      (ω := lm (Index.mk r q)) (α := lm (Index.mk r (colIndex q)))
      (β := lm (Index.mk r (rowIndex q)) ≫ Canon.mapSpace.precomp (inv j) Z)
      (γ := lm (Index.mk r pointIndex) ≫ Canon.mapSpace.precomp (inv o) Z)
      (hlm _) (hlm _) ((hlm _).comp (CobordismLow.Local.isWeakEquivalence_precomp_inv j))
      ((hlm _).comp (CobordismLow.Local.isWeakEquivalence_precomp_inv o)) ?_ ?_ ?_ ?_
      (hcart r q).w ?_).1 (hcart r q)
    · rw [Sub.lift_ι, show φ = corepMap (vertexIndex r (vertexHom (colVertices q))) from e _]
      exact (hcomm _).symm
    · rw [Sub.homOfLE_ι, ← hj, e, Canon.mapSpace.precomp_comp, ← Category.assoc,
        ← Category.assoc, hcomm]
    · rw [← ho, e, Canon.mapSpace.precomp_comp, ← Category.assoc, ← Category.assoc, hcomm]
    · rw [ha, Canon.mapSpace.precomp_comp,
        Canon.mapSpace.precomp_comp (corepMap (vertexIndex r (vertexHom (pointRowVertices q)))) j]
      simp only [Category.assoc]
      rw [← Category.assoc (Canon.mapSpace.precomp (inv j) Z) (Canon.mapSpace.precomp j (model C)),
        ← Canon.mapSpace.precomp_comp j (inv j), IsIso.hom_inv_id, Canon.mapSpace.precomp_id,
        Category.id_comp, ← Category.assoc (lm _), hcomm, Category.assoc]
    · rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp,
        ← Category.assoc, ← sq.w, Category.assoc]
  refine (Bridge.isWeakEquivalence_iff _).2 (IsWeakEquivalence.of_comp_right hl ?_)
  have he : hoPullback.lift hwhole.w =
      Canon.mapSpace.precomp W.ι Z ≫ hoPullback.lift pb.w := by
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (Canon.mapSpace.precomp_comp _ _ _)
      (Canon.mapSpace.precomp_comp _ _ _)
  exact he ▸ hwhole.isWeakEquivalence_lift

end FusionFieldTheory.Codiagonal

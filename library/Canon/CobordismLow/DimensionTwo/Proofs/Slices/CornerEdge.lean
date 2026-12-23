import Canon.CobordismLow.DimensionOne.Proofs.Local.Corepresentable
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PairingSquare
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairCorner
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapCollar
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Loop

/-!
# The right short edge of the corner

The sides of the corner are the left part with the right short edge, read in one direction,
attached along its boundary: its two ends and its maps without label.  Every complete target sees
that boundary as the two ends.

## Main definitions

* `CobordismLow.Slices.cornerEdge`: the edge, as a map of the edge read in two directions.
* `CobordismLow.Slices.endsToBoundary`: the two ends in the boundary of the edge.

## Main results

* `CobordismLow.Slices.isWeakEquivalence_precomp_endsToBoundary`
* `CobordismLow.Slices.exists_isPushout_cornerSides`: the sides are the left part with the edge.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (pairIndex cornerSides cornerLeft cornerLeft_le part part_mono)

noncomputable section

namespace CobordismLow.Slices

/-- The edge in two directions, read in one. -/
def edgeRead : DimensionOne.Index.mk 1 1 ⟶ forgetLast.obj (Local.Index.mk 1 edgeIndex) :=
  (𝟙 _, Quiver.Hom.op fun i ↦ match i with | 0 => 𝟙 _)

/-- The edge in two directions, in the edge read in two directions. -/
def edgeCorep : Local.corep (Local.Index.mk 1 edgeIndex) ⟶
    forgetLast ⋙ Local.corep (DimensionOne.Index.mk 1 1) :=
  elementMap (F := forgetLast ⋙ Local.corep (DimensionOne.Index.mk 1 1))
    (d := Local.Index.mk 1 edgeIndex) edgeRead

/-- Zero indices being terminal, an edge in two directions is an edge in one read in two. -/
instance : IsIso edgeCorep :=
  have : ∀ d, IsIso (edgeCorep.app d) := fun d ↦
    have : ∀ l, IsIso ((edgeCorep.app d).app l) := fun l ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun f g h ↦ Prod.ext ?_ (Quiver.Hom.unop_inj
        (funext fun i ↦ ?_)), fun p ↦ ⟨Prod.mkHom p.1 (Quiver.Hom.op fun i ↦ match i with
          | 0 => p.2.unop 0
          | 1 => SimplexCategory.const (d.2.unop 1) ⦋0⦌ 0), Prod.ext (Category.id_comp p.1)
            (Quiver.Hom.unop_inj (funext fun i ↦ ?_))⟩⟩
      · exact (Category.id_comp f.1).symm.trans ((congrArg Prod.fst h).trans (Category.id_comp g.1))
      · match i with
        | 0 =>
          exact (Category.comp_id (f.2.unop 0)).symm.trans
            ((congrArg (fun t : DimensionOne.Index.mk 1 1 ⟶ forgetLast.obj d ↦ t.2.unop 0) h).trans
              (Category.comp_id (g.2.unop 0)))
        | 1 => exact SimplexCategory.isTerminalZero.hom_ext _ _
      · match i with
        | 0 => exact Category.comp_id (p.2.unop 0)
    NatIso.isIso_of_isIso_app _
  NatIso.isIso_of_isIso_app _

/-- The vertices of the right short edge. -/
def edgeVertices : ∀ i : Fin 2, Fin ((edgeIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1) :=
  fun i ↦ match i with
  | 0 => OrderEmbedding.ofStrictMono (β := Fin 4) (![2, 3] : Fin 2 → Fin 4) fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)
  | 1 => OrderEmbedding.ofStrictMono (β := Fin 3) (![1] : Fin 1 → Fin 3) fun i j hij ↦
      absurd hij (by rw [Subsingleton.elim (α := Fin 1) i j]; exact lt_irrefl _)

/-- The faces of the edge lie in the sides. -/
theorem embFace_edgeVertices_mem (G : Local.Face 1 edgeIndex) :
    Local.embFace edgeVertices (Function.Embedding.refl (Fin 1)) G ∈ cornerSides := by
  refine cornerSides.lower (Local.embFace_mono _ _ (Local.le_topFace G)) ?_
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact (by decide : ({2, 3} : Finset (Fin 4)) ⊆ {1, 2, 3})
  · exact (by decide : ({1} : Finset (Fin 3)) ⊆ {0, 1})
  · exact Local.embFace_mem_avoiding_one _ _ (Finset.mem_singleton_self _) fun y ↦
      (by decide : ∀ y : Fin 1, (![1] : Fin 1 → Fin 3) y ≠ 0) y
  · exact Local.embFace_mem_avoiding_zero _ _ (Finset.mem_insert_self _ _) fun y ↦
      (by decide : ∀ y : Fin 2, (![2, 3] : Fin 2 → Fin 4) y ≠ 1) y
  · exact Local.embFace_mem_avoiding_zero _ _ (Finset.mem_insert_self _ _) fun y ↦
      (by decide : ∀ y : Fin 2, (![2, 3] : Fin 2 → Fin 4) y ≠ 1) y

/-- The edge, as a face of the sides. -/
def cornerEdgeFace : Local.corep (Local.Index.mk 1 edgeIndex) ⟶ (part cornerSides).toDiagram :=
  Local.Sub.lift (Local.faceMap edgeVertices (Function.Embedding.refl (Fin 1))) _ fun {d _} z ↦
    (congrArg (· ∈ cornerSides)
      (Local.face_faceHom_comp (d := d) edgeVertices _ z)).mpr (embFace_edgeVertices_mem _)

/-- The edge in the sides is the face. -/
theorem cornerEdgeFace_ι : cornerEdgeFace ≫ (part cornerSides).ι =
    Local.faceMap edgeVertices (Function.Embedding.refl (Fin 1)) :=
  rfl

/-- **The right short edge of the sides.** -/
def cornerEdge : forgetLast ⋙ Local.corep (DimensionOne.Index.mk 1 1) ⟶
    (part cornerSides).toDiagram :=
  inv edgeCorep ≫ cornerEdgeFace

/-- The edge is the face with vertices two and three. -/
theorem edgeCorep_cornerEdge : edgeCorep ≫ cornerEdge = cornerEdgeFace :=
  IsIso.hom_inv_id_assoc _ _

/-- The faces of the edge with at most one vertex. -/
def oneVertex : LowerSet (DimensionOne.Face 1 1) where
  carrier := {G | G.1.card ≤ 1}
  lower' _ _ hle h := (Finset.card_le_card hle.1).trans h

/-- The faces with one vertex miss an end. -/
theorem oneVertex_le : oneVertex ≤ DimensionOne.hullBoundary 1 1 := fun _ hG e ↦
  absurd (Finset.one_lt_card.2 ⟨0, e.1, 1, e.2.1, by decide⟩) (not_lt.2 hG)

/-- An end has one vertex. -/
theorem face_endArrow_comp_mem (i : Fin 2) {d : DimensionOne.Index}
    (u : DimensionOne.Index.mk 1 0 ⟶ d) :
    DimensionOne.face (DimensionOne.endArrow i ≫ u) ∈ oneVertex :=
  Finset.card_le_one.2 fun x hx y hy ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    exact congrArg i.succAbove (Subsingleton.elim (α := Fin 1) _ _)

/-- The two ends land in the faces with one vertex. -/
theorem pairingEnds_mem {d : DimensionOne.Index} {l : SimplexCategoryᵒᵖ}
    (z : ((Local.corep (DimensionOne.Index.mk 1 0) ⨿
      Local.corep (DimensionOne.Index.mk 1 0)).obj d).obj l) :
    (DimensionOne.part oneVertex).Mem ((DimensionOne.pairingEnds.app d).app l z) := by
  refine DimensionOne.Cells.mem_of_coprod (Local.Sub.preimage DimensionOne.pairingEnds
    (DimensionOne.part oneVertex)) (fun v ↦ ?_) (fun v ↦ ?_) z <;>
  [have e := coprod.inl_desc (Local.corepMap (DimensionOne.endArrow 1))
      (Local.corepMap (DimensionOne.endArrow 0));
    have e := coprod.inr_desc (Local.corepMap (DimensionOne.endArrow 1))
      (Local.corepMap (DimensionOne.endArrow 0))] <;>
  exact Eq.mpr (congrArg (DimensionOne.part oneVertex).Mem (ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app e _) _) v))
    (face_endArrow_comp_mem _ _)

/-- The two ends are the faces with one vertex. -/
theorem isIso_lift_pairingEnds :
    IsIso (Local.Sub.lift DimensionOne.pairingEnds (DimensionOne.part oneVertex)
      fun z ↦ pairingEnds_mem z) := by
  refine Local.Sub.isIso_lift _ _ _ (fun {d l} ↦ ?_) fun {d l} z hz ↦ ?_
  · exact (mono_iff_injective _).1 inferInstance
  have hval : ∀ a b, DimensionOne.vertexMap z a = DimensionOne.vertexMap z b := fun a b ↦
    Finset.card_le_one.1 hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)) _
      (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, j.succAbove (0 : Fin 1) = DimensionOne.vertexMap z 0 :=
    (by decide : ∀ c : Fin 2, ∃ j : Fin 2, j.succAbove (0 : Fin 1) = c) _
  let v : DimensionOne.Index.mk 1 0 ⟶ d :=
    (z.1, Quiver.Hom.op fun i ↦ SimplexCategory.const (d.2.unop i) ⦋0⦌ 0)
  have hv : DimensionOne.endArrow j ≫ v = z := by
    refine Prod.ext (Category.id_comp z.1) (Quiver.Hom.unop_inj (funext fun i ↦
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a ↦ ?_))))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hj.trans (hval 0 a)
  have h : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases h with rfl | rfl
  · exact ⟨((coprod.inr : Local.corep (DimensionOne.Index.mk 1 0) ⟶ _).app d).app l v,
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (coprod.inr_desc (Local.corepMap (DimensionOne.endArrow 1))
          (Local.corepMap (DimensionOne.endArrow 0))) d) l) v).trans hv⟩
  · exact ⟨((coprod.inl : Local.corep (DimensionOne.Index.mk 1 0) ⟶ _).app d).app l v,
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (coprod.inl_desc (Local.corepMap (DimensionOne.endArrow 1))
          (Local.corepMap (DimensionOne.endArrow 0))) d) l) v).trans hv⟩

/-- The boundary of the edge: its two ends and its maps without label. -/
abbrev edgeBoundary : Local.Sub (Local.corep (DimensionOne.Index.mk 1 1)) :=
  DimensionOne.part (DimensionOne.hullBoundary 1 1)

/-- The two ends in the boundary of the edge. -/
def endsToBoundary : Local.corep (DimensionOne.Index.mk 1 0) ⨿
    Local.corep (DimensionOne.Index.mk 1 0) ⟶ edgeBoundary.toDiagram :=
  Local.Sub.lift DimensionOne.pairingEnds _ fun z ↦ oneVertex_le (pairingEnds_mem z)

/-- The ends lie in the edge as the ends of a pairing. -/
theorem endsToBoundary_ι : endsToBoundary ≫ edgeBoundary.ι = DimensionOne.pairingEnds :=
  Local.Sub.lift_ι DimensionOne.pairingEnds edgeBoundary
    fun z ↦ oneVertex_le (pairingEnds_mem z)

/-- The two ends are added to the faces with one vertex. -/
theorem endsToBoundary_eq : endsToBoundary =
    Local.Sub.lift DimensionOne.pairingEnds (DimensionOne.part oneVertex)
        (fun z ↦ pairingEnds_mem z) ≫
      Local.Sub.homOfLE (DimensionOne.part_mono oneVertex_le) :=
  (cancel_mono edgeBoundary.ι).1 ((endsToBoundary_ι).trans rfl)

/-- Adding the maps without label to the two ends is local. -/
theorem isLocal_endsToBoundary : Local.IsLocal endsToBoundary := by
  have hcard : ∀ A : Finset (Fin 2), A.card ≤ 1 ↔ A ≠ Finset.univ := by decide
  have h : Local.IsLocal (Local.Sub.homOfLE
      (DimensionOne.part_mono oneVertex_le)) := by
    refine DimensionOne.isLocal_part_attach (OrderIso.refl (Fin 2)).toOrderEmbedding
      (⟨Fin.elim0, fun i ↦ i.elim0⟩ : Fin 0 ↪ Fin 1) oneVertex_le (fun e ↦ ?_)
      (fun G hG ↦ ?_) ?_
    · exact absurd (e.2.2.ge (Finset.mem_univ (0 : Fin 1))) (by simp [DimensionOne.embFace])
    · refine (em (G ∈ oneVertex)).imp id fun h ↦ ⟨fun x _ ↦
        Finset.mem_map.2 ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩
      have hu : G.1 = Finset.univ := not_not.1 fun hne ↦ h ((hcard _).2 hne)
      intro β hβ
      refine absurd ⟨hu ▸ Finset.mem_univ _, hu ▸ Finset.mem_univ _, ?_⟩ hG
      exact Finset.eq_univ_of_forall fun γ ↦ Subsingleton.elim β γ ▸ hβ
    · rw [show DimensionOne.pullFaces _ _ oneVertex = DimensionOne.boundary 0 1 from
        SetLike.ext fun G ↦ ?_]
      · exact DimensionOne.isLocal_boundary (by decide) 1
      refine (iff_of_eq (congrArg (· ≤ 1) (Finset.card_map _))).trans ((hcard G.1).trans ?_)
      exact not_congr ⟨fun e ↦ Prod.ext e (Finset.eq_univ_of_forall fun β ↦ β.elim0),
        congrArg Prod.fst⟩
  have := isIso_lift_pairingEnds
  rw [endsToBoundary_eq]
  exact (Local.isLocal_of_isIso _).comp h

/-- **Complete targets see the boundary of the edge as its two ends.** -/
theorem isWeakEquivalence_precomp_endsToBoundary {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp
      (Functor.whiskerLeft forgetLast endsToBoundary) (Local.model C)) :=
  isWeakEquivalence_precomp_forgetLast isLocal_endsToBoundary hC

/-- A face of the edge is in the left part when it is in the boundary. -/
theorem embFace_mem_cornerLeft_iff (G : Local.Face 1 edgeIndex) (h₁ : (G.1 1).Nonempty) :
    Local.embFace edgeVertices (Function.Embedding.refl (Fin 1)) G ∈ cornerLeft ↔
      ((G.1 0, G.2) : DimensionOne.Face 1 1) ∈ DimensionOne.hullBoundary 1 1 := by
  have hy : (0 : Fin 1) ∈ G.1 1 := by
    obtain ⟨y, hy⟩ := h₁
    rwa [Subsingleton.elim (α := Fin 1) (0 : Fin 1) y]
  have hL : G.2 = Finset.univ ↔ 0 ∈ G.2 := ⟨fun e ↦ e ▸ Finset.mem_univ _,
    fun h ↦ Finset.eq_univ_of_forall fun β ↦ Subsingleton.elim 0 β ▸ h⟩
  refine Iff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨embFace_edgeVertices_mem G, h⟩⟩
    ((Local.embFace_mem_avoiding edgeVertices (G := G)
      (a' := ({0, 1} : Finset (Fin 2))) (b' := ({0} : Finset (Fin 1))) rfl rfl).trans
        (not_congr ?_))
  rw [hL, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.singleton_subset_iff]
  exact ⟨fun h ↦ ⟨h.2.1.1, h.2.1.2, h.1⟩, fun h ↦ ⟨h.2.2, ⟨h.1, h.2.1⟩, hy⟩⟩

/-- **The sides are the left part with the edge attached along its boundary.** -/
theorem exists_isPushout_cornerSides :
    ∃ w : forgetLast ⋙ edgeBoundary.toDiagram ⟶ (part cornerLeft).toDiagram,
      IsPushout w (Functor.whiskerLeft forgetLast edgeBoundary.ι)
        (Local.Sub.homOfLE (part_mono cornerLeft_le)) cornerEdge := by
  let φ := inv edgeCorep ≫ Local.faceMap edgeVertices (Function.Embedding.refl (Fin 1))
  have hpt : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
      (z : DimensionOne.Index.mk 1 1 ⟶ forgetLast.obj d),
      ∃ g : Local.Index.mk 1 edgeIndex ⟶ d, edgeRead ≫ forgetLast.map g = z ∧
        (φ.app d).app l z = Local.faceHom edgeVertices (Function.Embedding.refl (Fin 1)) ≫ g := by
    intro d l z
    refine ⟨((inv edgeCorep).app d).app l z, ?_, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (IsIso.inv_hom_id edgeCorep) d) l) z
  have hφ : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
      (z : ((forgetLast ⋙ Local.corep (DimensionOne.Index.mk 1 1)).obj d).obj l),
      (part cornerSides).Mem ((φ.app d).app l z) := by
    intro d l z
    obtain ⟨g, -, e⟩ := hpt (l := l) z
    exact (congrArg (· ∈ cornerSides) ((congrArg (Local.face (d := d)) e).trans
      (Local.face_faceHom_comp (d := d) edgeVertices _ g))).mpr (embFace_edgeVertices_mem _)
  have hpre : ∀ {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
      (z : DimensionOne.Index.mk 1 1 ⟶ forgetLast.obj d),
      (part cornerLeft).Mem ((φ.app d).app l z) ↔
        DimensionOne.face z ∈ DimensionOne.hullBoundary 1 1 := by
    intro d l z
    obtain ⟨g, hg, e⟩ := hpt (l := l) z
    subst hg
    exact (iff_of_eq (congrArg (· ∈ cornerLeft) ((congrArg (Local.face (d := d)) e).trans
      (Local.face_faceHom_comp (d := d) edgeVertices _ g)))).trans
        (embFace_mem_cornerLeft_iff _ (Local.face_nonempty (d := d) g 1))
  have sq := Local.Sub.isPushout_attach φ (part_mono cornerLeft_le) hφ
    (fun {d l} z hz ↦ ?_) (fun {d l} y y' _ _ e ↦ ?_)
  · let k : forgetLast ⋙ edgeBoundary.toDiagram ⟶
        (Local.Sub.preimage φ (part cornerLeft)).toDiagram :=
      Local.Sub.lift (Functor.whiskerLeft forgetLast edgeBoundary.ι) _ fun {d l} z ↦
        (hpre z.1).2 z.2
    have : IsIso k := Local.Sub.isIso_lift _ _ _ (fun {d l} ↦ Subtype.val_injective)
      fun {d l} z hz ↦ ⟨⟨z, (hpre z).1 hz⟩, rfl⟩
    have hk : k ≫ (Local.Sub.preimage φ (part cornerLeft)).ι =
        Functor.whiskerLeft forgetLast edgeBoundary.ι := Local.Sub.lift_ι _ _ _
    refine ⟨k ≫ Local.Sub.lift ((Local.Sub.preimage φ (part cornerLeft)).ι ≫ φ) _ fun z ↦ z.2,
      sq.of_iso (asIso k).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_⟩
    · simp
    · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp]
      exact hk
    · simp
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      exact (cancel_mono (part cornerSides).ι).1 (by
        rw [Local.Sub.lift_ι, cornerEdge, Category.assoc]
        exact congrArg (inv edgeCorep ≫ ·) cornerEdgeFace_ι.symm)
  · by_cases h : (part cornerLeft).Mem z
    · exact Or.inl h
    refine Or.inr ?_
    have hz' := hz
    obtain ⟨⟨⟨⟨ha, hb⟩, hcut⟩, -⟩, hlong⟩ := hz'
    obtain ⟨hl, h0, h1⟩ := not_not.1 fun e ↦ h ⟨hz, e⟩
    have h2 : (2 : Fin 4) ∈ (Local.face (d := d) z).1 0 := h0 (Finset.mem_insert_self _ _)
    have h3 : (3 : Fin 4) ∈ (Local.face (d := d) z).1 0 :=
      h0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hle : Local.face (d := d) z ≤ Local.embFace edgeVertices (Function.Embedding.refl (Fin 1))
        (Local.topFace 1 edgeIndex) := by
      refine ⟨fun i x hx ↦ ?_, fun β _ ↦ Finset.mem_map.2 ⟨β, Finset.mem_univ _, rfl⟩⟩
      match i, x, hx with
      | 0, x, hx =>
        rcases (by decide : ∀ y : Fin 4, y ∈ ({1, 2, 3} : Finset (Fin 4)) → y = 1 ∨ y = 2 ∨ y = 3)
          x (ha hx) with rfl | rfl | rfl
        · exact absurd ⟨hl, Finset.insert_subset hx (Finset.singleton_subset_iff.2 h3), h1⟩ hlong
        · exact Finset.mem_map.2 ⟨(0 : Fin 2), Finset.mem_univ _, rfl⟩
        · exact Finset.mem_map.2 ⟨(1 : Fin 2), Finset.mem_univ _, rfl⟩
      | 1, x, hx =>
        rcases (by decide : ∀ y : Fin 3, y ∈ ({0, 1} : Finset (Fin 3)) → y = 0 ∨ y = 1)
          x (hb hx) with rfl | rfl
        · exact absurd ⟨hl, Finset.singleton_subset_iff.2 h2, Finset.singleton_subset_iff.2 hx⟩
            hcut
        · exact Finset.mem_map.2 ⟨(0 : Fin 1), Finset.mem_univ _, rfl⟩
    obtain ⟨g, hg⟩ := Local.exists_faceHom_comp (d := d) edgeVertices
      (Function.Embedding.refl (Fin 1)) (f := z) hle
    refine ⟨(edgeCorep.app d).app l g, Eq.trans ?_ hg⟩
    exact congrArg (((Local.faceMap edgeVertices (Function.Embedding.refl (Fin 1))).app d).app l)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
        (IsIso.hom_inv_id edgeCorep) d) l) g)
  · have hinj : Function.Injective (((inv edgeCorep).app d).app l) :=
      (mono_iff_injective _).1 inferInstance
    exact hinj (Local.faceHom_comp_injective (d := d) edgeVertices _ e)

end CobordismLow.Slices

import Canon.HigherFusion.Ribbon.Proofs.ArrowModel
import Canon.HigherFusion.Ribbon.Proofs.EndedLevels
import Canon.HigherFusion.Ribbon.Proofs.EndedLift

/-!
# The two faces of tangles between two configurations

The two intervals of heights of the standard grid give the two faces of the model of the level `1`
of the column.  Motions of either face lift to motions of a family with the same other face, up to
edges with degenerate faces.

## Main definitions

* `HigherFusion.Ribbon.endedFace j`: the face at the end `j`.

## Main results

* `HigherFusion.Ribbon.liftsEdges_endedFace`: edges at one face lift.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat SSet

noncomputable section

namespace HigherFusion.Ribbon

/-- The selection of one end interval. -/
abbrev endSelection (j : Fin 2) : Fin (⦋0⦌.len + 1) →o Fin 2 :=
  OrderHom.const _ j

/-- The face at the end `j` of the model of the level `1`. -/
def endedFace (j : Fin 2) :
    (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) ⟶ (endedModel ⦋0⦌ (endSelection j) : SSet.{0}) :=
  endedModelMap (n := ⦋1⦌) OrderHom.id (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)

/-- The face is the selection of the interval. -/
theorem endedFace_ι (j : Fin 2) :
    (endedModel ⦋1⦌ OrderHom.id).ι ≫
        (tangleColumn ⦋1⦌ ⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
      endedFace j ≫ (endedModel ⦋0⦌ (endSelection j)).ι :=
  endedModelMap_ι (n := ⦋1⦌) OrderHom.id _

/-- The face read at the standard level. -/
theorem endedFace_app_val (j : Fin 2) {L : SimplexCategoryᵒᵖ}
    (σ : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}).obj L) :
    ((endedFace j).app L σ).1 =
      (OrientedTangSimplex.reindex endedBack σ.1).reindex (endedSelect (endSelection j)) := by
  refine (show ((endedFace j).app L σ).1 = OrientedTangSimplex.reindex
    (heightSelect ⦋1⦌ ⦋1⦌ (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) σ.1 from rfl).trans ?_
  refine Eq.trans ?_ (OrientedTangSimplex.reindex_comp endedBack
    (endedSelect (endSelection j)) σ.1).symm
  refine congrArg (fun f => OrientedTangSimplex.reindex f σ.1) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The selection of an end keeps the frames. -/
theorem keepsFrame_endedSelect (j : Fin 2) :
    KeepsFrame (k := fun _ => 1) (endedSelect (endSelection j)) := fun i => by
  fin_cases i <;> exact ⟨rfl, rfl⟩

/-- A face of a family at rest at the standard level, as a simplex of the model. -/
theorem endedFace_app_reindex (j : Fin 2) {L : SimplexCategoryᵒᵖ}
    {σ : OrientedTangSimplex (fun _ => 1) L.unop.len}
    (hσ : σ ∈ (restedIntervals endedLevel endedGrid).obj L) :
    ((endedFace j).app L ⟨σ.reindex (endedSelect (n := ⦋1⦌) OrderHom.id),
      reindex_endedSelect_mem _ hσ⟩).1 = σ.reindex (endedSelect (endSelection j)) := by
  refine (endedFace_app_val j _).trans ?_
  show ((σ.reindex (endedSelect (n := ⦋1⦌) OrderHom.id)).reindex endedBack).reindex
    (endedSelect (endSelection j)) = _
  rw [OrientedTangSimplex.reindex_comp, OrientedTangSimplex.reindex_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- An edge at rest at the standard level between two vertices, as an edge of the model. -/
theorem exists_edge_endedModel {ε : OrientedTangSimplex (fun _ => 1) 1}
    (hε : ε ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋1⦌))
    (a a' : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋0⦌)
    (h₀ : (ε.spatial fun _ : Fin 1 => 0).reindex (endedSelect (n := ⦋1⦌) OrderHom.id) = a.1)
    (h₁ : (ε.spatial fun _ : Fin 1 => 1).reindex (endedSelect (n := ⦋1⦌) OrderHom.id) = a'.1) :
    ∃ e : Edge a a', e.edge.1 = ε.reindex (endedSelect (n := ⦋1⦌) OrderHom.id) := by
  refine ⟨Edge.mk ⟨_, reindex_endedSelect_mem _ hε⟩ (Subtype.ext ?_) (Subtype.ext ?_), rfl⟩
  · refine Eq.trans ?_ h₀
    show OrientedTangSimplex.spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom
      (OrientedTangSimplex.reindex _ ε) = _
    rw [OrientedTangSimplex.spatial_reindex]
    exact congrArg (fun f : Fin 1 → Fin 2 => OrientedTangSimplex.reindex _ (ε.spatial f))
      (funext fun i => by fin_cases i; rfl)
  · refine Eq.trans ?_ h₁
    show OrientedTangSimplex.spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom
      (OrientedTangSimplex.reindex _ ε) = _
    rw [OrientedTangSimplex.spatial_reindex]
    exact congrArg (fun f : Fin 1 → Fin 2 => OrientedTangSimplex.reindex _ (ε.spatial f))
      (funext fun i => by fin_cases i; rfl)

/-- A degenerate edge. -/
theorem id_edge_val {n : SimplexCategory} {g : Fin (n.len + 1) →o Fin 2}
    (x : (endedModel n g : SSet.{0}) _⦋0⦌) :
    (Edge.id x).edge.1 = OrientedTangSimplex.spatial (fun _ : Fin 2 => 0) x.1 := by
  rw [Edge.id_edge]
  exact congrArg (fun f : Fin 2 → Fin 1 => OrientedTangSimplex.spatial f x.1)
    (funext fun i => Subsingleton.elim (α := Fin 1) _ _)

/-- A vertex at rest is joined by edges with degenerate faces to a canonical one that rests next
to both ends. -/
theorem exists_fibreJoined_canonical (j i : Fin 2)
    (a : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋0⦌) :
    ∃ a₁ : OrientedTangSimplex (fun _ => 1) 0,
      ∃ ha₁ : a₁ ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌),
        (∀ x ∈ a₁.M, IsCanonicalRows (tangleRows a₁ x)) ∧ (∀ l, IsRestedOn a₁ (endBand l)) ∧
        FibreJoined (endedFace j) (endedFace i) a
          ⟨a₁.reindex (endedSelect (n := ⦋1⦌) OrderHom.id), reindex_endedSelect_mem _ ha₁⟩ := by
  obtain ⟨a₁, e₁, e₂, ha₁, hc, hb, he₁, he₂, h₁₀, h₁₂, h₂₁, hdeg⟩ :=
    exists_edge_canonical (reindex_endedBack_mem a.2)
  refine ⟨a₁, ha₁, hc, hb, ?_⟩
  let mid : OrientedTangSimplex (fun _ => 1) 0 := e₁.spatial fun _ : Fin 1 => 1
  have hmid : mid ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋0⦌) :=
    (restedIntervals endedLevel endedGrid).map
      (SimplexCategory.mkHom (OrderHom.const (Fin 1) (1 : Fin 2))).op he₁
  let m : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋0⦌ :=
    ⟨mid.reindex (endedSelect (n := ⦋1⦌) OrderHom.id), reindex_endedSelect_mem _ hmid⟩
  obtain ⟨u, hu⟩ := exists_edge_endedModel he₁ a m (by rw [h₁₀]; exact reindex_endedBack a.1) rfl
  obtain ⟨w, hw⟩ := exists_edge_endedModel he₂ m
    ⟨a₁.reindex (endedSelect (n := ⦋1⦌) OrderHom.id), reindex_endedSelect_mem _ ha₁⟩
    (by rw [← h₁₂]) (by rw [h₂₁])
  have hcst : ∀ l i i', endedSelect (endSelection l) (2 : Fin 3) i =
      endedSelect (endSelection l) (2 : Fin 3) i' := fun _ _ _ => rfl
  have hface : ∀ l, ((endedFace l).app _ m).1 =
      OrientedTangSimplex.reindex (endedSelect (endSelection l))
        (OrientedTangSimplex.reindex endedBack a.1) := fun l => by
    refine (endedFace_app_reindex l (L := op ⦋0⦌) hmid).trans ?_
    show (e₁.spatial _).reindex _ = _
    rw [← OrientedTangSimplex.spatial_reindex, (hdeg _ _ (hcst l)).1,
      ← OrientedTangSimplex.spatial_comp]
    exact (congrArg (fun f : Fin 1 → Fin 1 => OrientedTangSimplex.spatial f _)
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans
        (OrientedTangSimplex.spatial_id _)
  have hstep : ∀ l, (endedFace l).app _ u.edge = (Edge.id ((endedFace l).app _ a)).edge ∧
      (endedFace l).app _ w.edge = (Edge.id ((endedFace l).app _ m)).edge := fun l => by
    constructor <;> refine Subtype.ext ?_
    · rw [id_edge_val, endedFace_app_val, endedFace_app_val, hu]
      refine Eq.trans ?_ (hdeg _ _ (hcst l)).1
      rw [OrientedTangSimplex.reindex_comp, OrientedTangSimplex.reindex_comp]
      congr 1
      funext i
      fin_cases i <;> rfl
    · rw [id_edge_val, hface, endedFace_app_val, hw]
      refine Eq.trans ?_ (hdeg _ _ (hcst l)).2
      rw [OrientedTangSimplex.reindex_comp, OrientedTangSimplex.reindex_comp]
      congr 1
      funext i
      fin_cases i <;> rfl
  exact .trans _ m _ (.rel _ _ ⟨u, (hstep j).1, (hstep i).1⟩)
    (.rel _ _ ⟨w, (hstep j).2, (hstep i).2⟩)

/-- **Edges at one end lift.** -/
theorem liftsEdges_endedFace {j i : Fin 2} (hij : i ≠ j) :
    LiftsEdges (endedFace j) (endedFace i) := by
  intro a x
  obtain ⟨a₁, ha₁, hc, hb, hjoin⟩ := exists_fibreJoined_canonical j i a
  set b₁ : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋0⦌ :=
    ⟨a₁.reindex (endedSelect (n := ⦋1⦌) OrderHom.id), reindex_endedSelect_mem _ ha₁⟩
  have hends : ∀ {p q : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋0⦌},
      FibreJoined (endedFace j) (endedFace i) p q →
        (endedFace j).app _ q = (endedFace j).app _ p ∧
          (endedFace i).app _ q = (endedFace i).app _ p := by
    intro p q h
    induction h with
    | rel p q h =>
      obtain ⟨ε, h₁, h₂⟩ := h
      refine ⟨?_, ?_⟩
      · have := (ε.map (endedFace j)).tgt_eq
        rw [Edge.map_edge, h₁] at this
        exact this.symm.trans (Edge.id _).tgt_eq
      · have := (ε.map (endedFace i)).tgt_eq
        rw [Edge.map_edge, h₂] at this
        exact this.symm.trans (Edge.id _).tgt_eq
    | refl p => exact ⟨rfl, rfl⟩
    | symm p q _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans p q r _ _ ih ih' => exact ⟨ih'.1.trans ih.1, ih'.2.trans ih.2⟩
  obtain ⟨hbj, hbi⟩ := hends hjoin
  have hsel : ∀ c, endedSelect (endSelection j) (2 : Fin 3) c = j := fun _ => rfl
  have hfree : ∀ c, endedSelect (endSelection i) (2 : Fin 3) c ≠ j := fun _ => hij
  -- the lift of an edge of the face that has the face of `a` at `b`
  have lift : ∀ {p q : (endedModel ⦋0⦌ (endSelection j) : SSet.{0}) _⦋0⦌} (g : Edge p q)
      (b : Fin 2), (b = 0 ∧ p = (endedFace j).app _ a ∨ b = 1 ∧ q = (endedFace j).app _ a) →
      ∃ (ε : OrientedTangSimplex (fun _ => 1) 1)
        (hε : ε ∈ (restedIntervals endedLevel endedGrid).obj (op ⦋1⦌)),
        ε.spatial (fun _ : Fin 1 => b) = a₁ ∧
          (endedFace j).app _ ⟨ε.reindex (endedSelect (n := ⦋1⦌) OrderHom.id),
            reindex_endedSelect_mem _ hε⟩ = g.edge ∧
          (endedFace i).app _ ⟨ε.reindex (endedSelect (n := ⦋1⦌) OrderHom.id),
            reindex_endedSelect_mem _ hε⟩ = (Edge.id ((endedFace i).app _ a)).edge := by
    intro p q g b hb'
    obtain ⟨hgI, hgr⟩ := g.edge.2
    have hend : OrientedTangSimplex.spatial (fun _ : Fin 1 => b) g.edge.1 =
        a₁.reindex (endedSelect (endSelection j)) := by
      rw [← endedFace_app_reindex j (L := op ⦋0⦌) ha₁, hbj]
      rcases hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine Eq.trans ?_ (congrArg Subtype.val g.src_eq)
        exact congrArg (fun f : Fin 1 → Fin 2 => OrientedTangSimplex.spatial f g.edge.1)
          (funext fun c => by fin_cases c; rfl)
      · refine Eq.trans ?_ (congrArg Subtype.val g.tgt_eq)
        exact congrArg (fun f : Fin 1 → Fin 2 => OrientedTangSimplex.spatial f g.edge.1)
          (funext fun c => by fin_cases c; rfl)
    obtain ⟨ε, hε, -, hεb, hεj, hεi⟩ := exists_edge_lift ha₁ hc (hb j)
      (keepsFrame_endedSelect j) hsel (γ := g.edge.1) hgI (hgr 0) b hend
    refine ⟨ε, hε, hεb, Subtype.ext ((endedFace_app_reindex j hε).trans hεj), Subtype.ext ?_⟩
    refine (endedFace_app_reindex i hε).trans ((hεi _ _ hfree).trans ?_)
    rw [id_edge_val, ← hbi, endedFace_app_reindex i (L := op ⦋0⦌) ha₁,
      OrientedTangSimplex.spatial_reindex]
  refine ⟨fun g => ?_, fun g => ?_⟩
  · obtain ⟨ε, hε, hε₀, hj', hi'⟩ := lift g 0 (.inl ⟨rfl, rfl⟩)
    let a₂ : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋0⦌ :=
      ⟨(ε.spatial fun _ : Fin 1 => 1).reindex (endedSelect (n := ⦋1⦌) OrderHom.id),
        reindex_endedSelect_mem _ ((restedIntervals endedLevel endedGrid).map
          (SimplexCategory.mkHom (OrderHom.const (Fin 1) (1 : Fin 2))).op hε)⟩
    obtain ⟨u, hu⟩ := exists_edge_endedModel hε b₁ a₂ (by rw [hε₀]) rfl
    have hue : u.edge = (⟨ε.reindex (endedSelect (n := ⦋1⦌) OrderHom.id),
        reindex_endedSelect_mem _ hε⟩ : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋1⦌) :=
      Subtype.ext hu
    exact ⟨b₁, a₂, hjoin, u, (congrArg ((endedFace j).app _) hue).trans hj',
      (congrArg ((endedFace i).app _) hue).trans hi'⟩
  · obtain ⟨ε, hε, hε₁, hj', hi'⟩ := lift g 1 (.inr ⟨rfl, rfl⟩)
    let a₂ : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋0⦌ :=
      ⟨(ε.spatial fun _ : Fin 1 => 0).reindex (endedSelect (n := ⦋1⦌) OrderHom.id),
        reindex_endedSelect_mem _ ((restedIntervals endedLevel endedGrid).map
          (SimplexCategory.mkHom (OrderHom.const (Fin 1) (0 : Fin 2))).op hε)⟩
    obtain ⟨u, hu⟩ := exists_edge_endedModel hε a₂ b₁ rfl (by rw [hε₁])
    have hue : u.edge = (⟨ε.reindex (endedSelect (n := ⦋1⦌) OrderHom.id),
        reindex_endedSelect_mem _ hε⟩ : (endedModel ⦋1⦌ OrderHom.id : SSet.{0}) _⦋1⦌) :=
      Subtype.ext hu
    exact ⟨b₁, a₂, hjoin, u, (congrArg ((endedFace j).app _) hue).trans hj',
      (congrArg ((endedFace i).app _) hue).trans hi'⟩

end HigherFusion.Ribbon

end

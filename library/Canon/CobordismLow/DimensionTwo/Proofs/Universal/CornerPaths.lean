import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerFillers
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.EdgePaths

/-!
# Paths of boundaries of the corner

The values at one face form a map out of the space of maps out of a part.  The right short edge is
attached to the left sides along its ends, up to a local map, and the long edge is forced.  So a
path of pinned right edges which keeps the pins of the vertices is, up to its arrow, the path of
right edges of a path of maps out of the boundary of the corner over fixed left sides.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.valueMap`: the value at a face as a map of spaces, with
  `valueMap_app`, `precomp_valueMap`, `valueMap_fst`, `valueMap_snd`.
* `CobordismLow.DimensionTwo.DualPart.rightLeft`: the part of the right short edge among the left
  sides, with `isPullback_rightSide` and `exists_path_of_rightSide`.
* `CobordismLow.DimensionTwo.DualPart.exists_path_cornerBoundary`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace)

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2}

/-- The value map at a face of part of the configuration. -/
noncomputable def valueMap {s : LowerSet (Local.Face 1 Local.pairIndex)} {a b : ℕ}
    (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ s) :
    mapSpace (Local.part s).toDiagram Z ⟶ ((diagramCells Z) _⦋a⦌) _⦋b⦌ :=
  mapSpace.precomp (Local.Sub.lift (Local.corepMap (pairFace α β)) (Local.part s) fun {d _} z =>
    s.lower (Local.face_comp_le (d' := d) (pairFace α β) z) h) Z ≫
    (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex a b)) Z).hom

/-- The value map takes the value. -/
theorem valueMap_app {s : LowerSet (Local.Face 1 Local.pairIndex)} {a b : ℕ}
    (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ s)
    (y : (mapSpace (Local.part s).toDiagram Z) _⦋0⦌) :
    (valueMap α β h).app (op ⦋0⦌) y = cellValue y α β h := by
  refine congrArg (fun t => (y.app _).app (op ⦋0⦌) (t, mapSpace.idSimplex (op ⦋0⦌)))
    (Subtype.ext ?_)
  exact Category.comp_id (pairFace α β)

/-- Value maps along inclusions of parts. -/
theorem precomp_valueMap {s t : LowerSet (Local.Face 1 Local.pairIndex)} (hst : s ≤ t) {a b : ℕ}
    (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ s) :
    mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono hst)) Z ≫ valueMap α β h =
      valueMap α β (hst h) := by
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex a b)) Z).hom)
      (Canon.mapSpace.precomp_comp _ _ Z).symm)

/-- Value maps at faces in the first direction. -/
theorem valueMap_fst {s : LowerSet (Local.Face 1 Local.pairIndex)} {a a' b : ℕ}
    (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ s)
    (h' : Local.face (d := Local.Index.mk 1 (cellIndex a' b)) (pairFace (θ ≫ α) β) ∈ s) :
    valueMap α β h ≫ ((diagramCells Z).map θ.op).app (op ⦋b⦌) = valueMap (θ ≫ α) β h' := by
  change (mapSpace.precomp _ Z ≫ (mapSpace.evalCorep _ Z).hom) ≫
    Z.map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((θ, 𝟙 ⦋b⦌) : ((⦋a'⦌, ⦋b⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌)))) = _
  rw [Category.assoc, ← Canon.mapSpace.precomp_corepMap, ← Category.assoc]
  refine (congrArg (· ≫ _) (Canon.mapSpace.precomp_comp _ _ Z).symm).trans ?_
  refine congrArg (fun m => mapSpace.precomp m Z ≫ _) ((cancel_mono (Local.part s).ι).1 ?_)
  exact (Local.corepMap_comp _ _).trans (congrArg Local.corepMap
    ((pairFace_comp α β θ (𝟙 ⦋b⦌)).trans (congrArg (pairFace _) (Category.id_comp β))))

/-- Value maps at faces in the second direction. -/
theorem valueMap_snd {s : LowerSet (Local.Face 1 Local.pairIndex)} {a b b' : ℕ}
    (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌) (θ : ⦋b'⦌ ⟶ ⦋b⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex a b)) (pairFace α β) ∈ s)
    (h' : Local.face (d := Local.Index.mk 1 (cellIndex a b')) (pairFace α (θ ≫ β)) ∈ s) :
    valueMap α β h ≫ ((diagramCells Z) _⦋a⦌).map θ.op = valueMap α (θ ≫ β) h' := by
  change (mapSpace.precomp _ Z ≫ (mapSpace.evalCorep _ Z).hom) ≫
    Z.map (Local.vertexIndex 1 ((cellIndexFunctor 1 2).map
      ((𝟙 ⦋a⦌, θ) : ((⦋a⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌)))) = _
  rw [Category.assoc, ← Canon.mapSpace.precomp_corepMap, ← Category.assoc]
  refine (congrArg (· ≫ _) (Canon.mapSpace.precomp_comp _ _ Z).symm).trans ?_
  refine congrArg (fun m => mapSpace.precomp m Z ≫ _) ((cancel_mono (Local.part s).ι).1 ?_)
  exact (Local.corepMap_comp _ _).trans (congrArg Local.corepMap
    ((pairFace_comp α β (𝟙 ⦋a⦌) θ).trans (congrArg (pairFace · _) (Category.id_comp α))))

/-- Value maps depend on the vertices alone. -/
theorem valueMap_congr {s : LowerSet (Local.Face 1 Local.pairIndex)} {a b : ℕ}
    {α α' : ⦋a⦌ ⟶ ⦋3⦌} {β β' : ⦋b⦌ ⟶ ⦋2⦌} (eα : α = α') (eβ : β = β') {h h'} :
    valueMap (Z := Z) (s := s) α β h = valueMap α' β' h' := by
  subst eα eβ
  rfl

/-- A path between two points over one point of the base, whose image under a weak equivalence of
Kan complexes is constant, has, among the paths over that image, the arrow of a path over that
point. -/
theorem exists_path_over {E B C : SSet.{0}} [SSet.KanComplex B] [SSet.KanComplex C] (q : E ⟶ B)
    [Fibration q] {r : B ⟶ C} [Fibration r] (hr : Canon.IsWeakEquivalence r) {p : E ⟶ C}
    (hp : q ≫ r = p)
    (e : (Δ[1] : SSet.{0}) ⟶ E) (b : B _⦋0⦌) (h : ∀ i, intervalVertex i ≫ e ≫ q = SSet.const b)
    (he : e ≫ p = SSet.const (r.app (op ⦋0⦌) b)) :
    ∃ f : (Δ[1] : SSet.{0}) ⟶ pullback p (SSet.const (X := Δ[0]) (r.app (op ⦋0⦌) b)),
      (∀ i, intervalVertex i ≫ f ≫ pullback.fst _ _ = intervalVertex i ≫ e) ∧
      f ≫ pullback.fst _ _ ≫ q = SSet.const b ∧
      pathArrow f = pathArrow (pullback.lift e (SSet.stdSimplex.isTerminalObj₀.from _)
        (by rw [he, SSet.comp_const])) := by
  subst hp
  have := Canon.kanComplex_point.{0}
  let Φ : pullback q (SSet.const (X := Δ[0]) b) ⟶
      pullback (q ≫ r) (SSet.const (X := Δ[0]) (r.app (op ⦋0⦌) b)) :=
    pullback.map _ _ _ _ (𝟙 _) (𝟙 _) r (by simp)
      (by rw [SSet.const_comp, Category.id_comp])
  have hΦ : Canon.IsWeakEquivalence Φ := Canon.IsWeakEquivalence.pullback_map _ _
    (.of_isIso _) (.of_isIso _) hr
  have := Canon.fibration_pullback_snd q (SSet.const (X := Δ[0]) b)
  have := Canon.fibration_pullback_snd (q ≫ r) (SSet.const (X := Δ[0]) (r.app (op ⦋0⦌) b))
  have hK : SSet.KanComplex (pullback q (SSet.const (X := Δ[0]) b) : SSet.{0}) :=
    isFibrant_of_fibration (pullback.snd q (SSet.const (X := Δ[0]) b))
  have hK' : SSet.KanComplex
      (pullback (q ≫ r) (SSet.const (X := Δ[0]) (r.app (op ⦋0⦌) b)) : SSet.{0}) :=
    isFibrant_of_fibration (pullback.snd (q ≫ r) (SSet.const (X := Δ[0]) (r.app (op ⦋0⦌) b)))
  let g : (Δ[1] : SSet.{0}) ⟶ pullback (q ≫ r) (SSet.const (X := Δ[0]) (r.app (op ⦋0⦌) b)) :=
    pullback.lift e (SSet.stdSimplex.isTerminalObj₀.from _) (by rw [he, SSet.comp_const])
  let z (i : Fin 2) : (pullback q (SSet.const (X := Δ[0]) b) : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv
    (pullback.lift (intervalVertex i ≫ e) (𝟙 _) (by rw [Category.assoc, h, Category.id_comp]))
  have hz : ∀ i, Φ.app (op ⦋0⦌) (z i) = pathEnd g i := fun i => by
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv
      (pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
    simp only [g, Φ, pullback.map, Category.assoc, pullback.lift_fst, Category.comp_id]
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := isSegalSpace_const _) (pathArrow g)
    (p := ⟨Φ.app (op ⦋0⦌) (z 0)⟩) (q := ⟨Φ.app (op ⦋0⦌) (z 1)⟩) (hz 0).symm (hz 1).symm
  obtain ⟨v, hv⟩ := (mapSpace.bijective_mapπ₀_map (constSpaceMap Φ) (fun _ => hK)
    (fun _ => hK') (fun _ => (Bridge.isWeakEquivalence_iff Φ).1 hΦ) (z 0) (z 1)).2 w
  obtain ⟨R, -, -, hR⟩ := exists_pathArrow_eq
    (K := (pullback q (SSet.const (X := Δ[0]) b) : SSet.{0})) ⟨z 0, z 1, v⟩
  have hRΦ : pathArrow (R ≫ Φ) = pathArrow g := by
    rw [← pathArrow_map, hR, ← hw]
    exact congrArg (fun c => (⟨Φ.app (op ⦋0⦌) (z 0), Φ.app (op ⦋0⦌) (z 1), c⟩ :
      HoArrow (constSimplicialSpace _))) hv
  have e₁ : Φ ≫ pullback.fst _ _ = pullback.fst q (SSet.const (X := Δ[0]) b) :=
    (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  refine ⟨R ≫ Φ, fun i => ?_, ?_, hRΦ⟩
  · have hg : ∀ i, intervalVertex i ≫ R ≫ Φ = intervalVertex i ≫ g := fun i => by
      refine (eq_const_yonedaEquiv _).trans (Eq.trans ?_ (eq_const_yonedaEquiv _).symm)
      fin_cases i
      exacts [congrArg (fun t => SSet.const t.src) hRΦ, congrArg (fun t => SSet.const t.tgt) hRΦ]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hg i)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))))
  · rw [Category.assoc, reassoc_of% e₁, pullback.condition, ← Category.assoc, SSet.comp_const]

/-- The vertices of the right short edge. -/
def rightVertices : ∀ i : Fin 2,
    Fin ((cellIndex 1 0 i).len + 1) ↪o Fin ((Local.pairIndex i).len + 1) := fun i => match i with
  | 0 => OrderEmbedding.ofStrictMono (β := Fin 4) (![2, 3] : Fin 2 → Fin 4)
      fun i j => by revert i j; decide
  | 1 => OrderEmbedding.ofStrictMono (β := Fin 3) (fun _ : Fin 1 => (1 : Fin 3))
      fun i j => by revert i j; decide

/-- The two ends of the right short edge. -/
def rightEnds : LowerSet (Local.Face 1 (cellIndex 1 0)) where
  carrier := {G | (∀ x ∈ G.1 0, x.val = 0) ∨ ∀ x ∈ G.1 0, x.val = 1}
  lower' _ _ hle h := h.imp (fun h x hx => h x (hle.1 0 hx)) fun h x hx => h x (hle.1 0 hx)

/-- The right short edge lies in the boundary of the corner. -/
theorem rightEdge_mem_cornerBoundary :
    Local.face (d := Local.Index.mk 1 (cellIndex 1 0)) (pairFace
      (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) ∈
        Local.cornerBoundary :=
  pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
    (Or.inl (Or.inl (by decide)))

/-- The right short edge lies among the sides. -/
theorem rightVertices_mem_cornerSides :
    Local.embFace rightVertices (Function.Embedding.refl (Fin 1))
      (Local.topFace 1 (cellIndex 1 0)) ∈ Local.cornerSides :=
  have e₀ : (Finset.univ : Finset (Fin 2)).map (rightVertices 0).toEmbedding =
      ({2, 3} : Finset (Fin 4)) := rfl
  have e₁ : (Finset.univ : Finset (Fin 1)).map (rightVertices 1).toEmbedding =
      ({1} : Finset (Fin 3)) := rfl
  ⟨⟨⟨⟨e₀.subset.trans (by decide : ({2, 3} : Finset (Fin 4)) ⊆ {1, 2, 3}),
      e₁.subset.trans (by decide : ({1} : Finset (Fin 3)) ⊆ {0, 1})⟩,
    fun h => (by decide : ¬ ({0} : Finset (Fin 3)) ⊆ {1}) (h.2.2.trans e₁.subset)⟩,
    fun h => (by decide : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {1}) (h.2.2.trans e₁.subset)⟩,
    fun h => (by decide : ¬ ({1, 3} : Finset (Fin 4)) ⊆ {2, 3}) (h.2.1.trans e₀.subset)⟩

/-- A face of the sides outside the left ones lies in the right short edge. -/
theorem le_rightVertices {G : Local.Face 1 Local.pairIndex} (hG : G ∈ Local.cornerSides)
    (hG' : G ∉ Local.cornerLeft) : G ≤ Local.embFace rightVertices (Function.Embedding.refl (Fin 1))
      (Local.topFace 1 (cellIndex 1 0)) := by
  obtain ⟨hl, h23, h1⟩ := not_not.1 fun h => hG' ⟨hG, h⟩
  obtain ⟨⟨⟨⟨hs, ht⟩, hc⟩, -⟩, h13⟩ := hG
  refine ⟨fun i x hx => ?_, fun γ _ => Finset.mem_map.2 ⟨γ, Finset.mem_univ _, rfl⟩⟩
  match i, x, hx with
  | 0, x, hx =>
    rcases (by decide : ∀ y : Fin 4, y ∈ ({1, 2, 3} : Finset (Fin 4)) → y = 1 ∨ y = 2 ∨ y = 3)
      x (hs hx) with rfl | rfl | rfl
    exacts [absurd ⟨hl, Finset.insert_subset hx ((Finset.subset_insert _ _).trans h23), h1⟩ h13,
      Finset.mem_map.2 ⟨(0 : Fin 2), Finset.mem_univ _, rfl⟩,
      Finset.mem_map.2 ⟨(1 : Fin 2), Finset.mem_univ _, rfl⟩]
  | 1, x, hx =>
    rcases (by decide : ∀ y : Fin 3, y ∈ ({0, 1} : Finset (Fin 3)) → y = 0 ∨ y = 1)
      x (ht hx) with rfl | rfl
    exacts [absurd ⟨hl, Finset.singleton_subset_iff.2 (h23 (Finset.mem_insert_self _ _)),
        Finset.singleton_subset_iff.2 hx⟩ hc,
      Finset.mem_map.2 ⟨(0 : Fin 1), Finset.mem_univ _, rfl⟩]

/-- The ends of the right short edge are among the left sides. -/
theorem rightEnds_le :
    rightEnds ≤ Local.pullFaces rightVertices (Function.Embedding.refl (Fin 1)) Local.cornerLeft :=
  fun G hG => ⟨Local.cornerSides.lower (Local.embFace_mono _ _ (Local.le_topFace G))
    rightVertices_mem_cornerSides, fun ⟨_, h, _⟩ => by
    obtain ⟨x, hx, hx'⟩ := Finset.mem_map.1 (h (Finset.mem_insert_self _ _))
    obtain ⟨y, hy, hy'⟩ := Finset.mem_map.1
      (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have key : ∀ x y : Fin 2, (![2, 3] : Fin 2 → Fin 4) x = 2 →
        (![2, 3] : Fin 2 → Fin 4) y = 3 → x.val = 0 ∧ y.val = 1 := by decide
    obtain ⟨k₁, k₂⟩ := key x y hx' hy'
    exact hG.elim (fun h => absurd (k₂.symm.trans (h y hy)) Nat.one_ne_zero)
      fun h => absurd (k₁.symm.trans (h x hx)) Nat.zero_ne_one⟩

/-- Only faces without labels lie between the ends and the left sides. -/
theorem isLocal_rightEnds {U : Local.Sub (Local.corep (Local.Index.mk 1 (cellIndex 1 0)))}
    (h : Local.part rightEnds ≤ U)
    (hU : U = Local.part (Local.pullFaces rightVertices (Function.Embedding.refl (Fin 1))
      Local.cornerLeft)) :
    Local.IsLocal (Local.Sub.homOfLE h) := by
  subst hU
  refine Local.isLocal_part_of_noLabels rightEnds_le fun G hG hGs hG' => ?_
  by_contra hne
  obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.2 hne
  obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩⟩ := not_or.1 hGs |>.imp
    (fun h => by push Not at h; exact h) fun h => by push Not at h; exact h
  have key : ∀ x y : Fin 2, x.val ≠ 0 → y.val ≠ 1 → x = 1 ∧ y = 0 := by decide
  obtain ⟨rfl, rfl⟩ := key x y hx' hy'
  obtain ⟨u, hu⟩ := hG' 1
  exact hG.2 ⟨Finset.mem_map.2 ⟨0, Subsingleton.elim γ 0 ▸ hγ, rfl⟩,
    Finset.insert_subset (Finset.mem_map.2 ⟨_, hy, rfl⟩)
      (Finset.singleton_subset_iff.2 (Finset.mem_map.2 ⟨_, hx, rfl⟩)),
    Finset.singleton_subset_iff.2 (Finset.mem_map.2 ⟨u, hu, rfl⟩)⟩

/-- The right short edge is the face on its vertices. -/
theorem faceMap_rightVertices :
    Local.faceMap rightVertices (Function.Embedding.refl (Fin 1)) = Local.corepMap (pairFace
      (SimplexCategory.mkOfLe (n := 3) 2 3 (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)) := by
  refine congrArg Local.corepMap ((Local.faceHom_refl rightVertices
    (fun i => SimplexCategory.Hom.mk (rightVertices i).toOrderHom) fun _ _ => rfl).trans ?_)
  refine congrArg (Local.vertexIndex 1) (funext fun i => ?_)
  match i with
  | 0 =>
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
    match x with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl
  | 1 => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- An end of the right short edge. -/
def endVertices (a : Fin 2) : ∀ i : Fin 2,
    Fin ((cellIndex 0 0 i).len + 1) ↪o Fin ((cellIndex 1 0 i).len + 1) := fun i => match i with
  | 0 => OrderEmbedding.ofStrictMono (β := Fin 2) (fun _ : Fin 1 => a)
      fun i j h => absurd h (Subsingleton.elim (α := Fin 1) i j ▸ lt_irrefl _)
  | 1 => (OrderIso.refl _).toOrderEmbedding

/-- The ends are among the ends. -/
theorem endVertices_mem_rightEnds (a : Fin 2) :
    Local.embFace (endVertices a) (Function.Embedding.refl (Fin 1))
      (Local.topFace 1 (cellIndex 0 0)) ∈ rightEnds := by
  fin_cases a
  · exact Or.inl fun x hx => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hx
      rfl
  · exact Or.inr fun x hx => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hx
      rfl

/-- The value at an end. -/
noncomputable def endMap (a : Fin 2) :
    mapSpace (Local.part rightEnds).toDiagram Z ⟶ ((diagramCells Z) _⦋0⦌) _⦋0⦌ :=
  mapSpace.precomp (Local.Sub.lift (Local.faceMap (endVertices a) (Function.Embedding.refl (Fin 1)))
    (Local.part rightEnds) fun {d _} z =>
      (congrArg (· ∈ rightEnds) (Local.face_faceHom_comp (d := d) (endVertices a) _ z)).mpr
        (rightEnds.lower (Local.embFace_mono _ _ (Local.le_topFace _))
          (endVertices_mem_rightEnds a))) Z ≫
    (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 0 0)) Z).hom

/-- The value at an end of an edge is the vertex. -/
theorem precomp_endMap (a : Fin 2) :
    mapSpace.precomp (Local.part rightEnds).ι Z ≫ endMap a =
      (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 1 0)) Z).hom ≫
        Bridge.vertexApp (diagramCells Z) (op ⦋1⦌) (op ⦋0⦌) a := by
  let g : cellIndex 0 0 ⟶ cellIndex 1 0 := (cellIndexFunctor 1 2).map
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ a, 𝟙 ⦋0⦌) :
      ((⦋0⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋0⦌))
  have e : Local.faceMap (endVertices a) (Function.Embedding.refl (Fin 1)) =
      Local.corepMap (Local.vertexIndex 1 g) := by
    refine congrArg Local.corepMap (Local.faceHom_refl (endVertices a) g fun i x => ?_)
    fin_cases i
    · rfl
    · exact Subsingleton.elim (α := Fin 1) _ _
  refine Eq.trans ?_ (Canon.mapSpace.precomp_corepMap (Local.vertexIndex 1 g) Z)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (Canon.mapSpace.precomp_comp _ _ Z).symm).trans ?_)
  exact congrArg (fun t => mapSpace.precomp t Z ≫ _) e

/-- Maps to the maps out of the ends agree when their values at both ends do. -/
theorem rightEnds_hom_ext {T : SSet.{0}}
    {f g : T ⟶ mapSpace (Local.part rightEnds).toDiagram Z}
    (h : ∀ a, f ≫ endMap a = g ≫ endMap a) : f = g := by
  refine (Canon.mapSpace.cotensorEquiv _).injective ?_
  ext d l ⟨z, hz⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 2, ∀ x ∈ (Local.face (d := d) z).1 0, ((x : Fin 2) : ℕ) = a.val :=
    hz.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  obtain ⟨u, hu⟩ : ∃ u, Local.faceHom (endVertices a) (Function.Embedding.refl (Fin 1)) ≫ u = z :=
    Local.exists_faceHom_comp (d := d) (endVertices a) _ (f := z) ⟨fun i x hx => by
      fin_cases i
      · exact Finset.mem_map.2 ⟨(0 : Fin 1), Finset.mem_univ _, Fin.ext (ha x hx).symm⟩
      · exact Finset.mem_map.2 ⟨(0 : Fin 1), Finset.mem_univ _,
          Subsingleton.elim (α := Fin 1) _ _⟩,
      fun γ _ => Finset.mem_map.2 ⟨γ, Finset.mem_univ _, rfl⟩⟩
  let κ := Local.Sub.lift (Local.faceMap (endVertices a) (Function.Embedding.refl (Fin 1)))
    (Local.part rightEnds) fun {d _} z =>
      (congrArg (· ∈ rightEnds) (Local.face_faceHom_comp (d := d) (endVertices a) _ z)).mpr
        (rightEnds.lower (Local.embFace_mono _ _ (Local.le_topFace _))
          (endVertices_mem_rightEnds a))
  have e₀ : f ≫ mapSpace.precomp κ Z = g ≫ mapSpace.precomp κ Z :=
    (cancel_mono (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 0 0)) Z).hom).1
      ((Category.assoc _ _ _).trans ((h a).trans (Category.assoc _ _ _).symm))
  have e := (Canon.mapSpace.cotensorEquiv_precomp κ f).symm.trans
    ((congrArg (Canon.mapSpace.cotensorEquiv _) e₀).trans
      (Canon.mapSpace.cotensorEquiv_precomp κ g))
  have e' := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e d) l) u
  subst hu
  exact e'

/-- Edges over fixed values at the ends are edges over fixed pins of the ends. -/
theorem exists_pinned_over_ends (b₀ : (mapSpace (Local.part rightEnds).toDiagram Z) _⦋0⦌)
    (x : Fin 2 → levelPoint (pinned (diagramCells Z)) 0)
    (hb : ∀ a, (endMap a).app (op ⦋0⦌) b₀ =
      (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (x a)) :
    ∃ ψ : pullback (mapSpace.precomp (Local.part rightEnds).ι Z) (SSet.const (X := Δ[0]) b₀) ⟶
        (pinned (diagramCells Z) _⦋1⦌) _⦋0⦌,
      ψ ≫ ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋0⦌) = pullback.fst _ _ ≫
        (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 1 0)) Z).hom ∧
      ∀ a : Fin 2, ψ ≫ Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋0⦌) a =
        SSet.const (x a) :=
  exists_pinned_lift (Y := diagramCells Z) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (pullback.fst (mapSpace.precomp (Local.part rightEnds).ι Z) (SSet.const (X := Δ[0]) b₀) ≫
      (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 1 0)) Z).hom)
    (fun a => SSet.const (x a)) fun a => by
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg
      (pullback.fst (mapSpace.precomp (Local.part rightEnds).ι Z) (SSet.const (X := Δ[0]) b₀) ≫ ·)
      (precomp_endMap a))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ endMap a) pullback.condition).symm
    rw [SSet.comp_const, SSet.const_comp, hb]

/-- The faces of the right short edge lie among the sides. -/
theorem mem_cornerSides_rightVertices {d : Local.Index 2} {l}
    (z : ((Local.corep (Local.Index.mk 1 (cellIndex 1 0))).obj d).obj l) :
    (Local.part Local.cornerSides).Mem
      (((Local.faceMap rightVertices (Function.Embedding.refl (Fin 1))).app d).app l z) :=
  (congrArg (· ∈ Local.cornerSides) (Local.face_faceHom_comp (d := d) rightVertices _ z)).mpr
    (Local.cornerSides.lower (Local.embFace_mono _ _ (Local.le_topFace _))
      rightVertices_mem_cornerSides)

/-- The right short edge as a map to the sides. -/
noncomputable def rightSide :
    Local.corep (Local.Index.mk 1 (cellIndex 1 0)) ⟶ (Local.part Local.cornerSides).toDiagram :=
  Local.Sub.lift (Local.faceMap rightVertices (Function.Embedding.refl (Fin 1)))
    (Local.part Local.cornerSides) fun z => mem_cornerSides_rightVertices z

/-- The value of the sides on the right short edge is the value map there. -/
theorem precomp_rightSide :
    mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z ≫
      mapSpace.precomp rightSide Z ≫
        (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 1 0)) Z).hom =
      valueMap _ _ rightEdge_mem_cornerBoundary :=
  ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (Canon.mapSpace.precomp_comp _ _ Z).symm)).trans
    (congrArg (fun t => mapSpace.precomp t Z ≫
      (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 1 0)) Z).hom)
      ((cancel_mono (Local.part Local.cornerBoundary).ι).1 faceMap_rightVertices))

/-- The edge of a boundary between its last two vertices, as a map out of the right short edge. -/
theorem evalCorep_inv_edgeOf (γ : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌) :
    (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 1 0)) Z).inv.app (op ⦋0⦌)
        (edgeOf (diagramCells Z) (boundaryTop γ) 1 2) =
      (mapSpace.precomp rightSide Z).app (op ⦋0⦌)
        ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z).app
          (op ⦋0⦌) γ) := by
  have hc : (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 1 0)) Z).hom.app (op ⦋0⦌)
      ((mapSpace.precomp rightSide Z).app (op ⦋0⦌)
        ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z).app
          (op ⦋0⦌) γ)) = edgeOf (diagramCells Z) (boundaryTop γ) 1 2 :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app precomp_rightSide (op ⦋0⦌)) γ).trans
      ((valueMap_app _ _ _ γ).trans (((map_fst_cellValue γ _
        (h' := pairFace_mem_cornerBoundary (by decide) (by decide) (Or.inr (by decide))
          (Or.inl (Or.inl (by decide))))).trans
            (cellValue_congr γ (by decide) (by decide))).symm))
  exact (congrArg ((mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 1 0)) Z).inv.app (op ⦋0⦌))
    hc.symm).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 1 0)) Z).hom_inv_id (op ⦋0⦌)) _)

/-- A path of right short edges over fixed pins of the vertices starting over given values at the
ends stays over them, and these are the pinned points. -/
theorem ends_of_path (R : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋1⦌) _⦋0⦌)
    (x : Fin 2 → levelPoint (pinned (diagramCells Z)) 0)
    (hR : ∀ i : Fin 2, R ≫ Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋0⦌) i =
      SSet.const (x i))
    {e : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.corep (Local.Index.mk 1 (cellIndex 1 0))) Z}
    (he : e ≫ (mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 1 0)) Z).hom =
      R ≫ ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋0⦌))
    {b₀ : (mapSpace (Local.part rightEnds).toDiagram Z) _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ e ≫ mapSpace.precomp (Local.part rightEnds).ι Z = SSet.const b₀) :
    (∀ a, (endMap a).app (op ⦋0⦌) b₀ =
      (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (x a)) ∧
      e ≫ mapSpace.precomp (Local.part rightEnds).ι Z = SSet.const b₀ := by
  have hv : ∀ a, (e ≫ mapSpace.precomp (Local.part rightEnds).ι Z) ≫ endMap a =
      SSet.const ((((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (x a)) :=
    fun a => ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (precomp_endMap a)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans
        (Category.assoc _ _ _))))).trans
      ((congrArg (R ≫ ·) (pinnedι_vertexApp (op ⦋1⦌) (op ⦋0⦌) a).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (hR a)).trans (SSet.const_comp _ _))))
  have hb : ∀ a, (endMap a).app (op ⦋0⦌) b₀ =
      (((pinnedι (diagramCells Z)).app (op ⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (x a) := fun a =>
    eq_of_const_eq ((((SSet.const_comp b₀ (endMap a)).symm.trans
      (congrArg (· ≫ endMap a) h₀.symm)).trans (Category.assoc _ _ _)).trans
        ((congrArg (intervalVertex 0 ≫ ·) (hv a)).trans (SSet.comp_const _ _)))
  exact ⟨hb, rightEnds_hom_ext fun a =>
    (hv a).trans ((congrArg SSet.const (hb a).symm).trans (SSet.const_comp _ _).symm)⟩

/-- The part of the right short edge among the left sides. -/
noncomputable def rightLeft : Local.Sub (Local.corep (Local.Index.mk 1 (cellIndex 1 0))) :=
  Local.Sub.preimage (Local.faceMap rightVertices (Function.Embedding.refl (Fin 1)))
    (Local.part Local.cornerLeft)

/-- The sides are the left sides with the right short edge attached along its part among them, on
spaces of maps. -/
theorem isPullback_rightSide : IsPullback
    (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerLeft_le)) Z)
    (mapSpace.precomp rightSide Z)
    (mapSpace.precomp (Local.Sub.lift (rightLeft.ι ≫
      Local.faceMap rightVertices (Function.Embedding.refl (Fin 1)))
      (Local.part Local.cornerLeft) fun z => z.2) Z)
    (mapSpace.precomp rightLeft.ι Z) :=
  Canon.mapSpace.isPullback_precomp (Local.Sub.isPushout_attach _
    (Local.part_mono Local.cornerLeft_le) (fun z => mem_cornerSides_rightVertices z)
    (fun {d _} _ hz => Classical.byCases Or.inl fun h =>
      Or.inr (Local.exists_faceHom_comp (d := d) _ _ (le_rightVertices hz h)))
    (fun {d _} _ _ _ _ e =>
      Local.faceHom_comp_injective (d := d) rightVertices (Function.Embedding.refl (Fin 1)) e)) Z

/-- The part of the right short edge among the left sides is read off the left sides. -/
theorem rightLeft_app (γ : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌) :
    (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z ≫
      mapSpace.precomp rightSide Z ≫ mapSpace.precomp rightLeft.ι Z).app (op ⦋0⦌) γ =
    (mapSpace.precomp (Local.Sub.lift (rightLeft.ι ≫
      Local.faceMap rightVertices (Function.Embedding.refl (Fin 1)))
      (Local.part Local.cornerLeft) fun z => z.2) Z).app (op ⦋0⦌)
        ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
          (Local.cornerLeft_le.trans Local.cornerSides_le))) Z).app (op ⦋0⦌) γ) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (isPullback_rightSide (Z := Z)).w (op ⦋0⦌))
    ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z).app
      (op ⦋0⦌) γ)).symm.trans
    (congrArg ((mapSpace.precomp (Local.Sub.lift (rightLeft.ι ≫
      Local.faceMap rightVertices (Function.Embedding.refl (Fin 1)))
      (Local.part Local.cornerLeft) fun z => z.2) Z).app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Canon.mapSpace.precomp_comp
        (Local.Sub.homOfLE (Local.part_mono Local.cornerLeft_le))
        (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z).symm (op ⦋0⦌)) γ))

/-- A path of right short edges which is constant on the part among the left sides is that of a
path of boundaries over fixed left sides. -/
theorem exists_path_of_rightSide (hF : Canon.IsInjectivelyFibrant Z)
    (hT : Local.IsTarget (Functor.curry.obj Z))
    {β β' : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌}
    (he : (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
        (Local.cornerLeft_le.trans Local.cornerSides_le))) Z).app (op ⦋0⦌) β =
      (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
        (Local.cornerLeft_le.trans Local.cornerSides_le))) Z).app (op ⦋0⦌) β')
    (f : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.corep (Local.Index.mk 1 (cellIndex 1 0))) Z)
    (hf : f ≫ mapSpace.precomp rightLeft.ι Z = SSet.const
      ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z ≫
        mapSpace.precomp rightSide Z ≫ mapSpace.precomp rightLeft.ι Z).app (op ⦋0⦌) β))
    (h₀ : intervalVertex 0 ≫ f = SSet.const β ≫
      mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z ≫
        mapSpace.precomp rightSide Z)
    (h₁ : intervalVertex 1 ≫ f = SSet.const β' ≫
      mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z ≫
        mapSpace.precomp rightSide Z) :
    ∃ B : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.part Local.cornerBoundary).toDiagram Z,
      intervalVertex 0 ≫ B = SSet.const β ∧ intervalVertex 1 ≫ B = SSet.const β' ∧
      B ≫ mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
          (Local.cornerLeft_le.trans Local.cornerSides_le))) Z =
        SSet.const ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
          (Local.cornerLeft_le.trans Local.cornerSides_le))) Z).app (op ⦋0⦌) β) ∧
      B ≫ mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z ≫
        mapSpace.precomp rightSide Z = f := by
  have pb := isPullback_rightSide (Z := Z)
  let res := mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
    (Local.cornerLeft_le.trans Local.cornerSides_le))) Z
  let sides := mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z
  have hres : sides ≫ mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerLeft_le)) Z =
      res :=
    (Canon.mapSpace.precomp_comp _ _ Z).symm
  let S := pb.lift (SSet.const (res.app (op ⦋0⦌) β)) f
    ((SSet.const_comp _ _).trans ((congrArg SSet.const (rightLeft_app β).symm).trans hf.symm))
  have := Canon.mapSpace.fibration_precomp
    (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) hF
  have := Canon.mapSpace.kanComplex hF (X := (Local.part Local.cornerSides).toDiagram)
  have hS : ∀ (i : Fin 2) γ, res.app (op ⦋0⦌) γ = res.app (op ⦋0⦌) β →
      intervalVertex i ≫ f = SSet.const γ ≫ sides ≫ mapSpace.precomp rightSide Z →
      intervalVertex i ≫ S = SSet.const γ ≫ sides := fun i γ hγ h => by
    refine pb.hom_ext ?_ ?_
    · rw [Category.assoc, pb.lift_fst, SSet.comp_const, Category.assoc, hres, SSet.const_comp, hγ]
    · rw [Category.assoc, pb.lift_snd, h, Category.assoc]
  obtain ⟨B, hB₀, hB₁, hB⟩ := exists_path_of_rlp
    (isLocal_cornerSides_le.isWeakEquivalence_precomp_of_fibrant hF hT).rlp_of_fibration
    (SSet.const β) (SSet.const β') S
    (by rw [SSet.stdSimplex.δ_one_eq_const]; exact hS 0 β rfl h₀)
    (by rw [SSet.stdSimplex.δ_zero_eq_const]; exact hS 1 β' he.symm h₁)
  rw [SSet.stdSimplex.δ_one_eq_const] at hB₀
  rw [SSet.stdSimplex.δ_zero_eq_const] at hB₁
  refine ⟨B, hB₀, hB₁, ?_, ?_⟩
  · exact (congrArg (B ≫ ·) hres.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hB).trans (pb.lift_fst _ _ _)))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hB).trans (pb.lift_snd _ _ _))

/-- **Paths of boundaries.**  A path of pinned right short edges which keeps the pins of the
vertices is, up to its arrow, that of a path of maps out of the boundary over fixed left sides. -/
theorem exists_path_cornerBoundary (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    {β β' : (mapSpace (Local.part Local.cornerBoundary).toDiagram Z) _⦋0⦌}
    (he : (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
        (Local.cornerLeft_le.trans Local.cornerSides_le))) Z).app (op ⦋0⦌) β =
      (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
        (Local.cornerLeft_le.trans Local.cornerSides_le))) Z).app (op ⦋0⦌) β')
    (R : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋1⦌) _⦋0⦌)
    (h₀ : intervalVertex 0 ≫ R ≫ ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      SSet.const (edgeOf (diagramCells Z) (boundaryTop β) 1 2))
    (h₁ : intervalVertex 1 ≫ R ≫ ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      SSet.const (edgeOf (diagramCells Z) (boundaryTop β') 1 2))
    (x : Fin 2 → levelPoint (pinned (diagramCells Z)) 0)
    (hR : ∀ i : Fin 2, R ≫ Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋0⦌) i =
      SSet.const (x i)) :
    ∃ B : (Δ[1] : SSet.{0}) ⟶ mapSpace (Local.part Local.cornerBoundary).toDiagram Z,
      intervalVertex 0 ≫ B = SSet.const β ∧ intervalVertex 1 ≫ B = SSet.const β' ∧
      B ≫ mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
          (Local.cornerLeft_le.trans Local.cornerSides_le))) Z =
        SSet.const ((mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
          (Local.cornerLeft_le.trans Local.cornerSides_le))) Z).app (op ⦋0⦌) β) ∧
      ∃ R' : (Δ[1] : SSet.{0}) ⟶ (pinned (diagramCells Z) _⦋1⦌) _⦋0⦌,
        R' ≫ ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋0⦌) =
          B ≫ valueMap _ _ rightEdge_mem_cornerBoundary ∧
        (∀ i : Fin 2, R' ≫ Bridge.vertexApp (pinned (diagramCells Z)) (op ⦋1⦌) (op ⦋0⦌) i =
          SSet.const (x i)) ∧
        pathArrow R' = pathArrow R := by
  let ev := mapSpace.evalCorep (Local.Index.mk 1 (cellIndex 1 0)) Z
  let ι₁ := ((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋0⦌)
  let e₀ := (R ≫ ι₁) ≫ ev.inv
  let right := mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono Local.cornerSides_le)) Z ≫
    mapSpace.precomp rightSide Z
  have hP : rightLeft = Local.part
      (Local.pullFaces rightVertices (Function.Embedding.refl (Fin 1)) Local.cornerLeft) :=
    Local.preimage_part _ _ _
  have hle : Local.part rightEnds ≤ rightLeft := hP.symm ▸ Local.part_mono rightEnds_le
  let j : (Local.part rightEnds).toDiagram ⟶ rightLeft.toDiagram := Local.Sub.homOfLE hle
  have hj : Local.IsLocal j := isLocal_rightEnds hle hP
  have := Canon.mapSpace.fibration_precomp rightLeft.ι hF
  have := Canon.mapSpace.fibration_precomp j hF
  have := Canon.mapSpace.kanComplex hF (X := rightLeft.toDiagram)
  have := Canon.mapSpace.kanComplex hF (X := (Local.part rightEnds).toDiagram)
  -- the values at the ends
  let b := (right ≫ mapSpace.precomp rightLeft.ι Z).app (op ⦋0⦌) β
  have hb' : (right ≫ mapSpace.precomp rightLeft.ι Z).app (op ⦋0⦌) β' = b :=
    (rightLeft_app β').trans ((congrArg _ he.symm).trans (rightLeft_app β).symm)
  have he₀ : ∀ (i : Fin 2) γ, intervalVertex i ≫ R ≫ ι₁ =
      SSet.const (edgeOf (diagramCells Z) (boundaryTop γ) 1 2) →
      intervalVertex i ≫ e₀ = SSet.const γ ≫ right := fun i γ h =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ev.inv) h).trans
      ((SSet.const_comp _ _).trans ((congrArg SSet.const (evalCorep_inv_edgeOf γ)).trans
        (SSet.const_comp γ right).symm)))
  have hend : ∀ (i : Fin 2) γ, (right ≫ mapSpace.precomp rightLeft.ι Z).app (op ⦋0⦌) γ = b →
      intervalVertex i ≫ e₀ = SSet.const γ ≫ right →
      intervalVertex i ≫ e₀ ≫ mapSpace.precomp rightLeft.ι Z = SSet.const b := fun i γ hγ h =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      ((Category.assoc _ _ _).trans ((SSet.const_comp _ _).trans (congrArg SSet.const hγ))))
  have hback : e₀ ≫ ev.hom = R ≫ ι₁ :=
    (Category.assoc _ _ _).trans
      ((congrArg ((R ≫ ι₁) ≫ ·) ev.inv_hom_id).trans (Category.comp_id _))
  have hpj : mapSpace.precomp rightLeft.ι Z ≫ mapSpace.precomp j Z =
      mapSpace.precomp (Local.part rightEnds).ι Z :=
    (Canon.mapSpace.precomp_comp _ _ Z).symm
  obtain ⟨hb, hconst⟩ := ends_of_path R x hR (b₀ := (mapSpace.precomp j Z).app (op ⦋0⦌) b) hback
    (((congrArg (fun t => intervalVertex 0 ≫ e₀ ≫ t) hpj.symm).trans
      ((congrArg (intervalVertex 0 ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm)).trans
      ((congrArg (· ≫ mapSpace.precomp j Z) (hend 0 β rfl (he₀ 0 β h₀))).trans
        (SSet.const_comp _ _)))
  obtain ⟨ψ, hψ, hψv⟩ := exists_pinned_over_ends ((mapSpace.precomp j Z).app (op ⦋0⦌) b) x hb
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hZ
  obtain ⟨f, hi, hf, ha⟩ := exists_path_over (mapSpace.precomp rightLeft.ι Z)
    (r := mapSpace.precomp j Z) (hj.isWeakEquivalence_precomp_of_fibrant hF hT) hpj e₀ b
    (fun i => match i with
      | 0 => hend 0 β rfl (he₀ 0 β h₀)
      | 1 => hend 1 β' hb' (he₀ 1 β' h₁)) hconst
  obtain ⟨B, hB₀, hB₁, hleft, hright⟩ := exists_path_of_rightSide hF hT he
    (f ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans hf)
    ((hi 0).trans (he₀ 0 β h₀)) ((hi 1).trans (he₀ 1 β' h₁))
  refine ⟨B, hB₀, hB₁, hleft, f ≫ ψ, ?_, fun i => ?_, ?_⟩
  · exact ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) hψ)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ev.hom) hright.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (B ≫ ·)
          ((Category.assoc _ _ _).trans (precomp_rightSide (Z := Z)))))))
  · rw [Category.assoc, hψv, SSet.comp_const]
  · rw [← pathArrow_map ψ, ha, pathArrow_map]
    refine congrArg pathArrow (pinned_hom_ext ?_ fun i => ?_)
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hψ)).trans ?_
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ev.hom) (pullback.lift_fst _ _ _)).trans hback)
    · rw [Category.assoc, hψv, SSet.comp_const, hR]

end CobordismLow.DimensionTwo.DualPart

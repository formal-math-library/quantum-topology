import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Descent
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.FibreLift
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Zigzags

/-!
# Adjunctions in fibres over a constant space

A 4-simplex of the fibre of a bisimplicial Segal space over a constant one whose image presents an
adjunction presents one in the fibre. No connectivity of the base is needed: the unit, the
identifications of the repeated sides and the counit lift with prescribed faces, and the counit is
then corrected.

## Main results

* `HigherFusion.DualizablePart.isAdjunctionCell_of_fibre`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra SSet.modelCategoryQuillen
  HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

namespace HigherFusion.DualizablePart

/-- A one-sided inverse of an invertible arrow is two-sided, the invertible arrow being second. -/
theorem isComposite_swap_of_isIso_right {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    {f g : HoArrow Z} {x : (Z _⦋0⦌) _⦋0⦌} (hg : g.IsIso)
    (h : HoArrow.IsComposite f g (HoArrow.id x)) :
    HoArrow.IsComposite g f (HoArrow.id f.tgt) ∧ f.IsIso := by
  obtain ⟨h₁, h₂, h₃⟩ := h.endpoints
  obtain ⟨a, b, k⟩ := f
  obtain rfl : x = a := h₂
  obtain ⟨i, hi⟩ := HoPoint.exists_arrow_eq (hZ := hZ) g (p := ⟨b⟩) (q := ⟨x⟩) h₁.symm h₃.symm
  obtain ⟨j, hj⟩ : ∃ j : (⟨x⟩ : HoPoint hZ) ⟶ ⟨b⟩, HoPoint.arrow j = ⟨x, b, k⟩ := ⟨k, rfl⟩
  rw [← hi] at hg
  rw [← hi, ← hj] at h
  have : IsIso i := (HoPoint.isIso_iff i).2 hg
  have e : j ≫ i = 𝟙 _ := (HoPoint.isComposite_arrow_iff j i (𝟙 _)).1 h
  obtain rfl : j = inv i := IsIso.eq_inv_of_inv_hom_id e
  show HoArrow.IsComposite g ⟨x, b, k⟩ (HoArrow.id b) ∧ HoArrow.IsIso ⟨x, b, k⟩
  rw [← hi, ← hj]
  exact ⟨(HoPoint.isComposite_arrow_iff i (inv i) (𝟙 _)).2 (IsIso.hom_inv_id i),
    (HoPoint.isIso_iff (inv i)).1 inferInstance⟩

variable {Y Z : SimplicialObject (SimplicialObject SSet.{u})} {ι : Y ⟶ Z} {K : SSet.{u}}
  [SSet.KanComplex K] {e : K _⦋0⦌}
  {π : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj ((Functor.const SimplexCategoryᵒᵖ).obj K)}
  (hπ : ∀ a m, Fibration ((π.app a).app m))
  (hp : ∀ a m, IsPullback ((ι.app a).app m) (SSet.stdSimplex.isTerminalObj₀.from _)
    ((π.app a).app m) (SSet.const e))

include hπ hp in
/-- An arrow of a level lifts to the fibre with a prescribed image on a face. -/
theorem exists_levelArrow_lift {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) (u : HoArrow (Z _⦋a⦌))
    {x y : levelPoint Y a} (hs : u.src = mapPoint ι x) (ht : u.tgt = mapPoint ι y)
    (κ : HoArrow (Y _⦋c⦌)) (hκs : κ.src = levelMap θ x) (hκt : κ.tgt = levelMap θ y)
    (h : κ.map (ι.app (op ⦋c⦌)) = u.map (Z.map θ.op)) :
    ∃ v : HoArrow (Y _⦋a⦌), v.src = x ∧ v.tgt = y ∧ v.map (ι.app (op ⦋a⦌)) = u ∧
      v.map (Y.map θ.op) = κ :=
  have := hπ (op ⦋a⦌)
  have := hπ (op ⦋c⦌)
  exists_hoArrow_fibre_over (hp _) (hp _) (Z.map θ.op)
    ((π.naturality θ.op).trans (Category.comp_id _)) (Y.map θ.op) (ι.naturality θ.op) u hs ht κ
    hκs hκt h

variable (hY : ∀ a, IsSegalSpace (Y.obj a))

include hπ hp hY in
/-- An arrow of a level whose image comes from a path comes from a path. -/
theorem exists_levelPath_lift {a : ℕ} (u : HoArrow (constSimplicialSpace ((Z _⦋a⦌) _⦋0⦌)))
    {x y : levelPoint Y a} (hs : u.src = mapPoint ι x) (ht : u.tgt = mapPoint ι y)
    (κ : HoArrow (Y _⦋a⦌)) (hκs : κ.src = x) (hκt : κ.tgt = y)
    (h : κ.map (ι.app (op ⦋a⦌)) = u.map (constMap (Z _⦋a⦌))) :
    ∃ v : HoArrow (constSimplicialSpace ((Y _⦋a⦌) _⦋0⦌)), v.src = x ∧ v.tgt = y ∧
      v.map (constMap (Y _⦋a⦌)) = κ := by
  have := (hY (op ⦋a⦌)).1 0
  have := hπ (op ⦋a⦌)
  have : ∀ m, Fibration ((constSpaceMap ((π.app (op ⦋a⦌)).app (op ⦋0⦌))).app m) :=
    fun _ => hπ _ _
  obtain ⟨v, vs, vt, -, hv⟩ := exists_hoArrow_fibre_over (K := K)
    (ι₁ := constSpaceMap ((ι.app (op ⦋a⦌)).app (op ⦋0⦌)))
    (π₁ := constSpaceMap ((π.app (op ⦋a⦌)).app (op ⦋0⦌))) (fun _ => hp _ _) (hp _)
    (constMap (Z _⦋a⦌))
    (NatTrans.ext (funext fun k => ((π.app (op ⦋a⦌)).naturality _).trans (Category.comp_id _)))
    (constMap (Y _⦋a⦌)) (constMap_naturality (ι.app (op ⦋a⦌))).symm u hs ht κ
    (hκs.trans (constMap_app_zero_apply (Y _⦋a⦌) x).symm)
    (hκt.trans (constMap_app_zero_apply (Y _⦋a⦌) y).symm) h
  exact ⟨v, vs, vt, hv⟩

omit [SSet.KanComplex K] in
/-- Paths give invertible arrows. -/
theorem isIso_map_constMap {S : SimplicialObject SSet.{u}} (hS : IsSegalSpace S)
    (p : HoArrow (constSimplicialSpace (S _⦋0⦌))) : (p.map (constMap S)).IsIso := by
  have := hS.1 0
  let hK : IsSegalSpace (constSimplicialSpace (S _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hK) p (p := ⟨p.src⟩) (q := ⟨p.tgt⟩) rfl rfl
  exact HoArrow.IsIso.map _ (hf ▸ (HoPoint.isIso_iff f).1 (HoPoint.isIso_constSpace f))

variable (hYc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) (hZ : ∀ a, IsSegalSpace (Z.obj a))
  (hZc : ∀ b, IsSegalSpace (Z ⋙ (evaluation _ _).obj b))

include hπ hp hY hZ in
/-- An arrow of objects of the fibre whose image is inverse to a path is inverse to a path. -/
theorem exists_inversePath (u : HoArrow (Y _⦋0⦌))
    (p : HoArrow (constSimplicialSpace ((Z _⦋0⦌) _⦋0⦌))) {x : levelPoint Y 0} (hu : u.src = x)
    (h : HoArrow.IsComposite (u.map (ι.app (op ⦋0⦌))) (p.map (constMap (Z _⦋0⦌)))
      (HoArrow.id (mapPoint ι x))) :
    ∃ e : HoArrow (constSimplicialSpace ((Y _⦋0⦌) _⦋0⦌)), e.src = u.tgt ∧ e.tgt = x ∧
      HoArrow.IsComposite u (e.map (constMap (Y _⦋0⦌))) (HoArrow.id x) ∧
      (e.map (constMap (Y _⦋0⦌))).map (ι.app (op ⦋0⦌)) = p.map (constMap (Z _⦋0⦌)) := by
  subst hu
  obtain ⟨hsw, hi⟩ := isComposite_swap_of_isIso_right (hZ _) (isIso_map_constMap (hZ _) p) h
  have := hπ (op ⦋0⦌)
  obtain ⟨⟨v, hv⟩, -⟩ := isIso_of_isIso_map (hp _) (hY _) (hZ _) u hi
  have hv' := hv.map (ι.app (op ⦋0⦌))
  rw [HoArrow.map_id_arrow] at hv'
  have hvp : v.map (ι.app (op ⦋0⦌)) = p.map (constMap (Z _⦋0⦌)) :=
    (HoArrow.eq_of_inverse (hZ _) hv' hsw).symm
  have cs : ∀ z : levelPoint Z 0,
      ((constMap (Z _⦋0⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z = z := fun z =>
    constMap_app_zero_apply (Z _⦋0⦌) z
  obtain ⟨e, es, et, he⟩ := exists_levelPath_lift hπ hp hY p (x := u.tgt) (y := u.src)
    ((cs _).symm.trans ((HoArrow.src_map _ p).symm.trans ((congrArg HoArrow.src hvp.symm).trans
      ((HoArrow.src_map _ v).trans (congrArg (mapPoint ι) hv.endpoints.1.symm)))))
    ((cs _).symm.trans ((HoArrow.tgt_map _ p).symm.trans ((congrArg HoArrow.tgt hvp.symm).trans
      ((HoArrow.tgt_map _ v).trans (congrArg (mapPoint ι) hv.endpoints.2.2.symm)))))
    v hv.endpoints.1.symm hv.endpoints.2.2.symm hvp
  exact ⟨e, es, et, he.symm ▸ hv, he.symm ▸ hvp⟩

/-- The image of the image of a pinned cell is the image of its image. -/
theorem pinnedImage_mapCell {a : ℕ} {x y : levelPoint (pinned Y) a}
    {x' y' : levelPoint (pinned Z) a} (hx : mapPoint (pinnedMap ι) x = x')
    (hy : mapPoint (pinnedMap ι) y = y') (f : (isPinned_pinned hY hYc).Cell x y) :
    pinnedImage ((isPinned_pinned hY hYc).mapCell (isPinned_pinned hZ hZc) (pinnedMap ι) hx hy f) =
      (pinnedImage f).map (ι.app (op ⦋a⦌)) := by
  rw [pinnedImage, IsPinned.arrow_mapCell, HoArrow.map_map, pinnedImage, HoArrow.map_map]
  exact congrArg (fun t => (HoPoint.arrow f).map t)
    (congrArg (fun t : pinned Y ⟶ Z => t.app (op ⦋a⦌)) (pinnedMap_comp_pinnedι ι))

include hπ hp hY hYc hZ hZc in
/-- A cell between edges of the pinned fibre is invertible when its image is. -/
theorem isIso_of_isIso_mapEdge {N : ℕ} {s : levelPoint (pinned Y) N} {i j i' j' : Fin (N + 1)}
    (w : (isPinned_pinned hY hYc).Cell (edgeOf _ s i j) (edgeOf _ s i' j'))
    (h : IsIso ((isPinned_pinned hY hYc).mapEdge (isPinned_pinned hZ hZc) (pinnedMap ι) w)) :
    IsIso w := by
  have := hπ (op ⦋1⦌)
  exact isIso_of_isIso_image hY hYc w (isIso_of_isIso_map (hp _) (hY _) (hZ _) _
    (Eq.mp (congrArg HoArrow.IsIso (pinnedImage_mapCell hY hYc hZ hZc
      (IsPinned.mapPoint_edgeOf (pinnedMap ι) s i j)
      (IsPinned.mapPoint_edgeOf (pinnedMap ι) s i' j') w))
      (HoArrow.IsIso.map _ ((HoPoint.isIso_iff _).1 h))))

include hπ hp hY hYc hZ hZc in
/-- **Adjunctions in a fibre.** A 4-simplex of the fibre whose image presents an adjunction
presents one. -/
theorem isAdjunctionCell_of_fibre (hc : IsCompleteSegalSpace (Z _⦋2⦌)) {ω : levelPoint Y 4}
    (h : AdmitsAdjoints.IsAdjunctionCell Z (mapPoint ι ω)) :
    AdmitsAdjoints.IsAdjunctionCell Y ω := by
  obtain ⟨q, η, ε, hz⟩ := exists_isLevelZigzag hZ hc h
  -- the paths of the vertices
  let p (v : Fin 3) : HoArrow (constSimplicialSpace ((Z _⦋0⦌) _⦋0⦌)) :=
    q.map (constSpaceMap ((Z.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op).app (op ⦋0⦌)))
  have hpv : ∀ v, (p v).map (constMap (Z _⦋0⦌)) = copyVertex q v := fun v => by
    rw [HoArrow.map_map, constMap_naturality, ← HoArrow.map_map]
  have vtxI : ∀ j, levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ j) (mapPoint ι ω) =
      mapPoint ι (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ j) ω) := fun j =>
    levelMap_mapPoint ι _ ω
  have edgI : ∀ i j, edgeOf Z (mapPoint ι ω) i j = mapPoint ι (edgeOf Y ω i j) := fun i j =>
    (IsPinned.mapPoint_edgeOf ι ω i j).symm
  have v₁ : ∀ {i j : Fin 5}, i ≤ j → levelMap (SimplexCategory.δ (1 : Fin 2)) (edgeOf Y ω i j) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ i) ω := fun hij =>
    (IsPinned.levelMap_edge_vertex ω hij).1
  have v₀ : ∀ {i j : Fin 5}, i ≤ j → levelMap (SimplexCategory.δ (0 : Fin 2)) (edgeOf Y ω i j) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ j) ω := fun hij =>
    (IsPinned.levelMap_edge_vertex ω hij).2
  have hδ : ∀ (w : HoArrow (Y _⦋1⦌)) (i : Fin 2),
      (w.map (Y.δ i)).map (ι.app (op ⦋0⦌)) = (w.map (ι.app (op ⦋1⦌))).map (Z.δ i) := fun w i =>
    (HoArrow.map_map_op ι (SimplexCategory.δ i) w).symm
  -- the unit and the counit in the fibre
  obtain ⟨η', ηs, ηt, hηι, hη₁⟩ := exists_levelArrow_lift hπ hp (SimplexCategory.δ (1 : Fin 2)) η
    (hz.src_unit.trans (edgI 1 1)) (hz.tgt_unit.trans (edgI 1 3))
    (HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω))
    (v₁ (j := 1) (by decide)).symm (v₁ (j := 3) (by decide)).symm
    ((HoArrow.map_id_arrow _ _).trans ((congrArg HoArrow.id (vtxI 1).symm).trans
      hz.unit_source.symm))
  obtain ⟨ε', εs, εt, hει, hε₀⟩ := exists_levelArrow_lift hπ hp (SimplexCategory.δ (0 : Fin 2)) ε
    (hz.src_counit.trans (edgI 0 2)) (hz.tgt_counit.trans (edgI 2 2))
    (HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) ω))
    (v₀ (i := 0) (by decide)).symm (v₀ (i := 2) (by decide)).symm
    ((HoArrow.map_id_arrow _ _).trans ((congrArg HoArrow.id (vtxI 2).symm).trans
      hz.counit_target.symm))
  obtain ⟨e₁, e₁s, e₁t, he₁, he₁ι⟩ := exists_inversePath hπ hp hY hZ (η'.map (Y.δ 0)) (p 1)
    (x := levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω)
    ((HoArrow.src_map _ _).trans ((congrArg _ ηs).trans (v₀ (i := 1) (by decide)))) (by
      rw [hδ, hηι, hpv, ← vtxI]
      exact hz.unit_target)
  obtain ⟨e₀, e₀s, e₀t, he₀, he₀ι⟩ := exists_inversePath hπ hp hY hZ (ε'.map (Y.δ 1)) (p 0)
    (x := levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 0) ω)
    ((HoArrow.src_map _ _).trans ((congrArg _ εs).trans (v₁ (j := 2) (by decide)))) (by
      rw [hδ, hει, hpv, ← vtxI]
      exact hz.counit_source)
  replace e₁s : e₁.src = levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω :=
    e₁s.trans ((HoArrow.tgt_map _ _).trans ((congrArg _ ηt).trans (v₀ (i := 1) (by decide))))
  replace e₀s : e₀.src = levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) ω :=
    e₀s.trans ((HoArrow.tgt_map _ _).trans ((congrArg _ εt).trans (v₁ (j := 2) (by decide))))
  -- the copy of the left adjoint
  have hQs : (copyArrow q).src = triangleOf Z (mapPoint ι ω) 2 3 4 :=
    (constMap_app_zero_apply _ _).trans hz.src_copy
  have hQt : (copyArrow q).tgt = triangleOf Z (mapPoint ι ω) 0 1 2 :=
    (constMap_app_zero_apply _ _).trans hz.tgt_copy
  have hd : ∀ (v : Fin 3) (θ : ⦋0⦌ ⟶ ⦋1⦌) (φ : ⦋1⦌ ⟶ ⦋2⦌),
      θ ≫ φ = SimplexCategory.const ⦋0⦌ ⦋2⦌ v →
      ((copyArrow q).map (Z.map φ.op)).map (Z.map θ.op) = copyVertex q v := fun v θ φ e =>
    map_map_vertex (copyArrow q) φ θ e
  have cs : ∀ {a : ℕ} (z : levelPoint Y a),
      ((constMap (Y _⦋a⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) z = z := fun z =>
    constMap_app_zero_apply _ z
  obtain ⟨A', As, At, hAι, hA₁⟩ := exists_levelArrow_lift hπ hp (SimplexCategory.δ (1 : Fin 2))
    ((copyArrow q).map (Z.δ 0))
    (((HoArrow.src_map _ _).trans ((congrArg (levelMap _) hQs).trans
      (IsPinned.levelMap_δ_zero _ (by decide) (by decide)))).trans (edgI 3 4))
    (((HoArrow.tgt_map _ _).trans ((congrArg (levelMap _) hQt).trans
      (IsPinned.levelMap_δ_zero _ (by decide) (by decide)))).trans (edgI 1 2))
    (e₁.map (constMap (Y _⦋0⦌)))
    ((HoArrow.src_map _ _).trans (((cs _).trans e₁s).trans (v₁ (j := 4) (by decide)).symm))
    ((HoArrow.tgt_map _ _).trans (((cs _).trans e₁t).trans (v₁ (j := 2) (by decide)).symm))
    (he₁ι.trans ((hpv 1).trans (hd 1 _ _ (by decide)).symm))
  obtain ⟨e₂, e₂s, e₂t, he₂⟩ := exists_levelPath_lift hπ hp hY (p 2)
    (x := levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 4) ω)
    (y := levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) ω)
    ((HoArrow.src_map _ _).trans ((congrArg (levelMap _) hz.src_copy).trans
      ((IsPinned.levelMap_levelMap (by decide) _).trans (vtxI 4))))
    ((HoArrow.tgt_map _ _).trans ((congrArg (levelMap _) hz.tgt_copy).trans
      ((IsPinned.levelMap_levelMap (by decide) _).trans (vtxI 2))))
    (A'.map (Y.δ 0))
    ((HoArrow.src_map _ _).trans ((congrArg _ As).trans (v₀ (i := 3) (by decide))))
    ((HoArrow.tgt_map _ _).trans ((congrArg _ At).trans (v₀ (i := 1) (by decide))))
    (by
      rw [hδ, hAι, hpv]
      exact hd 2 _ _ (by decide))
  -- the pins
  let x₁ := markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω)
  let x₂ := markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) ω)
  obtain ⟨x₀, k₀, hk₀, -, hx₀, -⟩ := exists_pinned_transport hY hYc x₂ e₀
    (e₀s.trans (mapPoint_pinnedι_markedPoint _).symm)
  obtain ⟨x₃, k₁, hk₁, hx₃⟩ := exists_pinned_start hY hYc e₁ x₁
    ((mapPoint_pinnedι_markedPoint _).trans e₁t.symm)
  obtain ⟨x₄, k₂, hk₂, hx₄⟩ := exists_pinned_start hY hYc e₂ x₂
    ((mapPoint_pinnedι_markedPoint _).trans e₂t.symm)
  obtain ⟨ω', rfl, hv⟩ := exists_pinned_point ω ![x₀, x₁, x₂, x₃, x₄] (by
    intro v
    fin_cases v
    exacts [hx₀.trans e₀t, mapPoint_pinnedι_markedPoint _, mapPoint_pinnedι_markedPoint _,
      hx₃.trans e₁s, hx₄.trans e₂s])
  have hW := isPinned_pinned hY hYc
  have hW' := isPinned_pinned hZ hZc
  have key : ∀ {i j : Fin 5} {x y : levelPoint (pinned Y) 0} (w : HoArrow (Y _⦋0⦌)),
      levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ i) ω' = x →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ j) ω' = y →
      (∃ κ : hW.Cell x y, pinnedImage κ = w) →
      ∃ κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ i) ω')
        (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ j) ω'), pinnedImage κ = w := by
    rintro i j _ _ w rfl rfl h
    exact h
  obtain ⟨κ₀, hκ₀⟩ := key _ (hv 2) (hv 0) ⟨k₀, hk₀⟩
  obtain ⟨κ₁, hκ₁⟩ := key _ (hv 3) (hv 1) ⟨k₁, hk₁⟩
  obtain ⟨κ₂, hκ₂⟩ := key _ (hv 4) (hv 2) ⟨k₂, hk₂⟩
  have := isIso_cell_zero hY hYc κ₀
  have := isIso_cell_zero hY hYc κ₁
  have edgP : ∀ i j, edgeOf Y (mapPoint (pinnedι Y) ω') i j =
      mapPoint (pinnedι Y) (edgeOf (pinned Y) ω' i j) := fun i j =>
    (IsPinned.mapPoint_edgeOf (pinnedι Y) ω' i j).symm
  -- the cells over the arrows
  obtain ⟨ηp, hηp⟩ := exists_edgeCell_lift hY hYc η' (ηs.trans (edgP 1 1)) (ηt.trans (edgP 1 3))
    (IsPinned.levelMap_edge_vertex ω'
        (by decide)).1 (IsPinned.levelMap_edge_vertex ω' (by decide)).1
    (𝟙 _) ((pinnedImage_id _).trans
      ((congrArg HoArrow.id (levelMap_mapPoint (pinnedι Y) _ ω').symm).trans hη₁.symm))
    (IsPinned.levelMap_edge_vertex ω'
        (by decide)).2 (IsPinned.levelMap_edge_vertex ω' (by decide)).2
    (inv κ₁) (Eq.symm (HoArrow.eq_of_inverse (hY _) (isComposite_pinnedImage_inv κ₁).1
      (hκ₁.symm ▸ he₁)))
  obtain ⟨εp, hεp⟩ := exists_edgeCell_lift hY hYc ε' (εs.trans (edgP 0 2)) (εt.trans (edgP 2 2))
    (IsPinned.levelMap_edge_vertex ω'
        (by decide)).1 (IsPinned.levelMap_edge_vertex ω' (by decide)).1
    (inv κ₀) (Eq.symm (HoArrow.eq_of_inverse (hY _) (isComposite_pinnedImage_inv κ₀).1
      (hκ₀.symm ▸ he₀)))
    (IsPinned.levelMap_edge_vertex ω'
        (by decide)).2 (IsPinned.levelMap_edge_vertex ω' (by decide)).2
    (𝟙 _) ((pinnedImage_id _).trans
      ((congrArg HoArrow.id (levelMap_mapPoint (pinnedι Y) _ ω').symm).trans hε₀.symm))
  obtain ⟨Ap, hAp⟩ := exists_edgeCell_lift hY hYc A' (As.trans (edgP 3 4)) (At.trans (edgP 1 2))
    (IsPinned.levelMap_edge_vertex ω'
        (by decide)).1 (IsPinned.levelMap_edge_vertex ω' (by decide)).1
    κ₁ (hκ₁.trans hA₁.symm)
    (IsPinned.levelMap_edge_vertex ω'
        (by decide)).2 (IsPinned.levelMap_edge_vertex ω' (by decide)).2
    κ₂ (hκ₂.trans he₂)
  have hApi : IsIso Ap := by
    have := hπ (op ⦋1⦌)
    refine isIso_of_isIso_image hY hYc Ap (hAp ▸ isIso_of_isIso_map (hp _) (hY _) (hZ _) _ ?_)
    rw [hAι]
    exact (isIso_map_constMap (hZ _) q).map _
  -- the image
  have hι' : mapPoint (pinnedι Z) (mapPoint (pinnedMap ι) ω') = mapPoint ι
      (mapPoint (pinnedι Y) ω') :=
    congrArg (fun t : pinned Y ⟶ Z => mapPoint t ω') (pinnedMap_comp_pinnedι ι)
  rw [← hι'] at hz
  let cell {i j : Fin 5} (κ : hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ i) ω')
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ j) ω')) :=
    hW.mapCell hW' (pinnedMap ι) (levelMap_mapPoint (pinnedMap ι) _ ω').symm
      (levelMap_mapPoint (pinnedMap ι) _ ω').symm κ
  obtain ⟨hr, a₀, b₀, _, _, ε₁, htri⟩ := exists_isTriangleData_of_lifts hZ hZc hz
    (cell κ₀) (by rw [pinnedImage_mapCell hY hYc hZ hZc, hκ₀, he₀ι, hpv])
    (cell κ₁) (by rw [pinnedImage_mapCell hY hYc hZ hZc, hκ₁, he₁ι, hpv])
    (cell κ₂) (by
      rw [pinnedImage_mapCell hY hYc hZ hZc, hκ₂, he₂, hδ, hAι]
      exact hd 2 _ _ (by decide))
    (hW.mapEdge hW' (pinnedMap ι) ηp) ((pinnedImage_mapCell hY hYc hZ hZc _ _ ηp).trans
        ((congrArg (HoArrow.map _) hηp).trans hηι))
    (hW.mapEdge hW' (pinnedMap ι) εp) ((pinnedImage_mapCell hY hYc hZ hZc _ _ εp).trans
        ((congrArg (HoArrow.map _) hεp).trans hει))
  -- the zigzags
  have hb : IsIso (hW.rightZigzag ηp εp) := by
    refine isIso_of_isIso_mapEdge hπ hp hY hYc hZ hZc _ ?_
    rw [IsPinned.mapCell_rightZigzag]
    exact hr
  have : IsIso (hW.mapEdge hW' (pinnedMap ι) (inv Ap)) := hW.isIso_mapCell hW' _ _
  have : IsIso (hW.mapEdge hW' (pinnedMap ι) (hW.rightZigzag ηp εp)) := hW.isIso_mapCell hW' _ _
  have hl : IsIso (hW.leftZigzag (inv Ap) (hW.rightZigzag ηp εp) ηp εp) := by
    refine isIso_of_isIso_mapEdge hπ hp hY hYc hZ hZc _ ?_
    rw [IsPinned.mapCell_leftZigzag]
    exact isIso_leftZigzag hW' htri _ _ _ (hW.mapCell_rightZigzag hW' (pinnedMap ι) ηp εp).symm
  exact UnitCounitCell.map (pinnedι Y)
    (hW.isAdjunctionCell_of_isIso_zigzag (inv Ap) (hW.rightZigzag ηp εp) ηp εp inferInstance hb)

end HigherFusion.DualizablePart

import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainCells

/-!
# Zigzags of the pinned space over zigzags of arrows

A 4-simplex of a Segal space in both directions with a path from its last triangle to its first, a
unit and a counit whose sides are identities or inverse to those of the path, and whiskerings of
them with an invertible zigzag and a zigzag with a section, is covered by such data in the pinned
space.  The pins of the third and fourth vertices can be those of any pinned edge whose image lies
in the path component of the edge between them; the others are transported along the path.

## Main definitions and results

* `HigherCat.Bridge.IsLevelZigzag`: the data in the given space.
* `HigherCat.Bridge.IsLevelZigzag.exists_pinned`: the data in the pinned space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The arrow of a path of triangles. -/
noncomputable abbrev copyArrow (q : HoArrow (constSimplicialSpace ((Y _⦋2⦌) _⦋0⦌))) : HoArrow (Y _⦋2⦌) :=
  q.map (constMap (Y _⦋2⦌))

/-- The arrow of a vertex of a path of triangles. -/
noncomputable abbrev copyVertex (q : HoArrow (constSimplicialSpace ((Y _⦋2⦌) _⦋0⦌))) (v : Fin 3) :
    HoArrow (Y _⦋0⦌) :=
  (copyArrow q).map (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op)

/-- A 4-simplex with a path `q` from its last triangle to its first, a unit and a counit with
sides given by `q`, and whiskerings of them, the first zigzag invertible and the second with a
section. -/
structure IsLevelZigzag (z : levelPoint Y 4) (q : HoArrow (constSimplicialSpace ((Y _⦋2⦌) _⦋0⦌)))
    (η ε : HoArrow (Y _⦋1⦌)) : Prop where
  src_copy : q.src = triangleOf Y z 2 3 4
  tgt_copy : q.tgt = triangleOf Y z 0 1 2
  src_unit : η.src = edgeOf Y z 1 1
  tgt_unit : η.tgt = edgeOf Y z 1 3
  unit_source : η.map (Y.δ 1) = HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) z)
  unit_target : HoArrow.IsComposite (η.map (Y.δ 0)) (copyVertex q 1)
    (HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) z))
  src_counit : ε.src = edgeOf Y z 0 2
  tgt_counit : ε.tgt = edgeOf Y z 2 2
  counit_source : HoArrow.IsComposite (ε.map (Y.δ 1)) (copyVertex q 0)
    (HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 0) z))
  counit_target : ε.map (Y.δ 0) = HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) z)
  right_zigzag : ∃ W V : HoArrow (Y _⦋2⦌), ∃ r : HoArrow (Y _⦋1⦌),
    W.src = triangleOf Y z 0 1 1 ∧ W.tgt = triangleOf Y z 0 1 3 ∧
    W.map (Y.δ 2) = HoArrow.id (edgeOf Y z 0 1) ∧ W.map (Y.δ 0) = η ∧
    V.src = triangleOf Y z 0 2 3 ∧ V.tgt = triangleOf Y z 2 2 3 ∧
    V.map (Y.δ 2) = ε ∧ V.map (Y.δ 0) = HoArrow.id (edgeOf Y z 2 3) ∧
    HoArrow.IsComposite (W.map (Y.δ 1)) (V.map (Y.δ 1)) r ∧ r.IsIso
  left_zigzag : ∃ W V : HoArrow (Y _⦋2⦌), ∃ r s : HoArrow (Y _⦋1⦌),
    W.src = triangleOf Y z 3 3 4 ∧ W.tgt = triangleOf Y z 1 3 4 ∧
    HoArrow.IsComposite ((copyVertex q 1).map (Y.σ 0)) η (W.map (Y.δ 2)) ∧
    W.map (Y.δ 0) = HoArrow.id (edgeOf Y z 3 4) ∧
    V.src = triangleOf Y z 1 2 4 ∧ V.tgt = triangleOf Y z 1 2 2 ∧
    V.map (Y.δ 2) = HoArrow.id (edgeOf Y z 1 2) ∧
    HoArrow.IsComposite ((copyArrow q).map (Y.δ 1)) ε (V.map (Y.δ 0)) ∧
    HoArrow.IsComposite (W.map (Y.δ 1)) (V.map (Y.δ 1)) r ∧
    HoArrow.IsComposite s r (HoArrow.id (edgeOf Y z 1 2))

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- An object over the start of a path, pinned through the path. -/
theorem exists_pinned_start (e : HoArrow (constSimplicialSpace ((Y _⦋0⦌) _⦋0⦌)))
    (x : levelPoint (pinned Y) 0) (hx : mapPoint (pinnedι Y) x = e.tgt) :
    ∃ (y : levelPoint (pinned Y) 0) (κ : (isPinned_pinned hrows hcols).Cell y x),
      pinnedImage κ = e.map (constMap (Y _⦋0⦌)) ∧ mapPoint (pinnedι Y) y = e.src := by
  have := (hrows (op ⦋0⦌)).1 0
  let hK : IsSegalSpace (constSimplicialSpace ((Y _⦋0⦌) _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hK) e (p := ⟨e.src⟩) (q := ⟨e.tgt⟩) rfl rfl
  have := HoPoint.isIso_constSpace f
  obtain ⟨y, k, hk, hi, hy, -⟩ := exists_pinned_transport hrows hcols x (HoPoint.arrow (inv f))
    hx.symm
  refine ⟨y, inv k, ?_, hy⟩
  have h := (HoPoint.isComposite_arrow (inv f) f).map (constMap (Y _⦋0⦌))
  rw [IsIso.inv_hom_id, HoPoint.arrow_id, HoArrow.map_id_arrow, ← hk, hf] at h
  exact HoArrow.eq_of_inverse (hrows _) h (isComposite_pinnedImage_inv k).2

/-- A pinned 4-simplex over a given one, with a given edge up to paths between the third and fourth
vertices and with cells over the vertices of the path. -/
theorem exists_pinned_simplex {z : levelPoint Y 4} {q : HoArrow (constSimplicialSpace ((Y _⦋2⦌) _⦋0⦌))}
    (hs : q.src = triangleOf Y z 2 3 4) (ht : q.tgt = triangleOf Y z 0 1 2)
    (c : levelPoint (pinned Y) 1)
    (hc : SSet.π₀.mk (mapPoint (pinnedι Y) c) = SSet.π₀.mk (edgeOf Y z 2 3)) :
    ∃ ω : levelPoint (pinned Y) 4, mapPoint (pinnedι Y) ω = z ∧
      SSet.π₀.mk (edgeOf (pinned Y) ω 2 3) = SSet.π₀.mk c ∧
      (∃ κ : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) ω)
          (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 0) ω), pinnedImage κ = copyVertex q 0) ∧
      (∃ κ : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)
          (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω), pinnedImage κ = copyVertex q 1) ∧
      ∃ κ : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 4) ω)
          (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) ω), pinnedImage κ = copyVertex q 2 := by
  -- the pinned edge
  have := (hrows (op ⦋1⦌)).1 0
  let hK : IsSegalSpace (constSimplicialSpace ((Y _⦋1⦌) _⦋0⦌)) := isSegalSpace_const _
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (hZ := hK) (p := ⟨mapPoint (pinnedι Y) c⟩)
    (q := ⟨edgeOf Y z 2 3⟩) hc
  obtain ⟨d, -, -, -, hd, hπ⟩ :=
    exists_pinned_transport hrows hcols c (HoPoint.arrow i.hom) rfl
  replace hd : mapPoint (pinnedι Y) d = edgeOf Y z 2 3 := hd
  -- the paths of the vertices
  let e (v : Fin 3) : HoArrow (constSimplicialSpace ((Y _⦋0⦌) _⦋0⦌)) :=
    q.map (constSpaceMap ((Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op).app (op ⦋0⦌)))
  have he : ∀ v, (e v).map (constMap (Y _⦋0⦌)) = copyVertex q v := fun v => by
    rw [HoArrow.map_map, constMap_naturality, ← HoArrow.map_map]
  have hes : ∀ v, (e v).src = levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ (![2, 3, 4] v)) z :=
    fun v => by
    refine (HoArrow.src_map _ _).trans ((congrArg (levelMap _) hs).trans ?_)
    refine IsPinned.levelMap_levelMap ?_ z
    fin_cases v <;> decide
  have het : ∀ v, (e v).tgt = levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ (![0, 1, 2] v)) z :=
    fun v => by
    refine (HoArrow.tgt_map _ _).trans ((congrArg (levelMap _) ht).trans ?_)
    refine IsPinned.levelMap_levelMap ?_ z
    fin_cases v <;> decide
  -- the pins
  have h₂ : mapPoint (pinnedι Y) (startOf d) = levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) z :=
    (levelMap_mapPoint (pinnedι Y) _ d).symm.trans ((congrArg (levelMap _) hd).trans
      (IsPinned.levelMap_edge_vertex z (by decide)).1)
  have h₃ : mapPoint (pinnedι Y) (endOf d) = levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) z :=
    (levelMap_mapPoint (pinnedι Y) _ d).symm.trans ((congrArg (levelMap _) hd).trans
      (IsPinned.levelMap_edge_vertex z (by decide)).2)
  obtain ⟨x₀, k₀, hk₀, -, hx₀, -⟩ := exists_pinned_transport hrows hcols (startOf d) (e 0)
    ((hes 0).trans h₂.symm)
  obtain ⟨x₁, k₁, hk₁, -, hx₁, -⟩ := exists_pinned_transport hrows hcols (endOf d) (e 1)
    ((hes 1).trans h₃.symm)
  obtain ⟨x₄, k₂, hk₂, hx₄⟩ := exists_pinned_start hrows hcols (e 2) (startOf d)
    (h₂.trans (het 2).symm)
  obtain ⟨ω, rfl, hv⟩ := exists_pinned_point z ![x₀, x₁, startOf d, endOf d, x₄] (by
    intro v
    fin_cases v
    exacts [hx₀.trans (het 0), hx₁.trans (het 1), h₂, h₃, hx₄.trans (hes 2)])
  refine ⟨ω, rfl, (congrArg SSet.π₀.mk (pinned_point_ext ?_ fun v => ?_)).trans hπ, ?_⟩
  · exact (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 2 3).trans hd.symm
  · fin_cases v
    · refine (IsPinned.levelMap_levelMap ?_ ω).trans ((hv 2).trans ?_)
      · decide
      · exact congrArg (levelMap · d) (by decide : SimplexCategory.δ (1 : Fin 2) =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    · refine (IsPinned.levelMap_levelMap ?_ ω).trans ((hv 3).trans ?_)
      · decide
      · exact congrArg (levelMap · d) (by decide : SimplexCategory.δ (0 : Fin 2) =
          SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  · have key : ∀ {i j : Fin 5} {x y : levelPoint (pinned Y) 0} (v : Fin 3),
        levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ i) ω = x →
        levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ j) ω = y →
        (∃ κ : (isPinned_pinned hrows hcols).Cell x y, pinnedImage κ = copyVertex q v) →
        ∃ κ : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ i) ω)
          (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ j) ω), pinnedImage κ = copyVertex q v := by
      rintro i j _ _ v rfl rfl h
      exact h
    exact ⟨key 0 (hv 2) (hv 0) ⟨k₀, hk₀.trans (he 0)⟩,
      key 1 (hv 3) (hv 1) ⟨k₁, hk₁.trans (he 1)⟩, key 2 (hv 4) (hv 2) ⟨k₂, hk₂.trans (he 2)⟩⟩

variable {ω : levelPoint (pinned Y) 4} {q : HoArrow (constSimplicialSpace ((Y _⦋2⦌) _⦋0⦌))}

/-- The invertible cells between the two copies of the short sides, over the path. -/
theorem exists_pinned_copies (hs : q.src = triangleOf Y (mapPoint (pinnedι Y) ω) 2 3 4)
    (ht : q.tgt = triangleOf Y (mapPoint (pinnedι Y) ω) 0 1 2)
    (κ₀ : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 0) ω)) (h₀ : pinnedImage κ₀ = copyVertex q 0)
    (κ₁ : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω)) (h₁ : pinnedImage κ₁ = copyVertex q 1)
    (κ₂ : (isPinned_pinned hrows hcols).Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 4) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) ω)) (h₂ : pinnedImage κ₂ = copyVertex q 2) :
    ∃ (A : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 3 4) (edgeOf _ ω 1 2))
      (B : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 2 3) (edgeOf _ ω 0 1)),
      IsIso A ∧ IsIso B ∧
      pinnedImage ((isPinned_pinned hrows hcols).sourceCell (by decide) (by decide) A) =
        (copyVertex q 1).map (Y.σ 0) ∧
      pinnedImage ((isPinned_pinned hrows hcols).hcomp (ω := ω) (i := 2) (j := 3) (k := 4)
        (i' := 0) (j' := 1) (k' := 2) (by decide) (by decide) (by decide) (by decide) B A) =
        (copyArrow q).map (Y.δ 1) := by
  have hW := isPinned_pinned hrows hcols
  have hQs : (copyArrow q).src = triangleOf Y (mapPoint (pinnedι Y) ω) 2 3 4 :=
    (constMap_app_zero_apply _ _).trans hs
  have hQt : (copyArrow q).tgt = triangleOf Y (mapPoint (pinnedι Y) ω) 0 1 2 :=
    (constMap_app_zero_apply _ _).trans ht
  have hQ : (copyArrow q).IsIso := by
    have := (hrows (op ⦋2⦌)).1 0
    let hK : IsSegalSpace (constSimplicialSpace ((Y _⦋2⦌) _⦋0⦌)) := isSegalSpace_const _
    obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hK) q (p := ⟨q.src⟩) (q := ⟨q.tgt⟩) rfl rfl
    exact HoArrow.IsIso.map _ (hf ▸ (HoPoint.isIso_iff f).1 (HoPoint.isIso_constSpace f))
  have hd : ∀ (v : Fin 3) (θ : ⦋0⦌ ⟶ ⦋1⦌) (φ : ⦋1⦌ ⟶ ⦋2⦌),
      θ ≫ φ = SimplexCategory.const ⦋0⦌ ⦋2⦌ v →
      ((copyArrow q).map (Y.map φ.op)).map (Y.map θ.op) = copyVertex q v := fun v θ φ e => by
    rw [HoArrow.map_map, ← Functor.map_comp, ← op_comp, e]
  obtain ⟨A, hA⟩ := exists_edgeCell_lift hrows hcols (e := edgeOf _ ω 3 4)
    (e' := edgeOf _ ω 1 2) ((copyArrow q).map (Y.δ 0))
    ((HoArrow.src_map _ _).trans ((congrArg (levelMap _) hQs).trans
      ((IsPinned.levelMap_δ_zero _ (by decide) (by decide)).trans
        (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 3 4).symm)))
    ((HoArrow.tgt_map _ _).trans ((congrArg (levelMap _) hQt).trans
      ((IsPinned.levelMap_δ_zero _ (by decide) (by decide)).trans
        (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 1 2).symm)))
    (IsPinned.levelMap_edge_vertex ω (by decide)).1 (IsPinned.levelMap_edge_vertex ω (by decide)).1
    κ₁ (h₁.trans (hd 1 _ _ (by decide)).symm)
    (IsPinned.levelMap_edge_vertex ω (by decide)).2 (IsPinned.levelMap_edge_vertex ω (by decide)).2
    κ₂ (h₂.trans (hd 2 _ _ (by decide)).symm)
  obtain ⟨Q, hQ', hQA⟩ := exists_triangle_lift_zero hrows hcols (by decide) (by decide) (by decide)
    (by decide) (copyArrow q) hQs hQt A hA κ₀ h₀
  refine ⟨A, hW.face _ (IsPinned.levelMap_δ_two ω 2 3 4) (IsPinned.levelMap_δ_two ω 0 1 2) Q,
    isIso_of_isIso_image hrows hcols A (hA ▸ hQ.map _),
    isIso_of_isIso_image hrows hcols _ ?_, ?_, ?_⟩
  · rw [pinnedImage_face hrows hcols, hQ']
    exact hQ.map _
  · rw [IsPinned.sourceCell, pinnedImage_degenerateCell hrows hcols]
    refine congrArg (HoArrow.map _) ((congrArg pinnedImage (hW.cell_zero_eq _ κ₁)).trans h₁)
  · rw [hW.hcomp_eq_face Q rfl hQA, pinnedImage_face hrows hcols, hQ']
    rfl

include hrows hcols in
/-- Zigzag data in the pinned space over such data in the given one, with the given edge up to
paths. -/
theorem IsLevelZigzag.exists_pinned {z : levelPoint Y 4} {η ε : HoArrow (Y _⦋1⦌)}
    (h : IsLevelZigzag z q η ε) (c : levelPoint (pinned Y) 1)
    (hc : SSet.π₀.mk (mapPoint (pinnedι Y) c) = SSet.π₀.mk (edgeOf Y z 2 3)) :
    ∃ (ω : levelPoint (pinned Y) 4)
      (a : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 1 2) (edgeOf _ ω 3 4))
      (b : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 0 1) (edgeOf _ ω 2 3))
      (_ : IsIso a) (_ : IsIso b)
      (η' : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 1 1) (edgeOf _ ω 1 3))
      (ε' : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 0 2) (edgeOf _ ω 2 2)),
      mapPoint (pinnedι Y) ω = z ∧
      SSet.π₀.mk (edgeOf (pinned Y) ω 2 3) = SSet.π₀.mk c ∧
      IsSplitEpi ((isPinned_pinned hrows hcols).leftZigzag a b η' ε') ∧
      IsIso ((isPinned_pinned hrows hcols).rightZigzag η' ε') := by
  have hW := isPinned_pinned hrows hcols
  obtain ⟨ω, rfl, hπ, ⟨κ₀, h₀⟩, ⟨κ₁, h₁⟩, κ₂, h₂⟩ :=
    exists_pinned_simplex hrows hcols h.src_copy h.tgt_copy c hc
  obtain ⟨A, B, hA, hB, hsA, hBA⟩ :=
    exists_pinned_copies hrows hcols h.src_copy h.tgt_copy κ₀ h₀ κ₁ h₁ κ₂ h₂
  have := isIso_cell_zero hrows hcols κ₀
  have := isIso_cell_zero hrows hcols κ₁
  -- the unit and the counit
  obtain ⟨η', hη⟩ := exists_edgeCell_lift hrows hcols η
    (h.src_unit.trans (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 1 1).symm)
    (h.tgt_unit.trans (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 1 3).symm)
    (IsPinned.levelMap_edge_vertex ω (by decide)).1 (IsPinned.levelMap_edge_vertex ω (by decide)).1
    (𝟙 _) ((pinnedImage_id _).trans
      ((congrArg HoArrow.id (levelMap_mapPoint (pinnedι Y) _ ω).symm).trans h.unit_source.symm))
    (IsPinned.levelMap_edge_vertex ω (by decide)).2 (IsPinned.levelMap_edge_vertex ω (by decide)).2
    (inv κ₁) (Eq.symm (HoArrow.eq_of_inverse (hrows _) (isComposite_pinnedImage_inv κ₁).1
      (h₁.symm ▸ h.unit_target)))
  obtain ⟨ε', hε⟩ := exists_edgeCell_lift hrows hcols ε
    (h.src_counit.trans (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 0 2).symm)
    (h.tgt_counit.trans (IsPinned.mapPoint_edgeOf (pinnedι Y) ω 2 2).symm)
    (IsPinned.levelMap_edge_vertex ω (by decide)).1 (IsPinned.levelMap_edge_vertex ω (by decide)).1
    (inv κ₀) (Eq.symm (HoArrow.eq_of_inverse (hrows _) (isComposite_pinnedImage_inv κ₀).1
      (h₀.symm ▸ h.counit_source)))
    (IsPinned.levelMap_edge_vertex ω (by decide)).2 (IsPinned.levelMap_edge_vertex ω (by decide)).2
    (𝟙 _) ((pinnedImage_id _).trans
      ((congrArg HoArrow.id (levelMap_mapPoint (pinnedι Y) _ ω).symm).trans h.counit_target.symm))
  refine ⟨ω, inv A, inv B, inferInstance, inferInstance, η', ε', rfl, hπ, ?_, ?_⟩
  · obtain ⟨W, V, r, s, hWs, hWt, hW₂, hW₀, hVs, hVt, hV₂, hV₀, hr, hs⟩ := h.left_zigzag
    rw [IsPinned.leftZigzag, IsPinned.copyCounit]
    simp only [IsIso.inv_inv]
    obtain ⟨c₁, hc₁, ⟨e₁, _, h₁'⟩, -⟩ := exists_whisker_right hrows hcols
      (i := 3) (j := 3) (k := 4) (i' := 1) (by decide) (by decide) (by decide)
      (hW.sourceCell (by decide) (by decide) A ≫ η') W hWs hWt
      (pinnedImage_comp_eq (hrows _) _ _ hsA hη hW₂).symm hW₀
    obtain ⟨c₂, hc₂, -, e₂, _, h₂'⟩ := exists_whisker_left hrows hcols
      (i := 1) (j := 2) (k := 4) (k' := 2) (by decide) (by decide) (by decide)
      (hW.hcomp (by decide) (by decide) (by decide) (by decide) B A ≫ ε') V hVs hVt
      (pinnedImage_comp_eq (hrows _) _ _ hBA hε hV₀).symm hV₂
    have e : pinnedImage (c₁ ≫ c₂) = r := pinnedImage_comp_eq (hrows _) c₁ c₂ hc₁ hc₂ hr
    obtain ⟨⟨g, hg⟩⟩ := isSplitEpi_of_image hrows hcols (c₁ ≫ c₂) (v := s)
      (by rw [e, IsPinned.mapPoint_edgeOf]; exact hs)
    refine IsSplitEpi.mk' ⟨e₂ ≫ g ≫ e₁, ?_⟩
    rw [h₁', h₂'] at hg
    rw [← cancel_mono e₂]
    simpa only [Category.assoc, Category.id_comp, Category.comp_id] using
      congrArg (e₂ ≫ ·) hg
  · obtain ⟨W, V, r, hWs, hWt, hW₂, hW₀, hVs, hVt, hV₂, hV₀, hr, hi⟩ := h.right_zigzag
    obtain ⟨c₁, hc₁, ⟨e₁, _, h₁'⟩, -⟩ := exists_whisker_left hrows hcols
      (i := 0) (j := 1) (k := 1) (k' := 3) (by decide) (by decide) (by decide) η' W hWs hWt
      (hW₀.trans hη.symm) hW₂
    obtain ⟨c₂, hc₂, -, e₂, _, h₂'⟩ := exists_whisker_right hrows hcols
      (i := 0) (j := 2) (k := 3) (i' := 2) (by decide) (by decide) (by decide) ε' V hVs hVt
      (hV₂.trans hε.symm) hV₀
    have e : pinnedImage (c₁ ≫ c₂) = r := pinnedImage_comp_eq (hrows _) c₁ c₂ hc₁ hc₂ hr
    have := isIso_of_isIso_image hrows hcols (c₁ ≫ c₂) (by rw [e]; exact hi)
    rw [h₁', h₂', Category.assoc, isIso_comp_left_iff, ← Category.assoc, isIso_comp_right_iff]
      at this
    exact this

end HigherCat.Bridge

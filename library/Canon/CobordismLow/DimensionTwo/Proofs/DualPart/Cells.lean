import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainDescent
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiagonalMirror
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairModel
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers

/-!
# Adjunction cells of a complete space lift to its pinned space

In a complete Segal space an invertible arrow comes from a path of objects. So, when the rows are
complete, a 4-simplex presenting an adjunction is covered by one of the pinned space with a given
pinned edge over its right adjoint, and, read backwards, presents one with the two adjoints
exchanged.

## Main results

* `CobordismLow.DimensionTwo.DualPart.isPath_of_isIso`
* `CobordismLow.DimensionTwo.DualPart.exists_pinned_adjunction`
* `CobordismLow.DimensionTwo.DualPart.exists_isAdjunctionCell_reverseFirst`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CobordismLow.DimensionTwo.DualPart

/-- In a complete Segal space every invertible arrow comes from a path of objects. -/
theorem isPath_of_isIso {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    (hc : IsCompleteSegalSpace Z) {p q : HoPoint hZ} (f : p ⟶ q) [IsIso f] : HoPoint.IsPath f := by
  obtain ⟨k, hk⟩ := SSet.π₀.mk_surjective (f : SSet.π₀ (mapSpace Z p.point q.point))
  obtain ⟨a, P, Q, hP₀, hP₁, hQ₀, hQ₁, hkP⟩ :=
    mapSpace.exists_eq_pathPoint Z (SSet.yonedaEquiv.symm k)
  have ha : IsInvertible Z a := by
    refine (isInvertible_iff_pathPoint Z hZ.1 a P Q hP₀ hP₁ hQ₀ hQ₁).2 ?_
    rw [← hkP, Equiv.apply_symm_apply, hk]
    have h₁ := HoPoint.isComposite_composite hZ f (inv f)
    have h₂ := HoPoint.isComposite_composite hZ (inv f) f
    rw [show HoPoint.composite hZ f (inv f) = SSet.π₀.mk (mapSpace.idPoint Z p.point) from
      IsIso.hom_inv_id f] at h₁
    rw [show HoPoint.composite hZ (inv f) f = SSet.π₀.mk (mapSpace.idPoint Z q.point) from
      IsIso.inv_hom_id f] at h₂
    exact ⟨⟨_, h₁⟩, _, h₂⟩
  have hmem : a ∈ (invSpace Z).obj (op ⦋0⦌) := fun i => by
    rwa [show SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id_apply]
  -- a path to a degenerate arrow
  obtain ⟨c, hz⟩ := hc.2.bijective_mapπ₀.2 (SSet.π₀.mk (X := invSpace Z) ⟨a, hmem⟩)
  obtain ⟨z, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hz
  have := hZ.1 0
  have := hZ.1 1
  have hz' : SSet.π₀.mk a = SSet.π₀.mk ((Z.σ 0).app (op ⦋0⦌) z) :=
    (SSet.mapπ₀_mk (invSpace Z).ι _).symm.trans
      ((congrArg (SSet.mapπ₀ (invSpace Z).ι) hz.symm).trans (SSet.mapπ₀_mk (invSpace Z).ι _))
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋1⦌) hz'
  let π : mapSpace Z p.point q.point ⟶ Z _⦋1⦌ := hoPullback.fst _ _
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : Fibration π := fibration_hoPullback_fst _ _
  have hfst : π.app (op ⦋0⦌) k = a := by
    have h := congrArg (fun t => SSet.yonedaEquiv (t ≫ π)) hkP
    rwa [show mapSpace.pathPoint Z a P Q hP₀ hP₁ hQ₀ hQ₁ ≫ π = SSet.const a from
      hoPullback.mk_fst ..,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
  obtain ⟨y, hy, hyγ⟩ := Canon.exists_lift_edge π k 1 γ.edge (γ.src_eq.trans hfst.symm)
  have hk' : SSet.π₀.mk ((mapSpace Z p.point q.point).δ 0 y) = f :=
    ((SSet.π₀.sound (SSet.Edge.mk y hy rfl)).symm).trans hk
  obtain ⟨a', P', Q', hP₀', hP₁', hQ₀', hQ₁', hk₁⟩ := mapSpace.exists_eq_pathPoint Z
    (SSet.yonedaEquiv.symm ((mapSpace Z p.point q.point).δ 0 y))
  have ha' : a' = (Z.σ 0).app (op ⦋0⦌) z := by
    have h := congrArg (fun t => SSet.yonedaEquiv (t ≫ π)) hk₁
    rw [show mapSpace.pathPoint Z a' P' Q' hP₀' hP₁' hQ₀' hQ₁' ≫ π = SSet.const a' from
      hoPullback.mk_fst ..,
      SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
    exact h.symm.trans ((SSet.δ_naturality_apply π 0 y).trans ((congrArg _ hyγ).trans γ.tgt_eq))
  subst ha'
  have hz₀ : ∀ i, (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
      ((Z.σ 0).app (op ⦋0⦌) z) = z := fun i => by
    show (Z.map (SimplexCategory.σ 0).op ≫ Z.map _).app (op ⦋0⦌) z = z
    rw [← Functor.map_comp, ← op_comp,
      show SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ 0 = 𝟙 _ from Subsingleton.elim _ _,
      op_id, CategoryTheory.Functor.map_id]
    rfl
  have hσ : ((constMap Z).app (op ⦋1⦌)).app (op ⦋0⦌) z = (Z.σ 0).app (op ⦋0⦌) z :=
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (Z.map θ.op).app (op ⦋0⦌) z) (Subsingleton.elim _ _)
  let g : HoArrow (constSimplicialSpace (Z _⦋0⦌)) := ⟨p.point, q.point, SSet.π₀.mk (SSet.yonedaEquiv
    (mapSpace.pathPoint (constSimplicialSpace (Z _⦋0⦌)) z P' Q'
      (hP₀'.trans (congrArg SSet.const (hz₀ 0))) hP₁'
      (hQ₀'.trans (congrArg SSet.const (hz₀ 1))) hQ₁'))⟩
  refine ⟨g, rfl, rfl, ?_⟩
  refine (HoArrow.map_mk_pathPoint (constMap Z) (constMap_app_zero_apply Z _)
    (constMap_app_zero_apply Z _) z P' Q' _ _ _ _).trans ?_
  refine congrArg (fun w => (⟨p.point, q.point, w⟩ : HoArrow Z)) (Eq.trans ?_ hk')
  refine congrArg SSet.π₀.mk (Eq.trans (congrArg SSet.yonedaEquiv ?_) (Equiv.apply_symm_apply _ _))
  rw [hk₁]
  exact mapSpace.pathPoint_ext hσ
    (by rw [constMap_app_zero]; exact Category.comp_id _)
    (by rw [constMap_app_zero]; exact Category.comp_id _) _ _ _ _ _ _ _ _

/-- Objects joined by an arrow of a constant simplicial space are in one path component. -/
theorem π₀_eq_of_constArrow {K : SSet.{u}} (g : HoArrow (constSimplicialSpace K)) :
    SSet.π₀.mk g.src = SSet.π₀.mk g.tgt := by
  obtain ⟨x, y, k⟩ := g
  obtain ⟨k, rfl⟩ := SSet.π₀.mk_surjective k
  obtain ⟨c, ⟨e₁⟩, ⟨e₂⟩⟩ := mapSpace.exists_edges (constSimplicialSpace K) k
  exact (SSet.π₀.sound e₁).symm.trans (SSet.π₀.sound e₂)

/-- In a complete Segal space isomorphic objects are in one path component. -/
theorem π₀_eq_of_isIso_arrow {Z : SimplicialObject SSet.{u}} (hc : IsCompleteSegalSpace Z)
    (e : HoArrow Z) (he : e.IsIso) : SSet.π₀.mk e.src = SSet.π₀.mk e.tgt := by
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hc.1) e (p := ⟨e.src⟩) (q := ⟨e.tgt⟩) rfl rfl
  have : IsIso f := (HoPoint.isIso_iff f).2 (by rw [hf]; exact he)
  obtain ⟨g, hs, ht, -⟩ := isPath_of_isIso hc f
  exact (congrArg SSet.π₀.mk hs).symm.trans
    ((π₀_eq_of_constArrow g).trans (congrArg SSet.π₀.mk ht))

/-- A one-sided inverse of an invertible arrow is two-sided. -/
theorem isComposite_swap {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z) {f g : HoArrow Z}
    {x : (Z _⦋0⦌) _⦋0⦌} (hf : f.IsIso) (h : HoArrow.IsComposite f g (HoArrow.id x)) :
    HoArrow.IsComposite g f (HoArrow.id f.tgt) ∧ g.IsIso := by
  obtain ⟨h₁, h₂, h₃⟩ := h.endpoints
  obtain ⟨x', y, k⟩ := f
  obtain rfl : x = x' := h₂
  obtain ⟨b, rfl⟩ := HoPoint.exists_arrow_eq (hZ := hZ) g (p := ⟨y⟩) (q := ⟨x⟩) h₁.symm h₃.symm
  obtain ⟨a, ha⟩ : ∃ a : (⟨x⟩ : HoPoint hZ) ⟶ ⟨y⟩, HoPoint.arrow a = ⟨x, y, k⟩ := ⟨k, rfl⟩
  rw [← ha] at hf h
  have : IsIso a := (HoPoint.isIso_iff a).2 hf
  have e : a ≫ b = 𝟙 _ := (HoPoint.isComposite_arrow_iff a b (𝟙 _)).1 h
  obtain rfl : b = inv a := IsIso.eq_inv_of_hom_inv_id e
  have hb : HoArrow.IsComposite (HoPoint.arrow (inv a)) (HoPoint.arrow a) (HoArrow.id y) :=
    (HoPoint.isComposite_arrow_iff (inv a) a (𝟙 _)).2 (IsIso.inv_hom_id a)
  refine ⟨?_, (HoPoint.isIso_iff (inv a)).1 inferInstance⟩
  show HoArrow.IsComposite (HoPoint.arrow (inv a)) ⟨x, y, k⟩ (HoArrow.id y)
  rw [← ha]
  exact hb

section Lift

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- A horizontal composite with an identity first fixes the source of the second factor. -/
theorem map_source_of_sides {W : HoArrow (Y _⦋2⦌)} {η : HoArrow (Y _⦋1⦌)} {e : levelPoint Y 1}
    (h₂ : W.map (Y.δ 2) = HoArrow.id e) (h₀ : W.map (Y.δ 0) = η) :
    η.map (Y.δ 1) = HoArrow.id (endOf e) := by
  have hδ : Y.δ (0 : Fin 3) ≫ Y.δ (1 : Fin 2) = Y.δ (2 : Fin 3) ≫ Y.δ (0 : Fin 2) := by
    simp only [SimplicialObject.δ]
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) by decide]
  rw [← h₀, HoArrow.map_map, hδ, ← HoArrow.map_map, h₂, HoArrow.map_id_arrow]
  rfl

/-- A horizontal composite with an identity second fixes the target of the first factor. -/
theorem map_target_of_sides {W : HoArrow (Y _⦋2⦌)} {η : HoArrow (Y _⦋1⦌)} {e : levelPoint Y 1}
    (h₂ : W.map (Y.δ 2) = η) (h₀ : W.map (Y.δ 0) = HoArrow.id e) :
    η.map (Y.δ 0) = HoArrow.id (startOf e) := by
  have hδ : Y.δ (2 : Fin 3) ≫ Y.δ (0 : Fin 2) = Y.δ (0 : Fin 3) ≫ Y.δ (1 : Fin 2) := by
    simp only [SimplicialObject.δ]
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) by decide]
  rw [← h₂, HoArrow.map_map, hδ, ← HoArrow.map_map, h₀, HoArrow.map_id_arrow]
  rfl

/-- The vertices of the image of an arrow of triangles along a side. -/
theorem map_map_vertex (T : HoArrow (Y _⦋2⦌)) (φ : ⦋1⦌ ⟶ ⦋2⦌) (θ : ⦋0⦌ ⟶ ⦋1⦌) {v : Fin 3}
    (e : θ ≫ φ = SimplexCategory.const ⦋0⦌ ⦋2⦌ v) :
    (T.map (Y.map φ.op)).map (Y.map θ.op) =
      T.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op) := by
  rw [HoArrow.map_map, ← Functor.map_comp, ← op_comp, e]

include hrows in
/-- The copy of a unit has its target over the vertex of the path. -/
theorem unit_target_of_copy {T' : HoArrow (Y _⦋2⦌)} {η η' : HoArrow (Y _⦋1⦌)} {x : levelPoint Y 0}
    (hT' : T'.IsIso)
    (hη : HoArrow.IsComposite (((T'.map (Y.δ 0)).map (Y.δ 1)).map (Y.σ 0)) η η')
    (hη' : η'.map (Y.δ 0) = HoArrow.id x) :
    HoArrow.IsComposite (η.map (Y.δ 0))
      (T'.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op))
      (HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) T'.tgt)) := by
  have hσ : ∀ u : HoArrow (Y _⦋0⦌), (u.map (Y.σ 0)).map (Y.δ 0) = u := fun u => by
    have h : Y.σ (0 : Fin 1) ≫ Y.δ (0 : Fin 2) = 𝟙 _ := Y.δ_comp_σ_self (i := 0)
    rw [HoArrow.map_map, h, HoPoint.map_id_arrow_eq]
  have h := hη.map (Y.δ 0)
  rw [hσ, hη'] at h
  simp only [SimplicialObject.δ] at h ⊢
  rw [map_map_vertex T' (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ (1 : Fin 2))
    (v := 1) (by decide)] at h
  exact (isComposite_swap (hrows _) (hT'.map _) h).1

include hrows in
/-- The copy of a counit has its source over the vertex of the path. -/
theorem counit_source_of_copy {T' : HoArrow (Y _⦋2⦌)} {ε ε' : HoArrow (Y _⦋1⦌)}
    {x : levelPoint Y 0} (hT' : T'.IsIso) (hε : HoArrow.IsComposite (T'.map (Y.δ 1)) ε ε')
    (hε' : ε'.map (Y.δ 1) = HoArrow.id x) :
    HoArrow.IsComposite (ε.map (Y.δ 1))
      (T'.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op))
      (HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) T'.tgt)) := by
  have h := hε.map (Y.δ 1)
  rw [hε'] at h
  simp only [SimplicialObject.δ] at h ⊢
  rw [map_map_vertex T' (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (1 : Fin 2))
    (v := 0) (by decide)] at h
  exact (isComposite_swap (hrows _) (hT'.map _) h).1

include hrows in
/-- An adjunction cell of a space whose row of triangles is complete has a path from its last
triangle to its first, with a unit, a counit and their zigzags. -/
theorem exists_isLevelZigzag (hc : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 4}
    (h : AdmitsAdjoints.IsAdjunctionCell Y z) : ∃ q η ε, IsLevelZigzag z q η ε := by
  obtain ⟨T, T', η, ε, η', ε', lη, εl, ηr, rε, hTs, hTt, hTT', hT'T, hηs, hηt, hεs, hεt, hη',
    hε', ⟨W₁, hW₁s, hW₁t, hW₁₂, hW₁₀, hW₁₁⟩, ⟨V₁, hV₁s, hV₁t, hV₁₂, hV₁₀, hV₁₁⟩,
    ⟨W₂, hW₂s, hW₂t, hW₂₂, hW₂₀, hW₂₁⟩, ⟨V₂, hV₂s, hV₂t, hV₂₂, hV₂₀, hV₂₁⟩,
    ⟨zl, hzl, hzl'⟩, ⟨zr, hzr, hzr'⟩⟩ := h
  have hT's : T'.src = triangleOf Y z 2 3 4 := hTT'.endpoints.1.symm.trans hTt
  have hT't : T'.tgt = triangleOf Y z 0 1 2 := hT'T.endpoints.1.trans hTs
  have hT'i : T'.IsIso :=
    ⟨⟨T, by rw [hT's, ← hTt]; exact hT'T⟩, ⟨T, by rw [hT't, ← hTs]; exact hTT'⟩⟩
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hrows (op ⦋2⦌)) T'
    (p := ⟨triangleOf Y z 2 3 4⟩) (q := ⟨triangleOf Y z 0 1 2⟩) hT's hT't
  have : IsIso f := (HoPoint.isIso_iff f).2 (by rw [hf]; exact hT'i)
  obtain ⟨q, hqs, hqt, hq⟩ := isPath_of_isIso hc f
  rw [hf] at hq
  have hV : ∀ v, copyVertex q v = T'.map (Y.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ v).op) :=
    fun v => by rw [copyVertex, copyArrow, hq]
  have hv : ∀ (v : Fin 3) (j : Fin 5),
      SimplexCategory.const ⦋0⦌ ⦋2⦌ v ≫ SimplexCategory.mkOfLeComp (0 : Fin 5) (0 ⊔ 1) (0 ⊔ 1 ⊔ 2)
        le_sup_left le_sup_left = SimplexCategory.const ⦋0⦌ ⦋4⦌ j →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ v) T'.tgt =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ j) z := fun v j e => by
    rw [hT't]
    exact IsPinned.levelMap_levelMap e z
  have hη₁ : η.map (Y.δ 1) = HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) z) :=
    (map_source_of_sides hW₁₂ hW₁₀).trans
      (congrArg HoArrow.id (IsPinned.levelMap_edge_vertex z (by decide)).2)
  have hε₀ : ε.map (Y.δ 0) = HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 2) z) :=
    (map_target_of_sides hV₁₂ hV₁₀).trans
      (congrArg HoArrow.id (IsPinned.levelMap_edge_vertex z (by decide)).1)
  have hη₀ : HoArrow.IsComposite (η.map (Y.δ 0)) (copyVertex q 1)
      (HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) z)) := by
    rw [hV, ← hv 1 1 (by decide)]
    exact unit_target_of_copy hrows hT'i hη' (map_target_of_sides hW₂₂ hW₂₀)
  have hε₁ : HoArrow.IsComposite (ε.map (Y.δ 1)) (copyVertex q 0)
      (HoArrow.id (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 0) z)) := by
    rw [hV, ← hv 0 0 (by decide)]
    exact counit_source_of_copy hrows hT'i hε' (map_source_of_sides hV₂₂ hV₂₀)
  have hzri : zr.IsIso := by
    have he := hzr'.endpoints
    obtain ⟨a, ha⟩ := HoPoint.exists_arrow_eq (hZ := hrows (op ⦋1⦌)) zr
      (p := ⟨edgeOf Y z 0 1⟩) (q := ⟨(T'.map (Y.δ 2)).src⟩) he.2.1.symm he.1
    obtain ⟨b, hb⟩ := HoPoint.exists_arrow_eq (hZ := hrows (op ⦋1⦌)) (T'.map (Y.δ 2))
      (p := ⟨(T'.map (Y.δ 2)).src⟩) (q := ⟨edgeOf Y z 0 1⟩) rfl he.2.2.symm
    have : IsIso b := (HoPoint.isIso_iff b).2 (by rw [hb]; exact hT'i.map _)
    have e : a ≫ b = 𝟙 _ :=
      (HoPoint.isComposite_arrow_iff a b (𝟙 _)).1 (by rw [ha, hb]; exact hzr')
    obtain rfl : a = inv b := by
      rw [← cancel_mono b, e, IsIso.inv_hom_id]
    rw [← ha]
    exact (HoPoint.isIso_iff (inv b)).1 inferInstance
  refine ⟨q, η, ε, hqs, hqt, hηs, hηt, hη₁, hη₀, hεs, hεt, hε₁, hε₀,
    ⟨W₁, V₁, zr, hW₁s, hW₁t, hW₁₂, hW₁₀, hV₁s, hV₁t, hV₁₂, hV₁₀, ?_, hzri⟩,
    ⟨W₂, V₂, zl, T.map (Y.δ 0), hW₂s, hW₂t, ?_, hW₂₀, hV₂s, hV₂t, hV₂₂, ?_, ?_, hzl'⟩⟩
  · rw [hW₁₁, hV₁₁]; exact hzr
  · simp only [SimplicialObject.δ] at hW₂₂ hη' ⊢
    rw [hW₂₂, hV, ← map_map_vertex T' (SimplexCategory.δ (0 : Fin 3))
      (SimplexCategory.δ (1 : Fin 2)) (v := 1) (by decide)]
    exact hη'
  · rw [hV₂₀, copyArrow, hq]; exact hε'
  · rw [hW₂₁, hV₂₁]; exact hzl

/-- An adjunction cell is covered by one of the pinned space with the given pinned edge over its
right adjoint. -/
theorem exists_pinned_adjunction (hc : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 4}
    (h : AdmitsAdjoints.IsAdjunctionCell Y z) (c : levelPoint (pinned Y) 1)
    (hz : SSet.π₀.mk (mapPoint (pinnedι Y) c) = SSet.π₀.mk (edgeOf Y z 2 3)) :
    ∃ (ω : levelPoint (pinned Y) 4)
      (a : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 1 2) (edgeOf _ ω 3 4))
      (b : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 0 1) (edgeOf _ ω 2 3))
      (_ : IsIso a) (_ : IsIso b)
      (η : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 1 1) (edgeOf _ ω 1 3))
      (ε : (isPinned_pinned hrows hcols).Cell (edgeOf _ ω 0 2) (edgeOf _ ω 2 2)),
      mapPoint (pinnedι Y) ω = z ∧ SSet.π₀.mk (edgeOf (pinned Y) ω 2 3) = SSet.π₀.mk c ∧
      (isPinned_pinned hrows hcols).IsTriangleData a b η ε := by
  obtain ⟨q, η, ε, hz'⟩ := exists_isLevelZigzag hrows hc h
  obtain ⟨ω, a, b, ha, hb, η', ε', hω, hπ, hl, hr⟩ := hz'.exists_pinned hrows hcols c hz
  obtain ⟨ε₁, hd⟩ := (isPinned_pinned hrows hcols).exists_isTriangleData a b η' ε' hl hr
  exact ⟨ω, a, b, ha, hb, η', ε₁, hω, hπ, hd⟩

include hrows in
/-- The rows read backwards are Segal spaces. -/
theorem isSegalSpace_reverseFirst_row (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((reverseFirst.obj Y).obj a) :=
  hrows _

include hcols in
/-- The columns read backwards are Segal spaces. -/
theorem isSegalSpace_reverseFirst_column (b : SimplexCategoryᵒᵖ) :
    IsSegalSpace (reverseFirst.obj Y ⋙ (evaluation _ _).obj b) := by
  refine ⟨fun n => (hcols b).1 n, fun m n => ?_⟩
  have key : ∀ (N : ℕ) (_ : N = n + m) (θ : ⦋n⦌ ⟶ ⦋N⦌) (φ : ⦋m⦌ ⟶ ⦋N⦌),
      (∀ i, (θ.toOrderHom i).val = i.val) → (∀ i, (φ.toOrderHom i).val = n + i.val) →
      IsHomotopyPullback ((Y ⋙ (evaluation _ _).obj b).map θ.op)
        ((Y ⋙ (evaluation _ _).obj b).map φ.op)
        ((Y ⋙ (evaluation _ _).obj b).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op)
        ((Y ⋙ (evaluation _ _).obj b).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op) := by
    rintro N rfl θ φ hθ hφ
    obtain rfl : θ = SimplexCategory.subinterval (n := n + m) 0 n (by omega) := by
      ext i : 3
      exact Fin.ext ((hθ i).trans (Nat.add_zero _).symm)
    obtain rfl : φ = SimplexCategory.subinterval (n := n + m) n m le_rfl := by
      ext i : 3
      exact Fin.ext ((hφ i).trans (Nat.add_comm _ _))
    exact (hcols b).2 n m
  have h := (isHomotopyPullback_flip_iff _ _ _ _).1 (key (m + n) (add_comm m n)
    (SimplexCategory.rev.map (SimplexCategory.subinterval (n := m + n) m n le_rfl))
    (SimplexCategory.rev.map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)))
    (fun i => ?_) (fun i => ?_))
  rotate_left
  · have hi : i.val < n + 1 := i.isLt
    show m + n + 1 - ((n + 1 - (i.val + 1)) + m + 1) = i.val
    omega
  · have hi : i.val < m + 1 := i.isLt
    show m + n + 1 - ((m + 1 - (i.val + 1)) + 0 + 1) = n + i.val
    omega
  have e₀ : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) =
      SimplexCategory.const ⦋0⦌ ⦋m⦌ 0 := by
    ext i : 3
    simp [SimplexCategory.rev_map_apply]
  have e₁ : SimplexCategory.rev.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n) := by
    ext i : 3
    simp [SimplexCategory.rev_map_apply]
  rw [← e₀, ← e₁] at h
  exact h

/-- An adjunction cell read backwards presents an adjunction with the two adjoints exchanged, up
to paths. -/
theorem exists_isAdjunctionCell_reverseFirst (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    (hc : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 4}
    (h : AdmitsAdjoints.IsAdjunctionCell Y z) :
    ∃ ω : levelPoint (reverseFirst.obj Y) 4,
      AdmitsAdjoints.IsAdjunctionCell (reverseFirst.obj Y) ω ∧
      SSet.π₀.mk (edgeOf (reverseFirst.obj Y) ω 1 2) = SSet.π₀.mk (edgeOf Y z 2 3) ∧
      SSet.π₀.mk (edgeOf (reverseFirst.obj Y) ω 2 3) = SSet.π₀.mk (edgeOf Y z 1 2) := by
  obtain ⟨c, hc', -⟩ := exists_pinned_point (edgeOf Y z 2 3)
    (fun v => markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (edgeOf Y z 2 3)))
    (fun _ => mapPoint_pinnedι_markedPoint _)
  obtain ⟨ω, a, b, _, _, η, ε, rfl, -, hd⟩ :=
    exists_pinned_adjunction hrows hcols hc h c (congrArg SSet.π₀.mk hc')
  let φ := (pinnedReverse Y).hom
  obtain ⟨A, B, _, _, η', ε', hd'⟩ := IsPinned.exists_isTriangleData_antiMap φ
    (isPinned_pinned hrows hcols) (isPinned_pinned (isSegalSpace_reverseFirst_row hrows)
      (isSegalSpace_reverseFirst_column hcols)) hd
  refine ⟨_, UnitCounitCell.map (pinnedι (reverseFirst.obj Y))
    ((isPinned_pinned (isSegalSpace_reverseFirst_row hrows)
      (isSegalSpace_reverseFirst_column hcols)).isAdjunctionCell_of_isTriangleData A B η' ε' hd'),
    ?_, ?_⟩ <;>
  · refine congrArg SSet.π₀.mk ?_
    have e : mapPoint (pinnedι (reverseFirst.obj Y)) (antiPoint φ ω) = mapPoint (pinnedι Y) ω :=
      congrArg (fun t : reverseFirst.obj (pinned Y) ⟶ reverseFirst.obj Y =>
        ((t.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) (pinnedReverse_hom_comp_pinnedι Y)
    refine (congrArg (fun x => edgeOf (reverseFirst.obj Y) x _ _) e).trans ?_
    exact edgeOf_reverseFirst _ (by decide)

end Lift

end CobordismLow.DimensionTwo.DualPart

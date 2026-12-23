import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Configuration
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerUnit
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.StrictPins

/-!
# Slabs with a unit in their last box

The last box of a slab carrying the unit of an adjunction carries one.  Conversely a slab whose
first box is invertible carries a unit as soon as its last box, with pins of the last three
vertices of its target, does: the pins extend to the slab, and the first box of the pinned slab is
invertible since its image is.

## Main results

* `CobordismLow.DimensionTwo.DualPart.IsUnitSlab.corner`, `IsUnitSlab.of_corner`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- Pasting two identifications of the short sides gives that of the long sides. -/
theorem paste_eqToHom {W : SimplicialObject (SimplicialObject SSet.{0})} (hW : IsPinned W)
    {N M : ℕ} {ω : levelPoint W N} {ω' : levelPoint W M} {i j k : Fin (N + 1)}
    {i' j' k' : Fin (M + 1)} {hij : i ≤ j} {hjk : j ≤ k} {hij' : i' ≤ j'} {hjk' : j' ≤ k'}
    (e : triangleOf W ω i j k = triangleOf W ω' i' j' k') (e₂ : edgeOf W ω i j = edgeOf W ω' i' j')
    (e₀ : edgeOf W ω j k = edgeOf W ω' j' k') (e₁ : edgeOf W ω i k = edgeOf W ω' i' k') :
    paste hW hij hjk hij' hjk' (eqToHom (congrArg HoPoint.mk e₂))
      (eqToHom (congrArg HoPoint.mk e₀)) = eqToHom (congrArg HoPoint.mk e₁) := by
  have key : ∀ {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c}
      (hx : levelMap θ x = x') (hy : levelMap θ y = y') (exy : x = y) (exy' : x' = y'),
      hW.face θ hx hy (eqToHom (congrArg HoPoint.mk exy)) = eqToHom (congrArg HoPoint.mk exy') := by
    intro a c θ x y x' y' hx hy exy exy'
    subst hx hy exy
    exact (HoPoint.map (W.map θ.op)).map_id _
  rw [paste_eq_face hW (eqToHom (congrArg HoPoint.mk e)) (key _ _ _ e e₂) (key _ _ _ e e₀)]
  exact key _ _ _ e e₁

/-- The first side of a square with invertible image is invertible. -/
theorem isIso_face_of_image {P Q : levelPoint (pinned Y) 2}
    (w : (isPinned_pinned hrows hcols).Cell P Q) {k : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k) {e e' : levelPoint (pinned Y) 1}
    (he : levelMap (SimplexCategory.δ (2 : Fin 3)) P = e)
    (he' : levelMap (SimplexCategory.δ (2 : Fin 3)) Q = e')
    (h : ((HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k)).map
      (Y.δ 2)).IsIso) :
    IsIso ((isPinned_pinned hrows hcols).face _ he he' w) := by
  refine isIso_of_isIso_image hrows hcols _ ?_
  rw [pinnedImage_face hrows hcols, pinnedImage, hw, HoArrow.map_ofEdge]
  exact h

/-- A square over a slab with given pins of its first column and of its last box. -/
theorem exists_square_lift {U : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌} {k₁ : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk₁ : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k₁ =
      ((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
    (c₀ : ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (hc₀ : (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) c₀ =
      (vertexApp Y (op ⦋2⦌) (op ⦋1⦌) (0 : Fin 3)).app (op ⦋0⦌) U) :
    ∃ k : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌,
      (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
      (((pinned Y).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) k = k₁ := by
  have comp : ∀ (W : SimplicialObject (SimplicialObject SSet.{0})) (r : Fin 2) (q : Fin 3),
      SimplexCategory.const ⦋0⦌ ⦋1⦌ r ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ q →
      (W.δ (0 : Fin 3)).app (op ⦋1⦌) ≫ vertexApp W (op ⦋1⦌) (op ⦋1⦌) r =
        vertexApp W (op ⦋2⦌) (op ⦋1⦌) q := fun W r q e => by
    dsimp only [vertexApp, SimplicialObject.δ]
    rw [← NatTrans.comp_app, ← W.map_comp, ← op_comp]
    exact congrArg (fun t => (W.map (Quiver.Hom.op t)).app (op ⦋1⦌)) e
  let col : Fin 3 → ((pinned Y _⦋0⦌) _⦋1⦌) _⦋0⦌ :=
    ![c₀, (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) (0 : Fin 2)).app (op ⦋0⦌) k₁,
      (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) (1 : Fin 2)).app (op ⦋0⦌) k₁]
  have side : ∀ (r : Fin 2) (q : Fin 3),
      SimplexCategory.const ⦋0⦌ ⦋1⦌ r ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ q →
      (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
          ((vertexApp (pinned Y) (op ⦋1⦌) (op ⦋1⦌) r).app (op ⦋0⦌) k₁) =
        (vertexApp Y (op ⦋2⦌) (op ⦋1⦌) q).app (op ⦋0⦌) U := fun r q e => by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, pinnedι_vertexApp,
      NatTrans.comp_app, ConcreteCategory.comp_apply, hk₁, ← comp Y r q e,
      NatTrans.comp_app, ConcreteCategory.comp_apply]
  obtain ⟨k, hk, hkv⟩ := exists_pinned_grid U col fun q => by
    fin_cases q
    exacts [hc₀, side 0 1 (by decide), side 1 2 (by decide)]
  refine ⟨k, hk, pinned_grid_ext ?_ fun r => ?_⟩
  · exact (congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) k)
      ((pinnedι Y).naturality (SimplexCategory.δ (0 : Fin 3)).op)).trans
        ((congrArg (((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌)) hk).trans hk₁.symm)
  · fin_cases r
    exacts [(congrArg (fun t => t.app (op ⦋0⦌) k) (comp (pinned Y) 0 1 (by decide))).trans
        (hkv (1 : Fin 3)),
      (congrArg (fun t => t.app (op ⦋0⦌) k) (comp (pinned Y) 1 2 (by decide))).trans
        (hkv (2 : Fin 3))]

/-- A pinned simplex on four vertices with given last triangle and first vertex. -/
theorem exists_level_lift {z : levelPoint Y 3} {T : levelPoint (pinned Y) 2}
    (hT : mapPoint (pinnedι Y) T = triangleOf Y z 1 2 3) (x₀ : levelPoint (pinned Y) 0)
    (hx₀ : mapPoint (pinnedι Y) x₀ = levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) z) :
    ∃ L : levelPoint (pinned Y) 3, mapPoint (pinnedι Y) L = z ∧
      levelMap (SimplexCategory.δ (0 : Fin 4)) L = T ∧
        levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ 0) L = x₀ := by
  have tz : ∀ (r : Fin 3) (q : Fin 4),
      SimplexCategory.const ⦋0⦌ ⦋2⦌ r ≫
        SimplexCategory.mkOfLeComp (n := 3) 1 (1 ⊔ 2) (1 ⊔ 2 ⊔ 3) le_sup_left le_sup_left =
          SimplexCategory.const ⦋0⦌ ⦋3⦌ q →
      mapPoint (pinnedι Y) (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ r) T) =
        levelMap (SimplexCategory.const ⦋0⦌ ⦋3⦌ q) z := fun r q e =>
    (levelMap_mapPoint (pinnedι Y) _ T).symm.trans
      ((congrArg (levelMap _) hT).trans (IsPinned.levelMap_levelMap e z))
  obtain ⟨L, hL, hLv⟩ := exists_pinned_point z
    ![x₀, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) T,
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) T,
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) T] fun q => by
    fin_cases q
    exacts [hx₀, tz 0 1 (by decide), tz 1 2 (by decide), tz 2 3 (by decide)]
  refine ⟨L, hL, pinned_point_ext ?_ fun r => ?_, hLv 0⟩
  · exact (levelMap_mapPoint (pinnedι Y) _ L).symm.trans ((congrArg (levelMap _) hL).trans
      ((congrArg (fun t => levelMap t z) (by decide)).trans hT.symm))
  · fin_cases r
    exacts [(IsPinned.levelMap_levelMap (by decide) L).trans (hLv 1),
      (IsPinned.levelMap_levelMap (by decide) L).trans (hLv 2),
      (IsPinned.levelMap_levelMap (by decide) L).trans (hLv 3)]

/-- Two pinned triangles agree when their images, first vertices and last sides do. -/
theorem pinned_triangle_ext {P Q : levelPoint (pinned Y) 2}
    (h : mapPoint (pinnedι Y) P = mapPoint (pinnedι Y) Q)
    (h₀ : levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) P =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) Q)
    (h₁ : levelMap (SimplexCategory.δ (0 : Fin 3)) P = levelMap (SimplexCategory.δ (0 : Fin 3)) Q) :
    P = Q := by
  refine pinned_point_ext h fun q => ?_
  have side : ∀ (r : Fin 2) (q : Fin 3),
      SimplexCategory.const ⦋0⦌ ⦋1⦌ r ≫ SimplexCategory.δ (0 : Fin 3) =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ q →
      levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ q) P = levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ q) Q :=
    fun r q e => (IsPinned.levelMap_levelMap e P).symm.trans
      ((congrArg (levelMap _) h₁).trans (IsPinned.levelMap_levelMap e Q))
  fin_cases q
  exacts [h₀, side 0 1 (by decide), side 1 2 (by decide)]

variable {hrows hcols}

/-- The last box of a slab carrying a unit carries a unit over the last triangle. -/
theorem IsUnitSlab.corner {U : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 3}
    (hU : IsUnitSlab hrows hcols U z) :
    IsUnitSquare hrows hcols (((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (triangleOf Y z 1 2 3) := by
  obtain ⟨L, P, k, w, a, b, f, g, i₁₂, i₂₃, φ, adj, rfl, rfl, hw, hi, hj, hφ, -, hη⟩ := hU
  let h := isMarked_pinned hrows hcols
  let P' : levelPoint (pinned Y) 1 := edgeOf (pinned Y) P 1 2
  let L' : levelPoint (pinned Y) 2 := triangleOf (pinned Y) L 1 2 3
  have eP : edgeOf (pinned Y) P' 0 1 = edgeOf (pinned Y) P 1 2 :=
    IsPinned.levelMap_levelMap (by decide) P
  have e₀₁ : edgeOf (pinned Y) L' 0 1 = edgeOf (pinned Y) L 1 2 :=
    IsPinned.levelMap_levelMap (by decide) L
  have e₁₂ : edgeOf (pinned Y) L' 1 2 = edgeOf (pinned Y) L 2 3 :=
    IsPinned.levelMap_levelMap (by decide) L
  have e₀₂ : edgeOf (pinned Y) L' 0 2 = edgeOf (pinned Y) L 1 3 :=
    IsPinned.levelMap_levelMap (by decide) L
  let w₀ : h.isPinned.Cell (edgeOf (pinned Y) P 1 2) (edgeOf (pinned Y) L 1 3) :=
    h.isPinned.face _ (IsPinned.levelMap_δ_zero P (by decide) (by decide))
      (IsPinned.levelMap_δ_zero L (by decide) (by decide)) w
  refine ⟨L', P', (((pinned Y).δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) k,
    eqToHom (congrArg HoPoint.mk eP) ≫ w₀ ≫ eqToHom (congrArg HoPoint.mk e₀₂.symm),
    a, b, f, g, eqToHom (congrArg HoPoint.mk e₀₁) ≫ i₁₂,
    eqToHom (congrArg HoPoint.mk e₁₂) ≫ i₂₃, eqToHom (congrArg HoPoint.mk eP) ≫ φ, adj,
    IsPinned.mapPoint_triangleOf (pinnedι Y) L 1 2 3, ?_, ?_, inferInstance, inferInstance,
    inferInstance, ?_⟩
  · exact congrArg (fun t => (t.app (op ⦋1⦌)).app (op ⦋0⦌) k)
      ((pinnedι Y).naturality (SimplexCategory.δ (0 : Fin 3)).op)
  · rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, h.isPinned.arrow_face, hw, HoArrow.map_ofEdge]
    rfl
  · rw [← paste_bracket (hij' := (by decide : (1 : Fin 4) ≤ 2))
        (hjk' := (by decide : (2 : Fin 4) ≤ 3)),
      paste_eqToHom h.isPinned (triangleOf_self L') e₀₁ e₁₂ e₀₂]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (eqToHom _ ≫ ·) hη

/-- **A unit in the last box gives a unit slab.**  A slab with invertible first box whose last box
carries a unit over the triangle on the last three vertices of the middle level carries a unit,
columns having pins over their first points. -/
theorem IsUnitSlab.of_corner
    (hθ : (MorphismProperty.monomorphisms SSet.{0}).rlp
      ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op))
    {U : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌} {z : levelPoint Y 3}
    (hU : edgeTarget (Y _⦋2⦌) U = triangleOf Y z 0 1 3)
    (hA : ((HoArrow.ofEdge U).map (Y.δ 2)).IsIso)
    (hB : IsUnitSquare hrows hcols (((Y.δ (0 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) U)
      (triangleOf Y z 1 2 3)) :
    IsUnitSlab hrows hcols U z := by
  obtain ⟨T, P₀, k₁, w₁, a, b, f, g, i, j, φ, adj, hT, hk₁, hw₁, hi, hj, hφ, hη⟩ := hB
  let h := isMarked_pinned hrows hcols
  let v := fun (n : ℕ) (q : Fin (n + 1)) => SimplexCategory.const ⦋0⦌ ⦋n⦌ q
  have hs₁ : edgeSource (pinned Y _⦋1⦌) k₁ = edgeOf (pinned Y) P₀ 0 1 :=
    (congrArg HoArrow.src hw₁).symm
  have ht₁ : edgeTarget (pinned Y _⦋1⦌) k₁ = edgeOf (pinned Y) T 0 2 :=
    (congrArg HoArrow.tgt hw₁).symm
  let c := (vertexApp Y (op ⦋2⦌) (op ⦋1⦌) (0 : Fin 3)).app (op ⦋0⦌) U
  obtain ⟨x, hx⟩ := exists_pinned_vertex hrows hcols
    (((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) c)
  obtain ⟨c₀, hc₀, -⟩ := exists_pinned_column _ hθ c x hx
  obtain ⟨k, hk, hk0⟩ := exists_square_lift hk₁ c₀ hc₀
  -- the middle level
  have hkt : mapPoint (pinnedι Y) (edgeTarget (pinned Y _⦋2⦌) k) = triangleOf Y z 0 1 3 :=
    ((edgeTarget_map ((pinnedι Y).app (op ⦋2⦌)) k).symm.trans
      (congrArg (edgeTarget (Y _⦋2⦌)) hk)).trans hU
  obtain ⟨L, hL, hLT, hL₀⟩ := exists_level_lift hT
    (levelMap (v 2 0) (edgeTarget (pinned Y _⦋2⦌) k))
    ((levelMap_mapPoint (pinnedι Y) _ _).symm.trans ((congrArg (levelMap _) hkt).trans
      (IsPinned.levelMap_levelMap (by decide) z)))
  have eT : ∀ (q r : Fin 4) (q' r' : Fin 3),
      SimplexCategory.mkOfLe q' (q' ⊔ r') le_sup_left ≫ SimplexCategory.δ (0 : Fin 4) =
        SimplexCategory.mkOfLe q (q ⊔ r) le_sup_left →
      edgeOf (pinned Y) L q r = edgeOf (pinned Y) T q' r' := fun q r q' r' e =>
    (IsPinned.levelMap_levelMap e L).symm.trans (congrArg (levelMap _) hLT)
  have eT₁₂ := eT 1 2 0 1 (by decide)
  have eT₂₃ := eT 2 3 1 2 (by decide)
  have eT₁₃ := eT 1 3 0 2 (by decide)
  have hLk : edgeTarget (pinned Y _⦋2⦌) k = triangleOf (pinned Y) L 0 1 3 := by
    refine pinned_triangle_ext (hkt.trans
      ((IsPinned.mapPoint_triangleOf (pinnedι Y) L 0 1 3).trans
        (congrArg (fun t => triangleOf Y t 0 1 3) hL)).symm) ?_ ?_
    · exact (hL₀.symm.trans (IsPinned.levelMap_levelMap (by decide) L).symm)
    · refine ((edgeTarget_map ((pinned Y).δ (0 : Fin 3)) k).symm.trans
        ((congrArg (edgeTarget (pinned Y _⦋1⦌)) hk0).trans (ht₁.trans eT₁₃.symm))).trans ?_
      exact (IsPinned.levelMap_δ_zero L (by decide) (by decide)).symm
  let P : levelPoint (pinned Y) 2 := edgeSource (pinned Y _⦋2⦌) k
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := h.isPinned.segal 2) (HoArrow.ofEdge k)
    (p := ⟨triangleOf (pinned Y) P 0 1 2⟩) (q := ⟨triangleOf (pinned Y) L 0 1 3⟩)
    (triangleOf_self P).symm hLk
  -- the faces
  have eP : edgeOf (pinned Y) P 1 2 = edgeOf (pinned Y) P₀ 0 1 :=
    ((congrArg (fun t => levelMap t P) (by decide)).trans
      (edgeSource_map ((pinned Y).δ (0 : Fin 3)) k).symm).trans
        ((congrArg (edgeSource (pinned Y _⦋1⦌)) hk0).trans hs₁)
  have hface : h.isPinned.face _ (IsPinned.levelMap_δ_zero P (by decide) (by decide))
      (IsPinned.levelMap_δ_zero L (by decide) (by decide)) w =
        eqToHom (congrArg HoPoint.mk eP) ≫ w₁ ≫ eqToHom (congrArg HoPoint.mk eT₁₃.symm) := by
    refine HoPoint.arrow_injective ?_
    rw [h.isPinned.arrow_face, hw, HoArrow.map_ofEdge, HoPoint.arrow_eqToHom_comp_comp_eqToHom,
      hw₁]
    exact congrArg HoArrow.ofEdge hk0
  refine ⟨L, P, k, w, a, b, f, g, eqToHom (congrArg HoPoint.mk eT₁₂) ≫ i,
    eqToHom (congrArg HoPoint.mk eT₂₃) ≫ j, eqToHom (congrArg HoPoint.mk eP) ≫ φ, adj, hL, hk,
    hw, inferInstance, inferInstance, inferInstance,
    isIso_face_of_image hrows hcols w hw _ _ (by rw [hk]; exact hA), ?_⟩
  rw [hface, ← paste_bracket (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2)),
    paste_eqToHom h.isPinned ((congrArg (fun t => levelMap t L) (by decide)).trans
      (hLT.trans (triangleOf_self T).symm)) eT₁₂ eT₂₃ eT₁₃]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom _ ≫ ·) hη

end CobordismLow.DimensionTwo.DualPart

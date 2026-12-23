import Canon.CobordismGeneral.Values.Proofs.CapGood.HoPullbackFibration
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PathClass
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitClassMap

/-!
# Squares of counit classes

In a bisimplicial space with complete rows isomorphisms come from paths, so pins move along them,
and an arrow of classes at pins which lies over the arrow of a square is, up to paths of the pins,
that of a pinned lift of the square.  So a square carries a counit exactly when its arrow is a
counit class on its triangle.

## Main results

* `CobordismProgram.Noncompact.exists_square_over`: squares lift to pins in a class of cells.
* `CobordismProgram.Noncompact.isCounitClass_ofEdge_iff`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open CobordismLow.DimensionOne (pathEquiv_of_const)
open scoped Bicategory

noncomputable section

namespace CobordismProgram.Noncompact

section Classes

variable {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z} {p p' q q' : HoPoint hZ}

/-- **An arrow with paths at its ends** is conjugate to the arrow by the arrows of the paths. -/
theorem comp_eq_comp_of_pathPoint (a : (Z _⦋1⦌) _⦋0⦌) (P Q : Δ[1] ⟶ Z _⦋0⦌)
    (hP₀ : intervalVertex 0 ≫ P = SSet.const (edgeSource Z a))
    (hP₁ : intervalVertex 1 ≫ P = SSet.const p'.point)
    (hQ₀ : intervalVertex 0 ≫ Q = SSet.const (edgeTarget Z a))
    (hQ₁ : intervalVertex 1 ≫ Q = SSet.const q'.point)
    (e : p ⟶ q) (he : HoPoint.arrow e = HoArrow.ofEdge a)
    (u : p ⟶ p') (hu : HoPoint.arrow u = (pathArrow P).map (constMap Z))
    (v : q ⟶ q') (hv : HoPoint.arrow v = (pathArrow Q).map (constMap Z))
    (m : p' ⟶ q') (hm : m = SSet.π₀.mk (SSet.yonedaEquiv
      (mapSpace.pathPoint Z a P Q hP₀ hP₁ hQ₀ hQ₁))) : u ≫ m = e ≫ v := by
  have : SSet.KanComplex (Z _⦋0⦌) := hZ.1 0
  have : SSet.KanComplex (Z _⦋1⦌) := hZ.1 1
  have : SSet.KanComplex (Z _⦋2⦌) := hZ.1 2
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌ ⊗ Z _⦋0⦌)
  obtain ⟨x⟩ := p
  obtain ⟨y⟩ := q
  obtain rfl : x = edgeSource Z a := congrArg HoArrow.src he
  obtain rfl : y = edgeTarget Z a := congrArg HoArrow.tgt he
  have hc : ∀ x : (Z _⦋0⦌) _⦋0⦌, ∀ i,
      intervalVertex i ≫ (SSet.const x : Δ[1] ⟶ Z _⦋0⦌) = SSet.const x :=
    fun x i => SSet.comp_const _ _
  -- the arrow of a path is the identity moved along it
  have arr : ∀ {s t : HoPoint hZ} (R : Δ[1] ⟶ Z _⦋0⦌)
      (h₀ : intervalVertex 0 ≫ R = SSet.const s.point)
      (h₁ : intervalVertex 1 ≫ R = SSet.const t.point) (w : s ⟶ t),
      HoPoint.arrow w = (pathArrow R).map (constMap Z) →
      w = mapSpace.pathEquiv Z (SSet.const s.point) R (hc _ 0) (hc _ 1) h₀ h₁ (𝟙 s) := by
    intro s t R h₀ h₁ w hw
    have e₀ : pathEnd R 0 = s.point :=
      (congrArg SSet.yonedaEquiv h₀).trans (SSet.yonedaEquiv_const _)
    have e₁ : pathEnd R 1 = t.point :=
      (congrArg SSet.yonedaEquiv h₁).trans (SSet.yonedaEquiv_const _)
    refine HoPoint.arrow_injective (hw.trans ((HoArrow.map_mk_pathPoint (constMap Z)
      ((constMap_app_zero_apply Z _).trans e₀) ((constMap_app_zero_apply Z _).trans e₁)
      _ _ _ _ _ _ _).trans ?_))
    refine congrArg (fun c => (⟨s.point, t.point, c⟩ : HoArrow Z)) (Eq.trans ?_
      (HoPoint.pathEquiv_mk_point_eq _ (mapSpace.edgeSource_σ Z _) (mapSpace.edgeTarget_σ Z _)
        (SSet.const s.point) R (hc _ 0) (hc _ 1) h₀ h₁).symm)
    refine congrArg (fun c => SSet.π₀.mk (SSet.yonedaEquiv c))
      (mapSpace.pathPoint_ext ?_ ?_ ?_ _ _ _ _ _ _ _ _)
    · exact (congrArg (((constMap Z).app (op ⦋1⦌)).app (op ⦋0⦌)) e₀).trans
        (congrArg (fun k : ⦋1⦌ ⟶ ⦋0⦌ => (Z.map k.op).app (op ⦋0⦌) s.point)
          (Subsingleton.elim _ _))
    · rw [constMap_app_zero, Category.comp_id, e₀]
    · rw [constMap_app_zero, Category.comp_id]
  have he' : e = SSet.π₀.mk (mapSpace.ofEdge Z a) := HoPoint.arrow_injective he
  have hm' : m = mapSpace.pathEquiv Z P Q hP₀ hP₁ hQ₀ hQ₁ e := by
    rw [hm, he', ← mapSpace.point_rfl, HoPoint.pathEquiv_mk_point_eq]
  have hl := (isComposite_pathEquiv_iff Z (SSet.const (edgeSource Z a)) P Q (hc _ 0) (hc _ 1)
    hP₀ hP₁ hQ₀ hQ₁ (𝟙 (⟨edgeSource Z a⟩ : HoPoint hZ)) e e).1
      (isComposite_idPoint_left Z (hZ.1 0) e)
  have hr := (isComposite_pathEquiv_iff Z (SSet.const (edgeSource Z a))
    (SSet.const (edgeTarget Z a)) Q (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1) hQ₀ hQ₁ e
    (𝟙 (⟨edgeTarget Z a⟩ : HoPoint hZ)) e).1 (isComposite_idPoint_right Z (hZ.1 0) e)
  have hconst : mapSpace.pathEquiv Z (SSet.const (edgeSource Z a))
      (SSet.const (edgeTarget Z a)) (hc _ 0) (hc _ 1) (hc _ 0) (hc _ 1) e = e :=
    pathEquiv_of_const _ _ _ (by simp [comp_lift, SSet.comp_const]) _ _ e
  rw [← arr P hP₀ hP₁ u hu, ← hm'] at hl
  rw [hconst, ← arr Q hQ₀ hQ₁ v hv] at hr
  exact (HoPoint.composite_eq hZ hl).trans (HoPoint.composite_eq hZ hr).symm

end Classes

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}

/-- **Pins move along isomorphisms**, the rows being complete. -/
theorem exists_cell_over_of_isIso {n : ℕ} (hc : IsCompleteSegalSpace (Y _⦋n⦌))
    (x : levelPoint (pinned Y) n) {W : HoArrow (Y _⦋n⦌)} (hW : W.IsIso)
    (hs : W.src = mapPoint (pinnedι Y) x) :
    ∃ (y : levelPoint (pinned Y) n) (T : (isMarked_pinned hrows hcols).isPinned.Cell x y),
      mapPoint (pinnedι Y) y = W.tgt ∧ IsIso T ∧
        (HoPoint.arrow T).map ((pinnedι Y).app (op ⦋n⦌)) = W := by
  obtain ⟨f, hf⟩ := HoPoint.exists_arrow_eq (hZ := hc.1) W (p := ⟨W.src⟩) (q := ⟨W.tgt⟩) rfl rfl
  have : IsIso f := (HoPoint.isIso_iff f).2 (hf.symm ▸ hW)
  obtain ⟨γ, hγs, hγt, hγ⟩ := isPath_of_isIso hc f
  have : SSet.KanComplex ((Y _⦋n⦌) _⦋0⦌) := hc.1.1 0
  obtain ⟨R, hR₀, hR₁, hR⟩ := exists_pathArrow_eq γ
  have := fibration_pinnedι_app (Y := Y) hrows (op ⦋n⦌) (op ⦋0⦌)
  obtain ⟨R', hR'₀, hR'⟩ := exists_path_lift (((pinnedι Y).app (op ⦋n⦌)).app (op ⦋0⦌))
    (SSet.const x) R (hR₀.trans ((congrArg SSet.const (hγs.trans hs)).trans
      (SSet.const_comp _ _).symm))
  obtain ⟨y, hy⟩ : ∃ y, intervalVertex 1 ≫ R' = SSet.const y := ⟨_, eq_const_yonedaEquiv _⟩
  obtain ⟨T, hT⟩ := HoPoint.exists_arrow_eq
    (hZ := (isMarked_pinned hrows hcols).isPinned.segal n)
    ((pathArrow R').map (constMap (pinned Y _⦋n⦌))) (p := ⟨x⟩) (q := ⟨y⟩)
    ((constMap_app_zero_apply _ _).trans
      ((congrArg SSet.yonedaEquiv hR'₀).trans (SSet.yonedaEquiv_const _)))
    ((constMap_app_zero_apply _ _).trans
      ((congrArg SSet.yonedaEquiv hy).trans (SSet.yonedaEquiv_const _)))
  refine ⟨y, T, eq_of_const_eq ?_, isIso_of_arrow_pathArrow T R' hT, ?_⟩
  · rw [← SSet.const_comp, ← hy, Category.assoc, hR', hR₁]
    exact congrArg SSet.const hγt
  · refine Eq.trans ?_ hf
    rw [hT, HoArrow.map_map, ← constMap_naturality ((pinnedι Y).app (op ⦋n⦌)),
      ← HoArrow.map_map, pathArrow_map, hR', hR]
    exact hγ

/-- **Arrows lift along fibrations.**  A class over the class of an edge is that of an edge over it
with paths of its ends, the first over a constant one. -/
theorem exists_pathPoint_over {A B : SimplicialObject SSet.{0}} (hB : IsSegalSpace B) (φ : A ⟶ B)
    [Fibration (φ.app (op ⦋1⦌))] [Fibration (φ.app (op ⦋0⦌))] {x y : (A _⦋0⦌) _⦋0⦌}
    (c : SSet.π₀ (mapSpace A x y)) {U : (B _⦋1⦌) _⦋0⦌}
    (hc : HoArrow.map φ ⟨x, y, c⟩ = HoArrow.ofEdge U) :
    ∃ (k : (A _⦋1⦌) _⦋0⦌) (P R : Δ[1] ⟶ A _⦋0⦌)
      (hP₀ : intervalVertex 0 ≫ P = SSet.const (edgeSource A k))
      (hP₁ : intervalVertex 1 ≫ P = SSet.const x)
      (hR₀ : intervalVertex 0 ≫ R = SSet.const (edgeTarget A k))
      (hR₁ : intervalVertex 1 ≫ R = SSet.const y),
      (φ.app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
        P ≫ φ.app (op ⦋0⦌) = SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x) ∧
        c = SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint A k P R hP₀ hP₁ hR₀ hR₁)) := by
  have := fibration_tensorHom (φ.app (op ⦋0⦌)) (φ.app (op ⦋0⦌))
  let π := mapSpace.map φ x y
  have : Fibration π := fibration_hoPullback_map _ _ _ _ _
  obtain ⟨m, rfl⟩ := SSet.π₀.mk_surjective c
  have hsU : edgeSource B U = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x := (congrArg HoArrow.src hc).symm
  have htU : edgeTarget B U = (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y := (congrArg HoArrow.tgt hc).symm
  have : SSet.KanComplex (mapSpace B ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x)
      ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)) := kanComplex_mapSpace hB.1 _ _
  have hπ : SSet.π₀.mk (π.app (op ⦋0⦌) m) = SSet.π₀.mk (mapSpace.point B U hsU htU) := by
    rw [← SSet.mapπ₀_mk]
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj
      (hc.trans (HoArrow.mk_point_eq_ofEdge U hsU htU).symm)).2)).2
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq _ hπ
  obtain ⟨e, he, heγ⟩ := Canon.exists_lift_edge π m 1 γ.edge γ.src_eq
  obtain ⟨k, P, R, hP₀, hP₁, hR₀, hR₁, hm'⟩ := mapSpace.exists_eq_pathPoint A
    (SSet.yonedaEquiv.symm ((mapSpace A x y).δ 0 e))
  have himg : mapSpace.pathPoint A k P R hP₀ hP₁ hR₀ hR₁ ≫ π =
      SSet.yonedaEquiv.symm (mapSpace.point B U hsU htU) := by
    rw [← hm']
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      SSet.δ_naturality_apply, heγ, γ.tgt_eq]
  have k₁ : mapSpace.pathPoint A k P R hP₀ hP₁ hR₀ hR₁ ≫ hoPullback.fst _ _ = SSet.const k :=
    hoPullback.mk_fst _ _ _ _ _
  have k₂ : mapSpace.pathPoint A k P R hP₀ hP₁ hR₀ hR₁ ≫ hoPullback.path _ _ =
      pathSpace.ofHom (lift P R) := hoPullback.mk_path _ _ _ _ _
  have π₁ : π ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ φ.app (op ⦋1⦌) :=
    hoPullback.map_fst _ _ _ _ _
  have π₂ : π ≫ hoPullback.path _ _ =
      hoPullback.path _ _ ≫ (ihom Δ[1]).map (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) :=
    hoPullback.map_path _ _ _ _ _
  have u₁ : SSet.yonedaEquiv.symm (mapSpace.point B U hsU htU) ≫ hoPullback.fst _ _ =
      SSet.const U :=
    (congrArg (· ≫ hoPullback.fst _ _) (Equiv.symm_apply_apply _ _)).trans (hoPullback.lift_fst _)
  have u₂ : SSet.yonedaEquiv.symm (mapSpace.point B U hsU htU) ≫ hoPullback.path _ _ =
      pathSpace.ofHom (SSet.const ((lift (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op ⦋0⦌) U)) :=
    (congrArg (· ≫ hoPullback.path _ _) (Equiv.symm_apply_apply _ _)).trans
      ((hoPullback.lift_path _).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pathSpace.const _) (SSet.const_comp _ _)).trans
          (pathSpace.const_comp_const _))))
  refine ⟨k, P, R, hP₀, hP₁, hR₀, hR₁, eq_of_const_eq ?_, ?_, ?_⟩
  · exact ((SSet.const_comp _ _).symm.trans ((congrArg (· ≫ φ.app (op ⦋1⦌)) k₁.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) π₁.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ hoPullback.fst _ _) himg).trans u₁))))))
  · have h : pathSpace.ofHom (lift P R ≫ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌))) = _ :=
      ((pathSpace.ofHom_map _ _).symm.trans ((congrArg (· ≫ (ihom Δ[1]).map _) k₂.symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) π₂.symm).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ hoPullback.path _ _) himg).trans u₂))))))
    have h' := pathSpace.ofHom_injective h =≫ fst _ _
    rw [← hsU]
    rw [Category.assoc, tensorHom_fst, lift_fst_assoc, SSet.const_comp] at h'
    exact h'
  · rw [← hm', Equiv.apply_symm_apply]
    exact SSet.π₀.sound (SSet.Edge.mk e he rfl)

/-- **Pins of a triangle follow a path of pins of its long edge.** -/
theorem exists_pinned_path_triangle {L : levelPoint (pinned Y) 2}
    (P : (Δ[1] : SSet.{0}) ⟶ (pinned Y _⦋1⦌) _⦋0⦌)
    (hP : P ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) =
      SSet.const (mapPoint (pinnedι Y) (edgeOf (pinned Y) L 0 2)))
    (hP₁ : intervalVertex 1 ≫ P = SSet.const (edgeOf (pinned Y) L 0 2)) :
    ∃ Γ : (Δ[1] : SSet.{0}) ⟶ (pinned Y _⦋2⦌) _⦋0⦌,
      Γ ≫ ((pinnedι Y).app (op ⦋2⦌)).app (op ⦋0⦌) = SSet.const (mapPoint (pinnedι Y) L) ∧
        Γ ≫ ((pinned Y).map (SimplexCategory.δ (1 : Fin 3)).op).app (op ⦋0⦌) = P ∧
        intervalVertex 1 ≫ Γ = SSet.const L := by
  have hvert : ∀ u : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ u ≫ SimplexCategory.δ (1 : Fin 3) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] u) := by decide
  have h02 : edgeOf (pinned Y) L 0 2 = levelMap (SimplexCategory.δ (1 : Fin 3)) L :=
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ L) (by decide)
  have hend : ∀ u : Fin 2, intervalVertex 1 ≫ P ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) u =
      SSet.const (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] u)) L) := fun u => by
    rw [← Category.assoc, hP₁, SSet.const_comp]
    exact congrArg SSet.const ((congrArg (levelMap _) h02).trans
      (IsPinned.levelMap_levelMap (hvert u) L))
  let g : Fin 3 → ((Δ[1] : SSet.{0}) ⟶ (pinned Y _⦋0⦌) _⦋0⦌) :=
    ![P ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 0,
      SSet.const (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) L),
      P ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) 1]
  have hgv : ∀ u : Fin 2, (P ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) u) ≫
      ((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌) =
      SSet.const (levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] u))
        (mapPoint (pinnedι Y) L)) := fun u => by
    rw [Category.assoc, ← NatTrans.comp_app, (pinnedι Y).naturality, NatTrans.comp_app,
      ← Category.assoc, hP, SSet.const_comp]
    refine congrArg SSet.const ((levelMap_mapPoint _ _ _).trans ?_)
    rw [h02, IsPinned.levelMap_levelMap (hvert u), ← levelMap_mapPoint]
  obtain ⟨Γ, hΓ, hΓv⟩ := exists_pinned_lift (Y := Y) (a := op ⦋2⦌) (b := op ⦋0⦌)
    (SSet.const (mapPoint (pinnedι Y) L) : (Δ[1] : SSet.{0}) ⟶ (Y _⦋2⦌) _⦋0⦌) g fun v => by
      rw [SSet.const_comp]
      fin_cases v
      · exact hgv 0
      · exact (SSet.const_comp _ _).trans (congrArg SSet.const (levelMap_mapPoint _ _ _).symm)
      · exact hgv 1
  refine ⟨Γ, hΓ, pinned_hom_ext (Y := Y) ?_ fun u => ?_, pinned_hom_ext (Y := Y) ?_ fun v => ?_⟩
  · rw [Category.assoc, ← NatTrans.comp_app, (pinnedι Y).naturality, NatTrans.comp_app,
      ← Category.assoc, hΓ, hP, SSet.const_comp, h02, ← levelMap_mapPoint]
  · rw [Category.assoc, vertexApp, ← NatTrans.comp_app, ← Functor.map_comp, ← op_comp, hvert]
    fin_cases u
    · exact hΓv 0
    · exact hΓv 2
  · rw [Category.assoc, hΓ, SSet.comp_const, SSet.const_comp]
  · refine ((Category.assoc _ _ _).trans ((congrArg (intervalVertex 1 ≫ ·) (hΓv v)).trans ?_)).trans
      (SSet.const_comp _ _).symm
    fin_cases v
    · exact hend 0
    · exact SSet.comp_const _ _
    · exact hend 1

/-- **Squares lift to pins in a class of cells.**  A cell from the long edge of pins of a triangle
over the arrow of a square is, after a path of pins of the triangle and an invertible cell, that
of a lift of the square. -/
theorem exists_square_over {L : levelPoint (pinned Y) 2} {Q : levelPoint (pinned Y) 1}
    {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (c : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L 0 2) Q)
    (hc : (HoPoint.arrow c).map ((pinnedι Y).app (op ⦋1⦌)) = HoArrow.ofEdge U) :
    ∃ (L' : levelPoint (pinned Y) 2) (Q' : levelPoint (pinned Y) 1)
      (k : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (w : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) L' 0 2)
        (edgeOf (pinned Y) Q' 0 1))
      (β : (isMarked_pinned hrows hcols).isPinned.Cell (edgeOf (pinned Y) Q' 0 1) Q)
      (T : (isMarked_pinned hrows hcols).isPinned.Cell (triangleOf (pinned Y) L' 0 1 2)
        (triangleOf (pinned Y) L 0 1 2)),
      mapPoint (pinnedι Y) L' = mapPoint (pinnedι Y) L ∧ imageAt (pinnedι Y) k = U ∧
        HoPoint.arrow w = HoArrow.ofEdge k ∧ IsIso β ∧ IsIso T ∧
        w ≫ β = (isMarked_pinned hrows hcols).isPinned.face _
          (IsPinned.levelMap_δ_one L' (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
          (IsPinned.levelMap_δ_one L (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
          T ≫ c := by
  let hW := (isMarked_pinned hrows hcols).isPinned
  have := fibration_pinnedι_app (Y := Y) hrows (op ⦋1⦌) (op ⦋1⦌)
  have := fibration_pinnedι_app (Y := Y) hrows (op ⦋1⦌) (op ⦋0⦌)
  obtain ⟨k, P, R, hP₀, hP₁, hR₀, hR₁, hk, hP, hc'⟩ :=
    exists_pathPoint_over (hrows (op ⦋1⦌)) ((pinnedι Y).app (op ⦋1⦌))
      (x := edgeOf (pinned Y) L 0 2) (y := Q) c hc
  obtain ⟨Γ, hΓ, hedge, hΓ₁⟩ := exists_pinned_path_triangle P hP hP₁
  obtain ⟨L', hΓ₀⟩ : ∃ L', intervalVertex 0 ≫ Γ = SSet.const L' := ⟨_, eq_const_yonedaEquiv _⟩
  obtain ⟨T₀, hT₀⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 2)
    ((pathArrow Γ).map (constMap (pinned Y _⦋2⦌))) (p := ⟨triangleOf (pinned Y) L' 0 1 2⟩)
    (q := ⟨triangleOf (pinned Y) L 0 1 2⟩)
    (((constMap_app_zero_apply _ _).trans ((congrArg SSet.yonedaEquiv hΓ₀).trans
      (SSet.yonedaEquiv_const _))).trans (triangleOf_self L').symm)
    (((constMap_app_zero_apply _ _).trans ((congrArg SSet.yonedaEquiv hΓ₁).trans
      (SSet.yonedaEquiv_const _))).trans (triangleOf_self L).symm)
  let u := hW.face _
    (IsPinned.levelMap_δ_one L' (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
    (IsPinned.levelMap_δ_one L (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)) T₀
  have hu : HoPoint.arrow u = (pathArrow P).map (constMap (pinned Y _⦋1⦌)) := by
    rw [hW.arrow_face, hT₀, HoArrow.map_map, ← hedge, ← pathArrow_map, HoArrow.map_map]
    exact congrArg (fun φ => HoArrow.map φ (pathArrow Γ))
      (constMap_naturality ((pinned Y).map (SimplexCategory.δ (1 : Fin 3)).op)).symm
  let Q' : levelPoint (pinned Y) 1 := edgeTarget (pinned Y _⦋1⦌) k
  have hsrc : edgeSource (pinned Y _⦋1⦌) k = edgeOf (pinned Y) L' 0 2 :=
    ((constMap_app_zero_apply _ _).trans ((congrArg SSet.yonedaEquiv hP₀).trans
      (SSet.yonedaEquiv_const _))).symm.trans (congrArg HoArrow.src hu).symm
  obtain ⟨w, hw⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1) (HoArrow.ofEdge k)
    (p := ⟨edgeOf (pinned Y) L' 0 2⟩) (q := ⟨edgeOf (pinned Y) Q' 0 1⟩) hsrc
    (CobordismLow.DimensionTwo.DualPart.edgeOf_self Q').symm
  obtain ⟨β, hβ⟩ := HoPoint.exists_arrow_eq (hZ := hW.segal 1)
    ((pathArrow R).map (constMap (pinned Y _⦋1⦌)))
    (p := ⟨edgeOf (pinned Y) Q' 0 1⟩) (q := ⟨Q⟩)
    (((constMap_app_zero_apply _ _).trans ((congrArg SSet.yonedaEquiv hR₀).trans
      (SSet.yonedaEquiv_const _))).trans (CobordismLow.DimensionTwo.DualPart.edgeOf_self Q').symm)
    ((constMap_app_zero_apply _ _).trans ((congrArg SSet.yonedaEquiv hR₁).trans
      (SSet.yonedaEquiv_const _)))
  refine ⟨L', Q', k, w, β, T₀, ?_, hk, hw, isIso_of_arrow_pathArrow β R hβ,
    isIso_of_arrow_pathArrow T₀ Γ hT₀,
    (comp_eq_comp_of_pathPoint k P R hP₀ hP₁ hR₀ hR₁ w hw u hu β hβ c hc').symm⟩
  exact eq_of_const_eq (by rw [← SSet.const_comp, ← hΓ₀, Category.assoc, hΓ, SSet.comp_const])

variable (hc : ∀ a, IsCompleteSegalSpace (Y.obj a)) {U : ((Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
  {z : levelPoint Y 2}

include hc in
/-- **A square carries a counit exactly when its arrow is a counit class on its triangle.** -/
theorem isCounitClass_ofEdge_iff :
    IsCounitClass hrows hcols z (HoArrow.ofEdge U) ↔ IsCounitSquare hrows hcols U z := by
  refine ⟨?_, isCounitClass_of_isCounitSquare⟩
  rintro ⟨L, a, b, f, g, i, j, adj, W, r, q, hi, hj, hW, hs, ht, hr, hq, hv⟩
  let h₀ := isMarked_pinned hrows hcols
  obtain ⟨L₁, T, hL₁, _, hTW⟩ := exists_cell_over_of_isIso (hrows := hrows) (hcols := hcols)
    (hc _) L hW hs
  let T' : h₀.isPinned.Cell (triangleOf (pinned Y) L 0 1 2) (triangleOf (pinned Y) L₁ 0 1 2) :=
    eqToHom (congrArg HoPoint.mk (triangleOf_self L)) ≫ T ≫
      eqToHom (congrArg HoPoint.mk (triangleOf_self L₁).symm)
  have hT' : (HoPoint.arrow T').map ((pinnedι Y).app (op ⦋2⦌)) = W := by
    rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, hTW]
  let T₁ := h₀.isPinned.face _
    (IsPinned.levelMap_δ_one L (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
    (IsPinned.levelMap_δ_one L₁ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)) T'
  let T₂ := h₀.isPinned.face _ (IsPinned.levelMap_δ_two L 0 1 2)
    (IsPinned.levelMap_δ_two L₁ 0 1 2) T'
  let T₀ := h₀.isPinned.face _
    (IsPinned.levelMap_δ_zero L (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
    (IsPinned.levelMap_δ_zero L₁ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)) T'
  have : IsIso T' := inferInstance
  have : IsIso T₁ := h₀.isPinned.isIso_face _ _ _ T'
  have : IsIso T₂ := h₀.isPinned.isIso_face _ _ _ T'
  have : IsIso T₀ := h₀.isPinned.isIso_face _ _ _ T'
  let ι := HoPoint.map (hZ := h₀.isPinned.segal 1) (hZ' := hrows (op ⦋1⦌))
    ((pinnedι Y).app (op ⦋1⦌))
  let ε := bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f)
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) i j ≫ adj.counit
  have hδ : HoPoint.arrow (ι.map T₁) = W.map (Y.δ 1) :=
    ((congrArg (HoArrow.map ((pinnedι Y).app (op ⦋1⦌)))
      (h₀.isPinned.arrow_face _ _ _ T')).trans
        (HoArrow.map_map_op (pinnedι Y) (SimplexCategory.δ (1 : Fin 3))
          (HoPoint.arrow T')).symm).trans
      (congrArg (HoArrow.map (Y.map (SimplexCategory.δ (1 : Fin 3)).op)) hT')
  obtain ⟨he₁, he₂, he₃⟩ := hv.endpoints
  -- pins of the target of the square
  obtain ⟨Q, ψ, hQ, _, hψq⟩ := exists_cell_over_of_isIso (hrows := hrows) (hcols := hcols)
    (hc _) (idArr b).edge hq
    he₁.symm
  let c : h₀.isPinned.Cell (edgeOf (pinned Y) L₁ 0 2) Q :=
    inv T₁ ≫ CategoryStruct.comp (obj := HoPoint (h₀.isPinned.segal 1)) ε ψ
  have hcU : (HoPoint.arrow c).map ((pinnedι Y).app (op ⦋1⦌)) = HoArrow.ofEdge U := by
    change HoPoint.arrow (ι.map c) = _
    obtain ⟨he₄, -, he₅⟩ := hr.endpoints
    obtain ⟨v, hv'⟩ := HoPoint.exists_arrow_eq (hZ := hrows (op ⦋1⦌)) (HoArrow.ofEdge U)
      (p := ι.obj ⟨edgeOf (pinned Y) L₁ 0 2⟩) (q := ι.obj ⟨Q⟩)
      (he₄.symm.trans (congrArg HoArrow.tgt hδ).symm)
      ((he₅.symm.trans he₃).trans hQ.symm)
    rw [← hv', ← hδ] at hr
    rw [← hψq] at hv
    have e₁ : r = HoPoint.arrow (ι.map ε ≫ ι.map ψ) :=
      HoArrow.IsComposite.unique (hrows (op ⦋1⦌)) hv (HoPoint.isComposite_arrow _ _)
    rw [e₁] at hr
    have e₂ := (HoPoint.isComposite_arrow_iff (ι.map T₁) v _).1 hr
    rw [← hv']
    refine congrArg HoPoint.arrow ?_
    rw [ι.map_comp, ι.map_comp, ← e₂, ← Category.assoc, ← ι.map_comp, IsIso.inv_hom_id, ι.map_id,
      Category.id_comp]
  obtain ⟨L', Q', k, w, β, S, hL', hk, hw, _, _, hwβ⟩ := exists_square_over (hrows := hrows)
    (hcols := hcols) c hcU
  let S₁ := h₀.isPinned.face _
    (IsPinned.levelMap_δ_one L' (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
    (IsPinned.levelMap_δ_one L₁ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)) S
  let S₂ := h₀.isPinned.face _ (IsPinned.levelMap_δ_two L' 0 1 2)
    (IsPinned.levelMap_δ_two L₁ 0 1 2) S
  let S₀ := h₀.isPinned.face _
    (IsPinned.levelMap_δ_zero L' (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2))
    (IsPinned.levelMap_δ_zero L₁ (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)) S
  have : IsIso S₁ := h₀.isPinned.isIso_face _ _ _ S
  have : IsIso S₂ := h₀.isPinned.isIso_face _ _ _ S
  have : IsIso S₀ := h₀.isPinned.isIso_face _ _ _ S
  refine ⟨L', Q', k, w, a, b, f, g, (S₂ ≫ inv T₂) ≫ i, (S₀ ≫ inv T₀) ≫ j, β ≫ inv ψ, adj,
    hL'.trans (hL₁.trans ht), hk, hw, inferInstance, inferInstance, inferInstance, ?_⟩
  have hT₁ : paste h₀.isPinned (hij := (by decide : (0 : Fin 3) ≤ 1))
      (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2)) T₂ T₀ = T₁ :=
    paste_eq_face h₀.isPinned T' rfl rfl
  have hS₁ : paste h₀.isPinned (hij := (by decide : (0 : Fin 3) ≤ 1))
      (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2)) S₂ S₀ = S₁ :=
    paste_eq_face h₀.isPinned S rfl rfl
  have hb : bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (of_decide_eq_true rfl)
      (of_decide_eq_true rfl) ((S₂ ≫ inv T₂) ≫ i) ((S₀ ≫ inv T₀) ≫ j) =
      (S₁ ≫ inv T₁) ≫ bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f)
        (of_decide_eq_true rfl) (of_decide_eq_true rfl) i j := by
    have e : bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (of_decide_eq_true rfl)
        (of_decide_eq_true rfl) (inv T₂ ≫ i) (inv T₀ ≫ j) = inv T₁ ≫
          bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f)
            (of_decide_eq_true rfl) (of_decide_eq_true rfl) i j := by
      refine (IsIso.eq_inv_comp T₁).2 ((congrArg (· ≫ _) hT₁.symm).trans ?_)
      rw [paste_bracket, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
    rw [Category.assoc S₂, Category.assoc S₀,
      ← paste_bracket (hij' := (by decide : (0 : Fin 3) ≤ 1))
        (hjk' := (by decide : (1 : Fin 3) ≤ 2)), e, Category.assoc]
    exact congrArg (· ≫ _) hS₁
  rw [hb]
  refine Eq.symm ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inv ψ) hwβ).trans ?_))
  simp only [c, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rfl

end CobordismProgram.Noncompact

end

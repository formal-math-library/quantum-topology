/-
Pinned squares over the lower side joined to squares over the minimum.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.IdleMembers
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideFrames
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideMembers
import Canon.FusionFieldTheory.Proofs.Extension.RowIdle
import Canon.Lemmas.Bicategory.WhiskerEquivalence

/-!
# From the lower side to the minimum

Two idle rows over one cut carry the comparisons with the identity as values, so a cell between
them which keeps the values at an invertible boundary is the comparison of their identities. The
lower side and the minimum lie in one component and have idle lower rows. So pinned squares with
idle columns over them have rows joined by cells of which the lower one is that comparison.

## Main results

* `FusionFieldTheory.Extension.IsRowValue.comp_idleIso_eq`: **cells between idle rows.**
* `FusionFieldTheory.Extension.exists_frame_lowerMember`: **from the lower side to the minimum.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values (planeVertex)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex lineMap)
open FusionFieldTheory.CircleValue (cellMap curves pointLines emptyLines toPointLines)
open FusionFieldTheory.TwoDim
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

open SimplexCategory (σ const)

section Idle

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {m : ℕ}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a : LabelBicat hM m}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {u x : levelPoint (pinned (labelCells M m)) 0}

/-- **Cells between idle rows.** A cell between two idle rows which keeps their values at an
invertible boundary is the comparison of their identities. -/
theorem IsRowValue.comp_idleIso_eq {P : e ⟶ a} (hP : IsInvertible P) {R R' : a ⟶ a}
    (hR : R.edge = levelMap (σ (0 : Fin 1)) x) (hR' : R'.edge = levelMap (σ (0 : Fin 1)) x)
    {κ₀ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌} {V : P ≫ R ⟶ P} {V' : P ≫ R' ⟶ P}
    (hV : IsRowValue W u (cutsAt (σ (0 : Fin 1)) κ₀) V)
    (hV' : IsRowValue W u (cutsAt (σ (0 : Fin 1)) κ₀) V') {i : R ⟶ R'}
    (h : P ◁ i ≫ V' = V) : i ≫ (idleIso R' hR').hom = (idleIso R hR).hom := by
  obtain ⟨_, e₁⟩ := hV.idle (hR := hR)
  obtain ⟨_, e₂⟩ := hV'.idle (hR := hR')
  rw [eqToHom_refl, Category.comp_id] at e₁ e₂
  rw [e₁, e₂, ← Category.assoc, cancel_mono, ← Bicategory.whiskerLeft_comp] at h
  obtain ⟨P', ⟨η⟩, ⟨δ⟩⟩ := hP
  exact (Bicategory.precompEquivalenceOfIso η δ a).functor.map_injective h

end Idle

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ Z} {φ : forgetLast ⋙ curves ⟶ Z}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ φ)
  {π : pointDiagram ⟶ Z} (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
  {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)
  {p : levelPoint (pinned (diagramCells Z)) 0}
  (hp : imageAt (pinnedι _) p =
    (π.app (Local.Index.mk 1 (cellIndex 0 0))).app (op ⦋0⦌) HigherCat.pointVertex)
  {e a : LabelBicat hZ oneLabel} {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (diagramCells Z)) 0}

include hr in
/-- The lower row of the minimum is idle at the point. -/
theorem sideCurves_minimum {z : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z =
      minimumMember) :
    (q.app _).app (op ⦋0⦌)
        (((orientedMembers h 1).squareRow 0 ≫ (orientedMembers h 1).curve 1).app (op ⦋0⦌) z) =
      cutsAt (σ (0 : Fin 1))
        ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) := by
  rw [(orientedMembers h 1).squareRow_curve_eq, hz, minimumMember_eq_idleMember]
  refine (congrArg (fun k ↦ k.app (op ⦋0⦌) (cornerSquare planeVertex))
    (idleMember_outer q r hr (𝟙 ⦋1⦌) _ (squareFace_mem_boundary (.inr (not_surjective_const 0)))
      (.inl fun _ ↦ rfl))).trans ((SSet.const_app_vertex _ _).trans ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (r.naturality (lineMap 1 (σ (0 : Fin 1)))) (op ⦋0⦌)) HigherCat.pointVertex

include hG hr hp in
/-- **From the lower side to the minimum.** Pinned squares with idle columns over the lower side
and over the minimum have rows joined by cells which carry the one to the other, the lower one the
comparison of the idle rows, the upper one keeping every value at a boundary of the point, also
after maps of targets. -/
theorem exists_frame_lowerMember {z c : ((orientedMembers h 1).Pins 1 1) _⦋0⦌}
    (hz : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z = lowerMember)
    (hc : (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) c = minimumMember)
    (hzv : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
        idleColumn p)
    (hcv : ∀ v : Fin 2,
      columnAt v ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) c) =
        idleColumn p)
    {f g f₀ g₀ : a ⟶ a}
    (hf : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f.edge)
    (hg : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = g.edge)
    (hf₀ : edgeSource (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = f₀.edge)
    (hg₀ : edgeTarget (pinned (diagramCells Z) _⦋1⦌)
      ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) c) = g₀.edge)
    (hfx : f.edge = levelMap (σ (0 : Fin 1)) p) (hf₀x : f₀.edge = levelMap (σ (0 : Fin 1)) p)
    (hW : IsStrictBoundary φ (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {P : e ⟶ a} (hP : IsInvertible P)
    (hPb : IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) p
      P.edge) :
    ∃ (i : f ≅ f₀) (i' : g ≅ g₀),
      i.hom ≫ (idleIso f₀ hf₀x).hom = (idleIso f hfx).hom ∧
      (HoPoint.edgeHom (p := f.point) (q := g.point) _ hf hg : f ⟶ g) ≫ i'.hom =
          i.hom ≫ (HoPoint.edgeHom (p := f₀.point) (q := g₀.point) _ hf₀ hg₀ : f₀ ⟶ g₀) ∧
      (∀ {W₁ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
        {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
        {v : levelPoint (pinned (diagramCells Z)) 0},
        IsStrictBoundary φ (Functor.whiskerLeft joinIndex q ≫ W₁) 1 h₁ →
        imageAt (pinnedι _) v = headValue h₁ 0 →
        ∀ {e' : LabelBicat hZ oneLabel} {Q : e' ⟶ a},
          IsBoundary W₁ v ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) p Q.edge →
          ∀ (V : Q ≫ g ⟶ Q) (V' : Q ≫ g₀ ⟶ Q),
            IsRowValue W₁ v (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₁ v (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) c)) V' →
              Q ◁ i'.hom ≫ V' = V) ∧
      ∀ {Z' : Local.Diagram 2} (ψ : Z ⟶ Z')
        {hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj Z')}
        {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          Z'.obj (Local.Index.mk 1 (cellIndex 0 0))}
        {W₁ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z'}
        {v : levelPoint (pinned (diagramCells Z')) 0},
        IsStrictBoundary (φ ≫ ψ) (Functor.whiskerLeft joinIndex q ≫ W₁) 1 h₁ →
        imageAt (pinnedι _) v = headValue h₁ 0 →
        ∀ {e' : LabelBicat hZ' oneLabel}
          {Q : e' ⟶ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).obj a},
          IsBoundary W₁ v ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
            (targetPin ψ p) Q.edge →
          ∀ (V : Q ≫ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g ⟶ Q)
            (V' : Q ≫ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g₀ ⟶ Q),
            IsRowValue W₁ v (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₁ v (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) c)) V' →
              Q ◁ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map₂ i'.hom ≫ V' = V := by
  let D := orientedMembers h 1
  obtain ⟨i, i', hnat, hvals, hmap⟩ := exists_frame_of_π₀_eq h hG hr hp
    ((congrArg SSet.π₀.mk hz).trans (π₀_mk_lowerMember.trans (congrArg SSet.π₀.mk hc).symm))
    (fun v ↦ hz.symm ▸ column_lowerMember_mem v) hzv hcv hf hg hf₀ hg₀
  refine ⟨i, i', ?_, hnat, fun hW₁ hv _ _ hQ ↦ (hvals hW₁ hv hQ).2,
    fun {_} ψ {_ _ _ _} hW₁ hv {_ _} hQ ↦ (hmap ψ hW₁ hv hQ).2⟩
  let κ₀ := (r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex
  -- the idle values
  have hval : ∀ (y : (D.Pins 1 1) _⦋0⦌) {R : a ⟶ a},
      edgeSource (pinned (diagramCells Z) _⦋1⦌)
        ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) y) = R.edge →
      R.edge = levelMap (σ (0 : Fin 1)) p →
      (q.app _).app (op ⦋0⦌) ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) y) =
        cutsAt (σ (0 : Fin 1)) κ₀ →
      ∃ V : P ≫ R ⟶ P, IsRowValue W₀ u (cutsAt (σ (0 : Fin 1)) κ₀) V := fun y R hR hRx hy ↦ by
    let cy := (D.squareRow 0).app (op ⦋0⦌) y
    have hRy : mapPoint (pinnedι _) R.edge =
        (curveCells φ 1 1 0).app (op ⦋0⦌) ((D.curve 1).app (op ⦋0⦌) cy) := by
      rw [← hR]
      refine Eq.trans (congrArg (mapPoint (pinnedι _)) ?_)
        (congrArg (fun k ↦ k.app (op ⦋0⦌) cy) (D.fst_pinnedι 1))
      exact ((D.fst_pinMap_app _ _ y).trans (congrArg (rowAt _) (faceAt_id _))).symm
    have hb : ∀ v : Fin 2, IsBoundary (Functor.whiskerLeft joinIndex q ≫ W₀) u
        (cutsAt (const ⦋0⦌ ⦋1⦌ v) ((D.curve 1).app (op ⦋0⦌) cy)) p P.edge := fun v ↦
      (isBoundary_whiskerLeft_iff q W₀).2 (by
        rw [← cutsAt_imageCurve]
        refine Eq.mpr (congrArg (fun t ↦ IsBoundary W₀ u t p P.edge) ?_) hPb
        exact (congrArg (cutsAt (const ⦋0⦌ ⦋1⦌ v)) hy).trans ((cutsAt_cutsAt _ _ κ₀).trans
          ((congrArg (cutsAt · κ₀) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (cutsAt_id κ₀))))
    have hs : startOf R.edge = p ∧ endOf R.edge = p := by
      rw [hRx]
      exact ⟨(IsPinned.levelMap_levelMap (by decide) p).trans (levelMap_const_self p),
        (IsPinned.levelMap_levelMap (by decide) p).trans (levelMap_const_self p)⟩
    obtain ⟨V, hV⟩ := exists_isRowValue (Fa := P) (R := R) (Fb := P) hW hu hRy
      (hs.1.symm ▸ hb 0) (hs.2.symm ▸ hb 1)
    exact ⟨V, hy ▸ (isRowValue_whiskerLeft_iff q W₀).1 hV⟩
  obtain ⟨V, hV⟩ := hval z hf hfx (sideCurves_lower h hz hr)
  obtain ⟨V', hV'⟩ := hval c hf₀ hf₀x (sideCurves_minimum h hr hc)
  exact hV.comp_idleIso_eq hP hfx hf₀x hV' ((hvals hW hu hPb).1 V V'
    (Eq.mpr (congrArg (fun t ↦ IsRowValue W₀ u t V) (sideCurves_lower h hz hr)) hV)
    (Eq.mpr (congrArg (fun t ↦ IsRowValue W₀ u t V') (sideCurves_minimum h hr hc)) hV'))

end FusionFieldTheory.Extension

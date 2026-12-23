/-
Exact cubes at a curve cut in two, one step before its end.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LoweredCubes
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.StepValues

/-!
# The lowered edge of a curve cut in two

At a curve cut in two the boxes of the long row, lowered to the middle time, end at an edge which
is the long side of the triangle of the second short row: the values on the second short row go
through it. Over a square from an idle edge to the long row they are one end of an exact cube
whose other end is idle followed by a square with a given value.

## Main results

* `FusionFieldTheory.BicatCoslice.exists_loweredBoxes`: **the exact cube at the lowered edge.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex inRight lineIndex)
open FusionFieldTheory.Extension
open SimplexCategory (σ δ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.BicatCoslice

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
    M.obj (Local.Index.mk 1 (DualPart.cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}

/-- **The exact cube at the lowered edge** of a curve cut in two, over a square from an idle edge
to its long row. -/
theorem exists_loweredBoxes (hMF : Canon.IsInjectivelyFibrant M)
    (hW : IsStrictBoundary φ W 1 h₀) {u : levelPoint (pinned (labelCells M (1 : ℕ))) 0}
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {κ : (F.obj (lineIndex 1 ⦋2⦌)) _⦋0⦌}
    {P : levelPoint (pinned (labelCells M (1 : ℕ))) 2}
    (hP : mapPoint (pinnedι _) P = (curveCells φ 1 2 0).app (op ⦋0⦌) κ)
    {e a b : LabelBicat hM ((1 : ℕ) : SegalGamma)} {f : a ⟶ b} {g : b ⟶ a} {f₀ l : a ⟶ a}
    (hf : edgeOf _ P 0 1 = f.edge) (hg : edgeOf _ P 1 2 = g.edge)
    (hl : edgeOf _ P 0 2 = l.edge) {F₀ : e ⟶ a} {F₁ : e ⟶ b} {Vf : F₀ ≫ f ⟶ F₁}
    (hVf : IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) Vf)
    {x : levelPoint (pinned (labelCells M (1 : ℕ))) 0}
    (hf₀ : f₀.edge = levelMap (σ (0 : Fin 1)) x)
    (θ : ((pinned (labelCells M (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (hθs : edgeSource (pinned (labelCells M (1 : ℕ)) _⦋1⦌) θ = f₀.edge)
    (hθt : edgeTarget (pinned (labelCells M (1 : ℕ)) _⦋1⦌) θ = l.edge)
    (hθ : ∀ i, columnAt i θ = degenerateColumn 1 x) :
    ∃ (E : e ⟶ a) (T : F₁ ≫ g ≅ E) (k₀ : ((pinned (labelCells M (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
      (hs : edgeSource (pinned (labelCells M (1 : ℕ)) _⦋1⦌) k₀ = F₀.edge)
      (ht : edgeTarget (pinned (labelCells M (1 : ℕ)) _⦋1⦌) k₀ = E.edge)
      (Θ : ((labelCells M (1 : ℕ) _⦋2⦌) _⦋1⦌) _⦋0⦌)
      (τ : ((labelCells M (1 : ℕ) _⦋1⦌) _⦋2⦌) _⦋0⦌),
      (∀ i, columnAt i k₀ = degenerateColumn 1 (![u, x] i)) ∧
      (HoPoint.edgeHom (p := F₀.point) (q := E.point) k₀ hs ht : F₀ ⟶ E) =
        (ρ_ F₀).inv ≫ F₀ ◁ ((idleIso f₀ hf₀).inv ≫
          (HoPoint.edgeHom (p := f₀.point) (q := l.point) θ hθs hθt : f₀ ⟶ l) ≫
            (isoOfCell (rowComp hf hg hl)).hom) ≫ (α_ F₀ f g).inv ≫ Vf ▷ g ≫ T.hom ∧
      (∀ {F₂ : e ⟶ a} {Vg : F₁ ≫ g ⟶ F₂}, IsRowValue W u (cutsAt (δ (0 : Fin 3)) κ) Vg →
        ∃ (k : ((pinned (labelCells M (1 : ℕ)) _⦋1⦌) _⦋1⦌) _⦋0⦌)
          (hs : edgeSource (pinned (labelCells M (1 : ℕ)) _⦋1⦌) k = E.edge)
          (ht : edgeTarget (pinned (labelCells M (1 : ℕ)) _⦋1⦌) k = F₂.edge),
          IsPinnedBox W (a := 0) (b := 1) k
            (cutsAt (σ (1 : Fin 2)) (cutsAt (δ (0 : Fin 3)) κ)) ![u, endOf g.edge] ∧
          Vg = T.hom ≫ (HoPoint.edgeHom (p := E.point) (q := F₂.point) k hs ht : E ⟶ F₂)) ∧
      faceAt (δ (2 : Fin 3)) Θ = rowAt (σ (0 : Fin 1)) (mapPoint (pinnedι _) F₀.edge) ∧
      columnAt (0 : Fin 2) (mapPoint (pinnedι _) F₀.edge) = imageAt (pinnedι _) u ∧
      faceAt (δ (0 : Fin 3)) Θ = imageAt (pinnedι _) θ ∧
      rowAt (const ⦋0⦌ ⦋1⦌ 0) Θ = mapPoint (pinnedι _) (triangleOf _ F₀.edge 0 1 1) ∧
      rowAt (const ⦋0⦌ ⦋1⦌ 1) Θ =
        (boxValue W 1 1 0).app (op ⦋0⦌) (cutsAt (σ (0 : Fin 2)) (cutsAt (δ (1 : Fin 3)) κ)) ∧
      rowAt (δ (2 : Fin 3)) τ = faceAt (δ (1 : Fin 3)) Θ ∧
      rowAt (δ (0 : Fin 3)) τ = (boxValue W 1 0 1).app (op ⦋0⦌) κ ∧
      rowAt (δ (1 : Fin 3)) τ = imageAt (pinnedι _) k₀ ∧
      ∀ i, columnAt i τ = degenerateColumn 2 (imageAt (pinnedι _) (![u, x] i)) := by
  -- the pins
  have hθend : ∀ i, levelMap (const ⦋0⦌ ⦋1⦌ i) l.edge = x := fun i ↦
    (congrArg (columnAt i) hθt).symm.trans ((columnAt_rowAt _ i θ).trans
      ((congrArg (rowAt _) (hθ i)).trans
        ((rowAt_degenerateColumn _ x).trans (degenerateColumn_zero x))))
  have ends : ∀ {r : levelPoint (pinned (labelCells M (1 : ℕ))) 1},
      levelMap (const ⦋0⦌ ⦋1⦌ 0) r = startOf r ∧ levelMap (const ⦋0⦌ ⦋1⦌ 1) r = endOf r :=
    ⟨congrArg (levelMap · _) (by decide), congrArg (levelMap · _) (by decide)⟩
  have hls : startOf l.edge = x := ends.1.symm.trans (hθend 0)
  have hle : endOf l.edge = x := ends.2.symm.trans (hθend 1)
  have end_of : ∀ {r : levelPoint (pinned (labelCells M (1 : ℕ))) 1} {i j : Fin 3}, i ≤ j →
      edgeOf _ P i j = r → levelMap (const ⦋0⦌ ⦋2⦌ i) P = startOf r ∧
        levelMap (const ⦋0⦌ ⦋2⦌ j) P = endOf r := fun hij hr ↦
    ⟨(IsPinned.levelMap_edge_vertex P hij).1.symm.trans (congrArg startOf hr),
      (IsPinned.levelMap_edge_vertex P hij).2.symm.trans (congrArg endOf hr)⟩
  have hfl : startOf f.edge = x :=
    (end_of (by decide) hf).1.symm.trans ((end_of (by decide) hl).1.trans hls)
  have hgl : endOf g.edge = x :=
    (end_of (by decide) hg).2.symm.trans ((end_of (by decide) hl).2.trans hle)
  have hxv : ∀ v : Fin 3, imageAt (pinnedι _) (levelMap (const ⦋0⦌ ⦋2⦌ v) P) =
      (curveCells φ 1 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋2⦌ v) κ) := fun v ↦
    (levelMap_mapPoint (pinnedι _) _ P).symm.trans ((congrArg (levelMap _) hP).trans
      (congrArg (fun t ↦ t.app (op ⦋0⦌) κ) (curveCells_map φ (const ⦋0⦌ ⦋2⦌ v) (𝟙 ⦋0⦌))))
  have cut : ∀ (i : Fin 3) (j : Fin 2) (v : Fin 3),
      const ⦋0⦌ ⦋1⦌ j ≫ δ i = const ⦋0⦌ ⦋2⦌ v →
      imageAt (pinnedι _) (levelMap (const ⦋0⦌ ⦋2⦌ v) P) =
        (curveCells φ 1 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋1⦌ j) (cutsAt (δ i) κ)) :=
    fun i j v h ↦ (hxv v).trans (congrArg ((curveCells φ 1 0 0).app (op ⦋0⦌))
      ((congrArg (cutsAt · κ) h.symm).trans (cutsAt_cutsAt _ _ κ).symm))
  have row : ∀ (i : Fin 3) {r : levelPoint (pinned (labelCells M (1 : ℕ))) 1}
      {p q : Fin 3} (hpq : p ≤ q), edgeOf _ P p q = r →
      SimplexCategory.mkOfLe (n := 2) p (p ⊔ q) le_sup_left = δ i →
      mapPoint (pinnedι _) r = (curveCells φ 1 1 0).app (op ⦋0⦌) (cutsAt (δ i) κ) :=
    fun i r p q _ hr h ↦ (congrArg (mapPoint _) hr).symm.trans
      ((IsPinned.mapPoint_edgeOf _ P p q).trans ((congrArg (edgeOf _ · p q) hP).trans
        ((congrArg (levelMap · _) h).trans
          (congrArg (fun t ↦ t.app (op ⦋0⦌) κ) (curveCells_map φ (δ i) (𝟙 ⦋0⦌))))))
  -- the boxes of the long and of the second short row, and the square at the curve
  obtain ⟨ωl, kl, hbl⟩ := exists_isRowBoxes hW hu (κ := cutsAt (δ (1 : Fin 3)) κ)
    (x := startOf l.edge) (y := endOf l.edge)
    ((congrArg (imageAt _) (end_of (by decide) hl).1.symm).trans (cut 1 0 0 (by decide)))
    ((congrArg (imageAt _) (end_of (by decide) hl).2.symm).trans (cut 1 1 2 (by decide)))
  obtain ⟨ωg, kg, hbg⟩ := exists_isRowBoxes hW hu (κ := cutsAt (δ (0 : Fin 3)) κ)
    (x := startOf g.edge) (y := endOf g.edge)
    ((congrArg (imageAt _) (end_of (by decide) hg).1.symm).trans (cut 0 0 1 (by decide)))
    ((congrArg (imageAt _) (end_of (by decide) hg).2.symm).trans (cut 0 1 2 (by decide)))
  obtain ⟨k, hk⟩ := exists_isPinnedBox (a := 0) (b := 1) hW κ ![u, endOf l.edge] hu
    (Fin.forall_fin_one.2 ((congrArg (imageAt _) (end_of (by decide) hl).2.symm).trans
      ((hxv 2).trans (congrArg ((curveCells φ 1 0 0).app (op ⦋0⦌)) (congrArg (cutsAt · κ)
        (by decide : const ⦋0⦌ ⦋2⦌ (2 : Fin 3) =
          const ⦋0⦌ ⦋0⦌ 0 ≫ inRight ⦋0⦌ ⦋1⦌))))))
  have hk' : IsPinnedBox W (a := 0) (b := 1) k (cutsAt (𝟙 ⦋2⦌) κ) ![u, endOf l.edge] :=
    ⟨hk.image.trans (congrArg _ (cutsAt_id κ).symm), hk.column⟩
  have el₀ : edgeOf _ ωl 0 1 = F₀.edge := by
    refine hbl.first.unique ?_
    have h := hVf.isBoundary.1
    rw [hfl, ← hls, cutsAt_cutsAt, show const ⦋0⦌ ⦋1⦌ (0 : Fin 2) ≫ δ (2 : Fin 3) =
      const ⦋0⦌ ⦋1⦌ (0 : Fin 2) ≫ δ (1 : Fin 3) by decide, ← cutsAt_cutsAt] at h
    exact h
  have el₁ : edgeOf _ ωl 1 2 = l.edge := hbl.second hW (row 1 (by decide) hl (by decide))
  have eg₀ : edgeOf _ ωg 0 1 = F₁.edge := by
    refine hbg.first.unique ?_
    have h := hVf.isBoundary.2
    rw [← (end_of (by decide) hf).2, (end_of (by decide) hg).1, cutsAt_cutsAt,
      show const ⦋0⦌ ⦋1⦌ (1 : Fin 2) ≫ δ (2 : Fin 3) =
        const ⦋0⦌ ⦋1⦌ (0 : Fin 2) ≫ δ (0 : Fin 3) by decide, ← cutsAt_cutsAt] at h
    exact h
  have eg₁ : edgeOf _ ωg 1 2 = g.edge := hbg.second hW (row 0 (by decide) hg (by decide))
  have els : edgeSource (pinned (labelCells M (1 : ℕ)) _⦋1⦌) k = edgeOf _ ωl 0 2 := by
    refine (hk'.row (b' := 0) (const ⦋0⦌ ⦋1⦌ 0) (α' := δ (1 : Fin 3)) (by decide)
      (x' := ![u, endOf l.edge]) fun i ↦ rfl).unique ?_
    have h' := hbl.triangle.face (const ⦋0⦌ ⦋1⦌ 1) (α' := 𝟙 ⦋1⦌) (by decide)
      (x' := ![u, endOf l.edge]) (fun i ↦ by fin_cases i <;> rfl)
    replace h' : IsPinnedBox W (a := 0) (b := 0) _ _ ![u, endOf l.edge] :=
      ⟨h'.image.trans (congrArg _ (cutsAt_id _)), h'.column⟩
    rw [show edgeOf _ ωl 0 2 = faceAt (shiftMap (const ⦋0⦌ ⦋1⦌ 1)) ωl from congrArg (faceAt · ωl)
      (by decide : SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 2) le_sup_left = _)]
    exact h'
  have elt : edgeTarget (pinned (labelCells M (1 : ℕ)) _⦋1⦌) k = edgeOf _ ωg 0 2 := by
    refine (hk'.row (b' := 0) (const ⦋0⦌ ⦋1⦌ 1) (α' := δ (0 : Fin 3)) (by decide)
      (x' := ![u, endOf l.edge]) fun i ↦ rfl).unique ?_
    have h' := hbg.triangle.face (const ⦋0⦌ ⦋1⦌ 1) (α' := 𝟙 ⦋1⦌) (by decide)
      (x' := ![u, endOf l.edge]) (fun i ↦ by fin_cases i; exacts [rfl, hgl.trans hle.symm])
    replace h' : IsPinnedBox W (a := 0) (b := 0) _ _ ![u, endOf l.edge] :=
      ⟨h'.image.trans (congrArg _ (cutsAt_id _)), h'.column⟩
    rw [show edgeOf _ ωg 0 2 = faceAt (shiftMap (const ⦋0⦌ ⦋1⦌ 1)) ωg from congrArg (faceAt · ωg)
      (by decide : SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 2) le_sup_left = _)]
    exact h'
  -- the lowered edge
  let E : e ⟶ a :=
    { edge := edgeOf _ ωg 0 2
      start_eq := by
        refine Eq.trans (congrArg (markOf _) ?_) F₁.start_eq
        exact ((IsPinned.levelMap_edge_vertex ωg (by decide : (0 : Fin 3) ≤ 2)).1.trans
          (IsPinned.levelMap_edge_vertex ωg (by decide : (0 : Fin 3) ≤ 1)).1.symm).trans
            (congrArg startOf eg₀)
      end_eq := by
        refine Eq.trans (congrArg (markOf _) ?_) g.end_eq
        exact ((IsPinned.levelMap_edge_vertex ωg (by decide : (0 : Fin 3) ≤ 2)).2.trans
          (IsPinned.levelMap_edge_vertex ωg (by decide : (1 : Fin 3) ≤ 2)).2.symm).trans
            (congrArg endOf eg₁) }
  have := isIso_bracket (h := isMarked_label hM ((1 : ℕ) : SegalGamma))
    (hij := (by decide : (0 : Fin 3) ≤ 1)) (hjk := (by decide : (1 : Fin 3) ≤ 2)) (f := F₁) (g := g)
    (eqToHom (congrArg HoPoint.mk eg₀)) (eqToHom (congrArg HoPoint.mk eg₁))
  let T : F₁ ≫ g ≅ E := isoOfCell ((asIso (bracket (i := (0 : Fin 3)) (j := 1) (k := 2) _ _
    (f := F₁) (g := g) (eqToHom (congrArg HoPoint.mk eg₀))
    (eqToHom (congrArg HoPoint.mk eg₁)))).symm ≪≫ eqToIso rfl)
  have hT : T.hom = triangleValue (h := isMarked_label hM ((1 : ℕ) : SegalGamma)) (ω := ωg)
      (i := 0) (j := 1) (k := 2) (by decide) (by decide) (eqToHom (congrArg HoPoint.mk eg₀))
      (eqToHom (congrArg HoPoint.mk eg₁)) (eqToHom (congrArg HoPoint.mk (rfl : _ = E.edge))) := rfl
  have hstep := hVf.step hW hu hP hf hg hl hbg.triangle hbl.triangle hk eg₀ eg₁
    (rfl : _ = E.edge) el₀ el₁ els elt
  -- the cube
  have hF₀ : ∀ i, levelMap (const ⦋0⦌ ⦋1⦌ i) F₀.edge = ![u, x] i := by
    intro i
    refine (hVf.isBoundary.1.column i).trans ((degenerateColumn_zero _).trans ?_)
    fin_cases i
    exacts [rfl, hfl]
  obtain ⟨k₀, hs, ht, Θ, τ, hc, hβ, h₂, h₁, r₀, r₁, t₂, t₀, t₁, tc⟩ := exists_loweredCube hMF
    (isSegalSpace_cells_row hM (1 : ℕ)) (isSegalSpace_cells_column hM (1 : ℕ)) hM (Fb := E)
    hF₀ hf₀ θ hθs hθt hθ ωl k el₀ el₁ els elt
    (fun i ↦ (hk.column i).trans (congrArg (degenerateColumn 1) (by
      fin_cases i; exacts [rfl, hle])))
  refine ⟨E, T, k₀, hs, ht, Θ, τ, hc, ?_, ?_, h₂, ?_, h₁, r₀,
    r₁.trans hbl.triangle.image, t₂, t₀.trans hk.image, t₁, tc⟩
  · rw [hβ, hstep, hT]
    simp
  · intro F₂ Vg hVg
    obtain ⟨ω', k', a', b', hs', ht', hb', rfl⟩ := hVg
    obtain ⟨rfl, rfl⟩ := hb'.unique hbg
    refine ⟨_, hs', ht', hb'.square, ?_⟩
    rw [hT, ← triangleValue_comp, eqToHom_comp_edgeHom]
  · exact (columnAt_imageAt _ _ F₀.edge).trans (congrArg (imageAt _) (hF₀ 0))

end FusionFieldTheory.BicatCoslice

end

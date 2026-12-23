/-
The value of the long edge of a row cut in two, before the last square.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting

/-!
# The value of a row cut in two, one step before its end

A curve cut at three times has a triangle from the head over its long row and, on its long side,
a square to the last vertex at the middle time. The value of this box is the comparison with the
composite of the two short rows, followed by the value on the first, beside the second, and by the
comparison of the triangle over the second with its long side. No square of the second row enters.

## Main results

* `FusionFieldTheory.Extension.triangleValue_step`: the value of a slab.
* `FusionFieldTheory.Extension.IsRowValue.step`: **the value one step before the end.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex joinMap inRight lineIndex)
open FusionFieldTheory.CircleValue (cellMap gridFace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

attribute [local instance] IsPinned.isIso_face

/-- **The value of a slab.** A slab over the second short row which stands still there carries the
long side of its first triangle to the long side of its last: the value of this box is the
comparison, the value on the first short row and the comparison of the last triangle. -/
theorem triangleValue_step {X : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : X _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b c d : MarkedBicat h} {f : a ⟶ b}
    {g : b ⟶ c} {l : a ⟶ c} {P : levelPoint X 2} {ω : levelPoint X 3} {F₀ : d ⟶ a} {F₁ : d ⟶ b}
    {E : d ⟶ c} (hf : edgeOf X P 0 1 = f.edge) (hg : edgeOf X P 1 2 = g.edge)
    (hl : edgeOf X P 0 2 = l.edge) (K : ((X _⦋2⦌) _⦋1⦌) _⦋0⦌)
    (hK₀ : edgeSource (X _⦋2⦌) K = triangleOf X ω 0 2 3)
    (hωP : triangleOf X ω 1 2 3 = triangleOf X P 0 1 2)
    (hidle : squareImage (SimplexCategory.δ (0 : Fin 3)) K =
      ((X _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) g.edge)
    {ωf ωl ωg : levelPoint X 2} {kf kl : ((X _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hωf : triangleOf X ω 0 1 2 = ωf) (hωl : triangleOf X ω 0 1 3 = ωl)
    (hK₁ : edgeTarget (X _⦋2⦌) K = ωg)
    (hkf : squareImage (SimplexCategory.δ (2 : Fin 3)) K = kf)
    (hkl : squareImage (SimplexCategory.δ (1 : Fin 3)) K = kl)
    (ef₀ : edgeOf X ωf 0 1 = F₀.edge) (ef₁ : edgeOf X ωf 1 2 = f.edge)
    (efs : edgeSource (X _⦋1⦌) kf = edgeOf X ωf 0 2) (eft : edgeTarget (X _⦋1⦌) kf = F₁.edge)
    (eg₀ : edgeOf X ωg 0 1 = F₁.edge) (eg₁ : edgeOf X ωg 1 2 = g.edge)
    (eg₂ : edgeOf X ωg 0 2 = E.edge)
    (el₀ : edgeOf X ωl 0 1 = F₀.edge) (el₁ : edgeOf X ωl 1 2 = l.edge)
    (els : edgeSource (X _⦋1⦌) kl = edgeOf X ωl 0 2) (elt : edgeTarget (X _⦋1⦌) kl = E.edge) :
    triangleValue (h := h) (ω := ωl) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk el₀)) (eqToHom (congrArg HoPoint.mk el₁))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) kl els elt) =
      F₀ ◁ (isoOfCell (rowComp hf hg hl)).hom ≫ (α_ F₀ f g).inv ≫
        triangleValue (h := h) (ω := ωf) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk ef₀)) (eqToHom (congrArg HoPoint.mk ef₁))
          (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) kf efs eft) ▷ g ≫
        triangleValue (h := h) (ω := ωg) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk eg₀)) (eqToHom (congrArg HoPoint.mk eg₁))
          (eqToHom (congrArg HoPoint.mk eg₂)) := by
  -- the chain of the square and a square standing still
  let V : ((X _⦋1⦌) _⦋2⦌) _⦋0⦌ := rowAt (SimplexCategory.σ (1 : Fin 2)) kl
  have hV : ∀ {b' : ℕ} (θ : ⦋b'⦌ ⟶ ⦋2⦌) (θ' : ⦋b'⦌ ⟶ ⦋1⦌),
      θ ≫ SimplexCategory.σ (1 : Fin 2) = θ' → gridFace θ V = rowAt θ' kl := fun θ θ' e ↦
    (rowAt_rowAt _ _ kl).trans (congrArg (rowAt · kl) e)
  have hV₀ : gridFace (SimplexCategory.δ (0 : Fin 3)) V =
      rowAt (SimplexCategory.σ (0 : Fin 1)) (edgeTarget (X _⦋1⦌) kl) :=
    (hV _ _ (by decide : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).trans
      (rowAt_rowAt _ _ kl).symm
  have hends : ∀ i : Fin 2, rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      (rowAt (SimplexCategory.σ (0 : Fin 1)) (edgeTarget (X _⦋1⦌) kl)) =
        edgeTarget (X _⦋1⦌) kl := fun i ↦ (rowAt_rowAt _ _ _).trans
    ((congrArg (rowAt · _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ (𝟙 _))).trans (rowAt_id _))
  have es : edgeSource (X _⦋1⦌) (gridFace (SimplexCategory.δ (0 : Fin 3)) V) = edgeOf X ωg 0 2 :=
    (congrArg (edgeSource (X _⦋1⦌)) hV₀).trans ((hends 0).trans (elt.trans eg₂.symm))
  have et : edgeTarget (X _⦋1⦌) (gridFace (SimplexCategory.δ (0 : Fin 3)) V) = E.edge :=
    (congrArg (edgeTarget (X _⦋1⦌)) hV₀).trans ((hends 1).trans elt)
  refine (triangleValue_idle_grids hf hg hl K hK₀ V (hkl.trans ((hV _ (𝟙 _) (by decide)).trans
    (rowAt_id kl)).symm) hωP hidle hωf hωl hK₁ hkf ((hV _ (𝟙 _) (by decide)).trans (rowAt_id kl))
    rfl ef₀ ef₁ efs eft eg₀ eg₁ es et el₀ el₁ els elt).trans ?_
  obtain ⟨hpq, he⟩ := edgeHom_idle (hZ := h.isPinned.segal 1) (p := ⟨edgeOf X ωg 0 2⟩)
    (q := E.point) hV₀ es et
  rw [he]

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b c : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0}

open SimplexCategory (σ δ const mkOfLe mkOfLeComp) in
/-- **The value one step before the end.** At a curve cut in two the box of the long row with its
square up to the middle time is the comparison with the composite beside the boundary, the value
on the first short row and the comparison of the triangle over the second. -/
theorem IsRowValue.step (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌}
    {P : levelPoint (pinned (labelCells M m)) 2}
    (hP : mapPoint (pinnedι _) P = (curveCells φ m 2 0).app (op ⦋0⦌) κ)
    {f : a ⟶ b} {g : b ⟶ c} {l : a ⟶ c} (hf : edgeOf _ P 0 1 = f.edge)
    (hg : edgeOf _ P 1 2 = g.edge) (hl : edgeOf _ P 0 2 = l.edge) {F₀ : e ⟶ a} {F₁ : e ⟶ b}
    {E : e ⟶ c} {Vf : F₀ ≫ f ⟶ F₁} (hVf : IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) Vf)
    {ωg ωl : levelPoint (pinned (labelCells M m)) 2}
    {k : ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hωg : IsPinnedBox W (a := 1) (b := 0) ωg
      (cutsAt (σ (0 : Fin 2)) (cutsAt (δ (0 : Fin 3)) κ)) ![u, startOf g.edge, endOf g.edge])
    (hωl : IsPinnedBox W (a := 1) (b := 0) ωl
      (cutsAt (σ (0 : Fin 2)) (cutsAt (δ (1 : Fin 3)) κ)) ![u, startOf l.edge, endOf l.edge])
    (hk : IsPinnedBox W (a := 0) (b := 1) k κ ![u, endOf l.edge])
    (eg₀ : edgeOf _ ωg 0 1 = F₁.edge) (eg₁ : edgeOf _ ωg 1 2 = g.edge)
    (eg₂ : edgeOf _ ωg 0 2 = E.edge)
    (el₀ : edgeOf _ ωl 0 1 = F₀.edge) (el₁ : edgeOf _ ωl 1 2 = l.edge)
    (els : edgeSource (pinned (labelCells M m) _⦋1⦌) k = edgeOf _ ωl 0 2)
    (elt : edgeTarget (pinned (labelCells M m) _⦋1⦌) k = E.edge) :
    triangleValue (h := isMarked_label hM m) (ω := ωl) (i := 0) (j := 1) (k := 2) (by decide)
        (by decide) (eqToHom (congrArg HoPoint.mk el₀)) (eqToHom (congrArg HoPoint.mk el₁))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k els elt) =
      F₀ ◁ (isoOfCell (rowComp hf hg hl)).hom ≫ (α_ F₀ f g).inv ≫ Vf ▷ g ≫
        triangleValue (h := isMarked_label hM m) (ω := ωg) (i := 0) (j := 1) (k := 2) (by decide)
          (by decide) (eqToHom (congrArg HoPoint.mk eg₀)) (eqToHom (congrArg HoPoint.mk eg₁))
          (eqToHom (congrArg HoPoint.mk eg₂)) := by
  -- the pins of the cuts
  set x : Fin 3 → levelPoint (pinned (labelCells M m)) 0 :=
    fun v ↦ levelMap (const ⦋0⦌ ⦋2⦌ v) P with hx
  have end_of : ∀ {r : levelPoint (pinned (labelCells M m)) 1} {i j : Fin 3}, i ≤ j →
      edgeOf _ P i j = r → x i = startOf r ∧ x j = endOf r := fun hij hr ↦
    ⟨(IsPinned.levelMap_edge_vertex P hij).1.symm.trans (congrArg startOf hr),
      (IsPinned.levelMap_edge_vertex P hij).2.symm.trans (congrArg endOf hr)⟩
  obtain ⟨hf₀, hf₁⟩ := end_of (by decide) hf
  obtain ⟨hg₁, hg₂⟩ := end_of (by decide) hg
  obtain ⟨hl₀, hl₂⟩ := end_of (by decide) hl
  obtain ⟨ωf, kf, ef₀, ef₁, efs, eft, hbf, rfl⟩ := hVf
  have hxc : ∀ v : Fin 3, imageAt (pinnedι _) (x v) =
      (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋2⦌ v) κ) := fun v ↦
    (levelMap_mapPoint (pinnedι _) _ P).symm.trans ((congrArg (levelMap _) hP).trans
      (congrArg (fun t ↦ t.app (op ⦋0⦌) κ) (curveCells_map φ (const ⦋0⦌ ⦋2⦌ v) (𝟙 ⦋0⦌))))
  have cut : ∀ {a b : ℕ} (α : join ⦋a⦌ ⦋b⦌ ⟶ ⦋2⦌) (i : Fin (a + 1)) (v : Fin 3),
      const ⦋0⦌ ⦋a⦌ i ≫ inRight ⦋a⦌ ⦋b⦌ ≫ α = const ⦋0⦌ ⦋2⦌ v →
        imageAt (pinnedι _) (x v) = cutValue φ i (cutsAt α κ) :=
    fun α i v e ↦ (hxc v).trans (congrArg ((curveCells φ m 0 0).app (op ⦋0⦌))
      ((cutsAt_cutsAt _ _ κ).trans (congrArg (cutsAt · κ) ((Category.assoc _ _ _).trans e)))).symm
  -- the tetrahedron and the slab
  obtain ⟨ω, hω⟩ := exists_isPinnedBox (a := 2) (b := 0) hW (cutsAt (σ (0 : Fin 3)) κ)
    ![u, x 0, x 1, x 2] hu fun i ↦ by
      fin_cases i
      exacts [cut _ 0 0 (by decide), cut _ 1 1 (by decide), cut _ 2 2 (by decide)]
  obtain ⟨K, hK⟩ := exists_isPinnedBox (a := 1) (b := 1) hW (cutsAt (σ (1 : Fin 3)) κ)
    ![u, x 1, x 2] hu fun i ↦ by
      fin_cases i
      exacts [cut _ 0 1 (by decide), cut _ 1 2 (by decide)]
  -- their faces
  have hωf : triangleOf _ ω 0 1 2 = ωf := by
    have h' := hω.face (δ (2 : Fin 3)) (α' := σ (0 : Fin 2) ≫ δ (2 : Fin 3)) (by decide)
      (x' := ![u, startOf f.edge, endOf f.edge]) (fun i ↦ by fin_cases i; exacts [rfl, hf₀, hf₁])
    rw [← cutsAt_cutsAt] at h'
    exact (congrArg (faceAt · ω) (by decide : mkOfLeComp (n := 3) 0 (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left
      le_sup_left = shiftMap (δ (2 : Fin 3)))).trans (h'.unique hbf.triangle)
  have hωl' : triangleOf _ ω 0 1 3 = ωl := by
    have h' := hω.face (δ (1 : Fin 3)) (α' := σ (0 : Fin 2) ≫ δ (1 : Fin 3)) (by decide)
      (x' := ![u, startOf l.edge, endOf l.edge]) (fun i ↦ by fin_cases i; exacts [rfl, hl₀, hl₂])
    rw [← cutsAt_cutsAt] at h'
    exact (congrArg (faceAt · ω) (by decide : mkOfLeComp (n := 3) 0 (0 ⊔ 1) (0 ⊔ 1 ⊔ 3) le_sup_left
      le_sup_left = shiftMap (δ (1 : Fin 3)))).trans (h'.unique hωl)
  have hK₀ : edgeSource (pinned (labelCells M m) _⦋2⦌) K = triangleOf _ ω 0 2 3 :=
    ((hK.row (const ⦋0⦌ ⦋1⦌ 0) (α' := 𝟙 ⦋2⦌) (by decide) (x' := ![u, x 1, x 2])
      fun _ ↦ rfl).unique (hω.face (δ (0 : Fin 3)) (α' := 𝟙 ⦋2⦌) (by decide)
        (fun i ↦ by fin_cases i <;> rfl))).trans
      (congrArg (faceAt · ω) (by decide : mkOfLeComp (n := 3) 0 (0 ⊔ 2) (0 ⊔ 2 ⊔ 3) le_sup_left
        le_sup_left = shiftMap (δ (0 : Fin 3)))).symm
  have hK₁ : edgeTarget (pinned (labelCells M m) _⦋2⦌) K = ωg := by
    have h' := hK.row (const ⦋0⦌ ⦋1⦌ 1) (α' := σ (0 : Fin 2) ≫ δ (0 : Fin 3)) (by decide)
      (x' := ![u, startOf g.edge, endOf g.edge]) (fun i ↦ by fin_cases i; exacts [rfl, hg₁, hg₂])
    rw [← cutsAt_cutsAt] at h'
    exact h'.unique hωg
  have hkf : squareImage (δ (2 : Fin 3)) K = kf := by
    have h' := hK.face (const ⦋0⦌ ⦋1⦌ 0) (α' := σ (1 : Fin 2) ≫ δ (2 : Fin 3)) (by decide)
      (x' := ![u, endOf f.edge]) (fun i ↦ by fin_cases i; exacts [rfl, hf₁])
    rw [← cutsAt_cutsAt] at h'
    exact (congrArg (faceAt · K) (by decide : δ (2 : Fin 3) = shiftMap (const ⦋0⦌ ⦋1⦌ 0))).trans
      (h'.unique hbf.square)
  have hkl : squareImage (δ (1 : Fin 3)) K = k := by
    have h' := hK.face (const ⦋0⦌ ⦋1⦌ 1) (α' := 𝟙 ⦋2⦌) (by decide) (x' := ![u, endOf l.edge])
      (fun i ↦ by fin_cases i; exacts [rfl, hl₂])
    exact (congrArg (faceAt · K) (by decide : δ (1 : Fin 3) = shiftMap (const ⦋0⦌ ⦋1⦌ 1))).trans
      (h'.unique ⟨hk.image.trans (congrArg _ (cutsAt_id κ).symm), hk.column⟩)
  -- the face without the head is the triangle of the rows, and the slab idles on `g`
  have hωP : triangleOf _ ω 1 2 3 = triangleOf _ P 0 1 2 := by
    obtain ⟨hi, hc⟩ := hω.tail hW
    refine ((congrArg (faceAt · ω) (by decide : mkOfLeComp (n := 3) 1 (1 ⊔ 2) (1 ⊔ 2 ⊔ 3)
      le_sup_left le_sup_left = δ (0 : Fin 4))).trans
        (pinned_gridFamily_ext (hi.trans ?_) fun i ↦ ?_)).trans (triangleOf_self P).symm
    · exact (congrArg ((curveCells φ m 2 0).app (op ⦋0⦌))
        ((cutsAt_cutsAt (inRight ⦋2⦌ ⦋0⦌) _ κ).trans ((congrArg (cutsAt · κ)
          (by decide : inRight ⦋2⦌ ⦋0⦌ ≫ σ (0 : Fin 3) = 𝟙 ⦋2⦌)).trans
            (cutsAt_id κ)))).trans hP.symm
    · exact (hc i).trans ((degenerateColumn_zero _).trans (by fin_cases i <;> rfl))
  have hgc : mapPoint (pinnedι _) g.edge =
      (curveCells φ m 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ) :=
    (congrArg (mapPoint _) hg).symm.trans ((IsPinned.mapPoint_edgeOf _ P 1 2).trans
      ((congrArg (edgeOf _ · 1 2) hP).trans ((congrArg (levelMap · _) (by decide :
        mkOfLe (n := 2) 1 (1 ⊔ 2) le_sup_left = δ (0 : Fin 3))).trans
          (congrArg (fun t ↦ t.app (op ⦋0⦌) κ) (curveCells_map φ (δ (0 : Fin 3)) (𝟙 ⦋0⦌))))))
  have hidle : squareImage (δ (0 : Fin 3)) K = rowAt (σ (0 : Fin 1)) g.edge := by
    obtain ⟨hi, hc⟩ := hK.tail hW
    refine pinned_gridFamily_ext (hi.trans ?_) fun i ↦ ?_
    · refine Eq.trans ?_ ((congrArg (rowAt (σ (0 : Fin 1))) hgc.symm).trans (rowAt_imageAt _ _ _))
      refine Eq.trans ?_ (congrArg (fun t ↦ t.app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) κ))
        (curveCells_map φ (𝟙 ⦋1⦌) (σ (0 : Fin 1)))).symm
      exact congrArg ((curveCells φ m 1 1).app (op ⦋0⦌)) ((cutsAt_cutsAt _ _ κ).trans
        ((congrArg (cutsAt · κ) (by decide : inRight ⦋1⦌ ⦋1⦌ ≫ σ (1 : Fin 3) =
          δ (0 : Fin 3))).trans (cutsAt_id _).symm))
    · refine (hc i).trans ((congrArg (degenerateColumn 1)
        (?_ : _ = levelMap (const ⦋0⦌ ⦋1⦌ i) g.edge)).trans ?_)
      · fin_cases i
        · exact hg₁.trans (congrArg (levelMap · g.edge) (by decide))
        · exact hg₂.trans (congrArg (levelMap · g.edge) (by decide))
      · exact ((columnAt_rowAt _ i g.edge).trans (congrArg (fun t ↦ rowAt t (columnAt i g.edge))
          (by decide : σ (0 : Fin 1) = const ⦋1⦌ ⦋0⦌ 0))).symm
  exact triangleValue_step hf hg hl K hK₀ hωP hidle hωf hωl' hK₁ hkf hkl ef₀ ef₁ efs eft eg₀ eg₁
    eg₂ el₀ el₁ els elt

end FusionFieldTheory.Extension

end

/-
The value on a row cut in two.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowValuation
import Canon.FusionFieldTheory.Proofs.Extension.GridStaircase
import Canon.FusionFieldTheory.Proofs.Extension.UnitSlabs

/-!
# The value on a row cut in two

A curve cut at three times gives a pinned tetrahedron, a pinned slab and a pinned chain of two
squares, whose faces are the boxes of the row and of its two parts. So the value on the row is the
comparison with the composite of its parts followed by the pasting of their values.

## Main results

* `FusionFieldTheory.Extension.triangleValue_triangleOf`: a value read in a larger simplex.
* `FusionFieldTheory.Extension.IsRowValue.comp`: the value on a row cut in two.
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

section Triangle

variable {X : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : X _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h} {f : a ⟶ b}
  {g : b ⟶ c} {l : a ⟶ c} {N : ℕ} {ω : levelPoint X N} {i j k : Fin (N + 1)}

/-- An identification followed by the cell of a square is the cell of the square. -/
theorem eqToHom_comp_edgeHom {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {p p' q : HoPoint hZ} (e : p' = p) (k : (Z _⦋1⦌) _⦋0⦌) (hp : edgeSource Z k = p.point)
    (hq : edgeTarget Z k = q.point) (hp' : edgeSource Z k = p'.point) :
    eqToHom e ≫ HoPoint.edgeHom k hp hq = HoPoint.edgeHom k hp' hq := by
  subst e
  simp

/-- The cell of a degenerate square is an identification. -/
theorem edgeHom_idle {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z} {p q : HoPoint hZ}
    {x : (Z _⦋0⦌) _⦋0⦌} {k : (Z _⦋1⦌) _⦋0⦌} (hk : k = (Z.σ (0 : Fin 1)).app (op ⦋0⦌) x)
    (hp : edgeSource Z k = p.point) (hq : edgeTarget Z k = q.point) :
    ∃ hpq : p = q, HoPoint.edgeHom k hp hq = eqToHom hpq := by
  subst hk
  have hend : ∀ i : Fin 2, (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌)
      ((Z.σ (0 : Fin 1)).app (op ⦋0⦌) x) = x := fun i ↦ by
    refine (congrArg (fun t ↦ t.app (op ⦋0⦌) x) (Z.map_comp
      (SimplexCategory.σ (0 : Fin 1)).op (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op)).symm.trans ?_
    rw [← op_comp, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _), op_id, Z.map_id]
    rfl
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  obtain rfl : x = p := (hend 0).symm.trans hp
  obtain rfl : x = q := (hend 1).symm.trans hq
  exact ⟨rfl, HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans
    ((HoPoint.arrow_id _).trans (HoArrow.id_eq_ofEdge _)).symm)⟩

/-- The cell of a square followed by an identification is the cell of the square. -/
theorem edgeHom_comp_eqToHom {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {p q q' : HoPoint hZ} (e : q = q') (k : (Z _⦋1⦌) _⦋0⦌) (hp : edgeSource Z k = p.point)
    (hq : edgeTarget Z k = q.point) (hq' : edgeTarget Z k = q'.point) :
    HoPoint.edgeHom k hp hq ≫ eqToHom e = HoPoint.edgeHom k hp hq' := by
  subst e
  simp

/-- A face of an identification followed by one is one. -/
theorem face_eqToHom_comp {W : SimplicialObject (SimplicialObject SSet.{0})} (hW : IsPinned W)
    {a c : ℕ} (θ : ⦋c⦌ ⟶ ⦋a⦌) {x y : levelPoint W a} {x' y' : levelPoint W c} (e : x = y)
    (hx : levelMap θ x = x') (hy : levelMap θ y = y') {z : HoPoint (hW.segal c)}
    (e' : HoPoint.mk y' = z) (e'' : HoPoint.mk x' = z) :
    hW.face θ hx hy (eqToHom (congrArg HoPoint.mk e)) ≫ eqToHom e' = eqToHom e'' := by
  rw [face_eqToHom hW θ e hx hy]
  exact eqToHom_trans _ _

/-- The sides of the triangle on three vertices. -/
theorem edgeOf_triangleOf_sides (ω : levelPoint X N) (hij : i ≤ j) (hjk : j ≤ k) :
    edgeOf X (triangleOf X ω i j k) 0 1 = edgeOf X ω i j ∧
      edgeOf X (triangleOf X ω i j k) 1 2 = edgeOf X ω j k ∧
      edgeOf X (triangleOf X ω i j k) 0 2 = edgeOf X ω i k :=
  ⟨(congrArg (levelMap · _) (by decide : SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 1) le_sup_left =
      SimplexCategory.δ (2 : Fin 3))).trans (IsPinned.levelMap_δ_two ω i j k),
    (congrArg (levelMap · _) (by decide : SimplexCategory.mkOfLe (n := 2) 1 (1 ⊔ 2) le_sup_left =
      SimplexCategory.δ (0 : Fin 3))).trans (IsPinned.levelMap_δ_zero ω hij hjk),
    (congrArg (levelMap · _) (by decide : SimplexCategory.mkOfLe (n := 2) 0 (0 ⊔ 2) le_sup_left =
      SimplexCategory.δ (1 : Fin 3))).trans (IsPinned.levelMap_δ_one ω hij hjk)⟩

/-- A value read at three vertices of a simplex is the value of the triangle on them. -/
theorem triangleValue_triangleOf (hij : i ≤ j) (hjk : j ≤ k) {ω' : levelPoint X 2}
    (hω : triangleOf X ω i j k = ω') (e₀ : edgeOf X ω i j = f.edge)
    (e₁ : edgeOf X ω j k = g.edge) (e₀' : edgeOf X ω' 0 1 = f.edge)
    (e₁' : edgeOf X ω' 1 2 = g.edge) {q q' : ((X _⦋1⦌) _⦋1⦌) _⦋0⦌} (hq : q = q')
    (hs : edgeSource (X _⦋1⦌) q = edgeOf X ω i k) (ht : edgeTarget (X _⦋1⦌) q = l.edge)
    (hs' : edgeSource (X _⦋1⦌) q' = edgeOf X ω' 0 2) (ht' : edgeTarget (X _⦋1⦌) q' = l.edge)
    (c₀ : h.isPinned.Cell (edgeOf X ω i j) f.edge) [IsIso c₀]
    (hc₀ : c₀ = eqToHom (congrArg HoPoint.mk e₀))
    (c₁ : h.isPinned.Cell (edgeOf X ω j k) g.edge) [IsIso c₁]
    (hc₁ : c₁ = eqToHom (congrArg HoPoint.mk e₁))
    (v : h.isPinned.Cell (edgeOf X ω i k) l.edge)
    (hv : v = HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) q hs ht) :
    triangleValue hij hjk c₀ c₁ v =
      triangleValue (h := h) (ω := ω') (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk e₀')) (eqToHom (congrArg HoPoint.mk e₁'))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) q' hs' ht') := by
  subst hω hq hc₀ hc₁ hv
  obtain ⟨s₀, s₁, s₂⟩ := edgeOf_triangleOf_sides ω hij hjk
  have hB := isIso_bracket (hij := hij) (hjk := hjk) (f := f) (g := g)
    (eqToHom (congrArg HoPoint.mk e₀) : h.isPinned.Cell _ _)
    (eqToHom (congrArg HoPoint.mk e₁) : h.isPinned.Cell _ _)
  refine (cancel_epi (C := HoPoint (h.isPinned.segal 1)) (bracket hij hjk (f := f) (g := g)
    (eqToHom (congrArg HoPoint.mk e₀) : h.isPinned.Cell _ _)
    (eqToHom (congrArg HoPoint.mk e₁) : h.isPinned.Cell _ _))).1 ?_
  refine (bracket_comp_triangleValue hij hjk _ _ _).trans ?_
  have hb := bracket_triangleOf (h := h) (f := f) (g := g) ω hij hjk s₀ s₁ s₂
    (eqToHom (congrArg HoPoint.mk e₀)) (eqToHom (congrArg HoPoint.mk e₁))
  rw [eqToHom_trans, eqToHom_trans] at hb
  have hT := bracket_comp_triangleValue (h := h) (F := f) (g := g) (F' := l)
    (ω := triangleOf X ω i j k) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    (eqToHom (congrArg HoPoint.mk e₀')) (eqToHom (congrArg HoPoint.mk e₁'))
    (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) q hs' ht')
  rw [hb, Category.assoc] at hT
  refine ((cancel_epi (eqToHom (congrArg HoPoint.mk s₂) :
    h.isPinned.Cell _ (edgeOf X ω i k))).1 (hT.trans ?_)).symm
  exact (eqToHom_comp_edgeHom _ _ _ _ _).symm

/-- **The values of a staircase which idles on the second short row.** -/
theorem triangleValue_idle_grids {d : MarkedBicat h} {P : levelPoint X 2} {ω : levelPoint X 3}
    {F₀ : d ⟶ a} {F₁ : d ⟶ b} {F₂ : d ⟶ c} (hf : edgeOf X P 0 1 = f.edge)
    (hg : edgeOf X P 1 2 = g.edge) (hl : edgeOf X P 0 2 = l.edge) (K : ((X _⦋2⦌) _⦋1⦌) _⦋0⦌)
    (hK₀ : edgeSource (X _⦋2⦌) K = triangleOf X ω 0 2 3) (V : ((X _⦋1⦌) _⦋2⦌) _⦋0⦌)
    (hKV : squareImage (SimplexCategory.δ (1 : Fin 3)) K =
      gridFace (SimplexCategory.δ (2 : Fin 3)) V)
    (hωP : triangleOf X ω 1 2 3 = triangleOf X P 0 1 2)
    (hidle : squareImage (SimplexCategory.δ (0 : Fin 3)) K =
      ((X _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) g.edge)
    {ωf ωl ωg : levelPoint X 2} {kf kl kg : ((X _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hωf : triangleOf X ω 0 1 2 = ωf) (hωl : triangleOf X ω 0 1 3 = ωl)
    (hK₁ : edgeTarget (X _⦋2⦌) K = ωg)
    (hkf : squareImage (SimplexCategory.δ (2 : Fin 3)) K = kf)
    (hkl : gridFace (SimplexCategory.δ (1 : Fin 3)) V = kl)
    (hkg : gridFace (SimplexCategory.δ (0 : Fin 3)) V = kg)
    (ef₀ : edgeOf X ωf 0 1 = F₀.edge) (ef₁ : edgeOf X ωf 1 2 = f.edge)
    (efs : edgeSource (X _⦋1⦌) kf = edgeOf X ωf 0 2) (eft : edgeTarget (X _⦋1⦌) kf = F₁.edge)
    (eg₀ : edgeOf X ωg 0 1 = F₁.edge) (eg₁ : edgeOf X ωg 1 2 = g.edge)
    (egs : edgeSource (X _⦋1⦌) kg = edgeOf X ωg 0 2) (egt : edgeTarget (X _⦋1⦌) kg = F₂.edge)
    (el₀ : edgeOf X ωl 0 1 = F₀.edge) (el₁ : edgeOf X ωl 1 2 = l.edge)
    (els : edgeSource (X _⦋1⦌) kl = edgeOf X ωl 0 2) (elt : edgeTarget (X _⦋1⦌) kl = F₂.edge) :
    triangleValue (h := h) (ω := ωl) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk el₀)) (eqToHom (congrArg HoPoint.mk el₁))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) kl els elt) =
      F₀ ◁ (isoOfCell (rowComp hf hg hl)).hom ≫ (α_ F₀ f g).inv ≫
        triangleValue (h := h) (ω := ωf) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk ef₀)) (eqToHom (congrArg HoPoint.mk ef₁))
          (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) kf efs eft) ▷ g ≫
        triangleValue (h := h) (ω := ωg) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
          (eqToHom (congrArg HoPoint.mk eg₀)) (eqToHom (congrArg HoPoint.mk eg₁))
          (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) kg egs egt) := by
  subst hωf hωl hK₁ hkf hkl hkg
  obtain ⟨a₀, a₁, a₂⟩ := edgeOf_triangleOf_sides ω (by decide : (0 : Fin 4) ≤ 1)
    (by decide : (1 : Fin 4) ≤ 2)
  obtain ⟨-, b₁, b₂⟩ := edgeOf_triangleOf_sides ω (by decide : (0 : Fin 4) ≤ 1)
    (by decide : (1 : Fin 4) ≤ 3)
  have ed : edgeOf X ω 0 1 = F₀.edge := a₀.symm.trans ef₀
  let T := edgeTarget (X _⦋2⦌) K
  obtain ⟨w₀, hw₀⟩ : ∃ w : h.isPinned.Cell (triangleOf X ω 1 2 3) (triangleOf X P 0 1 2),
      w = eqToHom (congrArg HoPoint.mk hωP) := ⟨_, rfl⟩
  have : IsIso w₀ := hw₀ ▸ inferInstance
  have key := triangleValue_grids hf hg hl K hK₀ (triangleOf_self T).symm V hKV (els.trans b₂) egs
    elt egt w₀ (eqToHom (congrArg HoPoint.mk ed)) (eqToHom (congrArg HoPoint.mk eg₀))
    (eqToHom (congrArg HoPoint.mk eg₁)) ?_ (𝟙 _)
  · rw [Category.comp_id, Category.comp_id] at key
    subst hw₀
    refine ((triangleValue_triangleOf (by decide) (by decide) rfl ed (b₁.symm.trans el₁) el₀ el₁ rfl
      (els.trans b₂) elt els elt _ rfl _ ?_ _ rfl).symm.trans key).trans ?_
    · exact face_eqToHom_comp _ _ hωP _ _ _ _
    refine congrArg (fun t ↦ F₀ ◁ (isoOfCell (rowComp hf hg hl)).hom ≫ (α_ F₀ f g).inv ≫
      t ▷ g ≫ _) ?_
    refine triangleValue_triangleOf (by decide) (by decide) rfl ed (a₁.symm.trans ef₁) ef₀ ef₁ rfl
      (efs.trans a₂) eft efs eft _ rfl _ ?_ _ ?_
    · exact face_eqToHom_comp _ _ hωP _ _ _ _
    · rw [face_edgeHom (h := h)]
      exact edgeHom_comp_eqToHom _ _ _ _ _
  · subst hw₀
    rw [face_edgeHom (h := h)]
    obtain ⟨hpq, e⟩ := edgeHom_idle hidle _ _
    rw [e]
    refine (eqToHom_trans _ _).trans ?_
    exact (face_eqToHom_comp _ _ hωP _ _ _ _).symm

end Triangle

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b c : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0}

open SimplexCategory (σ δ const mkOfLe mkOfLeComp) in
/-- **The value on a row cut in two** is the comparison with the composite beside the boundary,
followed by the pasting of the values on the two parts. -/
theorem IsRowValue.comp (hW : IsStrictBoundary φ W m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {κ : (F.obj (lineIndex m ⦋2⦌)) _⦋0⦌}
    {P : levelPoint (pinned (labelCells M m)) 2}
    (hP : mapPoint (pinnedι _) P = (curveCells φ m 2 0).app (op ⦋0⦌) κ)
    {f : a ⟶ b} {g : b ⟶ c} {l : a ⟶ c} (hf : edgeOf _ P 0 1 = f.edge)
    (hg : edgeOf _ P 1 2 = g.edge) (hl : edgeOf _ P 0 2 = l.edge) {F₀ : e ⟶ a} {F₁ : e ⟶ b}
    {F₂ : e ⟶ c} {Vf : F₀ ≫ f ⟶ F₁} {Vg : F₁ ≫ g ⟶ F₂} {Vl : F₀ ≫ l ⟶ F₂}
    (hVf : IsRowValue W u (cutsAt (δ (2 : Fin 3)) κ) Vf)
    (hVg : IsRowValue W u (cutsAt (δ (0 : Fin 3)) κ) Vg)
    (hVl : IsRowValue W u (cutsAt (δ (1 : Fin 3)) κ) Vl) :
    Vl = F₀ ◁ (isoOfCell (rowComp hf hg hl)).hom ≫ (α_ F₀ f g).inv ≫ Vf ▷ g ≫ Vg := by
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
  obtain ⟨ωg, kg, eg₀, eg₁, egs, egt, hbg, rfl⟩ := hVg
  obtain ⟨ωl, kl, el₀, el₁, els, elt, hbl, rfl⟩ := hVl
  have hxc : ∀ v : Fin 3, imageAt (pinnedι _) (x v) =
      (curveCells φ m 0 0).app (op ⦋0⦌) (cutsAt (const ⦋0⦌ ⦋2⦌ v) κ) := fun v ↦
    (levelMap_mapPoint (pinnedι _) _ P).symm.trans ((congrArg (levelMap _) hP).trans
      (congrArg (fun t ↦ t.app (op ⦋0⦌) κ) (curveCells_map φ (const ⦋0⦌ ⦋2⦌ v) (𝟙 ⦋0⦌))))
  have cut : ∀ {a b : ℕ} (α : join ⦋a⦌ ⦋b⦌ ⟶ ⦋2⦌) (i : Fin (a + 1)) (v : Fin 3),
      const ⦋0⦌ ⦋a⦌ i ≫ inRight ⦋a⦌ ⦋b⦌ ≫ α = const ⦋0⦌ ⦋2⦌ v →
        imageAt (pinnedι _) (x v) = cutValue φ i (cutsAt α κ) :=
    fun α i v e ↦ (hxc v).trans (congrArg ((curveCells φ m 0 0).app (op ⦋0⦌))
      ((cutsAt_cutsAt _ _ κ).trans (congrArg (cutsAt · κ) ((Category.assoc _ _ _).trans e)))).symm
  -- the tetrahedron, the slab and the chain
  obtain ⟨ω, hω⟩ := exists_isPinnedBox (a := 2) (b := 0) hW (cutsAt (σ (0 : Fin 3)) κ)
    ![u, x 0, x 1, x 2] hu fun i ↦ by
      fin_cases i
      exacts [cut _ 0 0 (by decide), cut _ 1 1 (by decide), cut _ 2 2 (by decide)]
  obtain ⟨K, hK⟩ := exists_isPinnedBox (a := 1) (b := 1) hW (cutsAt (σ (1 : Fin 3)) κ)
    ![u, x 1, x 2] hu fun i ↦ by
      fin_cases i
      exacts [cut _ 0 1 (by decide), cut _ 1 2 (by decide)]
  obtain ⟨V, hV⟩ := exists_isPinnedBox (a := 0) (b := 2) hW (cutsAt (σ (2 : Fin 3)) κ)
    ![u, x 2] hu (Fin.forall_fin_one.2 (cut _ 0 2 (by decide)))
  -- their faces are the boxes of the three rows
  have hωf : triangleOf _ ω 0 1 2 = ωf := by
    have h' := hω.face (δ (2 : Fin 3)) (α' := σ (0 : Fin 2) ≫ δ (2 : Fin 3)) (by decide)
      (x' := ![u, startOf f.edge, endOf f.edge]) (fun i ↦ by fin_cases i; exacts [rfl, hf₀, hf₁])
    rw [← cutsAt_cutsAt] at h'
    exact (congrArg (faceAt · ω) (by decide : mkOfLeComp (n := 3) 0 (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left
      le_sup_left = shiftMap (δ (2 : Fin 3)))).trans (h'.unique hbf.triangle)
  have hωl : triangleOf _ ω 0 1 3 = ωl := by
    have h' := hω.face (δ (1 : Fin 3)) (α' := σ (0 : Fin 2) ≫ δ (1 : Fin 3)) (by decide)
      (x' := ![u, startOf l.edge, endOf l.edge]) (fun i ↦ by fin_cases i; exacts [rfl, hl₀, hl₂])
    rw [← cutsAt_cutsAt] at h'
    exact (congrArg (faceAt · ω) (by decide : mkOfLeComp (n := 3) 0 (0 ⊔ 1) (0 ⊔ 1 ⊔ 3) le_sup_left
      le_sup_left = shiftMap (δ (1 : Fin 3)))).trans (h'.unique hbl.triangle)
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
    exact h'.unique hbg.triangle
  have hkf : squareImage (δ (2 : Fin 3)) K = kf := by
    have h' := hK.face (const ⦋0⦌ ⦋1⦌ 0) (α' := σ (1 : Fin 2) ≫ δ (2 : Fin 3)) (by decide)
      (x' := ![u, endOf f.edge]) (fun i ↦ by fin_cases i; exacts [rfl, hf₁])
    rw [← cutsAt_cutsAt] at h'
    exact (congrArg (faceAt · K) (by decide : δ (2 : Fin 3) = shiftMap (const ⦋0⦌ ⦋1⦌ 0))).trans
      (h'.unique hbf.square)
  have hKV : squareImage (δ (1 : Fin 3)) K = gridFace (δ (2 : Fin 3)) V :=
    ((congrArg (faceAt · K) (by decide : δ (1 : Fin 3) = shiftMap (const ⦋0⦌ ⦋1⦌ 1))).trans
      ((hK.face (const ⦋0⦌ ⦋1⦌ 1) (α' := 𝟙 ⦋2⦌) (by decide) (x' := ![u, x 2])
        (fun i ↦ by fin_cases i <;> rfl)).unique
        (hV.row (δ (2 : Fin 3)) (α' := 𝟙 ⦋2⦌) (by decide) fun _ ↦ rfl)))
  have hVkl : gridFace (δ (1 : Fin 3)) V = kl := by
    have h' := hV.row (δ (1 : Fin 3)) (α' := σ (1 : Fin 2) ≫ δ (1 : Fin 3)) (by decide)
      (x' := ![u, endOf l.edge]) (fun i ↦ by fin_cases i; exacts [rfl, hl₂])
    rw [← cutsAt_cutsAt] at h'
    exact h'.unique hbl.square
  have hVkg : gridFace (δ (0 : Fin 3)) V = kg := by
    have h' := hV.row (δ (0 : Fin 3)) (α' := σ (1 : Fin 2) ≫ δ (0 : Fin 3)) (by decide)
      (x' := ![u, endOf g.edge]) (fun i ↦ by fin_cases i; exacts [rfl, hg₂])
    rw [← cutsAt_cutsAt] at h'
    exact h'.unique hbg.square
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
  have hidle : squareImage (δ (0 : Fin 3)) K =
      rowAt (σ (0 : Fin 1)) g.edge := by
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
  exact triangleValue_idle_grids hf hg hl K hK₀ V hKV hωP hidle hωf hωl hK₁ hkf hVkl hVkg ef₀ ef₁
    efs eft eg₀ eg₁ egs egt el₀ el₁ els elt

end FusionFieldTheory.Extension

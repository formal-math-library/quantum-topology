/-
The values on idle rows.
-/
import Canon.FusionFieldTheory.Proofs.Extension.RowPasting

/-!
# The value on an idle row

When a curve is cut twice at one time and the row is degenerate on its start, the two boundaries
are one boundary, the triangle is degenerate on it and the square stands still. So the value is
the comparison of the degenerate row with the identity, beside the boundary, followed by the
right unitor.

## Main definitions

* `FusionFieldTheory.Extension.idleIso`: a degenerate row compared with the identity.

## Main results

* `FusionFieldTheory.Extension.IsRowValue.idle`: **the value on an idle row.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex inRight lineIndex)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Marked

variable {X : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : X _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b : MarkedBicat h}

/-- The comparison of a degenerate edge with the identity only depends on its vertex. -/
theorem eqToHom_comp_unitCell {N M : ℕ} {ω : levelPoint X N} {ω' : levelPoint X M}
    {i : Fin (N + 1)} {i' : Fin (M + 1)} (hi : markAt σ ω i = a.mark)
    (hi' : markAt σ ω' i' = a.mark)
    (hv : levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) ω =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋M⦌ i') ω')
    (he : edgeOf X ω i i = edgeOf X ω' i' i') :
    eqToHom (congrArg HoPoint.mk he) ≫ unitCell ω' i' hi' = unitCell (a := a) (h := h) ω i hi := by
  obtain ⟨κ, hκ⟩ := exists_vertexCell_comp_unitCell (h := h) hi hi'
  refine (congrArg (· ≫ _) ?_).trans hκ
  rw [vertexCell, h.isPinned.cell_zero_eq κ (eqToHom (congrArg HoPoint.mk hv))]
  exact (face_eqToHom _ _ hv _ _).symm

/-- A degenerate edge is the edge at the vertex of its point. -/
theorem edgeOf_degenerate (x : levelPoint X 0) :
    levelMap (SimplexCategory.σ (0 : Fin 1)) x = edgeOf X x 0 0 :=
  (congrArg (levelMap _) (levelMap_const_self x).symm).trans (levelMap_σ_vertex x 0)

/-- The vertex of the point of a degenerate edge has the mark of the edge. -/
theorem markAt_of_degenerate {R : a ⟶ a} {x : levelPoint X 0}
    (hR : R.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x) : markAt σ x 0 = a.mark := by
  refine Eq.trans ?_ R.start_eq
  rw [hR]
  refine congrArg (markOf σ) (IsPinned.levelMap_levelMap ?_ x).symm
  decide

/-- A degenerate edge compared with the identity. -/
def idleIso (R : a ⟶ a) {x : levelPoint X 0}
    (hR : R.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x) : R ≅ 𝟙 a :=
  isoOfCell (eqToIso (congrArg HoPoint.mk (hR.trans (edgeOf_degenerate x))) ≪≫
    asIso (unitCell x 0 (markAt_of_degenerate hR)))

/-- The value of a degenerate triangle with a square standing still is the comparison with the
identity followed by the right unitor. -/
theorem triangleValue_idle {F : a ⟶ b} {R : b ⟶ b} {x : levelPoint X 0}
    (hR : R.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x)
    (hx : levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) F.edge = x) {ω : levelPoint X 2}
    (hω : triangleOf X F.edge 0 1 1 = ω) {k : ((X _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : k = ((X _⦋1⦌).σ (0 : Fin 1)).app (op ⦋0⦌) F.edge) (e₀ : edgeOf X ω 0 1 = F.edge)
    (e₁ : edgeOf X ω 1 2 = R.edge) (hs : edgeSource (X _⦋1⦌) k = edgeOf X ω 0 2)
    (ht : edgeTarget (X _⦋1⦌) k = F.edge) :
    triangleValue (h := h) (ω := ω) (i := 0) (j := 1) (k := 2) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk e₀)) (eqToHom (congrArg HoPoint.mk e₁))
        (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k hs ht) =
      F ◁ (idleIso R hR).hom ≫ (ρ_ F).hom := by
  have e₀' : edgeOf X F.edge 0 1 = F.edge := edgeOf_self F.edge
  have he : edgeOf X F.edge 1 1 = edgeOf X x 0 0 := by
    refine (levelMap_σ_vertex F.edge 1).symm.trans (Eq.trans ?_ (levelMap_σ_vertex x 0))
    rw [hx, levelMap_const_self]
  have e₁' : edgeOf X F.edge 1 1 = R.edge := (he.trans (edgeOf_degenerate x).symm).trans hR.symm
  obtain ⟨-, -, s₂⟩ := edgeOf_triangleOf_sides F.edge (by decide : (0 : Fin 2) ≤ 1)
    (le_refl (1 : Fin 2))
  subst hω
  have hs' : edgeSource (X _⦋1⦌) k = edgeOf X F.edge 0 1 := hs.trans s₂
  refine (triangleValue_triangleOf (i := (0 : Fin 2)) (j := 1) (k := 1) (by decide) le_rfl rfl e₀'
    e₁' e₀ e₁ rfl hs' ht hs ht _ rfl _ rfl _ rfl).symm.trans ?_
  have := isIso_bracket (hij := (by decide : (0 : Fin 2) ≤ 1)) (hjk := le_refl (1 : Fin 2))
    (f := F) (g := R) (eqToHom (congrArg HoPoint.mk e₀') : h.isPinned.Cell _ _)
    (eqToHom (congrArg HoPoint.mk e₁') : h.isPinned.Cell _ _)
  refine (cancel_epi (C := HoPoint (h.isPinned.segal 1))
    (bracket (i := (0 : Fin 2)) (j := 1) (k := 1) (by decide) le_rfl (f := F) (g := R)
      (eqToHom (congrArg HoPoint.mk e₀') : h.isPinned.Cell _ _)
      (eqToHom (congrArg HoPoint.mk e₁') : h.isPinned.Cell _ _))).1 ?_
  refine (bracket_comp_triangleValue _ _ _ _ _).trans ?_
  obtain ⟨_, e⟩ := edgeHom_idle (hZ := h.isPinned.segal 1) (p := ⟨edgeOf X F.edge 0 1⟩)
    (q := F.point) hk hs' ht
  refine e.trans (Eq.trans ?_ (Category.assoc (obj := HoPoint (h.isPinned.segal 1)) _
    (horCell (𝟙 F.point) (idleIso R hR).hom) (rightUnitorIso F).hom))
  rw [bracket_horCell]
  have hm : markAt σ F.edge 1 = b.mark := (markAt_self F).2
  refine Eq.trans (bracket_rightUnitor (f := F) (by decide : (0 : Fin 2) ≤ 1) hm _).symm ?_
  refine congrArg (· ≫ _) (congrArg₂ (bracket _ _) (Category.comp_id _).symm ?_)
  refine (eqToHom_comp_unitCell hm (markAt_of_degenerate hR)
    (hx.trans (levelMap_const_self x).symm) he).symm.trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans
    (congrArg HoPoint.mk e₁') (congrArg HoPoint.mk (hR.trans (edgeOf_degenerate x)))))).symm

end Marked

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M} {m : ℕ}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0}

open SimplexCategory (σ const) in
/-- **The value on an idle row**: a row which is degenerate on its start, over a curve cut twice at
one time, has one boundary at both ends and as value the comparison with the identity followed by
the right unitor. -/
theorem IsRowValue.idle {κ₀ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌} {Fa Fb : e ⟶ a} {R : a ⟶ a}
    {x : levelPoint (pinned (labelCells M m)) 0} (hR : R.edge = levelMap (σ (0 : Fin 1)) x)
    {V : Fa ≫ R ⟶ Fb} (hV : IsRowValue W u (cutsAt (σ (0 : Fin 1)) κ₀) V) :
    ∃ h : Fb = Fa, V ≫ eqToHom h = Fa ◁ (idleIso R hR).hom ≫ (ρ_ Fa).hom := by
  obtain ⟨ω, k, e₀, e₁, hs, ht, hb, rfl⟩ := hV
  have hxs : startOf R.edge = x ∧ endOf R.edge = x := by
    rw [hR]
    exact ⟨(IsPinned.levelMap_levelMap (by decide) x).trans (levelMap_const_self x),
      (IsPinned.levelMap_levelMap (by decide) x).trans (levelMap_const_self x)⟩
  have hc : ∀ v : Fin 2, cutsAt (const ⦋0⦌ ⦋1⦌ v) (cutsAt (σ (0 : Fin 1)) κ₀) = κ₀ := fun v ↦
    (cutsAt_cutsAt _ _ κ₀).trans ((congrArg (cutsAt · κ₀) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
      (cutsAt_id κ₀))
  have hFa : IsBoundary W u κ₀ x Fa.edge := by
    have h := hb.first
    rw [hxs.1, hc, e₀] at h
    exact h
  have hFb : IsBoundary W u κ₀ x Fb.edge := by
    have h := hb.target
    rw [hxs.2, hc, ht] at h
    exact h
  obtain rfl : Fb = Fa := hFb.eq hFa
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.comp_id]
  refine triangleValue_idle hR ?_ ?_ ?_ e₀ e₁ hs ht
  · exact (hFa.column 1).trans (degenerateColumn_zero x)
  · refine IsPinnedBox.unique ?_ hb.triangle
    have h' := hFa.face (σ (0 : Fin 1)) (α' := σ (0 : Fin 2) ≫ σ (0 : Fin 1)) (by decide)
      (x' := ![u, startOf R.edge, endOf R.edge]) (fun i ↦ by
        fin_cases i; exacts [rfl, hxs.1.symm, hxs.2.symm])
    rw [← cutsAt_cutsAt] at h'
    rw [show triangleOf (pinned (labelCells M m)) Fb.edge 0 1 1 =
        faceAt (shiftMap (σ (0 : Fin 1))) Fb.edge from congrArg (faceAt · Fb.edge) (by decide)]
    exact h'
  · refine IsPinnedBox.unique hb.square ?_
    have h' := hFb.row (σ (0 : Fin 1)) (α' := σ (1 : Fin 2) ≫ σ (0 : Fin 1)) (by decide)
      (x' := ![u, endOf R.edge]) (fun i ↦ by fin_cases i; exacts [rfl, hxs.2.symm])
    rw [← cutsAt_cutsAt] at h'
    exact h'

end FusionFieldTheory.Extension

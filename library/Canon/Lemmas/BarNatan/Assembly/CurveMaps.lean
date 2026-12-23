/-
Renamings of the loops of composed smoothings, on curves.
-/
import Canon.Lemmas.BarNatan.Assembly.PieceRenaming

/-!
# Renamings of composed smoothings on curves

Renamings of the loops of the smoothings in the holes of a diagram rename the loops of the composed
smoothing.  On curves, they are the renamings in the holes.

## Main results

* `BarNatan.ArcDiagram.curve_curveAt`: a renaming of loops that keeps closed curves keeps all
  curves.
* `BarNatan.ArcDiagram.mapIso_outer`, `BarNatan.ArcDiagram.mapIso_inner`: renamings in the holes.
* `BarNatan.ArcDiagram.map_ofIso`: the planar operation on the product cobordisms of renamings.
-/

namespace BarNatan

namespace ArcDiagram

namespace Joint

variable {k : ℕ} {ι : Type} {ks : ι → ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {D : ArcDiagram ι ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)} {L : ι → Type}
  {X M : Type} {p : X → X} (J : Joint D E L p M)

/-- A marked point lies on a curve with an end, or on a closed curve. -/
theorem curveAt_cases (z : SubstEnd ι ks k κ ls) :
    (∃ x, (curveSetoid (substArc_involutive D E) substSeam_involutive).r z (J.inc x) ∧
      J.curveAt z = Curves.thru x) ∨
      ∃ γ : SubstLoop D E, Quotient.mk _ z = γ.1 ∧
        J.curveAt z = Curves.closed (J.label (Sum.inr γ)) := by
  unfold curveAt
  rcases h : curveEnd (substArc_involutive D E) substSeam_involutive J.inc J.exists_inc z
    with x | γ
  · exact Or.inl ⟨x, curveSetoid_of_curveEnd_eq_inl _ _ _ _ h, rfl⟩
  · exact Or.inr ⟨γ, (curveEnd_eq_inr_iff _ _ _ _ J.seam_inc).1 h, rfl⟩

end Joint

variable {k : ℕ} {ι : Type} {ks : ι → ℕ} [Fintype ι] [DecidableEq ι]

section Single

variable {ι' : Type} {ks' : ι' → ℕ} [Fintype ι'] [DecidableEq ι'] {D : ArcDiagram ι ks k}
  {D' : ArcDiagram ι' ks' k} (hD : D.IsDrawable) (hD' : D'.IsDrawable)
  {O : ∀ i, Smoothing (ks i)} {O' : ∀ i, Smoothing (ks' i)}

/-- A renaming of the loops of a composed smoothing that carries the closed curves through the
seams to those through corresponding marked points does so with all curves. -/
theorem curve_curveAt (a : (D.smoothing O).Iso (D'.smoothing O'))
    (θ : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) →
      SubstEnd ι' ks' k (fun _ => Fin 0) (fun _ i => i.elim0))
    (hθ : ∀ {z z'}, (D.smoothingCurve O).r z z' → (D'.smoothingCurve O').r (θ z) (θ z'))
    (h1 : ∀ q, θ (Sum.inl (Sum.inl q)) = Sum.inl (Sum.inl q))
    (h2 : ∀ (γ : D.SubstLoop fun i => (O i).toArcDiagram) z, Quotient.mk _ z = γ.1 →
      ∃ γ' : D'.SubstLoop fun i => (O' i).toArcDiagram,
        a.loop (Sum.inr (Sum.inr γ)) = Sum.inr (Sum.inr γ') ∧ Quotient.mk _ (θ z) = γ'.1)
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    a.curve ((D.smoothingJoint hD O).curveAt z) = (D'.smoothingJoint hD' O').curveAt (θ z) := by
  rcases (D.smoothingJoint hD O).curveAt_cases z with ⟨q | y, hz, h⟩ | ⟨γ, hz, h⟩
  · rw [h, ← (D'.smoothingJoint hD' O').curveAt_congr (hθ hz)]
    show _ = (D'.smoothingJoint hD' O').curveAt (θ (Sum.inl (Sum.inl q)))
    rw [h1]
    exact ((D'.smoothingJoint hD' O').curveAt_inc (Sum.inl q)).symm
  · exact y.1.elim0
  · obtain ⟨γ', h3, h4⟩ := h2 γ z hz
    rw [h, (D'.smoothingJoint hD' O').curveAt_of_mk_eq h4]
    exact congrArg Curves.closed h3

end Single

section MapIso

variable (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {O O' : ∀ i, Smoothing (ks i)}
  (a : ∀ i, (O i).Iso (O' i))

theorem mapIso_curveAt (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (D.mapIso a).curve ((D.smoothingJoint hD O).curveAt z) =
      (D.smoothingJoint hD O').curveAt z := by
  refine curve_curveAt hD hD (D.mapIso a) id (fun {z z'} h => ?_) (fun _ => rfl)
    (fun γ z hz => ⟨_, rfl, ?_⟩) z
  · exact (curveSetoid_equiv_iff (substArc_involutive D fun i => (O' i).toArcDiagram)
      substSeam_involutive (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive (Equiv.refl _) (D.substArc_eq_of_iso a) (fun _ => rfl) z z').2 h
  · exact (mk_eq_closedCurveEquiv_iff (substArc_involutive D fun i => (O' i).toArcDiagram)
      substSeam_involutive (substArc_involutive D fun i => (O i).toArcDiagram)
      substSeam_involutive (Equiv.refl _) (D.substArc_eq_of_iso a) (fun _ => rfl) z γ).2 hz

theorem mapIso_outer (c : Curves D.pair (Fin D.loops)) :
    (D.mapIso a).curve ((D.smoothingJoint hD O).outer c) = (D.smoothingJoint hD O').outer c := by
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · exact D.mapIso_curveAt hD a (Sum.inl x)
  · rfl

theorem mapIso_inner (i : ι) (c : (O i).Curve) :
    (D.mapIso a).curve ((D.smoothingJoint hD O).inner ⟨i, c⟩) =
      (D.smoothingJoint hD O').inner ⟨i, (a i).curve c⟩ := by
  rcases c.exists_rep with ⟨q, rfl⟩ | ⟨l, rfl⟩
  · exact D.mapIso_curveAt hD a (Sum.inr ⟨i, Sum.inl q⟩)
  · rfl

include hD in
/-- **The planar operation on the product cobordisms of renamings.** -/
theorem map_ofIso : (D.map fun i => Cobordism.ofIso (a i)) = Cobordism.ofIso (D.mapIso a) := by
  have h := D.map_transport (fun i => Smoothing.Iso.refl (O i)) a fun i => Cobordism.id (O i)
  rw [D.map_id (hD.smoothing_pair O)] at h
  refine h.trans (congrArg (fun b => (Cobordism.id (D.smoothing O)).transport b (D.mapIso a)) ?_)
  refine Smoothing.Iso.ext_curve fun c => ((D.smoothingJoint hD O).isGlued.ext (h' := id)
    (D.mapIso_outer hD _) (fun ⟨i, c⟩ => (D.mapIso_inner hD _ i c).trans ?_) c).trans
    (Smoothing.Iso.curve_refl c).symm
  rw [Smoothing.Iso.curve_refl]
  rfl

end MapIso

end ArcDiagram

end BarNatan

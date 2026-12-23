/-
Surfaces between states identified by the labels of their points.
-/
import Canon.Lemmas.ClarkMorrisonWalker.PointClasses
import Canon.Lemmas.ClarkMorrisonWalker.SmoothingRenaming

/-!
# Labelled surfaces between states

A surface between states is a given surface when a labelling of the points by the regions of the
latter fits.  A surface carried along renamings is the composite with their isomorphisms.

## Main results

* `ClarkMorrisonWalker.stateSurface_isHomeomorphic_of_labels`.
* `ClarkMorrisonWalker.DisCob.ofSurface_carry`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum

open scoped Classical in
/-- A surface between states is a given one if the labels of the points are its regions. -/
theorem stateSurface_isHomeomorphic_of_labels {D D' : Diagram.PD} {o : D.Orientation}
    {o' : D'.Orientation} {s : D.State} {s' : D'.State}
    {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
    (h : IsSeamPairing (Diagram.PD.stateMate mate))
    {join : Diagram.PD.TwoPoint D D' → Diagram.PD.TwoPoint D D' → Prop}
    {Y : DisorientedSurface (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s')}
    {K : Type} [Fintype K] (L : Diagram.PD.PointLabelling mate join Y.Region)
    (M : Diagram.PD.PointLabelling mate (fun _ _ => False) K) (ρ : K → Y.Region)
    (hρ : ∀ p, ρ (M.label p) = L.label p)
    (eZ : PairingSeam (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s') ≃ Y.Seam)
    (hz : ∀ m, eZ (h.seamOf m) = Y.seamOf m)
    (hl : ∀ (C : D.UnmarkedCircle o s) p, Sum.elim (D.dartCircle s) (D.loopCircle s) p = C.1 →
      L.label (inl p) = Y.regionOf (inl C))
    (hr : ∀ (C : D'.UnmarkedCircle o' s') p,
      Sum.elim (D'.dartCircle s') (D'.loopCircle s') p = C.1 →
        L.label (inr p) = Y.regionOf (inr (inl C)))
    (hside : ∀ z b, L.label (Diagram.PD.markPoint (Diagram.PD.endKey z.1) b) =
      Y.regionOf (inr (inr (eZ z, b))))
    (he : ∀ r, Y.euler r + (Nat.card {k // ρ k = r} : ℤ) = 2) (hd : ∀ r, Y.dots r = 0) :
    (Diagram.PD.stateSurface h join).IsHomeomorphic Y := by
  refine ⟨eZ, Diagram.PD.regionLabelEquiv h join L, hz, ?_, fun r => ?_, fun r => hd _⟩
  · rintro (C | C | ⟨z, b⟩)
    exacts [hl C _ (by exact Diagram.PD.liesOn_pieceRep (inl C)),
      hr C _ (by exact Diagram.PD.liesOn_pieceRep (inl C)), hside z b]
  · rw [Diagram.PD.euler_stateSurface h join L M ρ hρ]
    linarith [he (Diagram.PD.regionLabelEquiv h join L r)]

open scoped Classical in
/-- A surface carried along renamings is conjugated by their isomorphisms. -/
theorem DisCob.ofSurface_carry {R : Type} [CommRing R] {ω : Rˣ} {S S' T T' : DisorientedSmoothing}
    (σ : SmoothingIso S S') (τ : SmoothingIso T T') (Y : DisorientedSurface S T) :
    (DisCob.ofSurface (Y.carry σ τ) : (DisCob.of S' : DisCob R ω) ⟶ DisCob.of T') =
      (DisCob.smoothingIso σ).inv ≫ DisCob.ofSurface Y ≫ (DisCob.smoothingIso τ).hom := by
  have h₁ := SplitSlide.ofSurface_comp (R := R) (ω := ω)
    (((DisorientedSurface.carry_refl Y).symm.comp
      (DisorientedSurface.IsHomeomorphic.rfl'
        ((DisorientedSurface.product T).carry (.refl T) τ))).trans
      ((DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
        ((DisorientedSurface.isHomeomorphic_comp_product Y).carry _ _)))
  refine Eq.symm ((congrArg ((DisCob.smoothingIso σ).inv ≫ ·) h₁).trans
    (SplitSlide.ofSurface_comp ?_))
  exact (DisorientedSurface.carry_comp_carry _ _ _ _ _).trans
    ((DisorientedSurface.isHomeomorphic_product_comp Y).carry _ _)

end ClarkMorrisonWalker

end

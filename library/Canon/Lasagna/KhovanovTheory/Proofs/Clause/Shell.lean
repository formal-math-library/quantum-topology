/-
The lasagna algebra of Khovanov homology on mirrored diagrams and shells.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.SpaceInstance
import Canon.Lasagna.KhovanovTheory.Proofs.StateOrder
import Canon.Lemmas.Lasagna.GlTwo.Clause.ShellReading
import Canon.Lemmas.Lasagna.GlTwo.TrackFacts
import Canon.Lemmas.Lasagna.ShellLaw

/-!
# Mirrored diagrams and shells

The lasagna algebra of an evaluation of diagrams in Khovanov homology has on the vertical mirror
of every drawn link the renormalised Khovanov homology of its diagram, for every order of the
states, and a shell acts there by the map of a movie up to a sign, once framing numbers are
writhes and shells act by the maps of cobordisms.

## Main definitions and results

* `Lasagna.GlTwo.drawnEquiv`: the groups of a drawn link in the orders of any choice.
* `Lasagna.GlTwo.DiagramTheory.mirrorEquiv`: the isomorphism with Khovanov homology.
* `Lasagna.GlTwo.DiagramTheory.shellClause`: the second conjunct of `Theory.IsKhRTwo`.
-/

open BarNatan CategoryTheory
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

namespace Lasagna.GlTwo

variable (so₀ so : StateOrders) (k : Type) [Field k]

/-- The link of space of a drawn link. -/
abbrev drawnLink (X : DrawnRecord) : SpaceLink := ⟨X.frame.n, X.link⟩

/-- A drawn link is its own chart. -/
abbrev drawnChart (X : DrawnRecord) : Chart (drawnLink X) where
  record := X
  track := Knot.LinkCobordism.cylinder X.link
  isTrack' := ⟨X.link, Knot.Link.Isotopy.refl X.link, isTrackOf_cylinder X.link⟩

/-- In its own charts a cobordism of drawn links has its own value. -/
theorem value_drawnChart (X Y : DrawnRecord)
    (S : Knot.LinkCobordism (drawnLink X).2 (drawnLink Y).2) :
    (drawnChart X).value so₀ (drawnChart Y) S = DrawnRecord.value so₀ X Y S := by
  refine DrawnRecord.value_eq_of_toHom so₀ ?_
  have hX := (drawnChart X).isTrack'.toHom_reverse_comp
  simp only [drawnChart, Knot.LinkCobordism.toHom_cylinder, Category.comp_id] at hX
  rw [Chart.toHom_carried]
  simp only [drawnChart, Knot.LinkCobordism.toHom_cylinder, hX, Category.id_comp, Category.comp_id]

/-- The homology of a drawn link, for any orders of the states. -/
def drawnEquiv (X : DrawnRecord) (h : ℤ) :
    (khovanovSpace so₀ k).space (drawnLink X) h ≃ₗ[k] k ⊗[ℤ] khTotal so X.diagram h :=
  (chartEquiv so₀ k (drawnChart X) h).trans
    (LinearEquiv.baseChange ℤ k _ _ (khReorder so₀ so X.diagram h))

/-- Extensions of scalars of parts go to those of their images. -/
theorem map_part_baseChange {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℤ M] [Module ℤ N] (f : M →ₗ[ℤ] N)
    (P : Submodule ℤ M) : (P.baseChange k).map (f.baseChange k) = (P.map f).baseChange k := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span]
  congr 1
  ext y
  simp

/-- The quantum parts correspond. -/
theorem map_drawnEquiv_part (X : DrawnRecord) (h j : ℤ) :
    ((khovanovSpace so₀ k).part (drawnLink X) h j).map (drawnEquiv so₀ so k X h).toLinearMap =
      (khPart so X.diagram h j).baseChange k := by
  have h₁ := map_chartEquiv_part so₀ k (drawnChart X) h j
  have h₂ := map_part_baseChange k (khReorder so₀ so X.diagram h).toLinearMap
    (khPart so₀ X.diagram h j)
  have h₃ : (khPart so₀ X.diagram h j).map (khReorder so₀ so X.diagram h).toLinearMap =
      khPart so X.diagram h j := map_khReorder_khovanovHomologyPart so₀ so X.diagram h j
  rw [← h₃, ← h₂, drawnEquiv, LinearEquiv.coe_trans, Submodule.map_comp, h₁]
  rfl

/-- **A cobordism of drawn links acts by the map of a movie that presents it, up to one sign.** -/
theorem exists_sign_drawnEquiv_map {X Y : DrawnRecord} {S S' : Knot.LinkCobordism X.link Y.link}
    {m : Movie X.diagram Y.diagram}
    {J : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents X.frame J Y.frame S') (hS : S'.IsotopicB S) :
    ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ h (x : (khovanovSpace so₀ k).space (drawnLink X) h),
      drawnEquiv so₀ so k Y h
          ((khovanovSpace so₀ k).map (L := drawnLink X) (M := drawnLink Y) S h x) =
        s • (m.homologyMap khFunctor so h).hom.baseChange k (drawnEquiv so₀ so k X h x) := by
  obtain ⟨ε, hε⟩ := DrawnRecord.exists_sign_khReorder_value so₀ so hm hS
  refine ⟨((ε : ℤ) : k), by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp, fun h x => ?_⟩
  show LinearEquiv.baseChange ℤ k _ _ (khReorder so₀ so Y.diagram h)
      (chartEquiv so₀ k (drawnChart Y) h ((khovanovSpace so₀ k).map _ h x)) =
    _ • (m.homologyMap khFunctor so h).hom.baseChange k
      (LinearEquiv.baseChange ℤ k _ _ (khReorder so₀ so X.diagram h)
        (chartEquiv so₀ k (drawnChart X) h x))
  rw [chartEquiv_map so₀ k (drawnChart X) (drawnChart Y), Chart.map, value_drawnChart]
  have key : ∀ y : k ⊗[ℤ] khTotal so₀ X.diagram h,
      LinearEquiv.baseChange ℤ k _ _ (khReorder so₀ so Y.diagram h)
          ((DrawnRecord.value so₀ X Y S h).baseChange k y) =
        ((ε : ℤ) : k) • (m.homologyMap khFunctor so h).hom.baseChange k
          (LinearEquiv.baseChange ℤ k _ _ (khReorder so₀ so X.diagram h) y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero, smul_zero]
    | tmul a v =>
      rw [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, LinearEquiv.baseChange_tmul,
        LinearMap.baseChange_tmul, hε h v]
      exact (map_zsmul ((TensorProduct.mk ℤ k (khTotal so Y.diagram h)) a) (ε : ℤ) _).trans
        (Int.cast_smul_eq_zsmul k (ε : ℤ) _).symm
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv, smul_add]
  exact key _

namespace DiagramTheory

variable {so₀ k} {B : SphereTheory (khovanovSpace so₀ k)} (W : DiagramTheory B)
  (hr : ∀ K, W.round K = mirrorRound K)
  (hw : ∀ (D : OrientedTangleDiagram []) (F : Knot.Frame D.toCode), D.IsPlaneRecord F →
    ∀ K, IsVerticalMirror K F.link → W.framing K = (D.numNegative : ℤ) - D.numPositive)

include hr in
/-- The link that stands for a vertical mirror is the link. -/
theorem isImage_round {n : ℕ} {K : SphereLink} {L : Knot.Link (𝓡 3) R3 n}
    (h : IsVerticalMirror K L) :
    RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (W.round K) (SpaceLink.inSphere ⟨n, L⟩) :=
  hr K ▸ isImage_mirrorRound_of_isVerticalMirror h

/-- **The algebra has Khovanov homology, renormalised, on the vertical mirrors of drawn links.** -/
def mirrorEquiv (X : DrawnRecord) (K : SphereLink) (hK : IsVerticalMirror K X.link)
    (p : ℤ × ℤ) : W.spherePart K p ≃ₗ[k] (khRTwoPart so X.diagram p).baseChange k :=
  ((W.readAt (W.isImage_round hr hK) p.1).trans (drawnEquiv so₀ so k X p.1)).ofSubmodules _ _ (by
    rw [LinearEquiv.coe_trans, Submodule.map_comp, spherePart, map_readAt_part,
      map_drawnEquiv_part, hw _ _ X.shows' K hK]
    rfl)

include hr hw in
/-- **The second conjunct of `Theory.IsKhRTwo`**: vertical mirrors carry Khovanov homology and
shells act by the maps of movies up to a sign. -/
theorem shellClause (hs : W.HasShellValues) (so : StateOrders) :
    ∃ e : W.toTheory.IntegralReading so, e.IsFunctorial := by
  refine ⟨fun D F hF K hK p => W.mirrorEquiv so hr hw ⟨D, F, hF⟩ K hK p, ?_⟩
  intro D D' F F' hF hF' K K' hK hK' S S' m J E _ hm hS hE
  obtain ⟨s, hs1, hs⟩ := hs K K' (drawnLink ⟨D, F, hF⟩) (drawnLink ⟨D', F', hF'⟩)
    (W.isImage_round hr hK) (W.isImage_round hr hK') S E hK hK' hE
  obtain ⟨t, ht1, ht⟩ :=
    exists_sign_drawnEquiv_map so₀ so k (X := ⟨D, F, hF⟩) (Y := ⟨D', F', hF'⟩) hm hS
  refine ⟨s * t, by rcases hs1 with rfl | rfl <;> rcases ht1 with rfl | rfl <;> simp,
    fun p x => ?_⟩
  have key : ∀ (q : ℤ) (e : ∑ _i : Unit, p.1 = q),
      DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so D' h) q
          (drawnEquiv so₀ so k ⟨D', F', hF'⟩ q (W.readAt (W.isImage_round hr hK') q
            (W.value E (fun _ => p.1) e fun _ => (Subtype.val (x : W.spherePart K p))))) =
        (s * t) • DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so D' h) p.1
          ((m.homologyMap khFunctor so p.1).hom.baseChange k
            (drawnEquiv so₀ so k ⟨D, F, hF⟩ p.1
              (W.readAt (W.isImage_round hr hK) p.1 (Subtype.val (x : W.spherePart K p))))) := by
    intro q e
    obtain rfl : p.1 = q := (Fintype.sum_unique fun _ : Unit => p.1).symm.trans e
    rw [hs, map_smul, ht, smul_smul, map_smul]
  exact key _ (sum_fst E fun _ => p)

end DiagramTheory

end Lasagna.GlTwo

end

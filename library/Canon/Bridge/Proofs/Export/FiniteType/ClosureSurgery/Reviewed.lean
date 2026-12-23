import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Basic
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Surgery.FramedPresentation
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Lemmas.Kirby.SurgeryExamples

/-!
# Surgery on framed closed braids in the two parts of the library

A bundled oriented manifold is the result of Kirby surgery on a framed closed braid of a word of
`β` in the 3-sphere exactly when it is presented by the braid in the sense of
`Export.ClosureSurgery.presented`.

## Main results

* `Export.ClosureSurgery.exists_isSurgery_closedBraid_iff`
-/

noncomputable section

open Function
open scoped Manifold ContDiff

namespace Export.ClosureSurgery

variable {n : ℕ} {β : Braid.BraidGroup n} {φ : Fin n → ℤ}
  {X : BordismB.ClosedOrientedManifold 3}

/-- Surgery on a framed closed braid of `β` in the 3-sphere, the framing at each position given
by `φ`, gives the manifolds that the older closure presents. -/
theorem exists_isSurgery_closedBraid_iff :
    (∃ (m : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin m → Fin n)
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      Braid.BraidGroup.mk n (FreeGroup.mk w) = β ∧ Braid.IsClosedBraidFrom w f L₀ ∧
        L.toLink.IsotopicB L₀.toSphere ∧
        (∀ c p, (Braid.strandPerm w).SameCycle (f c) p → L.framing c = φ p) ∧
        Kirby.IsSurgery L X.carrier X.orientation) ↔
      X.toOther ∈ presented (Bridge.Braid.groupEquiv n β) φ := by
  constructor
  · rintro ⟨m, w, f, L₀, L, rfl, hB, hiso, hφ, hS⟩
    obtain ⟨v, hv, g, hg, hl, -⟩ := hB.exists_isLabelledClosure
    obtain ⟨v', hv', hn⟩ :=
      Canon.SpatialFramedLink.exists_framingNumber_eq_apply L₀.toPeriodOne L.framing
    rw [Braid.groupEquiv_mk]
    refine ⟨L₀.toPeriodOne, v, hv, v', hv', g, hl,
      fun p => (hn (g p)).trans (hφ _ _ (hg p)), ?_⟩
    refine hS.isPresentedBy_other (L := Knot.IntFramedLink.ofPeriodOne
      ⟨L₀.toPeriodOne, v', hv'⟩ (Equiv.refl (Fin m))) ⟨Diffeomorph.refl _ _ _, ?_⟩ ?_ rfl fun _ => rfl
    · exact Manifold.Orientation.preserves_diffeomorph_refl _
    · refine Knot.IntFramedLink.isotopicB_of_toLink ?_ hn
      exact hiso.trans (Knot.Link.IsotopicB.of_eq
        (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀).symm))
  · intro h
    obtain ⟨a, rfl⟩ := Braid.BraidGroup.mk_surjective n β
    obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = a := ⟨a.toWord, FreeGroup.mk_toWord⟩
    rw [Braid.groupEquiv_mk] at h
    obtain ⟨L₁, ν₁, hν₁, v₁, hv₁, g₁, hl₁, hn₁, hX⟩ := id h
    set f : Fin L₁.numComponents → Fin n := surjInv hl₁.surjective with hf'
    have hgf : ∀ c, g₁ (f c) = c := surjInv_eq hl₁.surjective
    have hsame : ∀ p q, g₁ p = g₁ q ↔ (Braid.strandPerm w).SameCycle p q := fun p q => by
      rw [hl₁.apply_eq_iff, ← Braid.track_perm_eq_strandPerm, Canon.BraidWord.track,
        Equiv.Perm.sameCycle_inv]
    have hf : ∀ k, ∃! c, (Braid.strandPerm w).SameCycle (f c) k := fun k =>
      ⟨g₁ k, (hsame _ _).1 (hgf _), fun c hc => (hgf c).symm.trans ((hsame _ _).2 hc)⟩
    obtain ⟨L₀, hB⟩ : ∃ L₀, Braid.IsClosedBraidFrom w f L₀ :=
      ⟨_, Braid.ClosedBraid.isClosedBraidFrom_closedBraid w f hf⟩
    clear_value f
    obtain ⟨v, hv, g, hg, hl, -⟩ := hB.exists_isLabelledClosure
    have hφ : ∀ c p, (Braid.strandPerm w).SameCycle (f c) p → φ (f c) = φ p := fun c p hc => by
      rw [← hn₁, ← hn₁, (hsame _ _).2 hc]
    obtain ⟨v', hv', hn⟩ := Canon.SpatialFramedLink.exists_framingNumber_eq_apply
      L₀.toPeriodOne fun c => φ (f c)
    have hP := isPresentedBy_of_mem (v := v') (hv := hv') h hl
      fun p => (hn (g p)).trans (hφ _ _ (hg p))
    have : ConnectedSpace X.toOther.carrier := by
      obtain ⟨N, hN, e, -⟩ := hP
      obtain ⟨N', hN', hS⟩ := Kirby.exists_isSurgeryPresentation_and_isSurgery
        (L := Knot.IntFramedLink.ofPeriodOne ⟨L₀.toPeriodOne, v', hv'⟩
          (Equiv.refl (Fin L₁.numComponents))) rfl fun _ => rfl
      have := hS.connectedSpace
      obtain ⟨e', -⟩ := hN'.areOrientedHomeomorphic hN
      exact (e'.trans e).surjective.connectedSpace (e'.trans e).continuous
    refine ⟨L₁.numComponents, w, f, L₀, ⟨L₀.toSphere, fun c => φ (f c)⟩, rfl, hB,
      Knot.Link.IsotopicB.of_eq rfl, hφ, ?_⟩
    have hself : X.orientation.Diffeomorphic
        (Manifold.Orientation.ofOther X.toOther.orientation) :=
      ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _⟩
    have hl' : L₀ = Knot.Link.ofPeriodOne L₀.toPeriodOne (Equiv.refl _) :=
      (Knot.Link.ofPeriodOne_toPeriodOne L₀).symm
    refine hP.isSurgery (e := Equiv.refl (Fin L₁.numComponents))
      (L := Knot.IntFramedLink.mk L₀ fun c => φ (f c)) hself ?_ ?_
    · exact hl'
    · exact fun c => (hn c).symm

end Export.ClosureSurgery

end

/-
A layout of pieces gives a network of the prescription.
-/
import Canon.DefectTQFT.Proofs.FRS.Filling.Existence
import Canon.Lemmas.DefectTQFT.FRS.Existence.DrawnNetwork

/-!
# Redrawing the network of a layout

The network of a layout, with the ribbons at bulk insertions lifted to columns and the legs of
negative boundary germs turned as given families of curves and framings say, is a network of the
prescription.

## Main results

* `DefectTQFT.FRS.Layout.isFRS_drawnNetwork`: the drawn network, with its framings and germs.
* `DefectTQFT.FRS.Layout.exists_isFRS`: the network of the prescription.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB Bundle
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

namespace Layout

variable {c : BoundaryCollar X.carrier} (L : Layout c) {D : Double X}
  {Φ : X.Bulk → ℝ × ℝ → X.carrier} {O : X.Bulk → Set (ℝ × ℝ)}
  {f : ∀ i, (L.piece i).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
  (h : ∀ i, (L.piece i).part.IsDrawn D Φ O (f i) (ν i))

/-- **The drawn network is one of the prescription**, in its collar, with smooth framings, the
columns starting vertically in the directions of the marks and the turned legs vertically. -/
theorem isFRS_drawnNetwork (hΦ : ∀ p, IsFieldChart p (Φ p) (O p)) :
    (L.drawnNetwork hΦd h).IsFRS D ∧
    (L.drawnNetwork hΦd h).IsShiftedBoundary c.depth c.proj ∧
    (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, HasSmoothFramingAt (L.drawnNetwork hΦd h) r s) ∧
    (∀ p above r, (L.drawnNetwork hΦd h).IsVertical p above r → ∀ m ∈ D.surface.marks,
      D.incl m.pt = (L.drawnNetwork hΦd h).strand r 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
        ((L.drawnNetwork hΦd h).strand r s).1 = X.bulkPt p ∧ ∃ β > (0 : ℝ),
          ((L.drawnNetwork hΦd h).framing r s).1 =
          β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
            EuclideanSpace ℝ (Fin 2))) ∧
    ∀ b r, (L.drawnNetwork hΦd h).IsBoundaryLeg b r →
      ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
        ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), ((L.drawnNetwork hΦd h).framing r s).1 = 0 := by
  obtain ⟨hfrs, hshift⟩ := L.isFRS_drawn hΦd h hΦ
  set ν' := L.drawnFraming ν
  have hrest : ∀ r, L.network.IsPlanar r → _ := fun r hr => L.planar_drawn h hr
  refine ⟨hfrs, hshift, fun r s hs => ?_, fun p above r hp => (L.column_drawn h hp).2.2,
    fun b r hr hneg => ?_⟩
  · refine ⟨univ, univ_mem, ν' r, ?_, fun t _ => ⟨1, 0, one_pos, ?_⟩⟩
    · refine ContMDiffOn.mono ?_ inter_subset_right
      by_cases hv : L.network.IsPlanar r
      · exact (hrest r hv).2.1.1
      · obtain ⟨p, above, hp⟩ : ∃ p above, L.network.IsVertical p above r := by
          simp only [Network.IsPlanar, not_forall, not_not] at hv
          exact hv
        exact (L.column_drawn h hp).1.framed.1
    · show ν' r t = (1 : ℝ) • ν' r t + (0 : ℝ) • _
      rw [one_smul, zero_smul, add_zero]
  · exact ((hrest r hr.isPlanar).2.2.2.2 b hr hneg).2

/-- **A layout gives a network of the prescription**, in its collar, with smooth framings, the
columns starting vertically in the directions of the marks and the turned legs vertically. -/
theorem exists_isFRS {D : Double X} {Φ : X.Bulk → ℝ × ℝ → X.carrier}
    {O : X.Bulk → Set (ℝ × ℝ)}
    (hΦd : ∀ p p', p ≠ p' → Disjoint (Φ p '' O p) (Φ p' '' O p'))
    (hΦ : ∀ p, IsFieldChart p (Φ p) (O p))
    (hcols : ∀ i, ∀ p ∈ L.marks i, (L.piece i).part.HasColumns D p (Φ p) (O p))
    (htw : ∀ i, (L.piece i).part.HasTwists) : ∃ N : Network X,
    N.IsFRS D ∧ N.IsShiftedBoundary c.depth c.proj ∧
    (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, HasSmoothFramingAt N r s) ∧
    (∀ p above r, N.IsVertical p above r → ∀ m ∈ D.surface.marks,
      D.incl m.pt = N.strand r 0 → ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ),
        (N.strand r s).1 = X.bulkPt p ∧ ∃ β > (0 : ℝ), (N.framing r s).1 =
          β • (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (D.incl z).1) m.pt m.vec :
            EuclideanSpace ℝ (Fin 2))) ∧
    ∀ b r, N.IsBoundaryLeg b r →
      ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
        ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), (N.framing r s).1 = 0 := by
  choose f ν h using fun i => (L.piece i).part.exists_isDrawn (fun p d hd =>
    hcols i p ((L.piece i).bulk_at p d (Or.inl hd))) (htw i)
  exact ⟨_, L.isFRS_drawnNetwork hΦd h hΦ⟩

/-- In the drawn network of a spliced layout the segments kept from the old one are the images of
those of the old drawn network. -/
theorem Splice.drawnNetwork_strand_kept {Y : WorldSheet k A} {P : SheetPatch X Y}
    {c' : BoundaryCollar Y.carrier} (S : Splice L P c') {D' : Double Y}
    {Φ' : Y.Bulk → ℝ × ℝ → Y.carrier} {O' : Y.Bulk → Set (ℝ × ℝ)}
    {f' : ∀ i, (S.layout.piece i).part.Inner → ℝ → Y.carrier × ℝ}
    {ν' : ∀ i, (S.layout.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hΦd' : ∀ p p', p ≠ p' → Disjoint (Φ' p '' O' p) (Φ' p' '' O' p'))
    (h' : ∀ i, (S.layout.piece i).part.IsDrawn D' Φ' O' (f' i) (ν' i))
    (σ : {σ // σ ∉ S.removed}) :
    EqOn ((S.layout.drawnNetwork hΦd' h').strand (S.layout.ribbon (.inr (.inl σ))))
      (fun s => (P.toPart (c.push (L.curve σ.1 s)), (0 : ℝ))) (Icc 0 1) := fun s hs => by
  refine (congrFun (S.layout.drawnNetwork_strand_inr hΦd' h' (.inl σ)) s).trans ?_
  exact congrArg (fun y => (y, (0 : ℝ))) (S.follows.push_eq _ (S.kept_subset σ.1 σ.2 s hs))

end Layout

end DefectTQFT.FRS

end

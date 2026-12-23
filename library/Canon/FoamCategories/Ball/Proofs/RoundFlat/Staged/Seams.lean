/-
Times at which flat cobordisms are still, and parts of flat cobordisms.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.Part
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Still
import Canon.Lemmas.Knot.Cobordism.StepReverse

/-!
# Seams of flat cobordisms

A flat cobordism whose slices are the same near a time without critical points is still there, in
a link with a regular projection.  Its parts are flat over the same set.

## Main results

* `FloerLinks.EventValues.IsFlatOver.exists_isStillAt`: the seam.
* `FloerLinks.EventValues.IsFlatOver.part`: the parts.
-/

noncomputable section

open FoamCat Set GlFoam Canon Canon.LinkCobordism
open scoped Manifold

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n m : ℕ} {V : Set (ℝ × ℝ)} {z₀ : ℝ}
  {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {S : Knot.LinkCobordism K L}

/-- **A seam**: where the slices of a flat cobordism rest about a regular time it is still, in a
link with a regular projection. -/
theorem IsFlatOver.exists_isStillAt (hS : IsFlatOver S V z₀) (hV : IsClosed V)
    (hP : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf K) {c η : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hη : 0 < η) (hreg : ∀ p : SpaceTime, p.2 = c → ¬ S.toSlab.IsCriticalPoint p)
    (hconst : ∀ τ ∈ Icc (0 : ℝ) 1, |τ - c| < η → ∀ x,
      (x, τ) ∈ S.carrier ↔ (x, c) ∈ S.carrier) :
    ∃ (l : ℕ) (M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      S.toSlab.IsStillAt c M.toPeriodOne ∧
        ∃ P : Diagram.PlaneDiagram l, P.IsProjectionOf M := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hgen := hS.isGenericOver_of_regular hV hP hcI hreg
  obtain ⟨-, M, hM, -⟩ := S.toSlab.exists_drawing_of_isGenericOver hcI hgen
  refine ⟨_, Knot.Link.ofPeriodOne M (Equiv.refl _), ?_,
    Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne ?_⟩
  · rw [Knot.Link.toPeriodOne_ofPeriodOne]
    refine ⟨η / 2, half_pos hη, fun τ hτ hτc => ?_⟩
    have hmem : ∀ x, ∀ σ ∈ Ioo (c - η) (c + η) ∩ Icc (0 : ℝ) 1,
        ((x, σ) ∈ S.toSlab.carrier ↔ x ∈ M.image) := fun x σ hσ => by
      rw [← hM.1]
      exact ⟨fun h => ⟨(hconst σ hσ.2 (abs_lt.2 ⟨by linarith [hσ.1.1], by linarith [hσ.1.2]⟩) x).1
          h.1, hcI⟩,
        fun h => ⟨(hconst σ hσ.2 (abs_lt.2 ⟨by linarith [hσ.1.1], by linarith [hσ.1.2]⟩) x).2
          h.1, hσ.2⟩⟩
    have hτ' : τ ∈ Ioo (c - η) (c + η) ∩ Icc (0 : ℝ) 1 := by
      obtain ⟨h₁, h₂⟩ := abs_le.1 hτc
      exact ⟨⟨by linarith, by linarith⟩, hτ⟩
    have hprod := S.toSlab.isProductAt_of_open (L := M) isOpen_Ioo
      (I := Ioo (c - η) (c + η) ∩ Icc (0 : ℝ) 1)
      (ordConnected_Ioo.inter ordConnected_Icc).isPreconnected subset_rfl hmem (t₀ := c)
      ⟨⟨by linarith, by linarith⟩, hcI⟩ hM hτ'
    refine ⟨Set.ext fun x => hprod.mem_iff x, fun i s => ⟨(0, 1), one_pos, ?_⟩⟩
    refine (hprod.pos_iff _ _ _).2 ⟨M.mem_image_curve i s,
      (hprod.mem_span_iff _ (M.mem_image_curve i s) _).2 ⟨0, by simp⟩,
      (hprod.mem_span_iff _ (M.mem_image_curve i s) _).2 ⟨1, by simp [M.velocityAt_curve]⟩, ?_⟩
    rw [Product.form_apply]
    simpa [M.velocityAt_curve] using real_inner_self_pos.2 (M.deriv_ne_zero i s)
  · rw [Knot.Link.toPeriodOne_ofPeriodOne]
    exact hM.isGeneric hgen

/-- The points of a part. -/
theorem mem_carrier_part_iff {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Icc (0 : ℝ) 1) {p q : ℕ}
    {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q} {Q : Knot.LinkCobordism A B}
    (hQ : Q.toSlab.IsPart S.toSlab a b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (x, s) ∈ Q.carrier ↔ (x, a + s * (b - a)) ∈ S.carrier := by
  have h := hQ.mem_iff hab.ne hs (x := x)
  exact ⟨fun hx => (h.1 ⟨hx, hs⟩).1,
    fun hx => (h.2 ⟨hx, hsub (IsPart.mem_Icc_of_mem_Icc hab.le hs)⟩).1⟩

/-- **Parts of a flat cobordism are flat over the same set.** -/
theorem IsFlatOver.part (hS : IsFlatOver S V z₀) {a b : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Icc (0 : ℝ) 1) {p q : ℕ}
    {A : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    {B : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q} {Q : Knot.LinkCobordism A B}
    (hQ : Q.toSlab.IsPart S.toSlab a b) : IsFlatOver Q V z₀ where
  rest t ht x hx := by
    rw [← Q.mem_carrier_zero, mem_carrier_part_iff hab hsub hQ ht,
      mem_carrier_part_iff hab hsub hQ (left_mem_Icc.2 zero_le_one),
      hS.rest _ (hsub (IsPart.mem_Icc_of_mem_Icc hab.le ht)) x hx,
      hS.rest _ (hsub (IsPart.mem_Icc_of_mem_Icc hab.le (left_mem_Icc.2 zero_le_one))) x hx]
  height t ht x hx h :=
    hS.height _ (hsub (IsPart.mem_Icc_of_mem_Icc hab.le ht)) x hx
      ((mem_carrier_part_iff hab hsub hQ ht x).1 h)

end FloerLinks.EventValues

end

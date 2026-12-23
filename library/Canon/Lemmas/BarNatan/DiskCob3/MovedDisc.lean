/-
Moving a circle in a disc off a smoothing.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Birth
import Canon.Lemmas.BarNatan.DiskCob3.Rigid

/-!
# Moving an added circle

A homeomorphism of the plane that moves only points of a disc off a smoothing does not change the
smoothing, and its trace is the identity.  So a circle may be moved about in such a disc: it does
not matter whether it is born, or dies, before or after the move.

## Main results

* `BarNatan.DiskCob3.traceIso_hom_eq_id_of_disjoint`: the trace is the identity.
* `BarNatan.DiskCob3.AddsDisc.traceIso_hom_comp_death`,
  `BarNatan.DiskCob3.AddsDisc.birth_comp_traceIso_hom`: the moved circle.
-/

open Set Metric CategoryTheory

namespace BarNatan.DiskCob3

variable {B : Set ℂ} {S T T' : DiskCob3 B} {k n : ℂ ≃ₜ ℂ} {D : Set ℂ}

/-- A homeomorphism that moves only points off a smoothing carries the smoothing to itself. -/
theorem carries_of_disjoint {N : Set ℂ} (hk : IsInner k) (hS : Disjoint S.curve N)
    (hN : ∀ z ∉ N, k z = z) : Carries k S S :=
  ⟨hk, (image_congr fun _ hz => hN _ (disjoint_left.1 hS hz)).trans (image_id _)⟩

/-- **The trace of a homeomorphism that moves only points of a disc off the smoothing** is the
identity. -/
theorem traceIso_hom_eq_id_of_disjoint (hn : n '' closedBall 0 1 ⊆ ball 0 1)
    (hS : Disjoint S.curve (n '' closedBall 0 1)) (hk : ∀ z ∉ n '' closedBall 0 1, k z = z)
    (h : Carries k S S) : (traceIso h).hom = 𝟙 S := by
  have h1 : ∀ z ∉ interior (closedBall (0 : ℂ) 1), (n.trans (k.trans n.symm)) z = z := by
    have h2 : IsClosed {z | (n.trans (k.trans n.symm)) z = z} :=
      isClosed_eq (n.trans (k.trans n.symm)).continuous continuous_id
    intro z hz
    rw [← mem_compl_iff, ← closure_compl] at hz
    refine closure_minimal (fun w hw => ?_) h2 hz
    change n.symm (k (n w)) = w
    rw [hk _ fun h3 => hw (n.injective.mem_set_image.1 h3), n.symm_apply_apply]
  have h2 := (Slides.of_convex (convex_closedBall 0 1) isBounded_closedBall h1).conj n
  have h3 : n.symm.trans ((n.trans (k.trans n.symm)).trans n) = k := by
    ext z
    simp
  rw [h3, image_empty] at h2
  have h4 := image_mono (f := n) (interior_subset (s := closedBall (0 : ℂ) 1))
  exact traceIso_hom_eq_id_of_slides (h2.congr (h4.trans hn) fun z hz =>
    iff_of_false (notMem_empty z) fun hz' => disjoint_left.1 hS hz' (h4 hz)) h

namespace AddsDisc

variable (h : AddsDisc S T D) (h' : AddsDisc S T' (k '' D)) (hT : Carries k T T')
  (hn : n '' closedBall 0 1 ⊆ ball 0 1) (hS : Disjoint S.curve (n '' closedBall 0 1))
  (hk : ∀ z ∉ n '' closedBall 0 1, k z = z)

include hn hS hk

/-- A circle that is moved in a disc off the smoothing and dies. -/
theorem traceIso_hom_comp_death : (traceIso hT).hom ≫ h'.death = h.death := by
  have hk' := carries_of_disjoint hT.isInner hS hk
  have h1 := traceIso_hom_comp_move hT hk' h.death
  rwa [h.move_death hk' hT, traceIso_hom_eq_id_of_disjoint hn hS hk hk', Category.comp_id] at h1

/-- A circle that is born and moved in a disc off the smoothing. -/
theorem birth_comp_traceIso_hom : h.birth ≫ (traceIso hT).hom = h'.birth := by
  have hk' := carries_of_disjoint hT.isInner hS hk
  have h1 := traceIso_hom_comp_move hk' hT h.birth
  rw [h.move_birth hk' hT, traceIso_hom_eq_id_of_disjoint hn hS hk hk', Category.id_comp] at h1
  exact h1.symm

end AddsDisc

end BarNatan.DiskCob3

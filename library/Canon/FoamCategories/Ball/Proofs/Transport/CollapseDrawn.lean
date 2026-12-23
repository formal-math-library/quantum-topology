/-
A fitted drawing collapsed onto itself with arcs at its rim points.
-/
import Canon.FoamCategories.Ball.Proofs.Transport.CollapseData

/-!
# Collapse of a fitted drawing

Arcs through an annulus are given at the points where a drawing that fits the inner disc reaches
its rim.  A homeomorphism of the plane takes the inner disc onto the outer one as a given map does
on the rim, keeps the crossing points in the disc and the ends there, and takes each segment in
the disc onto itself with the arcs at its ends on the rim.

## Main results

* `FloerLinks.LocalMaps.exists_collapse_drawn`: **the collapse of a drawing.**
-/

open Set GlFoam FoamCat
open FloerLinks.MorseFlat FloerLinks.Adapted

noncomputable section

namespace FloerLinks.LocalMaps

variable {L : Canon.Link} {o c : ℝ × ℝ} {ρ₀ ρ r : ℝ} {m : ℕ}

/-- **The collapse of a drawing.**  With an arc at each point where segments in the disc reach the
rim, each of these segments is stretched over the arcs at its ends. -/
theorem exists_collapse_drawn (A : Drawn L) (hρ₀ : 0 < ρ₀) (hρ : ρ₀ < ρ)
    (hfit : FitsDisc A.diagram (FoamCat.roundDisc o ρ₀) m)
    (himg : A.chart '' FoamCat.roundDisc o ρ₀ = FoamCat.roundDisc c r)
    (hcr : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    {φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hφ : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = φ x)
    (hφU : φ '' FoamCat.roundDisc o ρ₀ = FoamCat.roundDisc o ρ) {P : ℝ × ℝ → Set (ℝ × ℝ)}
    {X : Set (ℝ × ℝ)}
    (hX : ∀ e, InDisc A.diagram (FoamCat.roundDisc o ρ₀) e → ∀ w,
      w = A.diagram.tail e ∨ w = A.diagram.head e →
        w ∈ frontier (FoamCat.roundDisc o ρ₀) → w ∈ X)
    (hP : ∀ p ∈ X, Jordan.IsArc (P p) p (φ p))
    (hPsub : ∀ p ∈ X, P p ⊆
      interior (FoamCat.roundDisc o ρ) \ FoamCat.roundDisc o ρ₀ ∪ {p, φ p})
    (hPdisj : ∀ p ∈ X, ∀ p' ∈ X, p ≠ p' → Disjoint (P p) (P p')) :
    ∃ F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = F x) ∧
      F '' FoamCat.roundDisc o ρ₀ = FoamCat.roundDisc o ρ ∧
      EqOn F φ (frontier (FoamCat.roundDisc o ρ₀)) ∧
      (∀ e, InDisc A.diagram (FoamCat.roundDisc o ρ₀) e → ∀ w,
        w = A.diagram.tail e ∨ w = A.diagram.head e →
          w ∉ frontier (FoamCat.roundDisc o ρ₀) → F w = w) ∧
      (∀ x : Fin A.diagram.numCrossings, m ≤ (x : ℕ) → ∀ p,
        Placement.IsCrossPoint A.diagram x p → F p = p) ∧
      ∀ e, InDisc A.diagram (FoamCat.roundDisc o ρ₀) e →
        F '' segment ℝ (A.diagram.tail e) (A.diagram.head e) =
          segment ℝ (A.diagram.tail e) (A.diagram.head e) ∪
            ⋃ p ∈ ({A.diagram.tail e, A.diagram.head e} : Set (ℝ × ℝ)) ∩
              frontier (FoamCat.roundDisc o ρ₀), P p := by
  obtain ⟨ι, _, a, q, κ, hκ, hκρ, ha, hq, hinj, hmeet, hpair, hedge, hcross, hends⟩ :=
    exists_collapseData A hρ₀ hcr hfit himg
  have hqX : ∀ l, q l ∈ X := fun l => by
    obtain ⟨e, he, hqe, -⟩ := hedge l
    exact hX e he _ hqe (hq l)
  obtain ⟨F, hFQ, hFiso, hFU, hFφ, hFS⟩ := exists_collapse hρ₀ hρ hκ hκρ ha hq hinj hmeet hφ hφU
    (P := fun l => P (q l)) (fun l => hP _ (hqX l)) (fun l => hPsub _ (hqX l))
    (fun l l' h => hPdisj _ (hqX l) _ (hqX l') (hinj.ne h)) hpair
  refine ⟨F, hFiso, hFU, hFφ, fun e he w hw hwf => ?_,
    fun x hx p hp => hFQ (interior_subset (hcross x hx p hp)), fun e he => ?_⟩
  · obtain ⟨b, -, hb⟩ := hends e he
    exact hFQ ((hb w hw).2 hwf (right_mem_segment ℝ _ _))
  · obtain ⟨b, hbe, hb⟩ := hends e he
    set t := A.diagram.tail e
    set h := A.diagram.head e
    have key : ∀ w, w = t ∨ w = h → F '' segment ℝ b w =
        segment ℝ b w ∪ ⋃ p ∈ ({w} : Set (ℝ × ℝ)) ∩ frontier (FoamCat.roundDisc o ρ₀), P p := by
      intro w hw
      by_cases hwf : w ∈ frontier (FoamCat.roundDisc o ρ₀)
      · obtain ⟨l, rfl, rfl⟩ := (hb w hw).1 hwf
        rw [hFS l, inter_eq_left.2 (singleton_subset_iff.2 hwf), biUnion_singleton]
      · rw [singleton_inter_eq_empty.2 hwf, biUnion_empty, union_empty,
          (hFQ.mono ((hb w hw).2 hwf)).image_eq, image_id]
    have hsplit : segment ℝ t h = segment ℝ b t ∪ segment ℝ b h := Subset.antisymm
      (by rw [segment_symm ℝ b t]; exact RoundMoves.segment_subset_union_of_mem hbe)
      (union_subset ((convex_segment _ _).segment_subset hbe (left_mem_segment ℝ _ _))
        ((convex_segment _ _).segment_subset hbe (right_mem_segment ℝ _ _)))
    rw [hsplit, image_union, key t (.inl rfl), key h (.inr rfl),
      show ({t, h} : Set (ℝ × ℝ)) = {t} ∪ {h} from insert_eq t {h}, union_inter_distrib_right,
      biUnion_union, union_union_union_comm]

end FloerLinks.LocalMaps

end

/-
Surgery does not see the direction of the solid tori.
-/
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Lemmas.Clasper.TurnOver

/-!
# Solid tori run backwards

A solid torus run backwards, with the disc reflected, is the same framed knot with the other
direction, and the surgery along it is the same surgery: the new solid torus is run backwards too.

## Main results

* `FiniteTypeFoundations.IsSurgeryRelBoundary.turn`.
-/

open Set Metric Clasper

noncomputable section

namespace FiniteTypeFoundations

variable {ι X M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {κ : ι → ℝ × ℂ → M}
  {m : X → M} {m' : X → M'}

theorem continuous_clasperTurn (b : Bool) : Continuous (Clasper.turn b) := by
  cases b
  · exact continuous_id
  · exact (continuous_fst.neg).prodMk (Complex.continuous_conj.comp continuous_snd)

theorem turn_mem_tube {b : Bool} {q : ℝ × ℂ} (hq : q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) :
    Clasper.turn b q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 :=
  ⟨trivial, mem_ball_zero_iff.2 (by rw [norm_turn_snd]; exact mem_ball_zero_iff.1 hq.2)⟩

theorem turn_point_eq_iff (b : Bool) (q q' : ℝ × ℂ) :
    ((Clasper.turn b q).2 = (Clasper.turn b q').2 ∧
        Complex.exp (((Clasper.turn b q).1 : ℂ) * Complex.I) =
          Complex.exp (((Clasper.turn b q').1 : ℂ) * Complex.I)) ↔
      q.2 = q'.2 ∧
        Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I) := by
  cases b
  · rfl
  · simp [Clasper.turn, turnOver, neg_mul, Complex.exp_neg, inv_inj,
      (starRingEnd ℂ).injective.eq_iff]

/-- Solid tori run backwards are solid tori. -/
theorem IsOpenSolidTori.turn (h : IsOpenSolidTori κ) (b : ι → Bool) :
    IsOpenSolidTori fun x => κ x ∘ Clasper.turn (b x) := by
  refine ⟨fun x => ⟨(h.1 x).1.comp (continuous_clasperTurn _).continuousOn
    fun q hq => turn_mem_tube hq, fun V hV => ?_⟩, fun x x' q hq q' hq' => ?_⟩
  · let T : (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 → (univ : Set ℝ) ×ˢ ball (0 : ℂ) 1 :=
      fun q => ⟨_, turn_mem_tube (b := b x) q.2⟩
    have hT : Continuous T :=
      ((continuous_clasperTurn _).comp continuous_subtype_val).subtype_mk _
    have e : T '' V = T ⁻¹' V := congrFun (image_eq_preimage_of_inverse
      (fun q => Subtype.ext (turn_turn _ _)) fun q => Subtype.ext (turn_turn _ _)) V
    rw [show ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (κ x ∘ Clasper.turn (b x)) '' V =
      ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1).domRestrict (κ x) '' (T '' V) by
        rw [image_image]; rfl, e]
    exact (h.1 x).2 _ (hV.preimage hT)
  · show κ x (Clasper.turn (b x) q) = κ x' (Clasper.turn (b x') q') ↔ _
    rw [h.2 x x' _ (turn_mem_tube hq) _ (turn_mem_tube hq')]
    exact and_congr_right fun e => by subst e; exact turn_point_eq_iff _ _ _

/-- **Surgery along solid tori run backwards is the same surgery.** -/
theorem IsSurgeryRelBoundary.turn (h : IsSurgeryRelBoundary κ m m') (b : ι → Bool) :
    IsSurgeryRelBoundary (fun x => κ x ∘ Clasper.turn (b x)) m m' := by
  obtain ⟨hκ, hoff, φ, ν, ⟨hemb, hν, hcore, hcov, hglue⟩, hm⟩ := h
  have hc : GraphClasper.tubeCores (fun x => κ x ∘ Clasper.turn (b x)) =
      GraphClasper.tubeCores κ := by
    refine iUnion_congr fun x => ?_
    show range (fun t : ℝ => κ x (Clasper.turn (b x) (t, 0))) = range fun t : ℝ => κ x (t, 0)
    cases b x
    · rfl
    · exact Set.ext fun p => ⟨fun ⟨t, e⟩ => ⟨-t, by simpa [Clasper.turn, turnOver] using e⟩,
        fun ⟨t, e⟩ => ⟨-t, by simpa [Clasper.turn, turnOver] using e⟩⟩
  have himg : ∀ x, (ν x ∘ Clasper.turn (b x)) '' ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) =
      ν x '' ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) := fun x => by
    rw [image_comp]
    refine congrArg _ (Subset.antisymm (image_subset_iff.2 fun q hq => turn_mem_tube hq)
      fun q hq => ⟨_, turn_mem_tube hq, turn_turn _ _⟩)
  refine ⟨hκ.turn b, hc.symm ▸ hoff, φ, fun x => ν x ∘ Clasper.turn (b x),
    ⟨hc ▸ hemb, hν.turn b, fun x s => ?_, ?_, fun x t θ r hr => ?_⟩, hm⟩
  · rw [hc]
    show ν x (Clasper.turn (b x) (s, 0)) ∉ _
    cases b x
    · exact hcore x s
    · simpa [Clasper.turn, turnOver] using hcore x (-s)
  · rw [hc, iUnion_congr himg]
    exact hcov
  · show φ (κ x (Clasper.turn (b x) _)) = ν x (Clasper.turn (b x) _)
    cases b x
    · exact hglue x t θ r hr
    · have h' := hglue x (-t) (-θ) r hr
      simpa [Clasper.turn, turnOver, map_mul, ← Complex.exp_conj] using h'

end FiniteTypeFoundations

end

import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Translated

/-!
# The collars inside the links of a datum

Where a radial coordinate of a link of a singularity datum is small the link is the product with
the cones on the links of the deeper stratum, read through representatives.  The width may be
taken the same over all nearby frames.

## Main results

* `CobordismSingularities.Collar.collar_ofShape`: the collars inside the links.
-/

open Bundle Set HigherBord Canon.Bordism
open CobordismSingularities.Structured.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} (X : StructuredSingularityDatum n k)

/-- **Near a wall a stratum of a link of a datum is the product with the cones**, with one width
near every frame. -/
theorem collar_ofShape (I : Fin k) (f₀ : (ofShape X.toStructuredShape).Frame I.succ) :
    ∃ U, IsOpen U ∧ f₀ ∈ U ∧ ∃ c : ℝ, 0 < c ∧ ∀ f ∈ U,
      ∀ (i : Fin (I : ℕ)) (j : Fin ((i : ℕ) + 1)) e
        (r : StratumRep ((ofShape X.toStructuredShape).cutLength I)
          (j.castLE (Nat.succ_le_succ i.isLt.le))),
        e (radialCoord I i) < c →
          ((e, r) ∈ (ofShape X.toStructuredShape).link I f
              (j.castLE (Nat.succ_le_succ i.isLt.le)) ↔
            ∃ e₀, ∃ r₀ : StratumRep ((ofShape X.toStructuredShape).cutLength I) i.succ,
              (e₀, r₀) ∈ (ofShape X.toStructuredShape).link I f i.succ ∧
                ∃ e' r', (e', r') ∈ ((ofShape X.toStructuredShape).cutLength I).link i r₀.frame j ∧
                  ∃ a p, 0 ≤ a ∧ IsOver (r₀.addRadial I) e' r' p r ∧
                    e = p + Pi.single (radialCoord I i) a + e₀) := by
  obtain ⟨U, hU, hf₀, c, hc, hwidth⟩ := exists_isEncodeWidth_linkFibreTuple X I f₀
  refine ⟨U, hU, hf₀, c, hc, fun f hf i j e r he ↦ ?_⟩
  have hX := X.isLink I f
  refine (mem_fibreLink_iff_isRepAt X.isDatumShape hX).trans
      ((isRepAt_iff_exists_isOver (p := linkFibreTuple X.isDatumShape hX)
    (β := 0) (I.isLt.le.trans X.length_le) (fun i' ↦ X.isLink (i'.castLE I.isLt.le))
    (fun _ ↦ hwidth f hf i _) he).trans (exists_congr fun s ↦ exists_congr fun r₀ ↦ ?_))
  exact and_congr_left' (mem_fibreLink_iff_isRepAt X.isDatumShape hX).symm

end CobordismSingularities.Collar

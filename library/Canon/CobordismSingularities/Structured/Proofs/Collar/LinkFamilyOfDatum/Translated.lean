import Canon.CobordismSingularities.Structured.Proofs.Collar.LinkFamilyOfDatum.Fibre
import Canon.CobordismSingularities.Structured.Proofs.Excision.EncodeCollar
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkFamily

/-!
# The walls inside the links of a datum near their corners

Near every label the fibres of a singularity datum have product neighbourhoods and agreeing
identifications of one width.  So over nearby frames the walls inside the links move with the
radial coordinates at the corners, with one width.

## Main results

* `CobordismSingularities.Collar.exists_isEncodeWidth_linkFibreTuple`: one width near a frame.
* `CobordismSingularities.Collar.translated_ofShape`: the walls near corners.
-/

open Bundle Set HigherBord Canon.Bordism
open CobordismSingularities.Structured.Excision

noncomputable section

namespace CobordismSingularities.Collar

variable {n k : ℕ} (X : StructuredSingularityDatum n k)

/-- Near a frame one positive width serves all fibres read through the frames. -/
theorem exists_isEncodeWidth_linkFibreTuple (I : Fin k)
    (f₀ : (ofShape X.toStructuredShape).Frame I.succ) :
    ∃ U, IsOpen U ∧ f₀ ∈ U ∧ ∃ c : ℝ, 0 < c ∧ ∀ f ∈ U, ∀ (i : Fin (I : ℕ))
      (q : (Fin n → ℝ) × ExtSimplex 0), IsEncodeWidth (linkFibreTuple X.isDatumShape (X.isLink I f))
          0 i q c := by
  obtain ⟨U, r, ε, hU, hf₀, hε, -, hall⟩ :=
    (X.isLinkBundle I).2.2.2 (OrthonormalFrameB.proj f₀)
  refine ⟨_, hU.preimage OrthonormalFrameB.continuous_proj, hf₀, ε / 2, half_pos hε,
    fun f hf i q ↦ ⟨fun j ↦ ⟨fun _ ↦ ε, half_lt_self hε, (hall f hf).1 i j⟩,
      fun i' jj ↦ ⟨fun _ ↦ ε, half_lt_self hε, (hall f hf).2 i i' jj⟩⟩⟩

/-- **The walls inside the links of a datum move with the radial coordinates at corners**, with
one width near every frame. -/
theorem translated_ofShape (I : Fin k)
    (f₀ : (ofShape X.toStructuredShape).Frame I.succ) :
    ∃ U, IsOpen U ∧ f₀ ∈ U ∧ ∃ c : ℝ, 0 < c ∧ ∀ f ∈ U, ∀ (i : Fin (I : ℕ)) e
      (r : StratumRep ((ofShape X.toStructuredShape).cutLength I) i.succ),
      (e, r) ∈ (ofShape X.toStructuredShape).link I f i.succ →
        ∀ i' : Fin (i : ℕ), IsTranslated i i' c r := by
  obtain ⟨U, hU, hf₀, c, hc, hwidth⟩ := exists_isEncodeWidth_linkFibreTuple X I f₀
  refine ⟨U, hU, hf₀, c, hc, fun f hf i e r h i' ↦ ?_⟩
  intro j hj e' V pt W hw he' a b ha hac
  obtain ⟨ε, hε, hn⟩ := (hwidth f hf i (sliceTime n I, ExtSimplex.vertex 0)).2 i'
    ⟨j, Nat.lt_succ_of_le hj⟩
  exact (((mem_fibreLink_iff_isRepAt X.isDatumShape (X.isLink I f)).1 h).walls_at_corner
    (j₁ := ⟨j, Nat.lt_succ_of_le hj⟩) (I.isLt.le.trans X.length_le)
    (X.isLink (i.castLE I.isLt.le) _) hn (hc.trans hε) hw he').2 a b ha (hac.trans hε)

end CobordismSingularities.Collar

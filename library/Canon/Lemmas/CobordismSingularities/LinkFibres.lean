import Canon.CobordismSingularities.Datum
import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# Compactness of strata, and frames at their corners

The part of a stratum over a compact set of times and parameters is compact: the double is proper
over the box and the orthant is closed.  So the bordisms of a singularity datum are compact over
compact sets of times, and the link of a label is a compact manifold at every time.  At a corner the
frame of a stratum is that of the link, read with the radial component and the frame of the deeper
stratum.

## Main results

* `CobordismSingularities.IsStratum.isCompact_points`: strata are proper over their box.
* `CobordismSingularities.SingularityShape.Tuple.isCompact_points`: so are bordisms.
* `CobordismSingularities.SingularityShape.Tuple.exists_link_frame`: the frame at a corner.
* `CobordismSingularities.SingularityDatum.isCompact_linkPoints`: so are links.
-/

open CategoryTheory Bundle HigherBord HigherCat

namespace CobordismSingularities

variable {n j c l m : ℕ} {L : Type} {K : Fin n → ℕ}

/-- The points of a stratum over a compact set of times and parameters of its box form a compact
set. -/
theorem IsStratum.isCompact_points {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum c I G) (β : Fin m)
    {T : Set ((Fin n → ℝ) × ExtSimplex l)} (hT : T ⊆ boxFamily I) (hTc : IsCompact T) :
    IsCompact ((fun z => z.1.1) '' G β ∩ Prod.snd ⁻¹' T) := by
  obtain ⟨r, σ, -, hσ⟩ := h
  obtain ⟨hI, -, F, -, -, hG⟩ := hσ β
  let S : Set (Total r n l) := {x | ∀ p : Fin r, (p : ℕ) < c → 0 ≤ x.1 p}
  have hS : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((continuous_apply p).comp continuous_fst)
  have hK : IsCompact ((σ β).M ∩ Prod.snd ⁻¹' T ∩ S) :=
    ((σ β).proper T (hI ▸ hT) hTc).inter_right hS
  have hcont : Continuous (Total.toInf : Total r n l → TotalInf n l) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    unfold extendZero
    split
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_const
  convert hK.image hcont using 1
  rw [hG]
  ext y
  constructor
  · rintro ⟨⟨_, ⟨q, rfl⟩, rfl⟩, hy⟩
    exact ⟨q.1.1, ⟨⟨q.2.1.1, hy⟩, q.2.2⟩, rfl⟩
  · rintro ⟨x, ⟨⟨hx, hxT⟩, hxS⟩, rfl⟩
    exact ⟨⟨_, ⟨⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hxS⟩, rfl⟩, rfl⟩, hxT⟩

/-- The points of a bordism in one stratum over a compact set of times and parameters form a
compact set. -/
theorem SingularityShape.Tuple.isCompact_points {k : ℕ} {X : SingularityShape n k}
    (p : X.Tuple m K l) (a : Fin (k + 1)) (β : Fin m)
    {T : Set ((Fin n → ℝ) × ExtSimplex l)} (hT : T ⊆ boxFamily p.1.1) (hTc : IsCompact T) :
    IsCompact ((fun z => z.1.1) '' p.1.2 a β ∩ Prod.snd ⁻¹' T) :=
  (p.2.1 a).isCompact_points β hT hTc

/-- At a point where the radial coordinate of codimension `i + 1` vanishes the frame is that of a
vector of the link at the label of a point of the stratum `i + 1` beneath, the component of that
vector being the radial component in the direction `i` and, in the later directions, the frame of
the stratum beneath, in its order. -/
theorem SingularityShape.Tuple.exists_link_frame {k : ℕ} {X : SingularityShape n k}
    (p : X.Tuple m K l) (i : Fin k) (a : Fin ((i : ℕ) + 1)) (β : Fin m)
    {z : X.Graph (a.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z ∈ p.1.2 (a.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (h0 : z.1.1.1 (radialCoord k i) = 0) :
    ∃ zS ∈ p.1.2 i.succ β, zS.1.1.2 = z.1.1.2 ∧
      ∃ zE ∈ X.link i zS.2.proj.ofTopology a, z.2 = zE.2 ∧
        ∀ d : Fin n, ((d : ℕ) < i → zE.1.2.2 d = 0) ∧
          ((d : ℕ) = i → zE.1.2.2 d = z.1.2.1 (radialCoord k i)) ∧
          ∀ e : Fin (n - ((i : ℕ) + 1)), (d : ℕ) = i + 1 + e → zE.1.2.2 d =
            (show EuclideanSpace ℝ (Fin (n - ((i : ℕ) + 1))) from zS.2.snd) e := by
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2 i a β
  obtain ⟨zS, hS, zE, hE, r, b, -, h1, h2, h3, h4⟩ :=
    (hε z (h0 ▸ hpos _ (SingularityShape.Tuple.subset_box p _ β hz))).1 hz
  have hb : z.1.2.1 (radialCoord k i) = b := by
    have hne : radialCoord k i ∉ stratumCoords k ((i.succ : Fin (k + 1)) : ℕ) := by
      have := i.is_lt
      unfold radialCoord stratumCoords
      simp only [Fin.val_succ, Set.mem_ofPred_eq]
      omega
    rw [h2]
    simp only [Pi.add_apply, Pi.single_eq_same, (p.2.2.1 i.succ β zS hS _ hne).2, add_zero,
      linkEmb_eq_zero (linkCoord_ne_radialCoord i.is_lt)]
  refine ⟨zS, hS, by rw [h1], zE, hE, h4,
    fun d => ⟨fun hd => ?_, fun hd => ?_, fun e hd => ?_⟩⟩
  · rw [h3, linkDirection, dif_neg (by omega), if_neg (by omega)]
  · rw [h3, hb, linkDirection, dif_neg (by omega), if_pos hd]
  · rw [h3, linkDirection, dif_pos (by omega)]
    exact congrArg _ (Fin.ext (show (d : ℕ) - ((i : ℕ) + 1) = e by omega))

/-- The points of a link at one time form a compact set. -/
theorem SingularityDatum.isCompact_linkPoints {k : ℕ} (X : SingularityDatum n k) (i : Fin k)
    (x : X.Label i.succ) (a : Fin ((i : ℕ) + 1)) {q : (Fin n → ℝ) × ExtSimplex 0}
    (hq : q ∈ boxFamily (linkIntervals n i)) :
    IsCompact ((fun z => z.1.1) '' X.link i x a ∩ Prod.snd ⁻¹' {q}) :=
  ((X.isLink i x).1.1 a).isCompact_points 0 (Set.singleton_subset_iff.2 hq) isCompact_singleton

end CobordismSingularities

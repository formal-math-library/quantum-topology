/-
The lift of the closure of a string link to framed chord diagrams.
-/
import Canon.Aarhus.Proofs.FramingLiftDeframed
import Canon.Aarhus.Proofs.FramingLiftPairs
import Canon.LMO.Invariant
import Canon.Lemmas.Kontsevich.FramedLift
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.LMO.Iota
import Canon.Lemmas.FurtherNotions.ModifiedIntegral

/-!
# The framing lift of the closure of a string link

The series `Δν · Z(T)` of a string link without framing is deframed.  If, with the factors of the
maxima, its closure is the final integral of the closed link among unframed chord diagrams, then
the map `j_n` takes on `Ž(T)` the values of the map `ι_n` on the modified framed integral
`Ž(L)` of the closed link: the closure commutes with deframing, and the factors `exp (wΘ/2)` and
`ν` become connected sums along the circles.

## Main results

* `Aarhus.IsReducedClosure T L`: the closure of `Δν · Z(T)` is the final integral of `L`.
* `Aarhus.mk_checkedStringLinkIntegral_mem_closurePairs`: the terms of `Ž(T)` and of `Ž(L)` are
  pairs.
* `Aarhus.jMap_checkedStringLinkIntegral`: the map `j_n` on `Ž(T)`.
-/

open scoped Manifold

noncomputable section

open Jacobi Finset

namespace Aarhus

open Kontsevich Kontsevich.stringLinkIntegral ChordDiagram

variable {m : ℕ}

/-- The term of degree `d` of the series `Δν · Z(T)` of a string link without framing. -/
def unframedClosing (T : TangleB m 0) (d : ℕ) :
    TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  ∑ p ∈ antidiagonal d,
    GradedCompletion.component _ p.1 (parallelNu m) * unframedTerm T p.2

/-- Some closure of the series `Δν · Z(T)`, corrected on each circle for the maxima of its
strand, is among unframed chord diagrams the final integral of the link `L`. -/
def IsReducedClosure (T : TangleB m 0)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) : Prop :=
  ∃ Y : ChordDiagram.Space.Completed ℂ m,
    (∀ d, (unframedClosing T d, (Y d : ChordDiagram.Space ℂ m)) ∈ closurePairs m) ∧
      (List.finRange m).foldr
          (fun i x => Completed.connectedSum i (Ring.inverse (integral hump) ^ numMaxima T i) x)
          (ChordDiagram.Space.Completed.toReduced ℂ m Y)
        = finalIntegral L

/-- Deframing fixes the series `Δν · Z(T)`. -/
theorem deframe_unframedClosing (T : TangleB m 0) (d : ℕ) :
    TangleSpace.deframe ℂ (Set.univ : Set (Fin m)) (unframedClosing T d) = unframedClosing T d := by
  rw [unframedClosing, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [TangleSpace.deframe_mul, deframe_parallelNu, deframe_unframedTerm]

/-- The connected sum of a series of closed diagrams with a series on the strands, along the
`i`-th strand. -/
def joinSeries (i : Fin m) (a : ℕ → ClosedSpace ℂ)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  fun d => ∑ p ∈ antidiagonal d,
    TangleSpace.connSum ℂ (fun _ : Fin m => SiteKind.interval) i (Or.inl rfl) (a p.1) (y p.2)

/-- The product with a fixed series on the left. -/
def mulSeries (u y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  fun d => ∑ p ∈ antidiagonal d, u p.1 * y p.2

theorem mulSeries_joinSeries (i : Fin m) (a : ℕ → ClosedSpace ℂ)
    (u y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    mulSeries u (joinSeries i a y) = joinSeries i a (mulSeries u y) := by
  funext d
  simp only [mulSeries, joinSeries, Finset.mul_sum, map_sum, mul_connSum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩)
    (fun x => ⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  all_goals
    rintro ⟨⟨p, q⟩, ⟨r, s⟩⟩ h
    simp at h ⊢
  all_goals omega

theorem mulSeries_foldr (a : Fin m → ℕ → ClosedSpace ℂ) (l : List (Fin m))
    (u y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    mulSeries u (l.foldr (fun i z => joinSeries i (a i) z) y)
      = l.foldr (fun i z => joinSeries i (a i) z) (mulSeries u y) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, List.foldr_cons, mulSeries_joinSeries, ih]

/-- Connected sums of series carry series of pairs to series of pairs. -/
theorem foldr_joinSeries_mem_closurePairs (a : Fin m → ChordDiagram.Space.Completed ℂ 1)
    {y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    {Y : ChordDiagram.Space.Completed ℂ m}
    (h : ∀ d, (y d, (Y d : ChordDiagram.Space ℂ m)) ∈ closurePairs m) (l : List (Fin m)) (d : ℕ) :
    (l.foldr (fun i z => joinSeries i
        (fun e => ofChordSpace ℂ (a i e : ChordDiagram.Space ℂ 1)) z) y d,
      ((l.foldr (fun i x => ChordDiagram.Space.Completed.connectedSum i (a i) x) Y) d
        : ChordDiagram.Space ℂ m)) ∈ closurePairs m := by
  induction l generalizing d with
  | nil => exact h d
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, joinSeries,
      ChordDiagram.Space.Completed.connectedSum_apply, prod_mk_sum]
    exact Submodule.sum_mem _ fun p _ => connSum_mem_closurePairs i _ (ih p.2)

/-- The terms of `Ž(T)` are the connected sums of those of `Δν · Z(T)` with the factors of the
framings, of the maxima and of `ν`. -/
theorem component_checkedStringLinkIntegral (T : TangleB m 0) (w : Fin m → ℤ) :
    (fun d => GradedCompletion.component _ d (checkedStringLinkIntegral T w))
      = (List.finRange m).foldr (fun i z => joinSeries i (humpPower 1) z)
          ((List.finRange m).foldr (fun i z => joinSeries i (humpPower (numMaxima T i)) z)
            ((List.finRange m).foldr (fun i z => joinSeries i (framingFactor (w i)) z)
              (unframedClosing T))) := by
  have h : (fun e => GradedCompletion.component _ e (parallelNu m * stringLinkIntegral T w))
      = mulSeries (fun e => GradedCompletion.component _ e (parallelNu m)) (term T w) := by
    funext e
    rw [GradedCompletion.component_mul]
    refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
    exact PowerSeries.coeff_mk _ _
  funext d
  rw [checkedStringLinkIntegral, GradedCompletion.component_mk]
  change (List.finRange m).foldr (fun i z => joinSeries i (humpPower 1) z) _ d = _
  rw [h]
  refine congrFun (congrArg
    (fun z => (List.finRange m).foldr (fun i z => joinSeries i (humpPower 1) z) z) ?_) d
  refine (mulSeries_foldr _ _ _ _).trans (congrArg
    (fun z => (List.finRange m).foldr (fun i z => joinSeries i (humpPower (numMaxima T i)) z) z) ?_)
  exact mulSeries_foldr _ _ _ _

/-- **The framing lift**: for a Morse link `L` which is, among unframed chord diagrams, the closure
of `T`, the terms of `Ž(T)` and of the modified framed integral of `L` form pairs of a diagram on
strands and its closure. -/
theorem mk_checkedStringLinkIntegral_mem_closurePairs {T : TangleB m 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.toLink.IsMorse)
    (h : IsReducedClosure T L.toLink) (d : ℕ) :
    (GradedCompletion.component _ d (checkedStringLinkIntegral T L.framing),
      (LMO.modifiedIntegral L d : ChordDiagram.Space ℂ m)) ∈ closurePairs m := by
  obtain ⟨Y, hY, hYL⟩ := h
  set H : ℕ → ChordDiagram.Space.Completed ℂ 1 :=
    fun n => Ring.inverse (framedIntegral.toFramed (integral hump)) ^ n
  set E : Fin m → ChordDiagram.Space.Completed ℂ 1 :=
    fun i => framedIntegral.expTheta ((L.framing i : ℂ) / 2)
  set Y₀ := framedIntegral.toFramed (ChordDiagram.Space.Completed.toReduced ℂ m Y)
  have hpair : ∀ e, (unframedClosing T e, (Y₀ e : ChordDiagram.Space ℂ m)) ∈ closurePairs m := by
    intro e
    have hYe : (Y₀ e : ChordDiagram.Space ℂ m)
        = ChordDiagram.deframe ℂ m (Y e : ChordDiagram.Space ℂ m) :=
      unframedSection_toReduced ℂ (Y e : ChordDiagram.Space ℂ m)
    rw [hYe, ← deframe_unframedClosing]
    exact deframe_mem_closurePairs (hY e)
  have hfinal : framedIntegral.toFramed (finalIntegral.ofMorse L.toLink)
      = (List.finRange m).foldr
          (fun i x => ChordDiagram.Space.Completed.connectedSum i (H (numMaxima T i)) x) Y₀ := by
    rw [← finalIntegral_of_isMorse hL, ← hYL, framedIntegral.toFramed_foldr_connectedSum]
    congr 1
    funext i x
    rw [framedIntegral.toFramed_pow,
      framedIntegral.toFramed_ringInverse (isUnit_integral hump)]
  have hswap : ∀ (l : List (Fin m)) (x : ChordDiagram.Space.Completed ℂ m),
      l.foldr (fun i y => ChordDiagram.Space.Completed.connectedSum i (E i) y)
          ((List.finRange m).foldr
            (fun i y => ChordDiagram.Space.Completed.connectedSum i (H (numMaxima T i)) y) x)
        = (List.finRange m).foldr
            (fun i y => ChordDiagram.Space.Completed.connectedSum i (H (numMaxima T i)) y)
            (l.foldr (fun i y => ChordDiagram.Space.Completed.connectedSum i (E i) y) x) := by
    intro l x
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons, List.foldr_cons, ih,
        ← ChordDiagram.Space.Completed.foldr_connectedSum_comm]
  have hmod : LMO.modifiedIntegral L
      = (List.finRange m).foldr
          (fun i x => ChordDiagram.Space.Completed.connectedSum i (H 1) x)
          ((List.finRange m).foldr
            (fun i x => ChordDiagram.Space.Completed.connectedSum i (H (numMaxima T i)) x)
            ((List.finRange m).foldr
              (fun i x => ChordDiagram.Space.Completed.connectedSum i (E i) x) Y₀)) := by
    rw [FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hL, finalFramedIntegral_eq_foldr_toFramed,
      hfinal, hswap]
    simp only [H, pow_one, LMO.modifiedIntegral.nu, framedIntegral_hump_zero_eq_toFramed]
  rw [congrFun (component_checkedStringLinkIntegral T L.framing) d, hmod]
  exact foldr_joinSeries_mem_closurePairs _
    (foldr_joinSeries_mem_closurePairs _
      (foldr_joinSeries_mem_closurePairs _ hpair (List.finRange m)) (List.finRange m))
    (List.finRange m) d

/-- **The closing theorem with framings**: the map `j_n` takes on the terms of `Ž(T)` the values of
`ι_n` on those of the modified framed integral of the closed link. -/
theorem jMap_checkedStringLinkIntegral {T : TangleB m 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.toLink.IsMorse)
    (h : IsReducedClosure T L.toLink) (n d : ℕ) :
    LMO.jMap ℂ (fun _ : Fin m => SiteKind.interval) (-2 * (n : ℂ)) n (fun _ => Or.inl rfl)
        (GradedCompletion.component _ d (checkedStringLinkIntegral T L.framing))
      = LMO.iota ℂ n m (LMO.modifiedIntegral L d : ChordDiagram.Space ℂ m) :=
  jMap_of_mem_closurePairs _ n (mk_checkedStringLinkIntegral_mem_closurePairs hL h d)

end Aarhus

end

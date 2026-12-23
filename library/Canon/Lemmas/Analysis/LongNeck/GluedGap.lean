/-
The spectral flow on a long neck from operators with a gap on the pieces.
-/
import Canon.Lemmas.Analysis.LongNeck.GluedLimit
import Canon.Lemmas.SpectralFlow.SpectralGap.PathWindows

/-!
# Glueing the flows of operators with a gap

On the pieces continuous paths of self-adjoint operators with discrete spectrum in a gap are
given, invertible at the ends.  Where the glued operators are compared with them along necks that
get longer, their flow is eventually the sum of the flows of the pieces, and the parity relative
to another base is the parity of that base times the product of the parities of the pieces.

## Main results

* `LongNeck.IsNeckComparison.add_comp`: terms of order zero which commute with the cut-offs.
* `LongNeck.eventually_segmentFlow_glued_of_gap`: the flows add.
* `LongNeck.eventually_negOnePow_segmentFlow_glued_of_gap`: the parities multiply.
-/

open Module Set AffineMap Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace LongNeck

open SpectralFlow (GapResolvent HasWindow)

section OrderZero

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗} {ι : Type*} [Fintype ι] {Z M : ι → Type*}
  [∀ i, AddCommGroup (Z i)] [∀ i, Module ℝ (Z i)] [∀ i, NormedAddCommGroup (M i)]
  [∀ i, InnerProductSpace ℝ (M i)] {k t : ∀ i, Z i →ₗ[ℝ] M i} {glue : ∀ i, Z i →ₗ[ℝ] X}
  {cut : ∀ i, X →ₗ[ℝ] Z i} {glueH : ∀ i, M i →ₗ[ℝ] 𝓗} {cutH : ∀ i, 𝓗 →ₗ[ℝ] M i}
  {neck : X →ₗ[ℝ] X} {neckH : 𝓗 →ₗ[ℝ] 𝓗} {e : ℝ}

/-- **Terms of order zero which commute with cutting off and glueing** keep a comparison. -/
theorem IsNeckComparison.add_comp
    (h : IsNeckComparison j T k t glue cut glueH cutH neck neckH e) (P : 𝓗 →L[ℝ] 𝓗)
    (Q : ∀ i, M i →ₗ[ℝ] M i) (hglue : ∀ i f, glueH i (Q i f) = P (glueH i f))
    (hcut : ∀ i F, cutH i (P F) = Q i (cutH i F)) (hneck : ∀ F, neckH (P F) = P (neckH F)) :
    IsNeckComparison j (T + P ∘L j) k (fun i => t i + Q i ∘ₗ k i) glue cut glueH cutH neck neckH e :=
  ⟨h.glue_incl, h.cut_incl, h.glue_orth, h.glue_le, h.neck_incl, h.cut_sq,
    fun a => by simpa [h.neck_incl, hneck] using h.neck_comm a,
    fun i z => by simpa [h.glue_incl, hglue] using h.glue_comm i z,
    fun i a => by simpa [h.cut_incl, hcut] using h.cut_comm i a⟩

end OrderZero

variable {α : Type*} {l : Filter α} {X 𝓗 Y : α → Type*}
  [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, CompleteSpace (X n)]
  [∀ n, NormedAddCommGroup (𝓗 n)] [∀ n, InnerProductSpace ℝ (𝓗 n)] [∀ n, CompleteSpace (𝓗 n)]
  [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)]
  {j : ∀ n, X n →L[ℝ] 𝓗 n} {S : ∀ n, Y n → X n →L[ℝ] 𝓗 n} {x y : ∀ n, Y n}
  {ι : Type*} [Fintype ι] {Z M : ι → Type*}
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)] [∀ i, CompleteSpace (Z i)]
  [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace ℝ (M i)] [∀ i, CompleteSpace (M i)]
  {k : ∀ i, Z i →L[ℝ] M i} {t : ℝ → ∀ i, Z i →L[ℝ] M i}
  {glue : ∀ n i, Z i →ₗ[ℝ] X n} {cut : ∀ n i, X n →ₗ[ℝ] Z i}
  {glueH : ∀ n i, M i →ₗ[ℝ] 𝓗 n} {cutH : ∀ n i, 𝓗 n →ₗ[ℝ] M i}
  {neck : ∀ n, X n →ₗ[ℝ] X n} {neckH : ∀ n, 𝓗 n →ₗ[ℝ] 𝓗 n} {e : α → ℝ} {g : ℝ}
  (hg : 0 < g) (hS : ∀ n, Continuous (S n)) (hcr : ∀ n p, GapResolvent (j n) (S n p) g)
  (ht : ∀ i, ContinuousOn (fun s => t s i) (Icc 0 1))
  (htr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, GapResolvent (k i) (t s i) g)
  (ht0 : ∀ i, Function.Injective (t 0 i)) (ht1 : ∀ i, Function.Injective (t 1 i))
  (he : ∀ n, 0 ≤ e n) (he0 : Tendsto e l (𝓝 0))
  (hcomp : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1,
    IsNeckComparison (j n) (S n (lineMap (x n) (y n) s))
      (fun i => (k i : Z i →ₗ[ℝ] M i)) (fun i => (t s i : Z i →ₗ[ℝ] M i)) (glue n) (cut n)
      (glueH n) (cutH n) (neck n) (neckH n) (e n))
  (hneck : ∀ᶠ n in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ b,
    g * ‖j n (neck n b)‖ ≤ ‖S n (lineMap (x n) (y n) s) (neck n b)‖)
  (hiso : ∀ i (V : Submodule ℝ (Z i)), FiniteDimensional ℝ V → ∀ θ > 0,
    ∀ᶠ n in l, ∀ z ∈ V, (1 - θ) * ‖k i z‖ ≤ ‖glueH n i (k i z)‖)

include hg hS hcr ht htr ht0 ht1 he he0 hcomp hneck hiso in
/-- **The flow on long necks** is eventually the sum of the flows of the pieces. -/
theorem eventually_segmentFlow_glued_of_gap :
    ∀ᶠ n in l, SpectralFlow.segmentFlow (j n) (S n) (x n) (y n) =
      ∑ i, SpectralFlow.segmentFlow (k i) (fun s => t s i) 0 1 := by
  obtain ⟨N, u, a, δ, η, W, W₀, W₁, hδg, hag, hu0, huN, hmono, hη, hηδ, hηa, hpiece, hleft,
    hright, hends, hflow⟩ := GapResolvent.exists_path_windows hg ht htr ht0 ht1
  filter_upwards [eventually_segmentFlow_glued (k := fun i => (k i : Z i →ₗ[ℝ] M i))
    (t := fun s i => (t s i : Z i →ₗ[ℝ] M i)) hS hcr he he0 hcomp hneck hiso hδg hag hu0 huN
    hmono hη hηδ hηa hpiece hleft hright hends] with n hn
  rw [hn]
  exact Finset.sum_congr rfl fun i _ => (hflow i).symm

include hg hS hcr ht htr ht0 ht1 he he0 hcomp hneck hiso in
/-- **The parity on long necks from another base**: that of the bases times those of the pieces. -/
theorem eventually_negOnePow_segmentFlow_glued_of_gap (z : ∀ n, Y n) :
    ∀ᶠ n in l, (SpectralFlow.segmentFlow (j n) (S n) (z n) (y n)).negOnePow =
      (SpectralFlow.segmentFlow (j n) (S n) (z n) (x n)).negOnePow *
        ∏ i, (SpectralFlow.segmentFlow (k i) (fun s => t s i) 0 1).negOnePow := by
  filter_upwards [eventually_segmentFlow_glued_of_gap hg hS hcr ht htr ht0 ht1 he he0 hcomp
    hneck hiso] with n hn
  rw [← negOnePow_sum, ← hn, ← Int.negOnePow_add,
    GapResolvent.segmentFlow_add convex_univ (hS n).continuousOn hg (fun p _ => hcr n p)
      trivial trivial trivial]

end LongNeck

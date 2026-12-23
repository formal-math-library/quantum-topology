/-
The framed circles of the pair's cores.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.EdgeBlocks
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.BandKillingRuns
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PlacedCoresRun
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.RoundFraming
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.RoundSquares
import Canon.Lemmas.FloerApplications.HaydenSundberg.RunBlocks
import Canon.Lemmas.FloerApplications.HaydenSundberg.SelfLinking
import Canon.Lemmas.Knot.PolygonChain.Isotopy

/-!
# The placed cores are round framed circles

The checked runs of the two placed pairs of cores go on from their triangles to one pair of
horizontal squares at different heights.  So framed links in the class of either pair, with
self-linking zero, are isotopic to one pair of round circles with the vertical field.

## Main results

* `FarFloer.HaydenSundberg.embedded_bandMovedCores`,
  `FarFloer.HaydenSundberg.embedded_archMovedTriangles`.
* `FarFloer.HaydenSundberg.exists_pairFraming`.
* `FarFloer.HaydenSundberg.exists_roundPair_isotopicB`.
-/

open Set Real Knot Knot.PolygonChain Kirby.DualHandles
open scoped Manifold

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

set_option maxRecDepth 100000 in
/-- The cores with the bore of the band moved are an embedded polygonal link. -/
theorem embedded_bandMovedCores {s : ℝ} (hs : 0 < s) :
    (polyLink 2 s bandMovedCores).Embedded :=
  embedded_of_validBlocksB (K := 2000000000) hs (by decide +kernel) rfl

/-- The triangles of the cores with the bore of the arch moved are an embedded polygonal link. -/
theorem embedded_archMovedTriangles {s : ℝ} (hs : 0 < s) :
    (polyLink 2 s archMovedTriangles).Embedded :=
  embedded_of_validBlocksB (K := 2000000000) hs (by decide +kernel) rfl

/-- Two squares at opposite heights, in the unit `1/200000`. -/
private def squarePair : List (List Point) :=
  [[(59000000, 420000000, 5000000), (60000000, 419000000, 5000000),
    (61000000, 420000000, 5000000), (60000000, 421000000, 5000000)],
   [(59000000, 420000000, -5000000), (60000000, 419000000, -5000000),
    (61000000, 420000000, -5000000), (60000000, 421000000, -5000000)]]

/-- The moves from the triangles of `bandPair_run` to the squares. -/
private def bandSquareSteps : List Step :=
  [.insert 0 0 (59000000, 420000000, 5000000), .delete 0 1,
   .insert 0 0 (61000000, 420000000, 5000000), .delete 0 1,
   .insert 0 0 (60000000, 421000000, 5000000), .delete 0 1,
   .insert 0 1 (60000000, 419000000, 5000000),
   .insert 1 0 (59000000, 420000000, -5000000), .delete 1 1,
   .insert 1 0 (61000000, 420000000, -5000000), .delete 1 1,
   .insert 1 0 (60000000, 421000000, -5000000), .delete 1 1,
   .insert 1 1 (60000000, 419000000, -5000000)]

/-- The moves from `archMovedTriangles` to the squares. -/
private def archSquareSteps : List Step :=
  [.insert 0 0 (61000000, 420000000, 5000000), .delete 0 3,
   .insert 0 2 (60000000, 421000000, 5000000), .delete 0 3,
   .insert 0 2 (59000000, 420000000, 5000000), .delete 0 3,
   .insert 1 0 (61000000, 420000000, -5000000), .delete 1 3,
   .insert 1 2 (60000000, 421000000, -5000000), .delete 1 3,
   .insert 1 2 (59000000, 420000000, -5000000), .delete 1 3,
   .insert 0 1 (60000000, 419000000, 5000000), .insert 1 1 (60000000, 419000000, -5000000)]

private theorem bandSquare_run : run bandSquareSteps bandPairTriangles = some squarePair :=
  eq_some_of_runsFastB (K := 2000000000) (by decide +kernel)

private theorem archSquare_run : run archSquareSteps archMovedTriangles = some squarePair :=
  eq_some_of_runsFastB (K := 2000000000) (by decide +kernel)

/-- The centres of the circles round the squares. -/
private def squareCentre : Fin 2 → E3 := ![!₂[300, 2100, 25], !₂[300, 2100, -25]]

/-- A link in the class of either pair of placed cores is in the class of the squares. -/
private theorem isRoundedBy_squarePair {L : Link 𝓘(ℝ, E3) E3 2}
    (h : IsRoundedBy (polyLink 2 (1 / 200000) bandMovedCores) L ∨
      IsRoundedBy (polyLink 2 (1 / 200000) archMovedTriangles) L) :
    IsRoundedBy (polyLink 2 (1 / 200000) squarePair) L := by
  have hs : (0 : ℝ) < 1 / 200000 := by norm_num
  rcases h with h | h
  · obtain ⟨hl, hE, hc⟩ :=
      spec_of_run hs (S := bandMovedCores) rfl (embedded_bandMovedCores hs) bandPair_run
    exact (spec_of_run hs hl hE bandSquare_run).2.2 L (hc L h)
  · exact (spec_of_run (n := 2) hs rfl (embedded_archMovedTriangles hs) archSquare_run).2.2 L h

/-- The squares are inscribed in the circles round their centres with radius `5`. -/
private theorem squarePair_isRotated (i : Fin 2) :
    (polyLink 2 (1 / 200000) squarePair i).IsRotated
      ([circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)].map
        fun x => squareCentre i + (5 : ℝ) • x) := by
  refine ⟨2, ?_⟩
  have h : 3 * π / 2 = π / 2 + π := by ring
  fin_cases i <;>
    simp [polyLink, squarePair, squareCentre, point, circlePt, List.rotate, h, cos_add_pi,
      sin_add_pi, PiLp.ext_iff, Fin.forall_fin_succ] <;> norm_num

/-- The centres lie at different heights. -/
private theorem squareCentre_two_injective :
    ∀ i j, squareCentre i 2 = squareCentre j 2 → i = j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [squareCentre] <;> norm_num

/-- A link in the class of either pair is isotopic to the circles round the squares. -/
private theorem isotopicB_circles {L : Link 𝓘(ℝ, E3) E3 2}
    (hL : IsRoundedBy (polyLink 2 (1 / 200000) bandMovedCores) L ∨
      IsRoundedBy (polyLink 2 (1 / 200000) archMovedTriangles) L) {M : Link 𝓘(ℝ, E3) E3 2}
    (hM : ∀ i t, M i t = squareCentre i + (5 : ℝ) • xyCircle 0 t) : L.IsotopicB M :=
  isotopicB_of_isRoundedBy_squares (fun _ => by norm_num) squareCentre_two_injective
    (fun _ => rfl) ((isRoundedBy_squarePair hL).of_isRotated squarePair_isRotated) hM

/-- Disjointness of the circles round the squares. -/
private theorem squareCircles_disjoint (i j : Fin 2) (p : E3)
    (hi : torusQ (squareCentre i) 5 p = 0) (hj : torusQ (squareCentre j) 5 p = 0) : i = j :=
  squareCentre_two_injective i j (by
    rw [torusQ, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
      sq_eq_zero_iff] at hi hj
    linarith [hi.2, hj.2])

/-- **The pair's cores are isotopic to round circles**, with no condition on a framing. -/
theorem exists_roundPair_isotopicB {L : Link 𝓘(ℝ, E3) E3 2}
    (hL : IsRoundedBy (polyLink 2 (1 / 200000) bandMovedCores) L ∨
      IsRoundedBy (polyLink 2 (1 / 200000) archMovedTriangles) L) :
    ∃ (C : Fin 2 → E3) (R : ℝ) (M : Link 𝓘(ℝ, E3) E3 2),
      0 < R ∧ (∀ i, range (M i) = {p | torusQ (C i) R p = 0}) ∧ L.IsotopicB M := by
  obtain ⟨M, hMfun, hMrange, -, -⟩ := exists_roundFraming (C := squareCentre)
    (R := fun _ => (5 : ℝ)) (fun _ => by norm_num) squareCircles_disjoint
  exact ⟨squareCentre, 5, M.toLink, by norm_num, hMrange, isotopicB_circles hL hMfun⟩

/-- **The circles of the pair's cores.**  There are two separate round circles whose framed link,
with the vertical field, is isotopic to every framed link of self-linking zero in the class of
either pair of placed cores. -/
theorem exists_pairFraming : ∃ (C : Fin 2 → E3) (R : Fin 2 → ℝ) (M : FramedLink E3 2),
    (∀ i, 0 < R i) ∧ (∀ i j, i ≠ j → 2 * R i + 2 * R j ≤ dist (C i) (C j)) ∧
    (∀ i, range (M.toFun i) = {p | torusQ (C i) (R i) p = 0}) ∧
    (∀ i t, M.toFun i t = C i + R i • xyCircle 0 t) ∧
    (∀ i t, M.framing i t = !₂[0, 0, 1]) ∧
    ∀ L : FramedLink E3 2,
      (IsRoundedBy (polyLink 2 (1 / 200000) bandMovedCores) L.toLink ∨
        IsRoundedBy (polyLink 2 (1 / 200000) archMovedTriangles) L.toLink) →
      (∀ i, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
        linkingIntegral (L.toFun i) (L.pushoff i ε) = 0) →
      M.IsotopicB L := by
  obtain ⟨M, hMfun, hMrange, hMf, hMlk⟩ := exists_roundFraming (C := squareCentre)
    (R := fun _ => (5 : ℝ)) (fun _ => by norm_num) squareCircles_disjoint
  refine ⟨squareCentre, fun _ => 5, M, fun _ => by norm_num, fun i j hij => ?_, hMrange, hMfun, hMf,
    fun L hL hlk => ?_⟩
  · have h50 : |squareCentre i 2 - squareCentre j 2| = 50 := by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | (simp [squareCentre]; norm_num)
    have := PiLp.norm_apply_le (squareCentre i - squareCentre j) 2
    rw [← dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs, h50] at this
    linarith
  · have h : M.toLink.IsotopicB L.toLink :=
      (isotopicB_circles hL hMfun).symm
    refine isotopicB_of_linkingIntegral_parallels h (P := fun i => M.pushoff i 1)
      (P' := fun i => L.pushoff i (hlk i).choose)
      (fun i => ⟨1, one_pos, fun ε hε _ => by rw [hMlk i ε hε, hMlk i 1 one_pos]⟩)
      (fun i => ⟨_, (hlk i).choose_spec.1, fun ε h0 h1 => by
        rw [(hlk i).choose_spec.2 ε h0 h1,
          (hlk i).choose_spec.2 _ (hlk i).choose_spec.1 le_rfl]⟩)
      fun i => by
        rw [hMlk i 1 one_pos, (hlk i).choose_spec.2 _ (hlk i).choose_spec.1 le_rfl]

end FarFloer.HaydenSundberg

end

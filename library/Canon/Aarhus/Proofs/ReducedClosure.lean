/-
The closing theorem: a Morse string link has the reduced closure of every link it closes to.
-/
import Canon.Aarhus.Proofs.Assembly.Closings
import Canon.Aarhus.Proofs.ClosingPairs
import Canon.Aarhus.Proofs.ClosingPairsEmpty
import Canon.Lemmas.Aarhus.Closure.Behind
import Canon.Lemmas.Kontsevich.Closing.Behind
import Canon.Lemmas.Kontsevich.Closing.HierIsotopy
import Canon.Lemmas.Kontsevich.Closing.HierTerm
import Canon.Lemmas.Kontsevich.Milnor.PresentsMaxima
import Canon.Lemmas.Kontsevich.Milnor.StringPictureExists
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The closing theorem

A Morse string link is presented by a string picture.  The picture carried by the hierarchical
data presents a link whose Kontsevich integral is the closure of the guarded words of the
picture, and this link is isotopic to the closure of the string link by arcs behind the box.

* `Aarhus.exists_norm_pos_le`: a picture of a string link is bounded.
* `Aarhus.isReducedClosure_of_closesTo`: the closing theorem.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Set Kontsevich Kontsevich.Milnor Kontsevich.Closing Kontsevich.LinkInvariance

variable {m : ℕ}

/-- A picture of a string link is bounded. -/
theorem exists_norm_pos_le {M : StringPicture m} {T : TangleB m 0} (hMT : M.Presents T) :
    ∃ B, 0 ≤ B ∧ ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B := by
  obtain ⟨a, b, hab, -, -, -, hedge⟩ := hMT
  have hc : ∀ i, Continuous (stringLinkIntegral.planar T i) := fun i =>
    Complex.equivRealProdCLM.symm.continuous.comp
      (((T.arc_contDiff i).continuous.fst).prodMk (T.arc_contDiff i).continuous.snd.fst)
  choose C hC using fun i => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc i).continuousOn
  refine ⟨∑ i, max (C i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _, fun e t ha => ?_⟩
  obtain ⟨-, -, hlo, hhi, hpos⟩ := hedge e
  have hcont : Continuous (T.arcHeight (M.strand e)) := (T.arc_contDiff _).continuous.snd.snd
  obtain ⟨x, hx, hxt⟩ : t ∈ T.arcHeight (M.strand e) '' Ioo (a e) (b e) := by
    rcases le_total (T.arcHeight (M.strand e) (a e)) (T.arcHeight (M.strand e) (b e)) with h | h
    · refine intermediate_value_Ioo (hab e).2.1.le hcont.continuousOn ⟨?_, ?_⟩
      · exact (min_eq_left h).symm.trans_lt (hlo ▸ ha.1)
      · exact (hhi ▸ ha.2).trans_eq (max_eq_right h)
    · refine intermediate_value_Ioo' (hab e).2.1.le hcont.continuousOn ⟨?_, ?_⟩
      · exact (min_eq_right h).symm.trans_lt (hlo ▸ ha.1)
      · exact (hhi ▸ ha.2).trans_eq (max_eq_left h)
  rw [← hxt, hpos x hx]
  exact ((hC _ x ⟨(hab e).1.trans hx.1.le, hx.2.le.trans (hab e).2.2⟩).trans
    (le_max_left _ _)).trans (Finset.single_le_sum (f := fun i => max (C i) 0)
      (fun i _ => le_max_right _ _) (Finset.mem_univ _))

/-- **The closing theorem.**  A Morse string link has the reduced closure of every link that it
closes to. -/
theorem isReducedClosure_of_closesTo {T : TangleB m 0}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hT : T.IsMorse) (hTL : T.ClosesTo L) :
    IsReducedClosure T L := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact isReducedClosure_fin_zero T L
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨p, hp⟩ := hTL.1
  obtain ⟨M, hMT, hM⟩ := exists_stringPicture hp hT
  obtain ⟨B₀, hB₀, hB₀M⟩ := exists_norm_pos_le hMT
  set B := max B₀ (∑ i, |p i|)
  have hB0 : 0 ≤ B := hB₀.trans (le_max_left _ _)
  have hpos : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B := fun e t ha =>
    (hB₀M e t ha).trans (le_max_left _ _)
  have hr : ∀ i, |p i| ≤ B := fun i =>
    (Finset.single_le_sum (f := fun i => |p i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_max_right _ _)
  have hinj : Function.Injective p := fun i k hik =>
    (T.arc_injective i k 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
      (by rw [(hp.2 i).1, (hp.2 k).1, hik])).1
  set π : Equiv.Perm (Fin m) := (Tuple.sort p)⁻¹
  have hπ : StrictMono fun k => p (π.symm k) :=
    (Tuple.monotone_sort p).strictMono_of_injective (hinj.comp (Tuple.sort p).injective)
  set u : ℝ := 1 / (4 * (B + 1))
  set ε₀ : ℝ := 1 / (2 * (B + 1))
  have hε0 : 0 < ε₀ := by positivity
  have hu : u ∈ Ioo 0 ε₀ := ⟨by positivity, by
    refine div_lt_div_of_pos_left one_pos (by positivity) ?_
    linarith⟩
  have hε : ε₀ ≤ 1 / 2 := by
    rw [div_le_div_iff_of_pos_left one_pos (by positivity) two_pos]
    linarith
  have hεB : ε₀ * B < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hh := T.height_pos
  have hnum : ∀ i, (StrandChord.ClosedPlat.strandList M.strand i).length =
      2 * stringLinkIntegral.numMaxima T i + 1 :=
    hM.length_strandList_eq_numMaxima hMT
  -- the link carried by the hierarchical data
  have hML := (isMorseLikeOn_insertFamily hM hh (isCarrier_hierClosing hπ hr hε hεB hB0)
    hpos).pic hu
  obtain ⟨K, hK, hKM⟩ := hML.exists_presents fun i => order_insert_ne_nil (h := T.height) (π := π)
    (F := hierClosing p π) (δ := fun v => v ^ m) i
  -- the link behind the box
  have hre : Function.Injective fun i : Fin m => ((p i : ℂ)).re := by simpa using hinj
  have hMB := (isMorseLikeOn_insertFamily hM hh (isCarrier_behindFamily hre
    (fun i => Complex.ofReal_im (p i)) (show (0 : ℝ) < B + 1 by linarith)
    (show B < B + 1 by linarith) Set.univ) hpos).pic (mem_univ 0)
  obtain ⟨K', hK', hKM'⟩ := hMB.exists_presents fun i => order_insert_ne_nil (h := T.height)
    (π := 1) (F := behindFamily (fun i => (p i : ℂ)) (B + 1)) (δ := fun _ => 1) i
  have hiso : K.IsotopicB K' := isotopicB_hierClosing hπ hu.1
    (hu.2.trans_le hε) hr hB0 ((mul_le_mul_of_nonneg_right hu.2.le hB0).trans_lt hεB) hM hh hpos
    (show B < B + 1 by linarith) hK hKM hK' hKM'
  have hLK : L.IsotopicB K' := Closure.isotopicB_behind hp hMT hM (by linarith) hK' hTL
  have hred : IsReducedClosure T K :=
    isReducedClosure_of_closing hMT hM (Complex.ofReal_injective.comp hinj) hKM (fun i => by
      unfold finalIntegral.numMaxima
      rw [hK.numCritical_eq]
      show (StrandChord.ClosedPlat.insertOrder M.strand i).length / 2 = _
      rw [StrandChord.ClosedPlat.insertOrder, List.length_append, List.length_map,
        List.length_singleton, hnum i]
      omega) fun d => integral_hierClosing hh hM hπ hr hε hεB hB0 hpos hε0 hu hK hKM d
  exact hred.of_isotopicB (hiso.trans hLK.symm)

end Aarhus

end

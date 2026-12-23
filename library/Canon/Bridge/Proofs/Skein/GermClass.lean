/-
The class of the framed link swept out by thin bands of a germ.
-/
import Canon.Skein.Module
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.BandWindow

/-!
# The class of a germ of bands

A family of band germs (`Skein.IsBandGerm`) sweeps out, once made thin enough, a framed link.  Its
isotopy class does not depend on the width and is unchanged along a smooth family of germs.

## Main definitions and results

* `Skein.OtherBridge.germClass`: the class.
* `Skein.OtherBridge.germClass_eq`: it is the class of any thin enough band family of the germ.
* `Skein.OtherBridge.germClass_eq_of_family`: invariance along families of germs.
* `Skein.OtherBridge.germClass_thinBand`, `Skein.OtherBridge.germClass_eq_of_bandSet`: changes of
  width, of sides, of numbering and of parameters which keep the thin band sets.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open scoped Classical in
/-- The isotopy class of the framed link swept out by a germ of bands made thin; the empty class
when no width gives a family of bands. -/
def germClass [T2Space M] {n : ℕ} (b : Fin n → ℝ × ℝ → M) : LinkClass I M :=
  if h : ∃ w : ℝ, 0 < w ∧ IsBandFamily I (thinBand w b) then
    Quotient.mk (FramedLink.isotopySetoid I M)
      ⟨bandSet (thinBand h.choose b), n, _, h.choose_spec.2, rfl⟩
  else Quotient.mk (FramedLink.isotopySetoid I M) ∅

omit [IsManifold I ∞ M] [TopologicalSpace M] [ChartedSpace H M] in
/-- Thinning twice multiplies the widths. -/
theorem thinBand_thinBand {n : ℕ} (w w' : ℝ) (b : Fin n → ℝ × ℝ → M) :
    thinBand w (thinBand w' b) = thinBand (w' * w) b := by
  funext i ⟨s, t⟩
  simp [thinBand_apply, mul_assoc]

variable [T2Space M]

/-- A germ gives a family of bands at every small enough width. -/
theorem exists_pos_forall_isBandFamily {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε → IsBandFamily I (thinBand w b) := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isBandFamily_thinBand (Φ := fun _ : ℝ => b)
    (fun i => (hb.1 i).comp contDiff_snd.contMDiff) (fun _ _ => hb)
  exact ⟨ε, hε, fun w => h 0 (left_mem_Icc.2 zero_le_one) w⟩

/-- **The class of a germ** is that of the framed link swept out at any admissible width. -/
theorem germClass_eq {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) {w : ℝ} (hw : 0 < w)
    (hband : IsBandFamily I (thinBand w b)) (K : FramedLink I M)
    (hK : (K : Set M) = bandSet (thinBand w b)) :
    germClass b = Quotient.mk (FramedLink.isotopySetoid I M) K := by
  have h : ∃ w : ℝ, 0 < w ∧ IsBandFamily I (thinBand w b) := ⟨w, hw, hband⟩
  refine (dif_pos h).trans ?_
  set v := h.choose with hv
  obtain ⟨hv0, hvband⟩ := h.choose_spec
  refine Quotient.sound (FramedLink.isotopic_of_isBandGerm_family
    (Φ := fun u => thinBand ((1 - Real.smoothTransition u) * v + Real.smoothTransition u * w) b)
    (fun i => ?_) (fun u _ => ?_) ?_ ?_ ?_ ?_)
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((p.2.1,
        ((1 - Real.smoothTransition p.1) * v + Real.smoothTransition p.1 * w) * p.2.2) :
          ℝ × ℝ) := by
      have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
      fun_prop
    refine ((hb.1 i).comp h1.contMDiff).congr fun p => ?_
    simp [thinBand, widthAffine]
  · refine IsBandGerm.thinBand hb (ne_of_gt ?_)
    rcases (Real.smoothTransition.nonneg u).eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · have := Real.smoothTransition.le_one u
      have := mul_pos h0 hw
      nlinarith
  · simpa using hvband
  · simpa using hband
  · simp
    rfl
  · simpa using hK

/-- The class of a family of bands, seen as a germ, is the class of its framed link. -/
theorem germClass_eq_of_isBandFamily {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (K : FramedLink I M) (hK : (K : Set M) = bandSet b) :
    germClass b = Quotient.mk (FramedLink.isotopySetoid I M) K :=
  germClass_eq hb.isBandGerm one_pos (by rwa [thinBand_one]) K (by rwa [thinBand_one])

/-- Scaling the width of a germ by a positive factor does not change its class. -/
theorem germClass_thinBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) {c : ℝ}
    (hc : 0 < c) : germClass (I := I) (thinBand c b) = germClass b := by
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isBandFamily (IsBandGerm.thinBand hb hc.ne')
  have hband := h ε hε le_rfl
  rw [germClass_eq (IsBandGerm.thinBand hb hc.ne') hε hband
    ⟨_, n, _, hband, rfl⟩ rfl]
  refine (germClass_eq hb (mul_pos hc hε) ?_ _ ?_).symm
  · rwa [← thinBand_thinBand]
  · exact congrArg bandSet (thinBand_thinBand ε c b)

/-- **Invariance along a family of germs.** -/
theorem germClass_eq_of_family {n : ℕ} {Φ : ℝ → Fin n → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u)) :
    germClass (I := I) (Φ 0) = germClass (Φ 1) := by
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand hΦ hgerm
  have h0 := hfam 0 (left_mem_Icc.2 zero_le_one) ε hε le_rfl
  have h1 := hfam 1 (right_mem_Icc.2 zero_le_one) ε hε le_rfl
  rw [germClass_eq (hgerm 0 (left_mem_Icc.2 zero_le_one)) hε h0 ⟨_, n, _, h0, rfl⟩ rfl,
    germClass_eq (hgerm 1 (right_mem_Icc.2 zero_le_one)) hε h1 ⟨_, n, _, h1, rfl⟩ rfl]
  refine Quotient.sound (FramedLink.BandIsotopic.isotopic
    ⟨n, fun u => thinBand ε (Φ u), fun i => ?_, fun u hu => hfam u hu ε hε le_rfl, rfl, rfl⟩)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1, ε * p.2.2) : ℝ × ℝ × ℝ) := by
    fun_prop
  refine ((hΦ i).comp h2.contMDiff).congr fun p => ?_
  simp [thinBand, widthAffine]

/-- Two germs whose thin bands sweep out the same sets have the same class. -/
theorem germClass_eq_of_bandSet {m n : ℕ} {b : Fin m → ℝ × ℝ → M} {b' : Fin n → ℝ × ℝ → M}
    (hb : IsBandGerm I b) (hb' : IsBandGerm I b')
    (h : ∀ w : ℝ, 0 < w → bandSet (thinBand w b) = bandSet (thinBand w b')) :
    germClass (I := I) b = germClass b' := by
  obtain ⟨ε, hε, h1⟩ := exists_pos_forall_isBandFamily hb
  obtain ⟨ε', hε', h2⟩ := exists_pos_forall_isBandFamily hb'
  have hw : 0 < min ε ε' := lt_min hε hε'
  have hw1 := h1 _ hw (min_le_left _ _)
  rw [germClass_eq hb hw hw1 ⟨_, m, _, hw1, rfl⟩ rfl]
  exact (germClass_eq hb' hw (h2 _ hw (min_le_right _ _)) _ (h _ hw)).symm

end Skein.OtherBridge

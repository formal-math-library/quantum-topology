/-
Maps of the closed upper half-plane, smooth near the boundary line and fixing it pointwise,
agree near the line with diffeomorphisms of the plane supported near the line.
-/
import Canon.Lemmas.Analysis.LineGerm.Smooth
import Canon.Lemmas.Analysis.Seeley.Rectangle

/-!
# Smooth germs of the half-plane along its boundary line

Let `G` be a map of the plane `ℝ × ℝ` that is smooth on the part `0 ≤ t` of a neighbourhood `W`
of the line `t = 0`, fixes every point of the line, and whose derivative within the upper
half-plane carries the vertical vector `(0, 1)`, along the line, to a vector pointing into the
upper half-plane.  Then `G` agrees on the part `0 ≤ t` of a neighbourhood of the line with a
diffeomorphism of the plane that is the identity outside any given neighbourhood of the line and
that preserves the two half-planes (`LineGerm.exists_homeomorph_of_contDiffOn`).

The map `G` is first cut off to the identity away from the line, which makes it smooth on the
whole closed half-plane; Seeley's theorem extends it to a smooth map of the plane, to which
`LineGerm.exists_homeomorph_of_contDiff` applies.
-/

open scoped ContDiff Topology
open Set

namespace LineGerm

/-- The closed upper half-plane, as a product. -/
theorem setOf_snd_nonneg_eq : {p : ℝ × ℝ | 0 ≤ p.2} = univ ×ˢ Ici (0 : ℝ) := by
  ext p
  simp

/-- The closed upper half-plane has unique derivatives. -/
theorem uniqueDiffOn_setOf_snd_nonneg : UniqueDiffOn ℝ {p : ℝ × ℝ | 0 ≤ p.2} := by
  rw [setOf_snd_nonneg_eq]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

variable {G : ℝ × ℝ → ℝ × ℝ}

/-- **Cutting off a smooth germ of the half-plane along its boundary line.**  A map `G` of the
plane that is smooth on the part `0 ≤ t` of a neighbourhood `W` of the line `t = 0`, fixes the
line pointwise, and whose derivative within the upper half-plane carries the vertical vector,
along the line, to a vector pointing into the upper half-plane agrees, on the part `0 ≤ t` of an
open set `O` containing the line, with a homeomorphism of the plane that is smooth with smooth
inverse, is the identity outside a given neighbourhood `V` of the line, and preserves the two
half-planes. -/
theorem exists_homeomorph_of_contDiffOn {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hWline : ∀ s : ℝ, (s, (0 : ℝ)) ∈ W) (hG : ContDiffOn ℝ ∞ G (W ∩ {p | 0 ≤ p.2}))
    (hG0 : ∀ s : ℝ, G (s, 0) = (s, 0))
    (hGpos : ∀ s : ℝ, 0 < (fderivWithin ℝ G {p | 0 ≤ p.2} (s, 0) (0, 1)).2)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) (hline : ∀ s : ℝ, (s, (0 : ℝ)) ∈ V) :
    ∃ (e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (O : Set (ℝ × ℝ)), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      IsOpen O ∧ (∀ s : ℝ, (s, (0 : ℝ)) ∈ O) ∧ (∀ p ∈ O, 0 ≤ p.2 → e p = G p) ∧
      (∀ p : ℝ × ℝ, p ∉ V → e p = p) ∧
      ∀ p : ℝ × ℝ, SignType.sign (e p).2 = SignType.sign p.2 := by
  -- a collar of `W`
  obtain ⟨ε₀, hε₀, hε₀pos, -, -, hε₀W⟩ := exists_contDiff_thin hW hWline
    (m := fun _ => 1) continuous_const (fun _ => one_pos)
  set ε : ℝ → ℝ := fun s => ε₀ s / 2 with hεdef
  have hε : ContDiff ℝ ∞ ε := hε₀.div_const 2
  have hεpos : ∀ s, 0 < ε s := fun s => half_pos (hε₀pos s)
  have hεW : ∀ p : ℝ × ℝ, |p.2| < 2 * ε p.1 → p ∈ W := fun p hp =>
    hε₀W p.1 p.2 (by simp only [hεdef] at hp; linarith)
  -- `G`, cut off to the identity outside the collar
  set F : ℝ × ℝ → ℝ × ℝ := fun p =>
    if |p.2| < 2 * ε p.1 then p + cutoff ε p • (G p - p) else p with hFdef
  have hFG : ∀ p : ℝ × ℝ, |p.2| ≤ ε p.1 / 2 → F p = G p := fun p hp => by
    have h : |p.2| < 2 * ε p.1 := by linarith [hεpos p.1]
    simp only [hFdef, if_pos h, cutoff_of_abs_le hεpos hp, one_smul, add_sub_cancel]
  have hFid : ∀ p : ℝ × ℝ, ε p.1 ≤ |p.2| → F p = p := fun p hp => by
    simp only [hFdef, cutoff_of_le_abs hεpos hp, zero_smul, add_zero, ite_self]
  have hopen : ∀ c : ℝ, IsOpen {p : ℝ × ℝ | |p.2| < c * ε p.1} := fun c =>
    isOpen_lt continuous_snd.abs (continuous_const.mul (hε.continuous.comp continuous_fst))
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ici (0 : ℝ)) := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    by_cases hx2 : |x.2| < 2 * ε x.1
    · refine ⟨{p | |p.2| < 2 * ε p.1}, hopen 2, hx2, ?_⟩
      have h : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p + cutoff ε p • (G p - p))
          (W ∩ {p | 0 ≤ p.2}) :=
        contDiff_id.contDiffOn.add
          ((contDiff_cutoff hε hεpos).contDiffOn.smul (hG.sub contDiff_id.contDiffOn))
      refine (h.mono fun p hp => ⟨hεW p hp.2, hp.1.2⟩).congr fun p hp => ?_
      simp only [hFdef, if_pos (show |p.2| < 2 * ε p.1 from hp.2)]
    · refine ⟨{p | ε p.1 < |p.2|},
        isOpen_lt (hε.continuous.comp continuous_fst) continuous_snd.abs, ?_, ?_⟩
      · have := hεpos x.1
        simp only [mem_ofPred_eq]
        linarith [not_lt.1 hx2]
      · exact contDiff_id.contDiffOn.congr fun p hp => hFid p (le_of_lt hp.2)
  -- Seeley's extension
  obtain ⟨g, hg, hgF⟩ := SeeleyExtension.exists_contDiffOn_extension_Ici convex_univ
    (by rw [interior_univ]; exact univ_nonempty) isClosed_univ (0 : ℝ) hF
  rw [univ_prod_univ, contDiffOn_univ] at hg
  have hgF' : ∀ p : ℝ × ℝ, 0 ≤ p.2 → g p = F p := fun p hp => hgF p.1 (mem_univ _) p.2 hp
  have hg0 : ∀ s : ℝ, g (s, 0) = (s, 0) := fun s => by
    rw [hgF' (s, 0) le_rfl, hFG (s, 0) (by simpa using (half_pos (hεpos s)).le), hG0]
  have hgpos : ∀ s : ℝ, 0 < (fderiv ℝ g (s, 0) (0, 1)).2 := fun s => by
    have hmem : ((s, (0 : ℝ)) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 ≤ p.2} := le_refl (0 : ℝ)
    have h1 : fderivWithin ℝ g {p : ℝ × ℝ | 0 ≤ p.2} (s, 0) = fderiv ℝ g (s, 0) :=
      ((hg.differentiable (by simp)) (s, 0)).fderivWithin
        (uniqueDiffOn_setOf_snd_nonneg _ hmem)
    have h2 : fderivWithin ℝ g {p : ℝ × ℝ | 0 ≤ p.2} (s, 0) =
        fderivWithin ℝ G {p : ℝ × ℝ | 0 ≤ p.2} (s, 0) := by
      refine Filter.EventuallyEq.fderivWithin_eq ?_ ((hg0 s).trans (hG0 s).symm)
      have hn : {p : ℝ × ℝ | |p.2| < (1 / 2) * ε p.1} ∈ 𝓝 ((s, (0 : ℝ)) : ℝ × ℝ) :=
        (hopen (1 / 2)).mem_nhds (by simpa using hεpos s)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hn, self_mem_nhdsWithin] with p hp hp0
      have hp' : |p.2| < (1 / 2) * ε p.1 := hp
      rw [hgF' p hp0, hFG p (by linarith)]
    rw [← h1, h2]
    exact hGpos s
  obtain ⟨e, O, he, hes, hO, hOline, heg, heV, hesign⟩ :=
    exists_homeomorph_of_contDiff hg hg0 hgpos hV hline
  refine ⟨e, O ∩ {p | |p.2| < (1 / 2) * ε p.1}, he, hes, hO.inter (hopen (1 / 2)),
    fun s => ⟨hOline s, by simpa using hεpos s⟩, fun p hp hp0 => ?_, heV, hesign⟩
  have hp' : |p.2| < (1 / 2) * ε p.1 := hp.2
  rw [heg p hp.1, hgF' p hp0, hFG p (by linarith)]

end LineGerm

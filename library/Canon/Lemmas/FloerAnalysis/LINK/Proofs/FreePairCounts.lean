/-
The counts of a small free pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeClassified
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeCounts
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeOldDiscs
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreePathExists
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeRegular
import Canon.Lemmas.FloerAnalysis.TR.RegularTranslate

/-!
# The counts of a small free pair

For a small parameter, small marks and a small scale a model has the discs of a free
stabilisation of the good path: those of index at most one lie over old discs or have no old
part, and over every old disc there is the one of its shape, regular and the only one.  So the
diagram with the pair has a good path with the coefficients of a free stabilisation (Manolescu,
Ozsváth and Sarkar, Proposition 2.3).

## Main results

* `FloerAnalysis.Link.FreeSetup.hasPairCounts`: every place for a pair has these coefficients.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

variable {k r : ℕ} {P : LinkPointed k} {comp : Fin k → Fin r} {A : AnalyticData P.D}
  {J : P.Path} {j₀ : Fin k}

open Classical in
/-- **The coefficients of a small free pair.** -/
theorem FreeSetup.hasPairCounts (S : FreeSetup P A J j₀) (hP : P.IsValid comp) :
    S.HasPairCounts comp := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨O, O', hO, hSO, hOO', -, hO', hW, hmodels⟩ := S.hasFreeNeckModels
  obtain ⟨ι, _, x, y, g, w, hw, hall, huniq⟩ := S.exists_oldDiscs hP
  let K := {p : ι × Bool // p.2 = true ∨ g p.1 (S.coord.point 0) = 0}
  choose F hFq hFc hF using fun p : K =>
    S.exists_free_regular hO hSO (fun z hz => (hO' z (hOO' hz)).1) (hw p.1.1) p.2
  obtain ⟨τ, hcl, hreg, hτ⟩ := ((S.eventually_disc_over hP hO hSO hO' hOO' hW hw hall).and
    ((eventually_all.2 hF).and (Ioc_mem_nhdsGT one_pos))).exists
  obtain ⟨η, hclη, hregη, hη⟩ := (hcl.and ((eventually_all.2 fun p => (hreg p).elim fun η₀ h =>
    mem_of_superset (Ioo_mem_nhdsGT h.1) h.2).and
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  obtain ⟨t, hclt, hregt, hs, χ, β, B, J', hM⟩ :=
    (hclη.and ((eventually_all.2 hregη).and (hmodels τ hτ η hη))).exists
  choose X hXz hXu hXF hX using hregt
  have hback : ∀ {X : Type} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X)) (σ : ℝ),
      translate (-σ) (translate σ u) = u := fun u σ => by
    rw [translate_translate, add_neg_cancel, translate_eq_comp_diskShift, diskShift_zero,
      ContinuousMap.comp_id]
  -- a disc over an old disc is a translate of the disc of the shape over a representative
  have hkey : ∀ (x' y' : P.D.Generator) (a : Bool) (g' : P.D.Surface → ℤ) (w' : _),
      IsOldDisc J x' y' g' w' → (a = true ∨ g' (S.coord.point 0) = 0) → ∀ (v : Fin 3 → ℤ) u,
      v 0 = 0 → IsPairDisc S.target S.disjoint hs J' x' y' a a g' v u →
      IsOver (freeProjection S.coord β (t ^ 10)) u w' →
      ∃ (p : K) (σ : ℝ), p.1.2 = a ∧ x p.1.1 = x' ∧ y p.1.1 = y' ∧
        (∀ q ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), g p.1.1 q = g' q) ∧
        translate σ w' = w p.1.1 ∧
        IsFreeShape S.coord β (t ^ 10) (t ^ 40) p.1.2 τ (X p) (w p.1.1) (translate σ u) := by
    intro x' y' a g' w' hold ha v u hv hpair hover
    obtain ⟨φ, hμ, hg, hw'⟩ := hold
    obtain ⟨φ', hd, hu⟩ := hpair
    have hc0 := source_subset_offCurves S.disjoint (S.coord.point_mem 0)
    have hsum := eq_centre_of_freeDomain S.target S.disjoint hs hτ.1 hg hd
    rcases hclt ⟨hs, χ, β, B, J', hM, x', y', a, a, φ, g', 0, 1, v, hg, hμ, by omega, by simp,
      by omega, φ', by simpa using hd, u, hu⟩ with ⟨-, h0, -⟩ | ⟨-, -, -, i, σ, hx, hy, hgi, hm⟩
    · simp at h0
    · obtain ⟨m, hm, X', hzero, hshape⟩ := hm
      dsimp only at hx hy hgi hzero hshape
      simp only [add_zero] at hgi
      have hp : a = true ∨ g i (S.coord.point 0) = 0 := ha.imp_right ((hgi _ hc0).trans ·)
      let p : K := ⟨(i, a), hp⟩
      obtain rfl : m = (F p).card := by exact_mod_cast hm.trans (hFc p).symm
      have hX' : X' = X p := hXu p X' fun z hz => by
        have hzq := hFq p hz
        have hz0 : z ≠ 0 := fun h => by simpa [h, quadrant] using hzq
        obtain ⟨hm1, hm2⟩ := quadrantTime_stripTime ⟨hzq.1.le, hzq.2.le⟩ hz0
        refine hzero z ⟨hzq.1.le, hzq.2.le⟩ ?_
        rw [diskExtension_quadrantDisc_eq _ ⟨hzq.1.le, hzq.2.le⟩ hz0]
        exact (hXF p _ hm1).2 (hm2.symm ▸ hz)
      subst hX'
      exact ⟨p, σ, rfl, hx, hy, hgi, (IsOver.translate hover σ).unique
        (fun q hq => hshape.projection q hq), hshape⟩
  refine S.hasPairCounts_of_hasPairDiscs hP hτ.1 (π := freeProjection S.coord β (t ^ 10))
    { isPath := hM.isPath, classify := ?_, exists_lift := ?_, eq_of_over := ?_,
      regular_of_over := ?_ }
  · intro x' y' a b φ g' e μ v hg hμ hle hsum hidx u hu _
    obtain ⟨φ', hd, hu⟩ := hu
    rcases hclt ⟨hs, χ, β, B, J', hM, x', y', a, b, φ, g', e, μ, v, hg, hμ, hsum, hle, hidx, φ',
      hd, u, hu⟩ with h | ⟨h1, hab, hv, i, σ, hx, hy, hgi, m, -, X', -, hshape⟩
    · exact Or.inl h
    · dsimp only at hx hy hgi
      subst hx hy
      obtain ⟨ψ, hψ, hψg, hψw⟩ := (hw i).translate (-σ)
      refine Or.inr ⟨h1, hab, hv, _, ⟨ψ, hψ, hψg.congr hgi, hψw⟩, ?_⟩
      have := IsOver.translate (π := freeProjection S.coord β (t ^ 10))
        (fun q hq => hshape.projection q hq) (-σ)
      rwa [hback] at this
  · intro x' y' a g' w' hold ha
    obtain ⟨i, σ, hx, hy, hgi, hwi⟩ := hall x' y' g' w' hold
    subst hx hy
    have hgc := hgi _ (source_subset_offCurves S.disjoint (S.coord.point_mem 0))
    let p : K := ⟨(i, a), ha.imp_right (hgc.trans ·)⟩
    obtain ⟨v, u, hv, hsum, ⟨φ', hd, hu⟩, hshape⟩ := (hX p hs χ β B J' hM).1
    refine ⟨v, translate (-σ) u, hv, hsum.trans hgc, ⟨φ',
      hd.congr (freeDomain_congr S.target S.disjoint hs hgi v), translate_mem_moduliSpace hu _⟩, ?_⟩
    have := IsOver.translate (π := freeProjection S.coord β (t ^ 10))
      (fun q hq => hshape.projection q hq) (-σ)
    rwa [show w p.1.1 = translate σ w' from hwi.symm, hback] at this
  · intro x' y' a g' w' hold ha v v' u u' hv hv' hu hu' hov hov'
    obtain ⟨p, σ, hpa, -, -, -, hwp, hsh⟩ := hkey x' y' a g' w' hold ha v u hv hu hov
    obtain ⟨p', σ', hpa', -, -, -, hwp', hsh'⟩ := hkey x' y' a g' w' hold ha v' u' hv' hu' hov'
    obtain ⟨hii, hσ⟩ := huniq p.1.1 p'.1.1 (σ' - σ) (by
      rw [← hwp, translate_translate, add_sub_cancel]
      exact hwp')
    obtain rfl : σ' = σ := by linarith
    obtain rfl : p = p' := Subtype.ext (Prod.ext hii (hpa.trans hpa'.symm))
    have := congrArg (translate (-σ')) ((hX p hs χ β B J' hM).2.1 _ _ hsh hsh')
    rwa [hback, hback] at this
  · intro x' y' a g' w' hold ha v u hv hu hov
    obtain ⟨p, σ, hpa, hpx, hpy, hpg, -, hsh⟩ := hkey x' y' a g' w' hold ha v u hv hu hov
    obtain ⟨φ', hd, hu⟩ := hu
    subst hpa hpx hpy
    exact (TR.isRegularDisc_translate_iff σ).1 ((hX p hs χ β B J' hM).2.2 v _ hv
      ⟨φ', hd.congr (freeDomain_congr S.target S.disjoint hs (fun q hq => (hpg q hq).symm) v),
        translate_mem_moduliSpace hu σ⟩ hsh)

end FloerAnalysis.Link

end

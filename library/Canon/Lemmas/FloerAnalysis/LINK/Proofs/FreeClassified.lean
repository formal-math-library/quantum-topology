/-
The discs of a model of a small free pair of index at most one.
-/
import Canon.Lemmas.FloerAnalysis.CPT.FiniteModuli
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeDiscData
import Canon.Lemmas.FloerAnalysis.LINK.FreeModelDiscs
import Canon.Lemmas.FloerAnalysis.LINK.FreeShapeTranslate
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeExactDisc
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeNearPairsExist

/-!
# The discs of a small free pair

For a small parameter, a small height of the marks and a small scale every disc of a model of
index at most one either has no old part or runs between two generators over one of the points,
has nothing in the lens, and a translate of it has the shape of one of finitely many old discs
with the quotient whose poles are the crossings of that disc.

## Main results

* `FloerAnalysis.Link.FreeSetup.eventually_disc_over`: the alternative.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Link

variable {k r₀ : ℕ} {comp : Fin k → Fin r₀} {P : LinkPointed k} {A : AnalyticData P.D}
  {J : P.Path} {j₀ : Fin k} {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)}

/-- An old disc has an index-one class, so it is not constant. -/
theorem IsOldDisc.nonconstant {x y : P.D.Generator} {g : P.D.Surface → ℤ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
    (h : IsOldDisc J x y g w) : ∃ z z', w z ≠ w z' := by
  obtain ⟨φ, hμ, -, hw⟩ := h
  exact CPT.not_forall_eq_of_isMaslovIndex_one (x := x) (y := y)
    (fun ν hν => (DiagramClasses.existsUnique_hasClassMaslovIndex P.D.isCurveFamily_lower
      P.D.isCurveFamily_upper P.D.crosses φ).unique hν hμ) hw.2.choose hw.2.choose_spec.1

/-- The translates of an old disc are old discs. -/
theorem IsOldDisc.translate {x y : P.D.Generator} {g : P.D.Surface → ℤ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
    (h : IsOldDisc J x y g w) (σ : ℝ) : IsOldDisc J x y g (FloerAnalysis.translate σ w) := by
  obtain ⟨φ, hμ, hg, hw⟩ := h
  exact ⟨φ, hμ, hg, translate_mem_moduliSpace hw σ⟩

/-- Translations compose. -/
theorem translate_translate {X : Type*} [TopologicalSpace X] (σ σ' : ℝ)
    (u : C(closedBall (0 : ℂ) 1, X)) :
    translate σ (translate σ' u) = translate (σ' + σ) u := by
  rw [translate_eq_comp_diskShift, translate_eq_comp_diskShift, translate_eq_comp_diskShift,
    ContinuousMap.comp_assoc, ← diskShift_add]

/-- A translated old disc on the quadrant is the disc at the scaled point. -/
theorem diskExtension_translate_scale {x y : P.D.Generator} {g : P.D.Surface → ℤ}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
    (h : IsOldDisc J x y g w) {z : ℂ} (hz : z ∈ closedQuadrant) (σ : ℝ) :
    diskExtension (translate σ w) (quadrantDisc z) =
      diskExtension w (quadrantDisc ((Real.exp (π / 2 * σ) : ℝ) * z)) := by
  obtain ⟨φ, -, -, hw⟩ := id h
  rcases eq_or_ne z 0 with rfl | h0
  · rw [mul_zero, (diskExtension_quadrantDisc_mem (translate_mem_moduliSpace hw σ).2.1).2.2,
      (diskExtension_quadrantDisc_mem hw.2.1).2.2]
  · have hpos := Real.exp_pos (π / 2 * σ)
    have hlz : ((Real.exp (π / 2 * σ) : ℝ) : ℂ) * z ∈ closedQuadrant :=
      ⟨by rw [Complex.re_ofReal_mul]; exact mul_nonneg hpos.le hz.1,
        by rw [Complex.im_ofReal_mul]; exact mul_nonneg hpos.le hz.2⟩
    rw [diskExtension_translate_quadrantDisc w σ hz h0, diskExtension_quadrantDisc_eq w hlz
      (mul_ne_zero (Complex.ofReal_ne_zero.2 hpos.ne') h0), stripTime_mul hpos h0, Real.log_exp]
    congr 2
    field_simp

open Classical in
/-- **The alternative.** -/
theorem FreeSetup.eventually_disc_over (S : FreeSetup P A J j₀) (hP : P.IsValid comp)
    (hO : IsOpen O) (hSO : ∀ ξ ∈ S.crossings, ξ ∈ O)
    (hO' : ∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1)
    (hOO' : O ⊆ O') (hW : ∃ W, IsOpen W ∧ A.marked ⊆ W ∧ ∀ x ∈ O', ∀ p ∈ points x, p ∉ W)
    {ι : Type} [Finite ι] {x y : ι → P.D.Generator} {g : ι → P.D.Surface → ℤ}
    {w : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface P.D.d)}
    (hw : ∀ i, IsOldDisc J (x i) (y i) (g i) (w i))
    (hall : ∀ x' y' g' w', IsOldDisc J x' y' g' w' → ∃ i σ, x i = x' ∧ y i = y' ∧
      (∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), g i p = g' p) ∧
      translate σ w' = w i) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ E : FreeIndexedDisc S τ η O O' t,
        (E.x = E.y ∧ E.index + 2 * E.e * k = 0 ∧
          ∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), E.g p + E.e = 0) ∨
        (E.index + 2 * E.e * k = 1 ∧ E.a = E.b ∧ E.v 0 = 0 ∧ ∃ i σ, x i = E.x ∧ y i = E.y ∧
          (∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), g i p = E.g p + E.e) ∧
          ∃ m : ℕ, (m : ℤ) = g i (S.coord.point 0) ∧ ∃ X : Fin (2 * m) → ℝ,
            (∀ z ∈ closedQuadrant, S.coord.point 0 ∈ points (diskExtension (w i) (quadrantDisc z)) →
              freePoly (innerWeight E.b τ) X z = 0) ∧
            IsFreeShape S.coord E.bump (t ^ 10) (t ^ 40) E.b τ X (w i) (translate σ E.disc)) := by
  have hc0 := source_subset_offCurves S.disjoint (S.coord.point_mem 0)
  have hdata : ∀ i, ∃ (c : ℕ) (p : Fin c → ℂ) (gg : Fin c → ℂ → ℂ),
      (c : ℤ) = g i (S.coord.point 0) ∧ Function.Injective p ∧ (∀ l, p l ∈ quadrant) ∧
      (∀ z ∈ closedQuadrant, S.coord.point 0 ∈ points (diskExtension (w i) (quadrantDisc z)) ↔
        ∃ l, p l = z) ∧
      ∀ l, AnalyticAt ℂ (gg l) (p l) ∧ gg l (p l) = 0 ∧ deriv (gg l) (p l) ≠ 0 ∧
        ∀ᶠ z in 𝓝 (p l), ∃ q,
          (points (diskExtension (w i) (quadrantDisc z))).filter (· ∈ coordDisc S.coord 3) = {q} ∧
            S.coord.coord 0 q = gg l z := fun i => by
    obtain ⟨φ, hμ, hg, hm⟩ := id (hw i)
    exact S.exists_crossing_times hμ le_rfl ((hg _ hc0 _).2 rfl) hm (hw i).nonconstant
  choose c p gg hc hpinj hpq hiff hgg using hdata
  filter_upwards [eventually_all.2 fun i => S.exists_free_exact_disc hP hO' hOO' (hpinj i) (hpq i)
    (fun l => (hgg i l).1) (fun l => (hgg i l).2.1) (fun l => (hgg i l).2.2.1),
    Ioc_mem_nhdsGT one_pos] with τ hE hτ
  filter_upwards [eventually_all.2 fun i => (hE i).elim fun η₀ h =>
    mem_of_superset (Ioo_mem_nhdsGT h.1) h.2, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)]
    with η hEη hη
  by_contra hcon
  obtain ⟨t, ht, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at hbad
  choose E hEbad using hbad
  obtain ⟨ψ, hψ, L, hidx, D, hD⟩ := S.exists_subseq_neckDiscs hP hτ.1 E
  have ht0 : Tendsto (fun n => t (ψ n)) atTop (𝓝 0) :=
    (ht.mono_right nhdsWithin_le_nhds).comp hψ.tendsto_atTop
  rcases S.exists_limit_or_zero hP hO' hW hτ hη (E (ψ 0)).isDomain_g (E (ψ 0)).isIndex
      (E (ψ 0)).old_le ht0 D with ⟨hxy, hz⟩ | ⟨hμ1, ψ', hψ', Z, δ, T, B, φ', u, hL⟩
  · have hkey : ∀ {x y : P.D.Generator}
        {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1}
        {g : P.D.Surface → ℤ} {μ e : ℤ}, x = y →
        IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ g →
        IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ →
        (∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), g p + e = 0) →
        μ + 2 * e * k = 0 := by
      rintro x y φ g μ e rfl h₁ h₂ h₃
      exact hP.shifted_index_of_eq_zero h₁ h₂ h₃
    obtain ⟨p, hp, hne⟩ :=
      (hEbad (ψ 0)).1 hxy (hkey hxy (E (ψ 0)).isDomain_g (E (ψ 0)).isIndex hz)
    exact hne (hz p hp)
  · obtain ⟨i, σ, hxi, hyi, hgi, hwi⟩ := hall _ _ (fun p => (E (ψ 0)).g p + (E (ψ 0)).e) u
      ⟨φ', hL.index_one, hL.isDomain, hL.mem_moduliSpace⟩
    have hnear := hL.eventually_isNearPairs hτ hO hSO (fun x hx => (hO' x hx).2) σ (hpq i)
      (by rw [hwi]; exact hiff i) (fun l => by rw [hwi]; exact (hgg i l).2.2.2)
    obtain ⟨ρ, hρE, hρN, hρ0⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (hEη i) (hnear.and self_mem_nhdsWithin))
    obtain ⟨r, ⟨ε, hε, hr⟩, hr0⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem hρE self_mem_nhdsWithin)
    have ht' : Tendsto (fun n => t (ψ (ψ' n))) atTop (𝓝[>] 0) :=
      ht.comp ((hψ.comp hψ').tendsto_atTop)
    obtain ⟨n, hn, hnp⟩ := ((ht'.eventually hr).and (hρN r hr0 ε hε)).exists
    obtain ⟨hDu, hDb, hx, hy, ha, hb, hv, hg⟩ := hD (ψ' n)
    have hv0 : (E (ψ 0)).v 0 = 0 ∧ (E (ψ 0)).v 1 + (E (ψ 0)).v 2 ≤ (c i : ℤ) := by
      have h1 := (E (ψ 0)).le_one
      have h2 := (E (ψ 0)).sum_v
      have h3 : (c i : ℤ) = (E (ψ 0)).g (S.coord.point 0) + (E (ψ 0)).e :=
        (hc i).trans (hgi _ hc0)
      have h4 := (nonneg_of_freeDomain S.target S.disjoint (D (ψ' n)).scale hτ.1
        (E (ψ 0)).isDomain_g (v := (E (ψ 0)).v) fun p hp => GLUA.isClassMultiplicity_nonneg
          (D (ψ' n)).data.toNearlySymmetricData (D (ψ' n)).isModel.isPath
          (D (ψ' n)).mem_moduliSpace hp (((D (ψ' n)).isDomain p hp _).2 rfl)).2 0
      have h5 := Bool.toNat_le (E (ψ 0)).a
      have h6 := Bool.toNat_le (E (ψ 0)).b
      omega
    obtain ⟨hab, wd, X, hwd, -, hshape, hiff'⟩ := hn _ _ _ _ _ _ _ (D (ψ' n)) φ' hL.isDomain
      hL.index_one ((hc i).trans (hgi _ hc0)) hv0.1 hv0.2 (T n + σ) hnp
    -- the translate that is a representative
    obtain ⟨j, σ', hxj, hyj, hgj, hwj⟩ := hall _ _ _ _ (hwd.translate (T n + σ))
    obtain ⟨X', hX', hshape'⟩ := hshape.exists_translate σ'
    rw [hwj, translate_translate] at hshape'
    refine absurd ?_ ((hEbad (ψ (ψ' n))).2 ((hidx _).trans hμ1) (by rw [ha, hb, hab])
      (by rw [hv]; exact hv0.1) j (T n + σ + σ') (hxj.trans hx.symm) (hyj.trans hy.symm)
      (fun q hq => (hgj q hq).trans (hg hq).symm) (c i) ?_ X' ?_)
    · rw [← hDb, ← hDu, hb]
      exact hshape'
    · rw [hc i, hgi _ hc0, hgj _ hc0]
    · rw [hb]
      intro z hz hzc
      refine (hX' z).2 ?_
      set lam := Real.exp (π / 2 * σ') with hlam
      have hlz : (lam : ℂ) * z ∈ closedQuadrant :=
        ⟨by rw [Complex.re_ofReal_mul]; exact mul_nonneg (Real.exp_pos _).le hz.1,
          by rw [Complex.im_ofReal_mul]; exact mul_nonneg (Real.exp_pos _).le hz.2⟩
      refine (hiff' _ hlz).1 ?_
      rwa [← hwj, diskExtension_translate_scale (hwd.translate _) hz σ'] at hzc

end FloerAnalysis.Link

end

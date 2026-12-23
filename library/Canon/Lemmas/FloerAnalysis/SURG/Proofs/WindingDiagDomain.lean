/-
The selected domains from a generator of a winding triple to the generator beside it.
-/
import Canon.Lemmas.FloerAnalysis.HS.TopTriangleList
import Canon.Lemmas.FloerAnalysis.SURG.DiagMultiplicity
import Canon.Lemmas.FloerAnalysis.SURG.WindingAdmissible
import Canon.Lemmas.FloerAnalysis.TRI.Assembly

/-!
# The domain beside a generator

Let the periodic domains of the diagram of the surgery vanish, as they do for a rational homology
sphere.  A multi-periodic domain of a winding triple that vanishes at both basepoints is then a
combination of the chains in the bands other than that of the meridian.  Outside the triangle
beside a generator each chain takes both signs, so such a domain is zero if it is non-negative
there.  Hence a class with a holomorphic triangle from a generator to the one beside it has the
multiplicities of every reference class that has the same values at the basepoints and vanishes
outside the triangles.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.eq_zero_of_nonneg_outside`: no domain outside the triangles.
* `FloerAnalysis.Surgery.WindingFrame.isTriangleMultiplicity_of_diag`: the multiplicities.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} {σ : Fin d → Circle} {k : ℕ}
  (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k ≤ a + b)

/-- The points of the surface in no triangle beside a generator. -/
def outsideDiag (a b : ℕ) (σ : Fin d → Circle) (k : ℕ) : Set S :=
  (⋃ j, F.band j '' F.diagTriangle a b σ k j)ᶜ

include hσ hk in
omit [RiemannSurface S] [Nonempty S] in
/-- The triangles beside a generator lie in the bands. -/
theorem abs_snd_lt_one_of_mem_diagTriangle {j : Fin d} {p : ℝ × ℝ}
    (hp : p ∈ F.diagTriangle a b σ k j) : |p.2| < 1 := by
  have key : ∀ {x h : ℝ}, x ∈ uIcc 0 h → |h| < 1 → |x| < 1 := fun {x h} hx hh => by
    have := abs_sub_left_of_mem_uIcc hx
    simp only [sub_zero] at this
    exact this.trans_lt hh
  rw [diagTriangle] at hp
  split_ifs at hp with hj
  · exact key hp.1 (F.diagHeight_ne_zero hσ hk j).2
  · exact key hp.2 ((translateHeight_spec.2.2 _).trans_lt (by norm_num))

include hσ hk in
omit [RiemannSurface S] [Nonempty S] in
/-- A point of a band beside the angles of its triangle is outside all triangles. -/
theorem band_mem_outsideDiag {j : Fin d} (hj : j ≠ F.μ) {q : ℝ × ℝ} (hq : |q.2| < 1)
    (h0 : q.1 ∈ Ioo 0 (2 * π)) (hout : q.1 ∉ uIcc (F.diagLevel σ k j) π) :
    F.band j q ∈ F.outsideDiag a b σ k := by
  intro h
  obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
  have hp1 := F.abs_snd_lt_one_of_mem_diagTriangle hσ hk hp
  obtain rfl := F.band_disjoint i j p q hp1 hq he
  obtain ⟨-, m, hm⟩ := (F.isBand i).injective p q hp1 hq he
  rw [diagTriangle, if_neg hj] at hp
  obtain ⟨hL, -⟩ := F.diagLevel_mem_of_ne hσ (k := k) hj
  have hpI : p.1 ∈ Ioo 0 (2 * π) := ordConnected_Ioo.uIcc_subset hL
    ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩ hp.1
  have h1 : |(m : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [Real.pi_pos, h0.1, h0.2, hpI.1, hpI.2]
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  exact hout (show q.1 = p.1 by push_cast at hm; linarith ▸ hp.1)

include hσ hk in
/-- **No domain outside the triangles.**  If the periodic domains of the surgery's diagram
vanish, a multi-periodic domain of a winding triple that vanishes at both basepoints and is
non-negative outside the triangles beside a generator vanishes off the circles. -/
theorem eq_zero_of_nonneg_outside {t : ℝ} {ht : |t| ≤ 1 / 4} {h0 : t ≠ 0}
    (hnull : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
        ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
    {φ : S → ℤ} (hφ : (F.tripleAt a b ht h0).IsMultiPeriodicDomain φ) (hw : φ F.wPoint = 0)
    (hz : φ F.zPoint = 0)
    (hpos : ∀ p ∈ F.outsideDiag a b σ k,
      p ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) → 0 ≤ φ p) :
    ∀ p ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S), φ p = 0 := by
  classical
  obtain ⟨c, ψ, hcμ, hψ, hval⟩ := F.exists_isSplit_add_chainSum hφ hw hz
  have hν : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| ≤ 1 / 4 := by norm_num
  have hG := F.isBandSystem_shearBand hν
  have hψz : ∀ y ∈ range (F.tripleZ a b).w, ψ y = 0 := by
    rintro _ ⟨m, rfl⟩
    change ψ F.zPoint = 0
    have hs : F.chainSum (1 / 4, 0) c F.zPoint = 0 := F.chainSum_eq_zero fun j hj => by
      rw [bandWeight, dif_neg]
      rintro ⟨q, hq, h⟩
      obtain rfl := F.band_disjoint j F.μ _ _ (F.abs_midHeight_add_lt hν j hq) (by norm_num) h
      exact hj hcμ
    linarith [hval F.zPoint (F.notMem_lower (by norm_num)) (F.notMem_winding a b (by norm_num))
      (F.notMem_core (by norm_num) (by norm_num))]
  have hψ0 := hnull ψ (isPeriodicDomain_of_isSplit hψ hψz)
  have hc : ∀ j, c j = 0 := by
    intro j
    rcases eq_or_ne j F.μ with rfl | hj
    · exact hcμ
    obtain ⟨hL, -⟩ := F.diagLevel_mem_of_ne hσ (k := k) hj
    have hπ := Real.pi_pos
    have hbox : ∀ (n : ℤ) (V : Set (ℝ × ℝ)), IsOpen V → V.Nonempty → V ⊆ bandStrip →
        (∀ r ∈ V, r.1 ∈ Ioo 0 (2 * π) ∧ r.1 ∉ uIcc (F.diagLevel σ k j) π ∧
          graphWeight (F.coreHeight (1 / 4, 0) j r.1) r.2 = n) → 0 ≤ c j * n := by
      intro n V hV hVne hVs hVd
      obtain ⟨_, ⟨r, hr, rfl⟩, hrc⟩ := (F.tripleAt a b ht h0).dense_compl_curves.inter_open_nonempty
        _ (hG.isOpen_image j V hV hVs) (hVne.image _)
      obtain ⟨h1, h2, h3⟩ := F.notMem_curves_iff.1 hrc
      obtain ⟨e1, e2, e3⟩ := hVd r hr
      have h : (0 : ℤ) ≤ φ (F.shearBand (1 / 4, 0) j r) := hpos _ (F.band_mem_outsideDiag hσ hk hj
        (F.abs_midHeight_add_lt hν j (hVs hr)) e1 e2) hrc
      rw [hval _ h1 h2 h3, hψ0 _ (fun e => e.elim h1 h2), zero_add,
        F.chainSum_apply hν c (hVs hr), e3] at h
      exact h
    have hcore : ∀ s, F.coreHeight (1 / 4, 0) j s = -(Real.sin s / 2) := fun s => by
      simp only [coreHeight, midHeight, if_neg hj, wave_quarter, translateHeight]
      ring
    -- to the left of the triangle the chain counts minus one, to the right one
    have e1 := hbox (-1) {r | r.1 ∈ Ioo 0 (min (F.diagLevel σ k j) π) ∧
        r.2 ∈ Ioo (F.coreHeight (1 / 4, 0) j r.1) 0} ?_ ?_ ?_ ?_
    · have e2 := hbox 1 {r | r.1 ∈ Ioo (max (F.diagLevel σ k j) π) (2 * π) ∧
          r.2 ∈ Ioo 0 (F.coreHeight (1 / 4, 0) j r.1)} ?_ ?_ ?_ ?_
      · linarith
      · exact (isOpen_Ioo.preimage continuous_fst).inter
          ((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd ((F.coreHeight_spec hν j).1.comp continuous_fst)))
      · obtain ⟨s, hs⟩ := nonempty_Ioo.2 (max_lt hL.2 (by linarith : π < 2 * π))
        have hs' := (le_max_right _ _).trans_lt hs.1
        have hsin : Real.sin s < 0 := by
          rw [show s = (s - 2 * π) + 2 * π by ring, Real.sin_add_two_pi]
          exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2]) (by linarith)
        exact ⟨(s, -(Real.sin s / 4)), hs, by linarith, by rw [hcore]; linarith⟩
      · exact fun r hr => ⟨mem_univ _, by linarith [hr.2.1],
          hr.2.2.trans ((F.coreHeight_spec hν j).2.2 _).2⟩
      · rintro r ⟨⟨h1, h2⟩, h3, h4⟩
        refine ⟨⟨((le_max_right _ π).trans_lt h1).trans' hπ, h2⟩,
          fun h => (h.2.trans_lt h1).false, ?_⟩
        simp [graphWeight, h4, h3.le, -one_div]
    · exact (isOpen_Ioo.preimage continuous_fst).inter
        ((isOpen_lt ((F.coreHeight_spec hν j).1.comp continuous_fst) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const))
    · obtain ⟨s, hs⟩ := nonempty_Ioo.2 (lt_min hL.1 hπ)
      have hsin := Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans_le (min_le_right _ _))
      exact ⟨(s, -(Real.sin s / 4)), hs, by rw [hcore]; linarith, by linarith⟩
    · exact fun r hr => ⟨mem_univ _, ((F.coreHeight_spec hν j).2.2 _).1.trans hr.2.1,
        by linarith [hr.2.2]⟩
    · rintro r ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h1, (h2.trans_le (min_le_right _ π)).trans (by linarith)⟩,
        fun h => (h.1.trans_lt' h2).false, ?_⟩
      simp [graphWeight, h4, h3.le, -one_div]
  intro p hp
  obtain ⟨h1, h2, h3⟩ := F.notMem_curves_iff.1 hp
  rw [hval p h1 h2 h3, hψ0 p (fun e => e.elim h1 h2),
    F.chainSum_eq_zero fun j hj => absurd (hc j) hj, add_zero]

include hσ hk in
/-- **The multiplicities of a selected triangle to the generator beside its start.**  A class
with a holomorphic triangle has the multiplicities of a class with the same vertices and the same
values at both basepoints that vanishes outside the triangles beside the generator. -/
theorem isTriangleMultiplicity_of_diag {t : ℝ} {ht : |t| ≤ 1 / 4} {h0 : t ≠ 0}
    (hnull : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
      (circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
        ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
    (Δ : MultiAnalyticData (F.tripleAt a b ht h0))
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {T : ℝ} {K : (F.tripleAt a b ht h0).FamilyOn}
    (hfam : IsTriangleFamily (range ∘ (F.tripleAt a b ht h0).curve 0)
      (range ∘ (F.tripleAt a b ht h0).curve 1) (range ∘ (F.tripleAt a b ht h0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {x : (F.tripleAt a b ht h0).Generator 0 1} {y : (F.tripleAt a b ht h0).Generator 1 2}
    {v : (F.tripleAt a b ht h0).Generator 0 2}
    {ψ₀ ψ : (F.tripleAt a b ht h0).TriClass x y v}
    (hψ₀ : IsWFreeTriangle (F.tripleAt a b ht h0).w ψ₀)
    (hψ : IsWFreeTriangle (F.tripleAt a b ht h0).w ψ) {nw nz : ℤ}
    (hw₀ : IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.wPoint ψ₀ nw)
    (hw₁ : IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.wPoint ψ nw)
    (hz₀ : IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.zPoint ψ₀ nz)
    (hz₁ : IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.zPoint ψ nz)
    (hO : ∀ p ∈ F.outsideDiag a b σ k,
      p ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) →
        IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) p ψ₀ 0)
    (hu : Nonempty ((F.tripleAt a b ht h0).ModuliPoints K x y v ψ))
    {p : S} (hp : p ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S)) {m : ℤ}
    (h : IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) p ψ₀ m) :
    IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) p ψ m := by
  obtain ⟨⟨u, hu⟩⟩ := hu
  obtain ⟨f, -, -, hnn, hf⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hfam hψ hu
  obtain ⟨N, hN, hNm⟩ :=
    (F.tripleAt a b ht h0).exists_triangleDomain (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) ψ hψ
  obtain ⟨N₀, hN₀, hN₀m⟩ :=
    (F.tripleAt a b ht h0).exists_triangleDomain (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) ψ₀ hψ₀
  have hoff : ∀ q, q ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) →
      ∀ i, q ∉ circleSet ((F.tripleAt a b ht h0).curve i) :=
    fun q hq i hi => hq (mem_iUnion.2 ⟨i, hi⟩)
  have hval : ∀ q, q ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) →
      f q = N q := fun q hq =>
    (hNm q hq _).1 ((hf q (hoff q hq 0) (hoff q hq 1) (hoff q hq 2) _).2 rfl)
  have hmid : ∀ {s : ℝ}, |s| ≤ 1 / 4 → s ≠ 0 →
      F.band F.μ (F.s₀, s) ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) := fun hs hs0 =>
    F.notMem_curves_iff.2 ⟨F.notMem_lower (hs.trans_lt (by norm_num)), F.notMem_winding a b hs,
      F.notMem_core (hs.trans_lt (by norm_num)) hs0⟩
  have hwc := hmid (s := -(1 / 4)) (by norm_num) (by norm_num)
  have hzc := hmid (s := 1 / 4) (by norm_num) (by norm_num)
  have hφ := F.eq_zero_of_nonneg_outside hσ hk hnull ((F.tripleAt a b ht h0).isMultiPeriodicDomain_sub hN hN₀)
    (sub_eq_zero.2 (((hNm _ hwc nw).1 hw₁).symm.trans ((hN₀m _ hwc nw).1 hw₀)))
    (sub_eq_zero.2 (((hNm _ hzc nz).1 hz₁).symm.trans ((hN₀m _ hzc nz).1 hz₀)))
    fun q hqO hq => by
      have h1 : (0 : ℤ) = N₀ q := (hN₀m q hq 0).1 (hO q hqO hq)
      have h2 := hnn q ⟨⟨trivial, fun h => h.elim (hoff q hq 0) (hoff q hq 1)⟩, hoff q hq 2⟩
      rw [hval q hq] at h2
      simp only [← h1, sub_zero]
      exact h2
  exact (hNm p hp m).2 (((hN₀m p hp m).1 h).trans (sub_eq_zero.1 (hφ p hp)).symm)

end FloerAnalysis.Surgery.WindingFrame

/-
Loops of two pairs of a triple with congruent domains, when the middle family does not separate.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.CLS.PeriodicCorners
import Canon.Lemmas.FloerAnalysis.CLS.Periodic

/-!
# No periodic classes on the middle family alone

A loop of the first pair of a triple of crossing curves whose domain is congruent modulo two, up
to a constant, to that of a loop of the second pair off all curves has one parity on each connected
set off the middle family: near each point of a curve of the first family off the middle one it is
read from the second domain.  Where the parity is constant on all regions the domain is up to a
constant twice a periodic domain and every character is one on it.

## Main results

* `FarFloer.Signs.dvd_sub_of_congruent`: the parity is constant on connected sets.
* `FarFloer.Signs.character_eq_one_of_parity`: a character is one where it is constant on all.
-/

open Set Filter Topology Metric Complex HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.WhitneyPath FloerAnalysis Manifold3

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S}

/-- **The parity is constant.**  A function on the regions of the first two families that is
congruent, off all three, to one on the regions of the last two up to a constant has one parity
on each connected set off the middle family. -/
theorem dvd_sub_of_congruent (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hac : ((⋃ i, range (a i)) ∩ ⋃ i, range (c i)).Finite)
    {F F' : S → ℤ}
    (hF : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, F z = F p)
    (hF' : ∀ p ∈ offCurves (range ∘ b) (range ∘ c), ∀ᶠ z in 𝓝 p, F' z = F' p) {k : ℤ}
    (h : ∀ p ∈ offTriple (range ∘ a) (range ∘ b) (range ∘ c), (2 : ℤ) ∣ F p - F' p - k)
    {P : Set S} (hP : IsPreconnected P) (hPb : P ⊆ (⋃ i, range (b i))ᶜ) {p q : S}
    (hp : p ∈ P ∩ offCurves (range ∘ a) (range ∘ b))
    (hq : q ∈ P ∩ offCurves (range ∘ a) (range ∘ b)) : (2 : ℤ) ∣ F p - F q := by
  set O := offCurves (range ∘ a) (range ∘ b) with hO
  set f : S → ℤ := fun p => F p % 2
  have hf : ∀ p ∈ O, ∀ᶠ z in 𝓝 p, f z = f p := fun p hp => (hF p hp).mono fun z hz => by
    simp [f, hz]
  have hB : IsOpen (⋃ i, range (b i))ᶜ :=
    (isClosed_iUnion_of_finite hb.isClosed_range).isOpen_compl
  have hval : ∀ z ∈ (⋃ i, range (b i))ᶜ,
      ∃ v, (∀ᶠ w in 𝓝 z, w ∈ O → f w = v) ∧ z ∈ closure O := by
    intro z hz
    by_cases hzO : z ∈ O
    · exact ⟨f z, (hf z hzO).mono fun w hw _ => hw, subset_closure hzO⟩
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 ((not_not.1 hzO).resolve_right hz)
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨r, Ψ, hr, -, hΨ, hsub, -, haxis⟩ :=
      exists_straightening_arc one_ne_zero ha ha.contMDiff i θ (hB.mem_nhds hz)
    have htgt : ∀ {w : ℂ}, ‖w‖ < 1 → w ∈ Ψ.target := fun hw =>
      hΨ.target_eq ▸ mem_ball_zero_iff.2 hw
    have hoff : ∀ w ∈ Ψ.source, w ∈ O ↔ (Ψ w).im ≠ 0 := fun w hw => by
      rw [Ne, ← haxis w hw, hO, offCurves, mem_compl_iff, mem_union, not_or]
      exact ⟨fun h => h.1, fun h => ⟨h, hsub hw⟩⟩
    set H : ℝ → Set ℂ := fun s => ball (0 : ℂ) 1 ∩ {w | 0 < s * w.im}
    have hH : ∀ s, IsPreconnected (H s) := fun s =>
      ((convex_ball 0 1).inter
        (convex_halfSpace_gt (s • imCLM).toLinearMap.isLinear 0)).isPreconnected
    have hmaps : ∀ s, MapsTo Ψ.symm (H s) O := fun s w hw => by
      have hwt : w ∈ Ψ.target := hΨ.target_eq ▸ hw.1
      rw [hoff _ (Ψ.map_target hwt), Ψ.right_inv hwt]
      exact fun h => by simpa [h] using hw.2
    have hconst : ∀ s, ∀ w ∈ H s, ∀ w' ∈ H s, f (Ψ.symm w) = f (Ψ.symm w') :=
      fun s w hw w' hw' => eq_of_isPreconnected hf (hH s)
        (Ψ.continuousOn_symm.mono (inter_subset_left.trans hΨ.target_eq.symm.subset)) (hmaps s)
        hw hw'
    -- a point of the axis off the third family
    obtain ⟨u, hu, huC⟩ : ∃ u ∈ Ioo (-1 : ℝ) 1, Ψ.symm (u : ℂ) ∉ ⋃ l, range (c l) := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      refine (Ioo_infinite (show (-1 : ℝ) < 1 by norm_num))
        (Finite.of_finite_image (f := fun u : ℝ => Ψ.symm (u : ℂ))
        (hac.subset (image_subset_iff.2 fun u hu => ?_)) fun u hu u' hu' e => ?_)
      · refine ⟨(haxis _ (Ψ.map_target (htgt ?_))).2 ?_, hall u hu⟩
        · simpa using abs_lt.2 hu
        · rw [Ψ.right_inv (htgt (by simpa using abs_lt.2 hu)), ofReal_im]
      · exact ofReal_injective (Ψ.symm.injOn (htgt (by simpa using abs_lt.2 hu))
          (htgt (by simpa using abs_lt.2 hu')) e)
    have hu' : |u| < 1 := abs_lt.2 hu
    have hut : (u : ℂ) ∈ Ψ.target := htgt (by simpa using hu')
    set y := Ψ.symm (u : ℂ) with hy
    have hyB : y ∉ ⋃ l, range (b l) := hsub (Ψ.map_target hut)
    have hyO : y ∈ offCurves (range ∘ b) (range ∘ c) := fun h => h.elim hyB huC
    have hnear : ∀ᶠ w in 𝓝 y, w ∈ O → f w = (F' y + k) % 2 := by
      filter_upwards [hF' y hyO,
        (isOpen_offCurves hb.isClosed_range hc.isClosed_range).mem_nhds hyO] with w hw hwo hwO
      have := h w ⟨hwO, hwo⟩
      simp only [f]
      omega
    have hside : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ w ∈ H s, f (Ψ.symm w) = (F' y + k) % 2 := by
      intro s hs w hw
      have hg : Tendsto (fun ε : ℝ => (u : ℂ) + (s * ε : ℝ) * I) (𝓝[>] 0) (𝓝 (u : ℂ)) := by
        have : Continuous fun ε : ℝ => (u : ℂ) + (s * ε : ℝ) * I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmem : ∀ᶠ ε : ℝ in 𝓝[>] 0, (u : ℂ) + (s * ε : ℝ) * I ∈ H s := by
        filter_upwards [hg.eventually_mem ((isOpen_ball (x := (0 : ℂ)) (ε := 1)).mem_nhds
          (show (u : ℂ) ∈ ball 0 1 by simpa using hu')), self_mem_nhdsWithin] with ε hε hε0
        refine ⟨hε, ?_⟩
        rcases hs with rfl | rfl <;> simpa using hε0
      obtain ⟨ε, hεH, hε⟩ :=
        (hmem.and (((Ψ.continuousAt_symm hut).tendsto.comp hg).eventually hnear)).exists
      rw [hconst s w hw _ hεH]
      exact hε (hmaps s hεH)
    refine ⟨(F' y + k) % 2, ?_, ?_⟩
    · filter_upwards [Ψ.open_source.mem_nhds hΨ.mem_source] with w hw hwO
      have hwt : Ψ w ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hw
      rw [← Ψ.left_inv hw]
      rcases lt_or_gt_of_ne ((hoff w hw).1 hwO) with hneg | hpos
      · exact hside (-1) (Or.inr rfl) _ ⟨hwt, by simpa using hneg⟩
      · exact hside 1 (Or.inl rfl) _ ⟨hwt, by simpa using hpos⟩
    · have h0 : (0 : ℂ) ∈ Ψ.target := htgt (by simp)
      have hg : Tendsto (fun ε : ℝ => (ε : ℂ) * I) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
        have : Continuous fun ε : ℝ => (ε : ℂ) * I := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have hlim := (Ψ.continuousAt_symm h0).tendsto.comp hg
      rw [show Ψ.symm 0 = a i (Circle.exp θ) by
        rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]] at hlim
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
      exact hmaps 1 ⟨mem_ball_zero_iff.2 (by simpa [abs_of_pos hε.1] using hε.2),
        by simpa using hε.1⟩
  choose! v hv using hval
  have hvc : ContinuousOn v (⋃ i, range (b i))ᶜ := fun z hz => by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [nhdsWithin_le_nhds (hv z hz).1.eventually_nhds, self_mem_nhdsWithin]
      with w hw hwB
    obtain ⟨q, hq, hqO⟩ := mem_closure_iff_nhds.1 (hv w hwB).2 _ (inter_mem hw (hv w hwB).1)
    exact (hq.2 hqO).symm.trans (hq.1 hqO)
  have h1 : f p = f q := by
    rw [(hv p (hPb hp.1)).1.self_of_nhds hp.2, (hv q (hPb hq.1)).1.self_of_nhds hq.2]
    exact hP.constant (hvc.mono hPb) hp.1 hq.1
  simp only [f] at h1
  omega

variable [Nonempty S]

/-- **A character is one on a loop whose domain has constant parity**, if it is one on constant
domains and half an even domain of a loop is that of a loop up to a constant. -/
theorem character_eq_one_of_parity {A B : Fin d → Set S}
    {χ : ∀ ⦃x y : ↥(torus A ∩ torus B)⦄,
      WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y → ℤˣ}
    (hχ : ∀ ⦃x y z : ↥(torus A ∩ torus B)⦄
      (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus A) (torus B) (y : SymmetricProductSpace S d) z),
      χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    (x : ↥(torus A ∩ torus B))
    (hconst : ∀ (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) x)
      (F : S → ℤ) (k : ℤ), IsDomain A B φ F → (∀ p ∈ offCurves A B, F p = k) →
      χ (x := x) (y := x) φ = 1)
    {φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) x} {F : S → ℤ}
    (hreal : ∀ (H : S → ℤ) (e : ℤ), IsDomain A B φ (fun p => 2 * H p + e) →
      ∃ (η : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) x) (k : ℤ),
        IsDomain A B η fun p => H p + k)
    (hF : IsDomain A B φ F) {e : ℤ} (he : ∀ p ∈ offCurves A B, (2 : ℤ) ∣ F p - e) :
    χ (x := x) (y := x) φ = 1 := by
  classical
  set H : S → ℤ := fun p => (F p - e) / 2
  have hH : ∀ p ∈ offCurves A B, F p = 2 * H p + e := fun p hp => by
    have := he p hp
    simp only [H]
    omega
  obtain ⟨η, k, hη⟩ := hreal H e (hF.congr hH)
  obtain ⟨ψ, hψe, hψ⟩ := exists_inverse x.2 x.2 φ
  have h1 : χ (x := x) (y := x) φ * χ (x := x) (y := x) ψ = 1 := by
    rw [← hχ, hψe]
    exact character_refl hχ x
  have h2 := hconst (juxtapose (juxtapose η η) ψ) _ (2 * k - e)
    (isDomain_juxtapose x.2 x.2 x.2 (isDomain_juxtapose x.2 x.2 x.2 hη hη) (hψ F hF))
    fun p hp => by
      simp only [Pi.add_apply, Pi.neg_apply, hH p hp]
      ring
  rw [hχ, hχ, Int.units_mul_self, one_mul] at h2
  rwa [h2, mul_one] at h1

end FarFloer.Signs

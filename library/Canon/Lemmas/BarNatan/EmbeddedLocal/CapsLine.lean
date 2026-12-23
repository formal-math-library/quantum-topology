/-
Windows in which two neighbouring sheets of a surface are two caps.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineWindow
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CapsWindow

/-!
# Neighbouring sheets as caps

Two sheets of a surface between which a line runs without meeting the surface are the two caps of a
cut neck in a suitable window.  Both caps may be on one component: every point of a surface is on
the side of a bowl in suitable coordinates.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_capsWindow_of_planes`: neighbouring sheets of a line window.
* `RefinedNotions.EmbeddedLocal.exists_capsWindow_self`: two caps on the component of a point.
-/

open Set Function Metric FurtherNotions FurtherNotions.AnnularCobordism ComparisonTheorems.WehrliEmbedded
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)}

/-- **Neighbouring planes as caps.** -/
theorem exists_capsWindow_of_planes {f : ℂ × ℝ → ℂ × ℝ} {m i : ℕ} (hf : IsWindow Ω f)
    (hU : f ⁻¹' U = planes (m + 1)) (hi : i < m) :
    ∃ e, IsWindow Ω e ∧ e ⁻¹' U = caps ∧
      (∃ p ∈ caps, 0 < p.2 ∧ e p = f ((i + 2 : ℝ), 0)) ∧
      ∃ p ∈ caps, p.2 < 0 ∧ e p = f ((i + 1 : ℝ), 0) := by
  obtain ⟨F, F', hF, hF', hFF, hFF', hcaps⟩ := exists_caps_diffeo
  obtain ⟨j, hj, hji, hjd, hjr, hj1⟩ := exists_embedding_ball (1 / 2 : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  have hj0 : j 0 = 0 := hj1 0 (by norm_num [Real.dist_eq])
  have hj1 : j 1 = 1 := hj1 1 (by norm_num [Real.dist_eq])
  have hjr : ∀ t, j t ∈ Ioo (-1 : ℝ) 2 := fun t => by
    have := mem_ball.1 (hjr (mem_range_self t))
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  -- the planes become horizontal
  let L : ℂ × ℝ → ℂ × ℝ := fun q => ((i + 1 + q.2 : ℝ) + q.1.re * Complex.I, q.1.im)
  let L' : ℂ × ℝ → ℂ × ℝ := fun q => (q.1.im + q.2 * Complex.I, q.1.re - (i + 1))
  have hr := fun (n : WithTop ℕ∞) => Complex.ofRealCLM.contDiff (n := n)
  have hre := fun (n : WithTop ℕ∞) => Complex.reCLM.contDiff (n := n)
  have him := fun (n : WithTop ℕ∞) => Complex.imCLM.contDiff (n := n)
  have hL : ContDiff ℝ ∞ L := (((hr _).comp (contDiff_const.add contDiff_snd)).add
    (((hr _).comp ((hre _).comp contDiff_fst)).mul contDiff_const)).prodMk
      ((him _).comp contDiff_fst)
  have hL' : ContDiff ℝ ∞ L' := (((hr _).comp ((him _).comp contDiff_fst)).add
    (((hr _).comp contDiff_snd).mul contDiff_const)).prodMk
      (((hre _).comp contDiff_fst).sub contDiff_const)
  have hp := isWindow_prodMap (U := univ) (J := univ) contDiff_id hj injective_id hji
    (fun z => by rw [fderiv_id]; exact bijective_id) hjd (subset_univ _) (subset_univ _)
  rw [univ_prod_univ] at hp
  have hw := ((hf.comp_of_inverse hL hL' (fun q => by ext <;> simp [L, L'])
    fun q => by ext <;> simp [L, L']).precomp hp).comp_of_inverse hF hF' hFF hFF'
  have hmem : ∀ t : ℝ, (∃ k : Fin (m + 1), i + 1 + j t = (k : ℝ) + 1) ↔ t = 0 ∨ t = 1 := fun t => by
    constructor
    · rintro ⟨k, hk⟩
      have h1 := hjr t
      have h2 : (i : ℤ) - 1 < k := by
        have : (i : ℝ) - 1 < k := by linarith [h1.1]
        exact_mod_cast this
      have h3 : (k : ℤ) < i + 2 := by
        have : (k : ℝ) < i + 2 := by linarith [h1.2]
        exact_mod_cast this
      rw [← hji.eq_iff (b := 0), ← hji.eq_iff (b := 1), hj0, hj1]
      obtain h4 | h4 : (k : ℕ) = i ∨ (k : ℕ) = i + 1 := by omega
      · exact Or.inl (by rw [h4] at hk; linarith)
      · exact Or.inr (by rw [h4] at hk; push_cast at hk; linarith)
    · rintro (rfl | rfl)
      · exact ⟨⟨i, by omega⟩, by rw [hj0, add_zero]⟩
      · exact ⟨⟨i + 1, by omega⟩, by rw [hj1]; push_cast; ring⟩
  refine ⟨_, hw, ?_, ⟨F' (0, 1), ?_⟩, F' (0, 0), ?_⟩
  · ext q
    have h1 : f (L (Prod.map id j (F q))) ∈ U ↔ L (Prod.map id j (F q)) ∈ planes (m + 1) :=
      Set.ext_iff.1 hU _
    have h2 : L (Prod.map id j (F q)) ∈ planes (m + 1) ↔ (F q).2 = 0 ∨ (F q).2 = 1 := by
      rw [← hmem]
      simp [planes, L]
    rw [mem_preimage, comp_apply, comp_apply, comp_apply, h1, h2, (hcaps q).1, (hcaps q).2, or_comm]
    exact (Set.ext_iff.1 caps_eq_union q).symm
  · have h : F (F' (0, 1)) = (0, 1) := hFF' _
    obtain ⟨h1, h2⟩ := (hcaps (F' (0, 1))).2.1 (by rw [h])
    refine ⟨h1, h2, congrArg f ?_⟩
    rw [h, Prod.map_apply, hj1]
    refine Prod.ext ?_ rfl
    simp only [L]
    push_cast
    simp
    ring
  · have h : F (F' (0, 0)) = (0, 0) := hFF' _
    obtain ⟨h1, h2⟩ := (hcaps (F' (0, 0))).1.1 (by rw [h])
    refine ⟨h1, h2, congrArg f ?_⟩
    rw [h, Prod.map_apply, hj0]
    refine Prod.ext ?_ rfl
    simp [L]

/-- **Two caps on one component.**  Near each of its points a smooth surface is a bowl in suitable
coordinates, and a line through the bowl meets it twice. -/
theorem exists_capsWindow_self (hΩ : IsOpen Ω) {p : ℂ × ℝ} (hs : IsSurfaceAt U p) (hp : p ∈ U)
    (hpΩ : p ∈ Ω) :
    ∃ e, IsWindow Ω e ∧ e ⁻¹' U = caps ∧ ∀ q ∈ caps, e q ∈ connectedComponentIn U p := by
  obtain ⟨e₀, he₀, rfl, hU⟩ := exists_planeWindow hs hp hΩ hpΩ
  have hn : ContDiff ℝ ∞ fun q : ℂ × ℝ => ‖q.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
  let ψ : ℂ × ℝ → ℂ × ℝ := fun q => (q.1, 1 + q.2 - ‖q.1‖ ^ 2)
  have hψ : ContDiff ℝ ∞ fun q : ℂ × ℝ => 1 + q.2 - ‖q.1‖ ^ 2 :=
    (contDiff_const.add contDiff_snd).sub hn
  have he₁ : IsWindow Ω (e₀ ∘ ψ) := he₀.comp_of_inverse (g := fun q => (q.1, q.2 + ‖q.1‖ ^ 2 - 1))
    (contDiff_fst.prodMk hψ) (contDiff_fst.prodMk ((contDiff_snd.add hn).sub contDiff_const))
    (fun q => Prod.ext rfl (by simp [ψ])) fun q => Prod.ext rfl (by simp [ψ])
  have hMe : ∀ q, q ∈ e₀ ∘ ψ ⁻¹' U ↔ 1 + q.2 - ‖q.1‖ ^ 2 = 0 := fun q => hU _
  set M := e₀ ∘ ψ ⁻¹' U
  have hMc : IsClosed M := by
    rw [show M = {q | 1 + q.2 - ‖q.1‖ ^ 2 = 0} from Set.ext hMe]
    exact isClosed_eq hψ.continuous continuous_const
  have hd : ∀ q : ℂ × ℝ, HasFDerivAt (fun q : ℂ × ℝ => 1 + q.2 - ‖q.1‖ ^ 2) _ q := fun q =>
    (hasFDerivAt_snd.const_add 1).sub
      ((hasStrictFDerivAt_norm_sq q.1).hasFDerivAt.comp q hasFDerivAt_fst)
  have hid : IsWindow univ (id : ℂ × ℝ → ℂ × ℝ) := ⟨contDiff_id, injective_id, fun q => by
    rw [fderiv_id]
    exact bijective_id, subset_univ _⟩
  obtain ⟨m, f, hf, hfM, φ, hφ, h1, h2, -⟩ := exists_lineWindow (U := M) (a := -1) (c := 1) hid
    isOpen_univ (isOpen_univ.sdiff hMc) (by norm_num) (fun _ _ => mem_univ _) (fun x _ hx => by
      refine ⟨univ, _, isOpen_univ, mem_univ _, hψ.contDiffOn, fun q _ => hMe q, ?_⟩
      have h1 := (hMe _).1 hx
      rw [(hd _).fderiv, fderiv_id]
      simp only [id, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
      have h2 : x ≠ 0 := by
        rintro rfl
        norm_num at h1
      simpa using h2) ((hMe _).2 (by simp)) ((hMe _).2 (by simp))
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_add, h1] at h2
    norm_num at h2
  obtain ⟨e, he, heM, -, -⟩ := exists_capsWindow_of_planes hf hfM hm
  refine ⟨e₀ ∘ ψ ∘ e, he₁.precomp he, heM, fun q hq => ?_⟩
  have hc : Continuous fun z : ℂ => e₀ (ψ (z, ‖z‖ ^ 2 - 1)) :=
    he₁.contDiff.continuous.comp (by fun_prop)
  refine (isPreconnected_range hc).subset_connectedComponentIn ⟨0, ?_⟩
    (range_subset_iff.2 fun z => (hMe (z, _)).2 (by ring)) ⟨(e q).1, ?_⟩
  · simp [ψ, Prod.mk_zero_zero]
  · have h3 := (hMe _).1 (heM.symm.subset hq)
    exact congrArg (fun t => e₀ (ψ ((e q).1, t))) (by linarith)

end RefinedNotions.EmbeddedLocal

end

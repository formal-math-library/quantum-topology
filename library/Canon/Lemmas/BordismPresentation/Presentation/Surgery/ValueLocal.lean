/-
Local constancy of the values of Morse functions.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.SlabStable
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueTransport
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueBand

/-!
# Values are locally constant

In a family of functions adapted to common collars the members near one with a value have the
same value.  At a cut the nearby members are first made equal to the given one near the level,
so that the two parts stay; this changes them only in a band without critical points.

## Main results

* `BordismPresentation.Surgery.Rules.HasValue.eventually`: values are locally constant.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function CategoryTheory BordismB

noncomputable section

namespace BordismPresentation

section Family

variable {m : ℕ} {L M : ClosedOrientedManifold m} {W : BordismB L M}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  {K : P → W.carrier → ℝ} {e₀ : P} {a b : ℝ}

/-- The critical values of the nearby members are close to those of a Morse member, and distinct
if those are. -/
theorem IsMorseFunctionOn.eventually_criticalValues (h : IsMorseFunctionOn W (K e₀) a b)
    (hK : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (m + 1))) 𝓘(ℝ, ℝ) ∞ fun q : P × W.carrier => K q.1 q.2)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ e in 𝓝 e₀,
      (∀ q : EuclideanHalfSpace 1 × L.carrier, q.1.1 0 < ε →
        K e (W.inCollar q) = a + q.1.1 0) ∧
      ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
        K e (W.outCollar q) = b - q.1.1 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝 e₀, IsMorseFunctionOn W (K e) a b ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (K e) x →
        ∃ p, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (K e₀) p ∧ |K e x - K e₀ p| < δ) ∧
      ({x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (K e₀) x}.Nonempty →
        {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (K e) x}.Nonempty) ∧
      (InjOn (K e₀) {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (K e₀) x} →
        InjOn (K e) {x | Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (K e) x}) := by
  obtain ⟨S, c, hS, hc, hev⟩ := h.exists_criticalPoints_family hK hcol
  have hKc : Continuous fun q : P × W.carrier => K q.1 q.2 := hK.continuous
  have hcv : ∀ p ∈ S, Tendsto (fun e => K e (c p e)) (𝓝 e₀) (𝓝 (K e₀ p)) := fun p hp => by
    obtain ⟨h0, hcc⟩ := hc p hp
    have h1 : ContinuousAt (fun e => K e (c p e)) e₀ :=
      ContinuousAt.comp (g := fun q : P × W.carrier => K q.1 q.2) hKc.continuousAt
        (continuousAt_id.prodMk hcc.self_of_nhds)
    simpa [h0] using h1.tendsto
  have hnear : ∀ᶠ e in 𝓝 e₀, ∀ p ∈ S, |K e (c p e) - K e₀ p| < δ :=
    S.eventually_all.2 fun p hp => (Metric.tendsto_nhds.1 (hcv p hp)) δ hδ
  have hne : ∀ᶠ e in 𝓝 e₀, ∀ p ∈ S, ∀ q ∈ S, K e₀ p ≠ K e₀ q → K e (c p e) ≠ K e (c q e) :=
    S.eventually_all.2 fun p hp => S.eventually_all.2 fun q hq =>
      eventually_imp_distrib_left.2 fun hpq =>
        ((hcv p hp).prodMk_nhds (hcv q hq)).eventually
          ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hpq)
  filter_upwards [hev, hnear, hne] with e he hen hene
  refine ⟨he.1, fun x hx => ?_, fun ⟨p, hp⟩ => ⟨c p e, (he.2.1 _).2 ⟨p, (hS p).2 hp, rfl⟩⟩,
    fun hinj x hx y hy hxy => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (he.2.1 x).1 hx
    exact ⟨p, (hS p).1 hp, hen p hp⟩
  · obtain ⟨p, hp, rfl⟩ := (he.2.1 x).1 hx
    obtain ⟨q, hq, rfl⟩ := (he.2.1 y).1 hy
    by_cases hpq : p = q
    · rw [hpq]
    · exact absurd hxy (hene p hp q hq fun e' => hpq (hinj ((hS p).1 hp) ((hS q).1 hq) e'))

/-- An open set which contains an end of a part contains a collar of it. -/
theorem exists_inCollar_mem {A B : ClosedOrientedManifold m} {V : BordismB A B}
    {j : V.carrier → W.carrier} (hj : Continuous j) {O : Set W.carrier} (hO : IsOpen O)
    (h : ∀ x, j (V.inEnd x) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : EuclideanHalfSpace 1 × A.carrier, q.1.1 0 < δ →
      j (V.inCollar q) ∈ O :=
  Manifold.exists_forall_halfLineCoord_lt_mem (O := (fun q => j (V.inCollar q)) ⁻¹' O)
    (hO.preimage (hj.comp V.isLocalDiffeomorph_inCollar.contMDiff.continuous)) h

/-- An open set which contains the other end of a part contains a collar of it. -/
theorem exists_outCollar_mem {A B : ClosedOrientedManifold m} {V : BordismB A B}
    {j : V.carrier → W.carrier} (hj : Continuous j) {O : Set W.carrier} (hO : IsOpen O)
    (h : ∀ y, j (V.outEnd y) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : EuclideanHalfSpace 1 × B.carrier, q.1.1 0 < δ →
      j (V.outCollar q) ∈ O :=
  Manifold.exists_forall_halfLineCoord_lt_mem (O := (fun q => j (V.outCollar q)) ⁻¹' O)
    (hO.preimage (hj.comp V.isLocalDiffeomorph_outCollar.contMDiff.continuous)) h

omit [NormedSpace ℝ P] [CompleteSpace P] in
/-- A family which near the two levels of a part is constant is adapted to common collars of the
part. -/
theorem IsPart.exists_collar_family {A B : ClosedOrientedManifold m} {V : BordismB A B}
    {j : V.carrier → W.carrier} {f : W.carrier → ℝ} {c d : ℝ} (hP : IsPart W f c d V j)
    {O : Set W.carrier} (hO : IsOpen O) (hcd : ∀ x, f x = c ∨ f x = d → x ∈ O)
    (hev : ∀ᶠ e in 𝓝 e₀, ∀ x ∈ O, K e x = f x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ e in 𝓝 e₀,
      (∀ q : EuclideanHalfSpace 1 × A.carrier, q.1.1 0 < ε →
        K e (j (V.inCollar q)) = c + q.1.1 0) ∧
      ∀ q : EuclideanHalfSpace 1 × B.carrier, q.1.1 0 < ε →
        K e (j (V.outCollar q)) = d - q.1.1 0 := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hP.inCollar
  obtain ⟨ε₂, hε₂, h₂⟩ := hP.outCollar
  obtain ⟨δ₁, hδ₁, g₁⟩ := exists_inCollar_mem hP.contMDiff.continuous hO
    fun x => hcd _ (Or.inl (hP.apply_inEnd x))
  obtain ⟨δ₂, hδ₂, g₂⟩ := exists_outCollar_mem hP.contMDiff.continuous hO
    fun y => hcd _ (Or.inr (hP.apply_outEnd y))
  refine ⟨min (min ε₁ δ₁) (min ε₂ δ₂), by positivity, hev.mono fun e he =>
    ⟨fun q hq => ?_, fun q hq => ?_⟩⟩
  · have hq' := hq.trans_le (min_le_left _ _)
    rw [he _ (g₁ q (hq'.trans_le (min_le_right _ _))), h₁ q (hq'.trans_le (min_le_left _ _))]
  · have hq' := hq.trans_le (min_le_right _ _)
    rw [he _ (g₂ q (hq'.trans_le (min_le_right _ _))), h₂ q (hq'.trans_le (min_le_left _ _))]

end Family

namespace Surgery.Rules

universe v u

variable {D : Type u} [Category.{v} D] {R : Rules D} {L M : ClosedOrientedManifold 2}
  {W : BordismB L M} {f : W.carrier → ℝ} {a b : ℝ} {v : R.obj L ⟶ R.obj M}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

/-- **Values are locally constant**: in a family adapted to common collars the members near one
with a value have that value. -/
theorem HasValue.eventually {K : P → W.carrier → ℝ} {e₀ : P}
    (hv : R.HasValue W (K e₀) a b v)
    (hK : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞ fun q : P × W.carrier => K q.1 q.2)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ e in 𝓝 e₀,
      (∀ q : EuclideanHalfSpace 1 × L.carrier, q.1.1 0 < ε →
        K e (W.inCollar q) = a + q.1.1 0) ∧
      ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
        K e (W.outCollar q) = b - q.1.1 0) :
    ∀ᶠ e in 𝓝 e₀, R.HasValue W (K e) a b v := by
  generalize hf : K e₀ = f at hv
  induction hv with
  | @regular L M W f a b h hC hx =>
    subst hf
    exact (h.eventually_criticalPoints_eq_empty hK hcol hC).mono fun e he =>
      .regular he.1 he.2 hx
  | @single L M W f a b h p hC P₀ hP =>
    subst hf
    filter_upwards [hP.eventually hK hcol h hC] with e ⟨he, q, hq, hPq⟩
    exact .single he hq hPq
  | @cut L L' M W f a c b h W₁ W₂ j₁ j₂ hcut hne₁ hne₂ v₁ v₂ h₁ h₂ ih₁ ih₂ =>
    subst hf
    set f := K e₀ with hfdef
    obtain ⟨hac, hcb⟩ : a < c ∧ c < b := ⟨hcut.isPart_left.lt, hcut.isPart_right.lt⟩
    have hinj : InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} :=
      (HasValue.cut h hcut hne₁ hne₂ h₁ h₂).injOn
    -- the width of the band
    obtain ⟨δ, hδ, hδa, hδb, hδC⟩ : ∃ δ > 0, a < c - 4 * δ ∧ c + 4 * δ < b ∧
        ∀ p, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f p → 4 * δ < |f p - c| := by
      have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), a < c - 4 * δ ∧ c + 4 * δ < b ∧
          ∀ p ∈ {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x}, 4 * δ < |f p - c| := by
        refine Eventually.and ?_ (Eventually.and ?_ (h.finite_criticalPoints.eventually_all.2
          fun p hp => ?_))
        · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.tendsto
            |>.eventually_const_lt (by simpa using hac)
        · exact (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto
            |>.eventually_lt_const (by simpa using hcb)
        · exact (continuous_const.mul continuous_id).continuousAt.tendsto.eventually_lt_const
            (by simpa using sub_ne_zero.2 (hcut.apply_ne h hp))
      obtain ⟨δ, hδ, hδpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      exact ⟨δ, hδpos, hδ.1, hδ.2.1, hδ.2.2⟩
    let ψ : ContDiffBump c := ⟨δ, 2 * δ, hδ, by linarith⟩
    set K' : P → W.carrier → ℝ := fun e x => K e x + ψ (f x) * (f x - K e x) with hK'def
    have hK'0 : K' e₀ = f := funext fun x => by simp [K', f]
    have hfs : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞
        fun q : P × W.carrier => f q.2 := h.contMDiff.comp contMDiff_snd
    have hK' : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞
        fun q : P × W.carrier => K' q.1 q.2 :=
      hK.add ((ψ.contDiff.contMDiff.comp hfs).mul (hfs.sub hK))
    obtain ⟨ε₀, hε₀, hcolev⟩ := hcol
    have hcol₀ := hcolev.self_of_nhds
    -- the open set where the new family is constant
    set O := W.collarNhd ε₀ ∪ f ⁻¹' Ioo (c - δ) (c + δ) with hOdef
    have hO : IsOpen O := (W.isOpen_collarNhd ε₀).union
      (isOpen_Ioo.preimage h.contMDiff.continuous)
    have hband : ∀ e x, f x ∈ Ioo (c - δ) (c + δ) → K' e x = f x := fun e x hx => by
      simp only [K']
      rw [ψ.one_of_mem_closedBall (mem_closedBall.2 (abs_le.2
        ⟨by linarith [hx.1], by linarith [hx.2]⟩))]
      ring
    have hOeq : ∀ᶠ e in 𝓝 e₀, ∀ x ∈ O, K' e x = f x := by
      filter_upwards [hcolev] with e he x hx
      rcases hx with (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | hx
      · simp only [K', f, he.1 q hq, hcol₀.1 q hq, sub_self, mul_zero, add_zero]
      · simp only [K', f, he.2 q hq, hcol₀.2 q hq, sub_self, mul_zero, add_zero]
      · exact hband e x hx
    have hclose : ∀ᶠ e in 𝓝 e₀, ∀ x, |K e x - f x| < δ / 2 := by
      have hu := isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun e x => |K e x - f x| < δ / 2) (x₀ := e₀) fun x _ =>
          ((hK.continuous.sub hfs.continuous).abs.continuousAt.tendsto
            (x := (e₀, x))).eventually_lt_const (by simp [f, hδ])
      exact hu.mono fun e he x => he x (mem_univ x)
    have hψ01 : ∀ e x, |K' e x - f x| ≤ |K e x - f x| := fun e x => by
      have h1 : K' e x - f x = (1 - ψ (f x)) * (K e x - f x) := by
        simp only [K']
        ring
      rw [h1, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.2 ⟨by linarith [ψ.le_one (x := f x)], by linarith [ψ.nonneg (x := f x)]⟩)
    have hK'col : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ e in 𝓝 e₀,
        (∀ q : EuclideanHalfSpace 1 × L.carrier, q.1.1 0 < ε →
          K' e (W.inCollar q) = a + q.1.1 0) ∧
        ∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε →
          K' e (W.outCollar q) = b - q.1.1 0 :=
      ⟨ε₀, hε₀, hOeq.mono fun e he =>
        ⟨fun q hq => (he _ (Or.inl (Or.inl ⟨q, hq, rfl⟩))).trans (hcol₀.1 q hq),
          fun q hq => (he _ (Or.inl (Or.inr ⟨q, hq, rfl⟩))).trans (hcol₀.2 q hq)⟩⟩
    have hlev : ∀ x, f x = a ∨ f x = c ∨ f x = b → x ∈ O := fun x hx => by
      by_cases hb : x ∈ (𝓡∂ (2 + 1)).boundary W.carrier
      · exact Or.inl (W.boundary_subset_collarNhd hε₀ hb)
      · obtain ⟨h3, h4⟩ := h.mem_Ioo x hb
        rcases hx with h5 | h5 | h5
        · exact absurd h5 h3.ne'
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact absurd h5 h4.ne
    -- the values of the two parts
    have hW₁ : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞
        fun q : P × W₁.carrier => (K' q.1 ∘ j₁) q.2 :=
      hK'.comp (contMDiff_fst.prodMk (hcut.isPart_left.contMDiff.comp contMDiff_snd))
    have hW₂ : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ (2 + 1))) 𝓘(ℝ, ℝ) ∞
        fun q : P × W₂.carrier => (K' q.1 ∘ j₂) q.2 :=
      hK'.comp (contMDiff_fst.prodMk (hcut.isPart_right.contMDiff.comp contMDiff_snd))
    have hcol₁ := hcut.isPart_left.exists_collar_family hO
      (fun x hx => hlev x (hx.imp_right Or.inl)) hOeq
    have hcol₂ := hcut.isPart_right.exists_collar_family hO
      (fun x hx => hlev x (Or.inr hx)) hOeq
    have hv₁ := ih₁ (K := fun e => K' e ∘ j₁) hW₁ hcol₁ (by rw [hK'0])
    have hv₂ := ih₂ (K := fun e => K' e ∘ j₂) hW₂ hcol₂ (by rw [hK'0])
    have hm₁ := IsMorseFunctionOn.eventually_criticalValues (K := fun e => K' e ∘ j₁) (e₀ := e₀)
      (by rw [hK'0]; exact (hcut.isPart_left.isMorseFunctionOn h).1) hW₁ hcol₁ hδ
    have hm₂ := IsMorseFunctionOn.eventually_criticalValues (K := fun e => K' e ∘ j₂) (e₀ := e₀)
      (by rw [hK'0]; exact (hcut.isPart_right.isMorseFunctionOn h).1) hW₂ hcol₂ hδ
    filter_upwards [hv₁, hv₂, hm₁, hm₂, hclose, hOeq,
      h.eventually_criticalValues hK ⟨ε₀, hε₀, hcolev⟩ hδ,
      IsMorseFunctionOn.eventually_criticalValues (K := K') (e₀ := e₀) (hK'0.symm ▸ h) hK'
        hK'col hδ] with e he₁ he₂ hem₁ hem₂ hec heO heK heK'
    rw [hK'0] at heK'
    obtain ⟨hg, hgC, -, -⟩ := heK'
    obtain ⟨hg', hg'C, -, hg'inj⟩ := heK
    have hsign : ∀ x, (f x < c → K' e x < c) ∧ (c < f x → c < K' e x) := fun x => by
      by_cases hb : f x ∈ Ioo (c - δ) (c + δ)
      · rw [hband e x hb]
        exact ⟨id, id⟩
      · have h1 := abs_lt.1 ((hψ01 e x).trans_lt (hec x))
        simp only [mem_Ioo, not_and_or, not_lt] at hb
        constructor <;> intro h2 <;> rcases hb with h3 | h3 <;> linarith
    have hgc : ∀ x, f x = c → K' e x = c := fun x hx => by
      rw [hband e x (by rw [hx]; exact ⟨by linarith, by linarith⟩), hx]
    have hend : ∀ x, f x = a ∨ f x = c ∨ f x = b → K' e =ᶠ[𝓝 x] f := fun x hx =>
      Filter.mem_of_superset (hO.mem_nhds (hlev x hx)) heO
    have hnb : ∀ x, f x ≠ a → f x ≠ b → x ∉ (𝓡∂ (2 + 1)).boundary W.carrier := fun x h1 h2 hb =>
      ((h.isPart_id.mem_boundary_iff x).1 hb).elim h1 h2
    have hp₁ : IsPart W (K' e) a c W₁ j₁ := by
      refine hcut.isPart_left.congr (Set.ext fun x => ?_) (fun x hx => ?_)
        (fun x hx => hend x (hx.imp_right Or.inl))
      · refine ⟨fun hx => ⟨(h.apply_mem_Icc x).1, le_of_not_gt fun h1 =>
          ((hsign x).2 h1).not_ge hx.2⟩, fun hx => ⟨(hg.apply_mem_Icc x).1, ?_⟩⟩
        rcases hx.2.lt_or_eq with h1 | h1
        · exact ((hsign x).1 h1).le
        · exact (hgc x h1).le
      · exact ⟨(hg.mem_Ioo x (hnb x hx.1.ne' (hx.2.trans hcb).ne)).1, (hsign x).1 hx.2⟩
    have hp₂ : IsPart W (K' e) c b W₂ j₂ := by
      refine hcut.isPart_right.congr (Set.ext fun x => ?_) (fun x hx => ?_)
        (fun x hx => hend x (Or.inr hx))
      · refine ⟨fun hx => ⟨le_of_not_gt fun h1 => ((hsign x).1 h1).not_ge hx.1,
          (h.apply_mem_Icc x).2⟩, fun hx => ⟨?_, (hg.apply_mem_Icc x).2⟩⟩
        rcases hx.1.lt_or_eq with h1 | h1
        · exact ((hsign x).2 h1).le
        · exact (hgc x h1.symm).ge
      · exact ⟨(hsign x).2 hx.1, (hg.mem_Ioo x (hnb x (hac.trans hx.1).ne' hx.2.ne)).2⟩
    have hval : R.HasValue W (K' e) a b (v₁ ≫ v₂) :=
      .cut hg ⟨hp₁, hp₂, hcut.apply_inEnd, hcut.apply_outEnd, hcut.seam, hcut.mk_comp_mk⟩
        (hem₁.2.2.1 (by rw [hK'0]; exact hne₁)) (hem₂.2.2.1 (by rw [hK'0]; exact hne₂)) he₁ he₂
    have hfree : ∀ g : W.carrier → ℝ, (∀ x, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x →
        ∃ p, Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f p ∧ |g x - f p| < δ) →
        ∀ x, g x ∈ Icc (c - 3 * δ) (c + 3 * δ) →
          ¬ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x := fun g hgp x hx hxc => by
      obtain ⟨p, hp, hpx⟩ := hgp x hxc
      have h1 := hδC p hp
      have h2 := abs_lt.1 hpx
      rcases lt_abs.1 h1 with h3 | h3 <;> linarith [hx.1, hx.2]
    refine hval.band hg hg' (α := c - 3 * δ) (β := c + 3 * δ) (by linarith) (by linarith)
      (by linarith) (fun x hx => ?_)
      (fun x hx => hfree _ hgC x (by rw [hx]; constructor <;> linarith))
      (fun x hx => hfree _ hgC x (by rw [hx]; constructor <;> linarith))
      (fun A B V j hV hV' w w' hw hw' => ?_) (hg'inj hinj)
    · have h1 := abs_lt.1 (hec x)
      have h2 := abs_lt.1 ((hψ01 e x).trans_lt (hec x))
      have hfar : f x < c - 2 * δ ∨ c + 2 * δ < f x := by
        simp only [mem_Ioo, not_and_or, not_lt] at hx
        rcases hx with (h3 | h3) | (h3 | h3)
        · left; linarith
        · right; linarith
        · left; linarith
        · right; linarith
      have hopen : IsOpen {y | f y < c - 2 * δ ∨ c + 2 * δ < f y} :=
        (isOpen_lt h.contMDiff.continuous continuous_const).union
          (isOpen_lt continuous_const h.contMDiff.continuous)
      refine Filter.mem_of_superset (hopen.mem_nhds hfar) fun y hy => ?_
      show K e y = K e y + ψ (f y) * (f y - K e y)
      rw [ψ.zero_of_le_dist (show 2 * δ ≤ dist (f y) c from le_abs.2 (hy.imp
        (fun h => by linarith) (fun h => by linarith)).symm), zero_mul, add_zero]
    · have hC : ∀ g : W.carrier → ℝ, IsMorseFunctionOn W g a b → (∀ x, g x ∈
          Icc (c - 3 * δ) (c + 3 * δ) → ¬ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x) →
          IsPart W g (c - 3 * δ) (c + 3 * δ) V j →
          {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (g ∘ j) x} = ∅ := fun g hgm hgf hgp =>
        eq_empty_iff_forall_notMem.2 fun x hx => hgf _ (hgp.apply_mem_Icc x)
          ((hgp.isMorseFunctionOn hgm).2.le hx :)
      have hC₁ := hC _ hg (hfree _ hgC) hV
      obtain ⟨hx₁, rfl⟩ := hw.eq_map hC₁
      obtain ⟨hx₂, rfl⟩ := hw'.eq_map (hC _ hg' (hfree _ hg'C) hV')
      rfl

end Surgery.Rules

end BordismPresentation

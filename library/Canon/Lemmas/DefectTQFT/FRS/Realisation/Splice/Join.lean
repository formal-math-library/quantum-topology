/-
Framed curves over a surface, joined along common pieces.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Curve

/-!
# Joining framed curves

Two framed curves in `X × ℝ` with a common piece, run through in one direction with one framing,
are parts of one framed curve.

## Main definitions

* `DefectTQFT.FRS.IsFramedCurve f ν`: framed curves.
* `DefectTQFT.FRS.SameAt f ν τ f' ν' s`: one point, direction and framing.

## Main results

* `DefectTQFT.FRS.exists_join`: the joined curve.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

/-- A regular smooth curve in `X × ℝ` with a continuous framing nowhere tangent to it. -/
structure IsFramedCurve (f : ℝ → X × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1)
  framing : ContinuousOn
    (fun s => (⟨f s, ν s⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X × ℝ))) (Icc 0 1)
  independent : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![curveVelocity f s, ν s]

/-- The curves pass at their times through one point, in one direction, with one framing. -/
def SameAt (f : ℝ → X × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (τ : ℝ) (f' : ℝ → X × ℝ)
    (ν' : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (s : ℝ) : Prop :=
  f τ = f' s ∧ ν τ = ν' s ∧ ∃ x > (0 : ℝ), curveVelocity f τ = x • curveVelocity f' s

theorem SameAt.trans {f f' f'' : ℝ → X × ℝ} {ν ν' ν'' : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {τ s u : ℝ} (h : SameAt f ν τ f' ν' s) (h' : SameAt f' ν' s f'' ν'' u) :
    SameAt f ν τ f'' ν'' u := by
  obtain ⟨e, e', x, hx, hv⟩ := h
  obtain ⟨g, g', y, hy, hw⟩ := h'
  exact ⟨e.trans g, e'.trans g', x * y, mul_pos hx hy, by rw [hv, hw, smul_smul]⟩

theorem SameAt.symm {f f' : ℝ → X × ℝ} {ν ν' : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {τ s : ℝ}
    (h : SameAt f ν τ f' ν' s) : SameAt f' ν' s f ν τ := by
  obtain ⟨e, e', x, hx, hv⟩ := h
  exact ⟨e.symm, e'.symm, x⁻¹, inv_pos.2 hx, by rw [hv, inv_smul_smul₀ hx.ne']⟩

theorem IsFramedCurve.sameAt_refl {f : ℝ → X × ℝ} {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (_ : IsFramedCurve f ν) (s : ℝ) : SameAt f ν s f ν s :=
  ⟨rfl, rfl, 1, one_pos, (one_smul ℝ _).symm⟩

theorem IsFramedCurve.velocity_ne_zero {f : ℝ → X × ℝ}
    {ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} (h : IsFramedCurve f ν) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : curveVelocity f s ≠ 0 :=
  (h.independent s hs).ne_zero 0

variable [T2Space X]

/-- **The joined curve.** The second curve passes through the points of the piece `[a, b]` of the
first in the same way; the joined curve follows the first up to a time `c`, inside this piece, and
then the second. -/
theorem exists_join {f₁ f₂ : ℝ → X × ℝ} {ν₁ ν₂ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (h₁ : IsFramedCurve f₁ ν₁) (h₂ : IsFramedCurve f₂ ν₂) (hinj : InjOn f₂ (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hov : ∀ s ∈ Icc a b, ∃ u ∈ Ioo (0 : ℝ) 1, SameAt f₁ ν₁ s f₂ ν₂ u) :
    ∃ (f : ℝ → X × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) (c : ℝ) (p q : ℝ → ℝ),
      IsFramedCurve f ν ∧ c ∈ Ioo (0 : ℝ) 1 ∧ p 0 = 0 ∧ a < p c ∧ p c < b ∧ q 1 = 1 ∧
      q c ∈ Ioo (0 : ℝ) 1 ∧ f₂ (q c) = f₁ (p c) ∧
      StrictMonoOn p (Icc 0 c) ∧ StrictMonoOn q (Icc c 1) ∧
      ContinuousOn p (Icc 0 c) ∧ ContinuousOn q (Icc c 1) ∧
      (∀ τ ∈ Icc 0 c, SameAt f ν τ f₁ ν₁ (p τ)) ∧ ∀ τ ∈ Icc c 1, SameAt f ν τ f₂ ν₂ (q τ) := by
  obtain ⟨L, c₀, c₁, q, hL, hc₀, hc₀₁, hc₁, haL, hLb, hqs, hqd, hq₀, hq1, heq⟩ :=
    exists_joinTime (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) h₁.smooth h₂.smooth hinj
      (fun u hu => h₂.velocity_ne_zero hu) ha hab hb fun s hs => by
        obtain ⟨u, hu, e, -, x, hx, hv⟩ := hov s hs
        exact ⟨u, hu, e.symm, x, hx, hv⟩
  have hqmono : StrictMonoOn q (Icc c₀ 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc c₀ 1) hqs.continuousOn fun τ hτ => ?_
    rw [interior_Icc] at hτ
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)]
    exact hqd τ (Ioo_subset_Icc_self hτ)
  have hqI : ∀ τ ∈ Icc c₀ 1, q τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨hq₀.le.trans (hqmono.monotoneOn (left_mem_Icc.2 (hc₀₁.trans hc₁).le) hτ hτ.1),
      hq1 ▸ hqmono.monotoneOn hτ (right_mem_Icc.2 (hτ.1.trans hτ.2)) hτ.2⟩
  have hLI : ∀ τ ∈ Icc 0 c₁, L * τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨mul_nonneg hL.le hτ.1, (mul_le_mul_of_nonneg_left hτ.2 hL.le).trans (hLb.le.trans hb)⟩
  have hν : ∀ τ ∈ Icc c₀ c₁, ν₁ (L * τ) = ν₂ (q τ) := by
    intro τ hτ
    obtain ⟨u, hu, e, e', -⟩ := hov (L * τ) ⟨haL.le.trans (mul_le_mul_of_nonneg_left hτ.1 hL.le),
      (mul_le_mul_of_nonneg_left hτ.2 hL.le).trans hLb.le⟩
    rw [e', hinj (hqI τ ⟨hτ.1, hτ.2.trans hc₁.le⟩) (Ioo_subset_Icc_self hu)
      ((heq τ hτ).trans e)]
  obtain ⟨e, he₀, he₁⟩ := exists_between hc₀₁
  set f : ℝ → X × ℝ := fun τ => if τ < e then f₁ (L * τ) else f₂ (q τ) with hf
  set ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun τ => if τ < e then ν₁ (L * τ) else ν₂ (q τ) with hνdef
  have hfst : ∀ τ, τ ≤ c₁ → f τ = f₁ (L * τ) ∧ ν τ = ν₁ (L * τ) := fun τ h => by
    by_cases h' : τ < e
    · simp [hf, hνdef, h']
    · have hm : τ ∈ Icc c₀ c₁ := ⟨he₀.le.trans (not_lt.1 h'), h⟩
      simp [hf, hνdef, h', heq τ hm, hν τ hm]
  have hsnd : ∀ τ, c₀ ≤ τ → f τ = f₂ (q τ) ∧ ν τ = ν₂ (q τ) := fun τ h => by
    by_cases h' : τ < e
    · have hm : τ ∈ Icc c₀ c₁ := ⟨h, (h'.trans he₁).le⟩
      simp [hf, hνdef, h', heq τ hm, hν τ hm]
    · simp [hf, hνdef, h']
  have hLs : ContDiff ℝ ∞ fun τ => L * τ := by fun_prop
  have hsm₁ : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 c₁) :=
    ((h₁.smooth.comp hLs.contMDiff.contMDiffOn fun τ hτ => hLI τ hτ).congr
      fun τ hτ => (hfst τ hτ.2).1)
  have hsm₂ : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc c₀ 1) :=
    ((h₂.smooth.comp hqs.contMDiffOn fun τ hτ => hqI τ hτ).congr fun τ hτ => (hsnd τ hτ.1).1)
  have hnhds : ∀ τ ∈ Icc (0 : ℝ) 1,
      Icc 0 c₁ ∈ 𝓝[Icc 0 1] τ ∨ Icc c₀ 1 ∈ 𝓝[Icc 0 1] τ := fun τ hτ => by
    rcases lt_or_ge τ e with h | h
    · exact Or.inl <| mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (h.trans he₁)))
        fun x hx => ⟨hx.1.1, (mem_Iio.1 hx.2).le⟩
    · exact Or.inr <| mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds (he₀.trans_le h)))
        fun x hx => ⟨(mem_Ioi.1 hx.2).le, hx.1.2⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1) := fun τ hτ => by
    rcases hnhds τ hτ with h | h
    · exact (hsm₁ τ (mem_of_mem_nhdsWithin hτ h)).mono_of_mem_nhdsWithin h
    · exact (hsm₂ τ (mem_of_mem_nhdsWithin hτ h)).mono_of_mem_nhdsWithin h
  have hmd : ∀ τ ∈ Icc (0 : ℝ) 1,
      MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) f (Icc 0 1) τ := fun τ hτ =>
    (hsm τ hτ).mdifferentiableWithinAt (by simp)
  have hv₁ : ∀ τ ∈ Icc 0 c₁, SameAt f ν τ f₁ ν₁ (L * τ) := fun τ hτ => by
    have hu : UniqueDiffWithinAt ℝ (Icc 0 c₁) τ := uniqueDiffOn_Icc (hc₀.trans hc₀₁) τ hτ
    refine ⟨(hfst τ hτ.2).1, (hfst τ hτ.2).2, L, hL, ?_⟩
    unfold curveVelocity
    rw [← mfderivWithin_subset (Icc_subset_Icc_right hc₁.le) hu.uniqueMDiffWithinAt
      (hmd τ ⟨hτ.1, hτ.2.trans hc₁.le⟩),
      mfderivWithin_congr_of_mem (f₁ := f) (f := f₁ ∘ fun τ => L * τ)
        (fun x hx => (hfst x hx.2).1) hτ]
    refine (mfderivWithin_comp_time (r := fun τ => L * τ)
      ((h₁.smooth _ (hLI τ hτ)).mdifferentiableWithinAt (by simp)) (by fun_prop) hu
      fun x hx => hLI x hx).trans ?_
    have hd : derivWithin (fun τ => L * τ) (Icc 0 c₁) τ = L :=
      (((hasDerivAt_id τ).const_mul L).congr_deriv (mul_one L)).hasDerivWithinAt.derivWithin hu
    rw [hd]
    rfl
  have hv₂ : ∀ τ ∈ Icc c₀ 1, SameAt f ν τ f₂ ν₂ (q τ) := fun τ hτ => by
    have hu : UniqueDiffWithinAt ℝ (Icc c₀ 1) τ := uniqueDiffOn_Icc (hc₀₁.trans hc₁) τ hτ
    refine ⟨(hsnd τ hτ.1).1, (hsnd τ hτ.1).2, _, hqd τ hτ, ?_⟩
    unfold curveVelocity
    rw [← mfderivWithin_subset (Icc_subset_Icc_left hc₀.le) hu.uniqueMDiffWithinAt
      (hmd τ ⟨hc₀.le.trans hτ.1, hτ.2⟩),
      mfderivWithin_congr_of_mem (f₁ := f) (f := f₂ ∘ q) (fun x hx => (hsnd x hx.1).1) hτ]
    exact mfderivWithin_comp_time ((h₂.smooth _ (hqI τ hτ)).mdifferentiableWithinAt (by simp))
      ((hqs τ hτ).differentiableWithinAt (by simp)) hu fun x hx => hqI x hx
  have hec : e ∈ Icc c₀ c₁ := ⟨he₀.le, he₁.le⟩
  have he1 : e < 1 := he₁.trans hc₁
  refine ⟨f, ν, e, fun τ => L * τ, q, ⟨hsm, fun τ hτ => ?_, fun τ hτ => ?_⟩,
    ⟨hc₀.trans he₀, he1⟩, mul_zero L, haL.trans (mul_lt_mul_of_pos_left he₀ hL),
    (mul_lt_mul_of_pos_left he₁ hL).trans hLb, hq1,
    ⟨hq₀.trans (hqmono (left_mem_Icc.2 (hc₀₁.trans hc₁).le) ⟨he₀.le, he1.le⟩ he₀),
      hq1 ▸ hqmono ⟨he₀.le, he1.le⟩ (right_mem_Icc.2 (hc₀₁.trans hc₁).le) he1⟩,
    heq e hec, fun x _ y _ hxy => mul_lt_mul_of_pos_left hxy hL,
    hqmono.mono (Icc_subset_Icc_left he₀.le), hLs.continuous.continuousOn,
    hqs.continuousOn.mono (Icc_subset_Icc_left he₀.le),
    fun τ hτ => hv₁ τ ⟨hτ.1, hτ.2.trans he₁.le⟩, fun τ hτ => hv₂ τ ⟨he₀.le.trans hτ.1, hτ.2⟩⟩
  · -- the framing is continuous
    have hmk : ∀ (p p' : X × ℝ) (v v' : EuclideanSpace ℝ (Fin 2) × ℝ), p = p' → v = v' →
        (⟨p, v⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X × ℝ)) = ⟨p', v'⟩ := by
      rintro p _ v _ rfl rfl
      rfl
    rcases hnhds τ hτ with h | h
    · refine ((((h₁.framing.comp hLs.continuous.continuousOn fun x hx => hLI x hx).congr
        fun x hx => ?_) τ (mem_of_mem_nhdsWithin hτ h))).mono_of_mem_nhdsWithin h
      exact hmk _ _ _ _ (hfst x hx.2).1 (hfst x hx.2).2
    · refine ((((h₂.framing.comp hqs.continuousOn fun x hx => hqI x hx).congr
        fun x hx => ?_) τ (mem_of_mem_nhdsWithin hτ h))).mono_of_mem_nhdsWithin h
      exact hmk _ _ _ _ (hsnd x hx.1).1 (hsnd x hx.1).2
  · have key : ∀ {g : ℝ → X × ℝ} {μ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {s : ℝ},
        IsFramedCurve g μ → s ∈ Icc (0 : ℝ) 1 → SameAt f ν τ g μ s →
        LinearIndependent ℝ ![curveVelocity f τ, ν τ] := by
      rintro g μ s hg hs ⟨-, e', x, hx, hv⟩
      rw [hv, e', LinearIndependent.pair_iff]
      intro m n hmn
      have h := LinearIndependent.pair_iff.1 (hg.independent s hs) (m * x) n
        (by rwa [mul_smul])
      exact ⟨(mul_eq_zero.1 h.1).resolve_right hx.ne', h.2⟩
    rcases le_total τ c₁ with h | h
    · exact key h₁ (hLI τ ⟨hτ.1, h⟩) (hv₁ τ ⟨hτ.1, h⟩)
    · exact key h₂ (hqI τ ⟨hc₀₁.le.trans h, hτ.2⟩) (hv₂ τ ⟨hc₀₁.le.trans h, hτ.2⟩)

end DefectTQFT.FRS

end

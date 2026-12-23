/-
Bands realising a renumbered and redirected marked diagram.
-/
import Canon.Diagram.MarkedSymmetry
import Canon.Lemmas.Skein.MarkedReidemeister.Framed
import Canon.Lemmas.Skein.SameBands.Components
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Bands of a renumbered and redirected marked diagram

Renumbering the bands of a family of annuli and Möbius bands, and running some of them through
backwards, gives a family of annuli and Möbius bands.  If the family realises a marked diagram
`D`, the new family realises the diagram `D` with its components renumbered and redirected in the
same way: the vertices and the marked corners are the same, so the coordinates of `M` about the
vertices serve again.

## Main results

* `Skein.IsTwistedBandFamily.comp_equiv`, `Skein.IsTwistedBandFamily.flipParam`: renumbered and
  reversed families of annuli and Möbius bands.
* `Diagram.MarkedDiagram.IsRealizationBand.reorient_reindex`: bands realising a renumbered and
  redirected marked diagram.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.PlaneDiagram

/-- Reversing the parameter or not is a smooth map of the line. -/
theorem contDiff_flipParam (c : Bool) : ContDiff ℝ ∞ (flipParam c) := by
  cases c
  · exact contDiff_id
  · exact contDiff_neg

/-- The map of the plane of parameters of a band which reverses the first parameter or not has an
injective derivative. -/
theorem hasFDerivAt_flipParam_prodMk (c : Bool) (q : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, Injective L ∧
      HasFDerivAt (fun q : ℝ × ℝ => (flipParam c q.1, q.2)) L q := by
  cases c
  · exact ⟨ContinuousLinearMap.id ℝ (ℝ × ℝ), injective_id, hasFDerivAt_id q⟩
  · refine ⟨(-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ), ?_,
      (hasFDerivAt_fst.neg).prodMk hasFDerivAt_snd⟩
    intro x y hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    simp only [ContinuousLinearMap.prod_apply, neg_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_inj] at h1 h2
    exact Prod.ext h1 h2

end Diagram.PlaneDiagram

namespace Skein.IsTwistedBandFamily

open Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] {n n' : ℕ} {b : Fin n' → ℝ × ℝ → M}

/-- Renumbering the bands of a family of annuli and Möbius bands gives such a family. -/
theorem comp_equiv (hb : IsTwistedBandFamily I b) (e : Fin n ≃ Fin n') :
    IsTwistedBandFamily I fun i => b (e i) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  refine ⟨fun i => h1 (e i), fun i => h2 (e i), fun i => h3 (e i), ?_, fun i => h5 (e i)⟩
  intro x hx y hy hxy
  have h6 := @h4 (e x.1, x.2) hx (e y.1, y.2) hy hxy
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h6
  exact Prod.ext h6.1 h6.2

/-- Running some bands of a family of annuli and Möbius bands through backwards gives such a
family. -/
theorem flipParam (hb : IsTwistedBandFamily I b) (ε : Fin n' → Bool) :
    IsTwistedBandFamily I fun i (q : ℝ × ℝ) => b i (PlaneDiagram.flipParam (ε i) q.1, q.2) := by
  have hφ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      fun q : ℝ × ℝ => (PlaneDiagram.flipParam (ε i) q.1, q.2) := fun i =>
    (((PlaneDiagram.contDiff_flipParam (ε i)).comp contDiff_fst).prodMk contDiff_snd).contMDiff
  refine ⟨fun i => (hb.1 i).comp (hφ i), fun i => ?_, fun i s u hu => ?_, ?_,
    fun i s u hu => hb.2.2.2.2 i _ u hu⟩
  · rcases hb.2.1 i with hper | hanti
    · left
      intro s u
      show b i (PlaneDiagram.flipParam (ε i) (s + 2 * Real.pi), u) =
        b i (PlaneDiagram.flipParam (ε i) s, u)
      cases ε i
      · exact hper s u
      · have h1 := hper (-(s + 2 * Real.pi)) u
        have h2 : -(s + 2 * Real.pi) + 2 * Real.pi = -s := by ring
        rw [h2] at h1
        exact h1.symm
    · right
      intro s u
      show b i (PlaneDiagram.flipParam (ε i) (s + 2 * Real.pi), u) =
        b i (PlaneDiagram.flipParam (ε i) s, -u)
      cases ε i
      · exact hanti s u
      · have h1 := hanti (-(s + 2 * Real.pi)) (-u)
        have h2 : -(s + 2 * Real.pi) + 2 * Real.pi = -s := by ring
        rw [h2, neg_neg] at h1
        exact h1.symm
  · obtain ⟨L, hL, hd⟩ := PlaneDiagram.hasFDerivAt_flipParam_prodMk (ε i) (s, u)
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I
        (b i ∘ fun q : ℝ × ℝ => (PlaneDiagram.flipParam (ε i) q.1, q.2)) (s, u) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (PlaneDiagram.flipParam (ε i) s, u)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
            (fun q : ℝ × ℝ => (PlaneDiagram.flipParam (ε i) q.1, q.2)) (s, u)) :=
      mfderiv_comp (s, u) ((hb.1 i).mdifferentiable (by simp) _)
        ((hφ i).mdifferentiable (by simp) (s, u))
    intro x y hxy
    have hxy' : mfderiv 𝓘(ℝ, ℝ × ℝ) I
        (b i ∘ fun q : ℝ × ℝ => (PlaneDiagram.flipParam (ε i) q.1, q.2)) (s, u) x =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I
          (b i ∘ fun q : ℝ × ℝ => (PlaneDiagram.flipParam (ε i) q.1, q.2)) (s, u) y := hxy
    rw [hcomp, mfderiv_eq_fderiv, hd.fderiv] at hxy'
    exact hL (hb.2.2.1 i _ u hu hxy')
  · intro x hx y hy hxy
    obtain ⟨i, s, u⟩ := x
    obtain ⟨j, s', u'⟩ := y
    have hs : s ∈ Ico 0 (2 * Real.pi) := hx.1
    have hu : u ∈ Icc (-1 : ℝ) 1 := hx.2
    have hs' : s' ∈ Ico 0 (2 * Real.pi) := hy.1
    have hu' : u' ∈ Icc (-1 : ℝ) 1 := hy.2
    have hxy' : b i (PlaneDiagram.flipParam (ε i) s, u) =
        b j (PlaneDiagram.flipParam (ε j) s', u') := hxy
    obtain ⟨hij, k, hk, hk'⟩ := hb.eq_and_exists_int_of_apply_eq (abs_le.2 hu) (abs_le.2 hu') hxy'
    subst hij
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        have h2 : |s' - s| < 2 * Real.pi := by
          rw [abs_lt]
          constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
        have h3 : |(k : ℝ) * (2 * Real.pi)| = |s' - s| := by
          cases hε : ε i
          · simp only [hε, PlaneDiagram.flipParam, cond_false] at hk
            rw [show (k : ℝ) * (2 * Real.pi) = s' - s by linarith]
          · simp only [hε, PlaneDiagram.flipParam, cond_true] at hk
            rw [show (k : ℝ) * (2 * Real.pi) = -(s' - s) by linarith, abs_neg]
        rw [h3]
        exact h2
      rw [abs_mul, abs_of_pos hpi] at h1
      have h4 : |(k : ℝ)| < 1 := by
        by_contra h5
        have h6 : 2 * Real.pi ≤ |(k : ℝ)| * (2 * Real.pi) :=
          le_mul_of_one_le_left hpi.le (not_lt.1 h5)
        linarith
      have h7 : |k| < 1 := by exact_mod_cast h4
      exact Int.abs_lt_one_iff.1 h7
    subst hk0
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    rw [windSign_zero, one_mul] at hk'
    have hss : s' = s := by
      have h1 := congrArg (PlaneDiagram.flipParam (ε i)) hk
      rwa [PlaneDiagram.flipParam_involutive, PlaneDiagram.flipParam_involutive] at h1
    rw [hss, hk']

end Skein.IsTwistedBandFamily

namespace Diagram.MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n n' : ℕ}

/-- At a parameter of a vertex, the point of the redirected curve at a small distance in the
direction of the marked half-branch is the point of the original curve at the same distance in
the direction of its marked half-branch. -/
theorem flipParam_add_aheadSign_reorient (D : MarkedDiagram J F n) (ε : Fin n → Bool)
    {i j : Fin n} {s u : ℝ} (h : D i (PlaneDiagram.flipParam (ε i) s) = D j u)
    (hne : ¬ SameParam i j (PlaneDiagram.flipParam (ε i) s) u) (τ : ℝ) :
    PlaneDiagram.flipParam (ε i) (s + (D.reorient ε).aheadSign i s * τ) =
      PlaneDiagram.flipParam (ε i) s + D.aheadSign i (PlaneDiagram.flipParam (ε i) s) * τ := by
  classical
  have hA : (D.reorient ε).IsAhead i s ↔
      (D.IsAhead i (PlaneDiagram.flipParam (ε i) s) ↔ ε i = false) :=
    and_iff_right ⟨j, u, h, hne⟩
  unfold aheadSign
  cases hε : ε i
  · have hA' : (D.reorient ε).IsAhead i s ↔ D.IsAhead i s := by
      rw [hA, hε]
      exact ⟨fun h' => h'.2 rfl, fun h' => ⟨fun _ => rfl, fun _ => h'⟩⟩
    show s + (if (D.reorient ε).IsAhead i s then (1 : ℝ) else -1) * τ =
      s + (if D.IsAhead i s then (1 : ℝ) else -1) * τ
    by_cases h1 : D.IsAhead i s
    · rw [if_pos (hA'.2 h1), if_pos h1]
    · rw [if_neg fun h2 => h1 (hA'.1 h2), if_neg h1]
  · have hA' : (D.reorient ε).IsAhead i s ↔ ¬ D.IsAhead i (-s) := by
      rw [hA, hε]
      exact ⟨fun h' h2 => Bool.noConfusion (h'.1 h2),
        fun h' => ⟨fun h2 => absurd h2 h', fun h2 => Bool.noConfusion h2⟩⟩
    show -(s + (if (D.reorient ε).IsAhead i s then (1 : ℝ) else -1) * τ) =
      -s + (if D.IsAhead i (-s) then (1 : ℝ) else -1) * τ
    by_cases h1 : D.IsAhead i (-s)
    · rw [if_neg fun h2 => hA'.1 h2 h1, if_pos h1]
      ring
    · rw [if_pos (hA'.2 h1), if_neg h1]
      ring

/-- **Bands of a renumbered and redirected diagram.**  If the family of bands `b` realises the
marked diagram `D`, then the bands renumbered along a bijection `e`, with some of them run
through backwards, realise the marked diagram `D` with its components renumbered along `e` and
the corresponding components redirected. -/
theorem IsRealizationBand.reorient_reindex {o : Manifold.Orientation I M} {p : M → F}
    {D : MarkedDiagram J F n'} {b : Fin n' → ℝ × ℝ → M} (hb : IsRealizationBand D o p b)
    (e : Fin n ≃ Fin n') (ε : Fin n → Bool) :
    IsRealizationBand ((D.reindex e).reorient ε) o p
      fun i q => b (e i) (PlaneDiagram.flipParam (ε i) q.1, q.2) := by
  obtain ⟨hband, hcore, hbb, hvert⟩ := hb
  refine ⟨(hband.comp_equiv e).flipParam ε, fun i s => hcore (e i) _, fun i s u hu => ?_,
    fun i j s t hst hne => ?_⟩
  · -- the blackboard framing
    have hinj := hbb (e i) (PlaneDiagram.flipParam (ε i) s) u hu
    have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b (e i) x))
        (PlaneDiagram.flipParam (ε i) s, u) := by
      by_contra hnd
      rw [mfderiv_zero_of_not_mdifferentiableAt hnd] at hinj
      have h1 := @hinj ((1 : ℝ), (0 : ℝ)) 0 rfl
      exact one_ne_zero (congrArg Prod.fst h1)
    obtain ⟨L, hL, hd⟩ := PlaneDiagram.hasFDerivAt_flipParam_prodMk (ε i) (s, u)
    have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) J
        ((fun x => p (b (e i) x)) ∘
          fun q : ℝ × ℝ => (PlaneDiagram.flipParam (ε i) q.1, q.2)) (s, u) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (b (e i) x))
          (PlaneDiagram.flipParam (ε i) s, u)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
            (fun q : ℝ × ℝ => (PlaneDiagram.flipParam (ε i) q.1, q.2)) (s, u)) :=
      mfderiv_comp (s, u) hdiff hd.differentiableAt.mdifferentiableAt
    intro x y hxy
    have hxy' : mfderiv 𝓘(ℝ, ℝ × ℝ) J
        ((fun x => p (b (e i) x)) ∘
          fun q : ℝ × ℝ => (PlaneDiagram.flipParam (ε i) q.1, q.2)) (s, u) x =
        mfderiv 𝓘(ℝ, ℝ × ℝ) J
          ((fun x => p (b (e i) x)) ∘
            fun q : ℝ × ℝ => (PlaneDiagram.flipParam (ε i) q.1, q.2)) (s, u) y := hxy
    rw [hcomp, mfderiv_eq_fderiv, hd.fderiv] at hxy'
    exact hL (hinj hxy')
  · -- the coordinates about a vertex
    have hst' : D (e i) (PlaneDiagram.flipParam (ε i) s) =
        D (e j) (PlaneDiagram.flipParam (ε j) t) := hst
    have hne₀ : ¬ SameParam i j (PlaneDiagram.flipParam (ε i) s)
        (PlaneDiagram.flipParam (ε j) t) := fun h' =>
      hne ((PlaneDiagram.sameParam_flipParam ε).1 h')
    have hne' : ¬ SameParam (e i) (e j) (PlaneDiagram.flipParam (ε i) s)
        (PlaneDiagram.flipParam (ε j) t) := fun h' => hne₀ ⟨e.injective h'.1, h'.2⟩
    obtain ⟨Ψ, hΨ, hfib, hpres, hev⟩ := hvert (e i) (e j) _ _ hst' hne'
    refine ⟨Ψ, hΨ, hfib, hpres, ?_⟩
    filter_upwards [hev] with τ hτ
    have h1 := (D.reindex e).flipParam_add_aheadSign_reorient ε (i := i) (j := j) hst' hne₀ τ
    have h2 := (D.reindex e).flipParam_add_aheadSign_reorient ε (i := j) (j := i) hst'.symm
      (fun h' => hne₀ h'.symm) τ
    show Ψ !₂[τ, 0, 1] = b (e i) (PlaneDiagram.flipParam (ε i)
        (s + ((D.reindex e).reorient ε).aheadSign i s * τ), 0) ∧
      Ψ !₂[0, τ, 0] = b (e j) (PlaneDiagram.flipParam (ε j)
        (t + ((D.reindex e).reorient ε).aheadSign j t * τ), 0)
    rw [h1, h2]
    exact hτ

end Diagram.MarkedDiagram

/-
Thickened immersed discs made generic and plumbed.
-/
import Canon.Lemmas.DiscEmbedding.Generic.Push
import Canon.Lemmas.DiscEmbedding.Good.TraceSign
import Canon.Lemmas.DiscEmbedding.Plumbing.Normal
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Thickened immersed discs in general position

Finitely many thickened discs in the interior of an oriented four-manifold, which preserve the
orientation and whose cores meet only inside smaller discs, are changed inside those discs into
plumbed discs: the planes of all discs are put side by side in one plane, one small push puts the
cores in general position, and the plumbing normal form does the rest.

## Main results

* `DiscEmbedding.exists_plumbedDiscs_near`: the plumbed discs.
-/

open Set Filter Function Metric MeasureTheory Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

open Plumbing

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}

/-- A thickened disc which near the rim is one preserving the orientation preserves it too. -/
theorem preservesAt_of_eq_near_rim {g g' : ℂ × ℂ → M} {η r : ℝ} (hη : 0 < η) (hr : r < 1)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ g (ball 0 2 ×ˢ ball 0 η))
    (hb : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) η, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J g p))
    (he : ∀ x v : ℂ, r ≤ ‖x‖ → g (x, v) = g' (x, v))
    (hg' : (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o g' (1, 0)) :
    ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) η,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o g p := by
  have h1 : ((1 : ℂ), (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) η :=
    ⟨by simp, mem_ball_self hη⟩
  have hev : g =ᶠ[𝓝 ((1 : ℂ), (0 : ℂ))] g' :=
    eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst.norm).mem_nhds
      (show r < ‖((1 : ℂ), (0 : ℂ)).1‖ by simpa using hr)) fun q hq => he q.1 q.2 (le_of_lt hq)
  exact fun p hp => Manifold.Orientation.PreservesAt.of_isPreconnected
    ((convex_ball (0 : ℂ) 2).prod (convex_ball (0 : ℂ) η)).isPreconnected
    (fun q hq => (hg.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hq)).of_le (by simp))
    hb h1 (hg'.congr_of_eventuallyEq hev.symm) hp

/-- A change of the product of two planes, regular along the unit disc and fixed near its rim,
is regular on a thin product. -/
theorem exists_thin_regular {Φ : ℂ × ℂ → ℂ × ℂ} {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : r < 1)
    (hΦ : ContDiff ℝ ∞ Φ) (hS : ∀ x : ℂ, ‖x‖ ≤ 1 → Φ (x, 0) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀)
    (hb : ∀ x : ℂ, ‖x‖ ≤ 1 → Bijective (fderiv ℝ Φ (x, 0)))
    (hid : ∀ p : ℂ × ℂ, r ≤ ‖p.1‖ → Φ p = p) :
    ∃ η, 0 < η ∧ η ≤ r₀ ∧ ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) η,
      Φ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀ ∧ Bijective (fderiv ℝ Φ p) := by
  set U := Φ ⁻¹' (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀) ∩
    fderiv ℝ Φ ⁻¹' range ((↑) : ((ℂ × ℂ) ≃L[ℝ] ℂ × ℂ) → (ℂ × ℂ →L[ℝ] ℂ × ℂ))
  have hU : IsOpen U := ((isOpen_ball.prod isOpen_ball).preimage hΦ.continuous).inter
    (ContinuousLinearEquiv.isOpen.preimage (hΦ.continuous_fderiv (by simp)))
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open hU
    (fun p ⟨hp1, hp2⟩ => by
      obtain ⟨x, v⟩ := p
      obtain rfl : v = 0 := hp2
      exact ⟨hS x (mem_closedBall_zero_iff.1 hp1),
        ⟨(LinearEquiv.ofBijective (fderiv ℝ Φ (x, 0) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)
          (hb x (mem_closedBall_zero_iff.1 hp1))).toContinuousLinearEquiv, rfl⟩⟩)
  refine ⟨min δ r₀, lt_min hδ hr₀, min_le_right _ _, fun p hp => ?_⟩
  obtain ⟨hp1, hp2⟩ : ‖p.1‖ < 2 ∧ ‖p.2‖ < min δ r₀ :=
    ⟨mem_ball_zero_iff.1 hp.1, mem_ball_zero_iff.1 hp.2⟩
  rcases le_or_gt ‖p.1‖ 1 with hc | hc
  · obtain ⟨h1, ⟨E, hE⟩⟩ := hsub (mem_thickening_iff.2 ⟨(p.1, 0),
      ⟨mem_closedBall_zero_iff.2 hc, rfl⟩,
      show dist p (p.1, (0 : ℂ)) < δ by
        simp [Prod.dist_eq, hp2.trans_le (min_le_left _ _)]⟩)
    exact ⟨h1, hE ▸ E.bijective⟩
  · have hev : Φ =ᶠ[𝓝 p] id :=
      eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst.norm).mem_nhds
        (show r < ‖p.1‖ by linarith)) fun q hq => hid q (le_of_lt hq)
    refine ⟨by rw [hid p (by linarith)]; exact ⟨hp.1, ball_subset_ball (min_le_right _ _) hp.2⟩,
      ?_⟩
    rw [hev.fderiv_eq, fderiv_id]
    exact bijective_id

omit [IsManifold J ∞ M] in
/-- Coinciding values of a small push, at points of which one is in a compact set `L` off the
coincidences of the surface, come from one point. -/
theorem eventually_push_eq_of_eq [T2Space M] {q : ℂ × ℂ → M} {N : Set (ℂ × ℂ)} {χ : ℂ → ℝ}
    (hq : ∀ p ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ q p) (hχ : Continuous χ)
    {L K : Set ℂ} (hL : IsCompact L) (hK : IsCompact K) (hLK : L ⊆ K)
    (hKN : ∀ x ∈ K, (x, (0 : ℂ)) ∈ N)
    (hfree : ∀ x ∈ L, ∀ y ∈ K, q (x, 0) = q (y, 0) → x = y) :
    ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), ∀ x ∈ L, ∀ y ∈ K,
      q (push χ A x) = q (push χ A y) → push χ A x = push χ A y := by
  suffices h : ∀ᶠ A in 𝓝 (0 : Fin 6 → ℂ × ℂ), ∀ z ∈ L ×ˢ K,
      q (push χ A z.1) = q (push χ A z.2) → push χ A z.1 = push χ A z.2 from
    h.mono fun A hA x hx y hy => hA (x, y) ⟨hx, hy⟩
  refine (hL.prod hK).eventually_forall_of_forall_eventually ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  have hpush : ∀ z : ℂ, push χ 0 z = (z, 0) := fun z => by simp [push, featurePerturb]
  have hT : ∀ π : ℂ × ℂ → ℂ, Continuous π → Continuous
      fun w : (Fin 6 → ℂ × ℂ) × (ℂ × ℂ) => push χ w.1 (π w.2) := fun π hπ =>
    (continuous_push_uncurry hχ).comp (continuous_fst.prodMk (hπ.comp continuous_snd))
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨V, hV, hinj⟩ := (hq _ (hKN x (hLK hx))).exists_injOn
    rw [← hpush x] at hV
    filter_upwards [(hT _ continuous_fst).continuousAt.preimage_mem_nhds
        (x := ((0 : Fin 6 → ℂ × ℂ), (x, x))) hV,
      (hT _ continuous_snd).continuousAt.preimage_mem_nhds
        (x := ((0 : Fin 6 → ℂ × ℂ), (x, x))) hV] with w h1 h2 heq
    exact hinj h1 h2 heq
  · have hc : ∀ π : ℂ × ℂ → ℂ, Continuous π → π (x, y) ∈ K →
        ContinuousAt (fun w : (Fin 6 → ℂ × ℂ) × (ℂ × ℂ) => q (push χ w.1 (π w.2))) (0, (x, y)) :=
      fun π hπ hz => (hq _ (hKN _ hz)).contMDiffAt.continuousAt.comp_of_eq
        (hT π hπ).continuousAt (hpush _)
    filter_upwards [((hc _ continuous_fst (hLK hx)).prodMk
      (hc _ continuous_snd hy)).preimage_mem_nhds
      (isClosed_diagonal.isOpen_compl.mem_nhds fun h =>
        hxy (hfree x hx y hy (by simpa [hpush] using h)))] with w hw heq
    exact absurd heq hw

/-- The planes of finitely many thickened discs, put side by side in one plane. -/
theorem exists_sideBySide [FiniteDimensional ℝ EM] {ι : Type*} [Finite ι] [Nonempty ι]
    {h : ι → ℂ × ℂ → M} {r₀ : ℝ}
    (hsm : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (h i) (ball 0 2 ×ˢ ball 0 r₀))
    (hbij : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀,
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (h i) p)) :
    ∃ (c : ι → ℂ) (q : ℂ × ℂ → M),
      (∀ {i j : ι} {x : ℂ}, ‖x - c i‖ < 2 → ‖x - c j‖ < 3 → i = j) ∧
      (∀ (i : ι) (p : ℂ × ℂ), ‖p.1 - c i‖ < 2 → q p = h i (p - (c i, 0))) ∧
      ∀ p ∈ ⋃ i, ball (c i) 2 ×ˢ ball (0 : ℂ) r₀,
        IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ q p := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have := FiniteDimensional.complete ℝ EM
  set c : ι → ℂ := fun i => ((5 * (Fintype.equivFin ι i : ℕ) : ℕ) : ℂ)
  have hsep : ∀ {i j : ι} {x : ℂ}, ‖x - c i‖ < 2 → ‖x - c j‖ < 3 → i = j := fun {i j x} hi hj => by
    by_contra hne
    have hk : (Fintype.equivFin ι i : ℕ) ≠ Fintype.equivFin ι j := fun h' =>
      hne ((Fintype.equivFin ι).injective (Fin.ext h'))
    have h5 : (5 : ℝ) ≤ ‖c i - c j‖ := by
      have : c i - c j = (((5 * ((Fintype.equivFin ι i : ℕ) : ℤ) -
          5 * (Fintype.equivFin ι j : ℕ) : ℤ)) : ℂ) := by
        simp only [c]; push_cast; ring
      rw [this, Complex.norm_intCast]
      have h0 : (5 : ℤ) ≤ |5 * ((Fintype.equivFin ι i : ℕ) : ℤ) -
          5 * (Fintype.equivFin ι j : ℕ)| := by
        rcases lt_or_gt_of_ne hk with h' | h'
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      exact_mod_cast h0
    linarith [norm_sub_le_norm_sub_add_norm_sub (c i) x (c j), norm_sub_rev x (c i)]
  set S : Set (ℂ × ℂ) := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀
  have hS : IsOpen S := isOpen_ball.prod isOpen_ball
  set q : ℂ × ℂ → M := fun p =>
    if hp : ∃ i, ‖p.1 - c i‖ < 2 then h hp.choose (p.1 - c hp.choose, p.2) else h i₀ (0, 0)
  set N : Set (ℂ × ℂ) := ⋃ i, ball (c i) 2 ×ˢ ball (0 : ℂ) r₀
  have hqi : ∀ (i : ι) (p : ℂ × ℂ), ‖p.1 - c i‖ < 2 → q p = h i (p - (c i, 0)) := fun i p hp => by
    have he : ∃ i, ‖p.1 - c i‖ < 2 := ⟨i, hp⟩
    have hi : he.choose = i := hsep he.choose_spec (hp.trans (by norm_num))
    obtain ⟨x, v⟩ := p
    simp only [q, dif_pos he, hi]
    simp
  have hq : ∀ p ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ q p := fun p hp => by
    obtain ⟨i, hpi, hpv⟩ := mem_iUnion.1 hp
    rw [mem_ball, dist_eq_norm] at hpi
    have hpS : p - (c i, 0) ∈ S :=
      ⟨mem_ball_zero_iff.2 hpi, by simpa using hpv⟩
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (h i) (p - (c i, 0)) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        (by simpa using BoundarylessManifold.isInteriorPoint)
        (mem_of_superset (hS.mem_nhds hpS) fun y hy => (hsm i).contMDiffAt (hS.mem_nhds hy))
        (hbij i _ hpS)
    have hsub : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun z : ℂ × ℂ => z - (c i, 0)) p :=
      Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (Eventually.of_forall fun _ => (contDiff_id.sub contDiff_const).contDiffAt)
        ((hasFDerivAt_id p).sub_const _) bijective_id
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (g := h i) _ _ hsub hloc) ?_
    refine eventuallyEq_of_mem ((isOpen_lt (continuous_fst.sub continuous_const).norm
      continuous_const).mem_nhds (show ‖p.1 - c i‖ < 2 from hpi)) fun z hz => (hqi i z hz).symm
  exact ⟨c, q, hsep, hqi, hq⟩

omit [IsManifold J ∞ M] in
/-- The differential along the core of a disc, read in the plane of all discs. -/
theorem mfderiv_core_eq {F : ℂ → M} {g : ℂ × ℂ → M} {a x : ℂ}
    (hF : MDifferentiableAt 𝓘(ℝ, ℂ) J F (a + x)) (hg : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J g (x, 0))
    (he : (fun y => F (a + y)) =ᶠ[𝓝 x] fun y => g (y, 0)) (v : ℂ) :
    (show EM from mfderiv 𝓘(ℝ, ℂ) J F (a + x) v) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) J g (x, 0) (v, 0) := by
  have hdt : HasFDerivAt (fun y : ℂ => a + y) (ContinuousLinearMap.id ℝ ℂ) x :=
    (hasFDerivAt_id x).const_add _
  have hdi : HasFDerivAt (fun y : ℂ => (y, (0 : ℂ))) (ContinuousLinearMap.inl ℝ ℂ ℂ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (0 : ℂ) x)
  have h1 := hF.hasMFDerivAt.comp x hdt.hasMFDerivAt
  have h2 := hg.hasMFDerivAt.comp (g := g) x hdi.hasMFDerivAt
  exact DFunLike.congr_fun (h1.mfderiv.symm.trans (he.mfderiv_eq.trans h2.mfderiv)) v

variable [FiniteDimensional ℝ EM] [T2Space M] {ι : Type*} [Finite ι] {h : ι → ℂ × ℂ → M}
  {r₀ r₁ : ℝ} {O : Set M}

/-- **Thickened immersed discs, made generic and plumbed.**  Thickened discs in the interior of
an oriented four-manifold, preserving the orientation, whose cores meet only at radius less than
`r₁ < 1` and lie in an open set `O`, are plumbed discs after a change away from the rims which
keeps the cores in `O` and preserves the orientation.  The cores are moved there through points
of the thickenings over `O`, fixed near the rims. -/
theorem exists_plumbedDiscs_near (hM : finrank ℝ EM = 4) (hr₀ : 0 < r₀)
    (hsm : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (h i) (ball 0 2 ×ˢ ball 0 r₀))
    (hbij : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀,
      Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (h i) p))
    (hint : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀, h i p ∈ J.interior M)
    (hor : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (h i) p)
    (hr₁ : r₁ < 1) (hrim : ∀ z ∈ coincidences h, ‖z.1.2‖ < r₁)
    (hO : IsOpen O) (hcore : ∀ i, ∀ x : ℂ, ‖x‖ < 1 → h i (x, 0) ∈ O) :
    ∃ D : PlumbedDiscs J M ι, D.radius ≤ r₀ ∧
      (∃ r' < (1 : ℝ), ∀ i (x v : ℂ), r' ≤ ‖x‖ → D.toFun i (x, v) = h i (x, v)) ∧
      (∀ i (x : ℂ), ‖x‖ < 1 → D.toFun i (x, 0) ∈ O) ∧
      (∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (D.toFun i) p) ∧
      ∀ i, ∃ (Ψ : ℝ × ℂ → ℂ × ℂ) (r : ℝ), r < 1 ∧ ContDiff ℝ ∞ Ψ ∧
        (∀ x, Ψ (0, x) = (x, 0)) ∧ (∀ x : ℂ, ‖x‖ ≤ 1 → D.toFun i (x, 0) = h i (Ψ (1, x))) ∧
        (∀ t (x : ℂ), r ≤ ‖x‖ → Ψ (t, x) = (x, 0)) ∧
        ∀ t (x : ℂ), ‖x‖ ≤ 1 → Ψ (t, x) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀ ∧
          (‖x‖ < 1 → h i (Ψ (t, x)) ∈ O) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨r₂, hr₂, hr₂1⟩ := exists_between (max_lt hr₁ zero_lt_one)
  obtain ⟨hr₁₂, hr₂0⟩ := max_lt_iff.1 hr₂
  obtain ⟨r₃, hr₂₃, hr₃⟩ := exists_between hr₂1
  -- no disc
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨D, hD, -⟩ := exists_plumbedDiscs (J := J) (h := h) (r₀ := r₀)
      ⟨hr₀, hsm, hbij, hint, fun z _ => isEmptyElim z.1.1, fun z _ => isEmptyElim z.1.1,
        fun z _ => isEmptyElim z.1.1, fun z _ => isEmptyElim z.1.1⟩
    exact ⟨D, hD, ⟨0, one_pos, fun i => isEmptyElim i⟩, fun i => isEmptyElim i,
      fun i => isEmptyElim i, fun i => isEmptyElim i⟩
  obtain ⟨c, q, hsep, hqi, hq⟩ := exists_sideBySide hsm hbij
  set S : Set (ℂ × ℂ) := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r₀
  have hS : IsOpen S := isOpen_ball.prod isOpen_ball
  set N : Set (ℂ × ℂ) := ⋃ i, ball (c i) 2 ×ˢ ball (0 : ℂ) r₀
  have hN : IsOpen N := isOpen_iUnion fun i => isOpen_ball.prod isOpen_ball
  -- the cutoff
  let b : ι → ContDiffBump (0 : ℂ) := fun _ => ⟨r₂, r₃, hr₂0, hr₂₃⟩
  let χi : ι → ℂ → ℝ := fun i x => b i (x - c i)
  set χ : ℂ → ℝ := fun x => ∑ i, χi i x
  have hχi : ∀ i, ContDiff ℝ ∞ (χi i) := fun i =>
    (b i).contDiff.comp (contDiff_id.sub contDiff_const)
  have hχ : ContDiff ℝ ∞ χ := ContDiff.sum fun i _ => hχi i
  have hχi0 : ∀ i x, r₃ ≤ ‖x - c i‖ → χi i x = 0 := fun i x hx =>
    (b i).zero_of_le_dist (by simpa [dist_zero_right] using hx)
  have hχ_eq : ∀ {i x}, ‖x - c i‖ < 2 → χ x = χi i x := fun {i x} hx => by
    refine Finset.sum_eq_single i (fun j _ hj => hχi0 j x ?_) (by simp)
    by_contra hlt
    exact hj (hsep hx ((not_le.1 hlt).trans (by linarith))).symm
  have hχne : ∀ {i x}, ‖x - c i‖ < r₂ → χ x ≠ 0 := fun {i x} hx => by
    rw [hχ_eq (show ‖x - c i‖ < 2 by linarith)]
    simp only [χi]
    rw [(b i).one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx.le)]
    exact one_ne_zero
  -- the compact parts
  set K : Set ℂ := ⋃ i, closedBall (c i) 1
  have hK : IsCompact K := isCompact_iUnion fun i => isCompact_closedBall _ _
  set L : Set ℂ := K \ ⋃ i, ball (c i) r₂
  have hL : IsCompact L := hK.diff (isOpen_iUnion fun i => isOpen_ball)
  have hKN : ∀ x ∈ K, (x, (0 : ℂ)) ∈ N := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, closedBall_subset_ball one_lt_two hi, mem_ball_self hr₀⟩
  have hfree : ∀ x ∈ L, ∀ y ∈ K, q (x, 0) = q (y, 0) → x = y := fun x hx y hy he => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx.1
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    rw [mem_closedBall, dist_eq_norm] at hi hj
    rw [hqi i _ (show ‖(x, (0 : ℂ)).1 - c i‖ < 2 by simp; linarith),
      hqi j _ (show ‖(y, (0 : ℂ)).1 - c j‖ < 2 by simp; linarith)] at he
    simp only [Prod.mk_sub_mk, sub_zero] at he
    by_contra hne
    have hz : ((i, x - c i), (j, y - c j)) ∈ coincidences h := ⟨fun h' => by
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, h''⟩ := h'
      exact hne (sub_left_inj.1 h''), hi, hj, he⟩
    exact hx.2 (mem_iUnion.2 ⟨i, by rw [mem_ball, dist_eq_norm]; linarith [hrim _ hz]⟩)
  set K₃ : Set ℂ := ⋃ i, closedBall (c i) r₃
  have hK₃ : IsCompact K₃ := isCompact_iUnion fun i => isCompact_closedBall _ _
  have hNO : IsOpen (N ∩ q ⁻¹' O) := ContinuousOn.isOpen_inter_preimage
    (fun p hp => (hq p hp).contMDiffAt.continuousAt.continuousWithinAt) hN hO
  have hK₃O : ∀ x ∈ K₃, (x, (0 : ℂ)) ∈ N ∩ q ⁻¹' O := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    rw [mem_closedBall, dist_eq_norm] at hi
    refine ⟨hKN x (mem_iUnion.2 ⟨i, by rw [mem_closedBall, dist_eq_norm]; linarith⟩), ?_⟩
    rw [mem_preimage, hqi i _ (show ‖(x, (0 : ℂ)).1 - c i‖ < 2 by simp; linarith)]
    simpa using hcore i (x - c i) (by linarith)
  -- the coefficient
  have hseg : ∀ᶠ A : Fin 6 → ℂ × ℂ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1,
      (∀ i, ∀ x ∈ closedBall (c i) 1, push χ (s • A) x ∈ ball (c i) 2 ×ˢ ball (0 : ℂ) r₀) ∧
        ∀ x ∈ K₃, push χ (s • A) x ∈ N ∩ q ⁻¹' O := by
    obtain ⟨ε, hε, hA⟩ := Metric.eventually_nhds_iff.1
      ((eventually_all.2 fun i => eventually_push_mem hχ.continuous
        (isCompact_closedBall (c i) 1) (V := ball (c i) 2 ×ˢ ball (0 : ℂ) r₀)
        (isOpen_ball.prod isOpen_ball)
        fun x hx => ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self hr₀⟩).and
          (eventually_push_mem hχ.continuous hK₃ hNO hK₃O))
    filter_upwards [Metric.ball_mem_nhds _ hε] with A hAε s hs
    refine hA ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (mem_ball_zero_iff.1 hAε)
  obtain ⟨A, ⟨hAN, hAL, hAinj, hAO, hAs, hAb⟩, hA2, hA3⟩ := exists_of_eventually_of_ae
    ((eventually_all.2 fun i => eventually_push_mem hχ.continuous
        (isCompact_closedBall (c i) 1) (V := ball (c i) 2 ×ˢ ball (0 : ℂ) r₀)
        (isOpen_ball.prod isOpen_ball)
        fun x hx => ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self hr₀⟩).and <|
      (eventually_push_eq_of_eq hq hχ.continuous hL hK sdiff_subset hKN hfree).and <|
      (eventually_injOn_push (hχ.of_le (by simp)) hK).and <|
      (eventually_push_mem hχ.continuous hK₃ hNO hK₃O).and <| hseg.and <|
      eventually_all.2 fun i => eventually_bijective_fderiv_pushMap ((hχi i).of_le (by simp))
        (isCompact_closedBall (c i) 1))
    ((ae_transverse_double hN hq hM (hχ.of_le (by simp)) Measure.addHaar).and
      (ae_not_triple hN hq hM (hχ.of_le (by simp)) Measure.addHaar))
  -- the changed discs
  let Φ : ι → ℂ × ℂ → ℂ × ℂ := fun i p => pushMap (χi i) A ((c i, 0) + p) - (c i, 0)
  have hΦ : ∀ i, ContDiff ℝ ∞ (Φ i) := fun i =>
    ((contDiff_pushMap (hχi i) A).comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hΦid : ∀ i (p : ℂ × ℂ), r₃ ≤ ‖p.1‖ → Φ i p = p := fun i p hp => by
    simp only [Φ, pushMap_eq_of_eq_zero A (hχi0 i ((c i, (0 : ℂ)) + p).1 (by simpa using hp)),
      add_sub_cancel_left]
  have hΦ0 : ∀ i {x : ℂ}, ‖x‖ < 2 → Φ i (x, 0) = push χ A (c i + x) - (c i, 0) := fun i x hx => by
    have hχe : χ (c i + x) = χi i (c i + x) := hχ_eq (by simpa using hx)
    simp only [Φ, Prod.mk_add_mk, add_zero, pushMap_apply_zero]
    simp [push, featurePerturb, quadFeatures, hχe]
  have hin : ∀ i {x : ℂ}, ‖x‖ ≤ 1 → c i + x ∈ K := fun i x hx =>
    mem_iUnion.2 ⟨i, by simpa [mem_closedBall, dist_eq_norm] using hx⟩
  have hbox : ∀ i {x : ℂ}, ‖x‖ ≤ 1 → push χ A (c i + x) - (c i, 0) ∈ S ∧
      ‖(push χ A (c i + x)).1 - c i‖ < 2 := fun i x hx => by
    obtain ⟨h1, h2⟩ := hAN i (c i + x) (by simpa [mem_closedBall, dist_eq_norm] using hx)
    rw [mem_ball, dist_eq_norm] at h1
    exact ⟨⟨mem_ball_zero_iff.2 h1, by simpa using h2⟩, h1⟩
  choose η hη hηr hreg using fun i => exists_thin_regular hr₀ hr₃ (hΦ i)
    (fun x hx => by rw [hΦ0 i (hx.trans_lt one_lt_two)]; exact (hbox i hx).1)
    (fun x hx => by
      have hd : HasFDerivAt (Φ i) (fderiv ℝ (pushMap (χi i) A) ((c i + x, (0 : ℂ)))) (x, 0) := by
        have h1 : HasFDerivAt (fun p : ℂ × ℂ => (c i, (0 : ℂ)) + p)
            (ContinuousLinearMap.id ℝ (ℂ × ℂ)) (x, 0) := (hasFDerivAt_id _).const_add _
        have h2 := ((contDiff_pushMap (hχi i) A).differentiable (by simp)
          ((c i, (0 : ℂ)) + (x, 0))).hasFDerivAt.comp (x, (0 : ℂ)) h1
        simpa [Φ, comp_def] using h2.sub_const (c i, (0 : ℂ))
      rw [hd.fderiv]
      exact hAb i _ (by simpa [mem_closedBall, dist_eq_norm] using hx))
    (hΦid i)
  obtain ⟨η₀, hη₀, hη₀r, hη₀le⟩ := exists_radius_le η hη hr₀
  set S' : Set (ℂ × ℂ) := ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) η₀
  have hS' : IsOpen S' := isOpen_ball.prod isOpen_ball
  have hregi : ∀ i, ∀ p ∈ S', Φ i p ∈ S ∧ Bijective (fderiv ℝ (Φ i) p) := fun i p hp =>
    hreg i p ⟨hp.1, ball_subset_ball (hη₀le i) hp.2⟩
  let G : ι → ℂ × ℂ → M := fun i p => h i (Φ i p)
  have hGs : ∀ i, ContMDiffOn 𝓘(ℝ, ℂ × ℂ) J ∞ (G i) S' := fun i =>
    (hsm i).comp (hΦ i).contMDiff.contMDiffOn fun p hp => (hregi i p hp).1
  have hGb : ∀ i, ∀ p ∈ S', Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (G i) p) := by
    intro i p hp
    show Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) J (h i ∘ Φ i) p)
    rw [mfderiv_comp p (((hsm i).contMDiffAt
      (hS.mem_nhds (hregi i p hp).1)).mdifferentiableAt (by simp))
      ((hΦ i).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (hbij i _ (hregi i p hp).1).comp (hregi i p hp).2
  have hGid : ∀ i (x v : ℂ), r₃ ≤ ‖x‖ → G i (x, v) = h i (x, v) := fun i x v hx => by
    simp only [G, hΦid i (x, v) hx]
  have hGor : ∀ i, ∀ p ∈ S',
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o (G i) p := fun i =>
    preservesAt_of_eq_near_rim hη₀ hr₃ (hGs i) (hGb i) (hGid i)
      (hor i _ ⟨by simp, mem_ball_self hr₀⟩)
  have hGq : ∀ i {x : ℂ}, ‖x‖ ≤ 1 → G i (x, 0) = q (push χ A (c i + x)) := fun i x hx => by
    rw [hqi i _ (hbox i hx).2]
    simp only [G, hΦ0 i (hx.trans_lt one_lt_two)]
  have hmem' : ∀ i {x : ℂ}, ‖x‖ ≤ 1 → push χ A (c i + x) ∈ N := fun i x hx =>
    mem_iUnion.2 ⟨i, hAN i (c i + x) (by simpa [mem_closedBall, dist_eq_norm] using hx)⟩
  -- double points
  have hc₂ : ∀ z ∈ coincidences G, c z.1.1 + z.1.2 ≠ c z.2.1 + z.2.2 ∧
      q (push χ A (c z.1.1 + z.1.2)) = q (push χ A (c z.2.1 + z.2.2)) ∧
      ‖z.1.2‖ < r₂ := by
    rintro ⟨⟨i, x⟩, ⟨j, y⟩⟩ ⟨hne, hx, hy, he⟩
    simp only at hne hx hy he ⊢
    rw [hGq i hx, hGq j hy] at he
    have hXY : c i + x ≠ c j + y := fun hXY => by
      obtain rfl : i = j := hsep (x := c i + x) (by simpa using hx.trans_lt one_lt_two)
        (by rw [hXY]; simpa using hy.trans_lt (by norm_num : (1 : ℝ) < 3))
      exact hne (by rw [add_left_cancel hXY])
    refine ⟨hXY, he, ?_⟩
    by_contra hle
    have hXL : c i + x ∈ L := by
      refine ⟨hin i hx, fun hmem => ?_⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
      rw [mem_ball, dist_eq_norm] at hk
      obtain rfl : i = k := hsep (x := c i + x) (by simpa using hx.trans_lt one_lt_two)
        (by linarith)
      exact hle (by simpa using hk)
    exact hXY (hAinj (hin i hx) (hin j hy) (hAL _ hXL _ (hin j hy) he))
  have hGtf : IsTransverseFamily J G η₀ := by
    refine ⟨hη₀, hGs, hGb, fun i p hp => hint i _ (hregi i p hp).1,
      fun z hz => (hc₂ z hz).2.2.trans hr₂1, fun z hz u w huw => ?_, fun z hz T hT => ?_,
      fun z hz z' hz' heq => ?_⟩
    · obtain ⟨hne, he, hlt⟩ := hc₂ z hz
      have hd : ∀ i {x : ℂ}, ‖x‖ ≤ 1 → ∀ v : ℂ,
          (show EM from mfderiv 𝓘(ℝ, ℂ) J (fun Z => q (push χ A Z)) (c i + x) v) =
            mfderiv 𝓘(ℝ, ℂ × ℂ) J (G i) (x, 0) (v, 0) := fun i x hx v => by
        have hF : MDifferentiableAt 𝓘(ℝ, ℂ) J (fun Z => q (push χ A Z)) (c i + x) :=
          ((hq _ (hmem' i hx)).contMDiffAt.mdifferentiableAt (by simp)).comp (c i + x)
            ((contDiff_push hχ A).differentiable (by simp) _).mdifferentiableAt
        have hG' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) J (G i) (x, 0) :=
          ((hGs i).contMDiffAt (hS'.mem_nhds ⟨by simpa using hx.trans_lt one_lt_two,
            mem_ball_self hη₀⟩)).mdifferentiableAt (by simp)
        have hev : (fun y => q (push χ A (c i + y))) =ᶠ[𝓝 x] fun y => G i (y, 0) := by
          have hcont : ContinuousAt (fun y => (push χ A (c i + y)).1 - c i) x :=
            (((contDiff_push hχ A).continuous.comp (continuous_const_add (c i))).fst.sub
              continuous_const).continuousAt
          filter_upwards [hcont.norm.preimage_mem_nhds (Iio_mem_nhds (hbox i hx).2),
            (isOpen_ball (α := ℂ) (x := 0) (ε := 2)).mem_nhds
              (mem_ball_zero_iff.2 (hx.trans_lt one_lt_two))] with y hy hy2
          rw [hqi i _ hy]
          simp only [G, hΦ0 i (mem_ball_zero_iff.1 hy2)]
        exact mfderiv_core_eq hF hG' hev v
      have hz1 := hz.2.1
      have hz2 := hz.2.2.1
      refine hA2 _ _ hne (hχne (i := z.1.1) (by simpa using hlt)) (hmem' _ hz1)
        (hmem' _ hz2) he u w ?_
      exact (hd _ hz1 u).trans (huw.trans (hd _ hz2 w).symm)
    · exact det_pos_of_preservesAt
        (hGor _ _ ⟨mem_ball_zero_iff.2 (hz.2.1.trans_lt one_lt_two), mem_ball_self hη₀⟩)
        (hGor _ _ ⟨mem_ball_zero_iff.2 (hz.2.2.1.trans_lt one_lt_two), mem_ball_self hη₀⟩)
        hz.2.2.2 hT
    · by_contra hne'
      obtain ⟨h12, e12, hlt1⟩ := hc₂ z hz
      obtain ⟨-, -, hlt2⟩ := hc₂ _ (IsTransverseFamily.swap_mem hz)
      obtain ⟨h13, e13, -⟩ := hc₂ z' hz'
      rw [← heq] at h13 e13
      refine hA3 _ _ _ h12 h13 ?_ (hχne (i := z.1.1) (by simpa using hlt1))
        (hχne (i := z.2.1) (by simpa using hlt2))
        (hmem' _ hz.2.1) (hmem' _ hz.2.2.1) (hmem' _ hz'.2.2.1) e13 (e12.symm.trans e13)
      intro h23
      have hii : z.2.1 = z'.2.1 := hsep (x := c z.2.1 + z.2.2)
        (by simpa using hz.2.2.1.trans_lt one_lt_two)
        (by rw [h23]; simpa using hz'.2.2.1.trans_lt (by norm_num : (1 : ℝ) < 3))
      rw [hii] at h23
      exact hne' (Prod.ext hii (add_left_cancel h23))
  obtain ⟨D, hD, hD0, ⟨r', hr', hDr⟩, -⟩ := exists_plumbedDiscs hGtf
  have hrim' : ∀ i (x v : ℂ), max r' r₃ ≤ ‖x‖ → D.toFun i (x, v) = h i (x, v) := fun i x v hx =>
    (hDr i x v ((le_max_left _ _).trans hx)).trans (hGid i x v ((le_max_right _ _).trans hx))
  refine ⟨D, hD.trans hη₀r, ⟨max r' r₃, max_lt hr' hr₃, hrim'⟩, fun i x hx => ?_, fun i =>
    preservesAt_of_eq_near_rim D.radius_pos (max_lt hr' hr₃) (D.contMDiffOn i)
      (D.bijective_mfderiv i) (hrim' i) (hor i _ ⟨by simp, mem_ball_self hr₀⟩), fun i => ?_⟩
  · rw [hD0]
    rcases le_or_gt ‖x‖ r₃ with hle | hgt
    · rw [hGq i hx.le]
      exact (hAO (c i + x) (mem_iUnion.2 ⟨i, by
        simpa [mem_closedBall, dist_eq_norm] using hle⟩)).2
    · rw [hGid i x 0 hgt.le]
      exact hcore i x hx
  -- the cores on their way
  let Ψ : ℝ × ℂ → ℂ × ℂ := fun p =>
    pushMap (χi i) (Real.smoothTransition p.1 • A) (c i + p.2, 0) - (c i, 0)
  have hsmooth : ContDiff ℝ ∞ Ψ := by
    have hz : ContDiff ℝ ∞ fun p : ℝ × ℂ => c i + p.2 := contDiff_const.add contDiff_snd
    exact (((hz.prodMk contDiff_const).add (ContDiff.sum fun j _ =>
      ((contDiff_pi.1 (contDiff_quadFeatures (hχi i)) j).comp hz).smul
        ((Real.smoothTransition.contDiff.comp contDiff_fst).smul
          (contDiff_const (c := A j))))).sub contDiff_const :)
  have hpush : ∀ t {x : ℂ}, ‖x‖ ≤ 1 →
      Ψ (t, x) = push χ (Real.smoothTransition t • A) (c i + x) - (c i, 0) := fun t x hx => by
    have hχe : χ (c i + x) = χi i (c i + x) := hχ_eq (by simpa using hx.trans_lt one_lt_two)
    simp only [Ψ, pushMap_apply_zero]
    simp [push, featurePerturb, quadFeatures, hχe]
  refine ⟨Ψ, r₃, hr₃, hsmooth, fun x => by simp [Ψ, pushMap], fun x hx => ?_, fun t x hx => ?_,
    fun t x hx => ?_⟩
  · rw [hD0]
    simp [G, Φ, Ψ]
  · simp only [Ψ, pushMap_eq_of_eq_zero (Real.smoothTransition t • A)
      (hχi0 i ((c i + x, (0 : ℂ))).1 (by simpa using hx))]
    simp
  · have hst : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    obtain ⟨h1, h2⟩ := (hAs _ hst).1 i (c i + x)
      (by simpa [mem_closedBall, dist_eq_norm] using hx)
    rw [mem_ball, dist_eq_norm] at h1
    rw [hpush t hx]
    refine ⟨⟨mem_ball_zero_iff.2 (by simpa using h1), by simpa using h2⟩, fun hx1 => ?_⟩
    rcases le_or_gt ‖x‖ r₃ with hle | hgt
    · have h3 := ((hAs _ hst).2 (c i + x) (mem_iUnion.2 ⟨i, by
        simpa [mem_closedBall, dist_eq_norm] using hle⟩)).2
      rwa [mem_preimage, hqi i _ h1] at h3
    · rw [← hpush t hx, show Ψ (t, x) = (x, 0) by
        simp only [Ψ, pushMap_eq_of_eq_zero (Real.smoothTransition t • A)
          (hχi0 i ((c i + x, (0 : ℂ))).1 (by simpa using hgt.le))]
        simp]
      exact hcore i x hx1

end DiscEmbedding

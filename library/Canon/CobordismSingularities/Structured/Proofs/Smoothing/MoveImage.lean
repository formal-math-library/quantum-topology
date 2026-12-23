import Canon.CobordismSingularities.Structured.Proofs.Excision.WallExtension
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedImage
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.StandardSequences
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The images of a move are banded

A move is, near every parameter, a family of immersions of the doubles of the strata which
respects supports, reflections and bands, so its images form a banded family, with a width smooth
in the parameter and at most that of the bands of the move.

## Main definitions

* `CobordismSingularities.StrataSmoothing.IsBandWidth`: a width of the bands of a move.

## Main results

* `StrataCoords.exists_smoothWidth`: a family banded near every parameter has a smooth width.
* `IsMove.exists_isBanded_moveImage`: the images of a move are banded.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Manifold Topology

namespace CobordismSingularities.StrataSmoothing

/-- A family banded near every parameter is banded with a smooth width below a given one. -/
theorem StrataCoords.exists_smoothWidth {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {k : ℕ} {B : StrataCoords E k} {d : Fin (k + 1) → ℕ} {S : Fin (k + 1) → Set (E × V)}
    {ε₀ : V → ℝ} (hε₀ : Continuous ε₀) (hpos : ∀ s, 0 < ε₀ s)
    (h : ∀ s, ∃ U, IsOpen U ∧ s ∈ U ∧ ∃ ε,
      B.IsBanded d (fun j ↦ S j ∩ Prod.snd ⁻¹' U) U ε) :
    ∃ ε : V → ℝ, ContDiff ℝ ∞ ε ∧ (∀ s, 0 < ε s) ∧ (∀ s, ε s ≤ ε₀ s) ∧
      B.IsBanded d S univ ε := by
  let Good : ℝ → V → Prop := fun c y ↦ ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc →
    ∀ e, (e, y) ∈ S j → |B.radial i e| < c → (B.proj i.succ e, y) ∈ S i.succ ∧
      (∀ a : ℝ, |a| < c → (B.slide i a e, y) ∈ S j) ∧
      (StrataCoords.tangent (S j) (e, y)).map (B.proj i.succ).toLinearMap =
        StrataCoords.tangent (S i.succ) (B.proj i.succ e, y)
  let t : V → Set ℝ := fun y ↦ {c | (0 < c ∧ c ≤ ε₀ y) ∧ Good c y}
  have ht : ∀ y, Convex ℝ (t y) := fun y ↦ by
    refine OrdConnected.convex (ordConnected_iff.2 fun a ha b hb _ c hc ↦ ?_)
    refine ⟨⟨ha.1.1.trans_le hc.1, hc.2.trans hb.1.2⟩, fun i j hij e he hr ↦ ?_⟩
    have hb' := hb.2 i j hij e he (hr.trans_le hc.2)
    exact ⟨hb'.1, fun a' ha' ↦ hb'.2.1 a' (ha'.trans_le hc.2), hb'.2.2⟩
  have hloc : ∀ y, ∃ c : ℝ, ∀ᶠ z in 𝓝 y, c ∈ t z := fun y ↦ by
    obtain ⟨U, hU, hyU, ε, hband⟩ := h y
    have hy := hband.width_pos y hyU
    refine ⟨min (ε y) (ε₀ y) / 2, ?_⟩
    have hlt : min (ε y) (ε₀ y) / 2 < min (ε y) (ε₀ y) := half_lt_self (lt_min hy (hpos y))
    filter_upwards [hU.mem_nhds hyU,
      continuousAt_const.eventually_lt (hband.continuous_width.continuousAt (hU.mem_nhds hyU))
        (hlt.trans_le (min_le_left _ _)),
      continuousAt_const.eventually_lt hε₀.continuousAt (hlt.trans_le (min_le_right _ _))]
      with z hz h1 h2
    refine ⟨⟨half_pos (lt_min hy (hpos y)), h2.le⟩, fun i j hij e he hr ↦ ?_⟩
    have he' : (e, z) ∈ S j ∩ Prod.snd ⁻¹' U := ⟨he, hz⟩
    refine ⟨(hband.proj_mem i j hij _ he' (hr.trans h1)).1,
      fun a ha ↦ (hband.slide_mem i j hij _ he' (hr.trans h1) a (ha.trans h1)).1, ?_⟩
    have hslice : ∀ (j) (q : E × V), q.2 ∈ U →
        StrataCoords.tangent (S j ∩ Prod.snd ⁻¹' U) q = StrataCoords.tangent (S j) q :=
      fun j q hq ↦ by
        show Submodule.span ℝ _ = Submodule.span ℝ _
        rw [show {e | (e, q.2) ∈ S j ∩ Prod.snd ⁻¹' U} = {e | (e, q.2) ∈ S j} from
          Set.ext fun e ↦ and_iff_left hq]
    have h3 := hband.submersive i j hij _ he' (hr.trans h1)
    rwa [hslice j _ hz, hslice i.succ (B.proj i.succ e, z) hz] at h3
  obtain ⟨g, hg⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, V) (n := (⊤ : ℕ∞)) ht hloc
  refine ⟨g, contMDiff_iff_contDiff.1 g.contMDiff, fun s ↦ (hg s).1.1, fun s ↦ (hg s).1.2, ?_⟩
  refine StrataCoords.IsBanded.of_locally isOpen_univ g.contMDiff.continuous.continuousOn
    (fun s _ ↦ (hg s).1.1) (fun _ _ _ ↦ trivial) fun s _ ↦ ?_
  obtain ⟨U, hU, hsU, ε, hband⟩ := h s
  have hslice : ∀ (j) (q : E × V), q.2 ∈ U →
      StrataCoords.tangent (S j ∩ Prod.snd ⁻¹' U) q = StrataCoords.tangent (S j) q :=
    fun j q hq ↦ by
      show Submodule.span ℝ _ = Submodule.span ℝ _
      rw [show {e | (e, q.2) ∈ S j ∩ Prod.snd ⁻¹' U} = {e | (e, q.2) ∈ S j} from
        Set.ext fun e ↦ and_iff_left hq]
  refine ⟨U, hU, hsU, ⟨hband.dom, hband.submanifold, hband.support, hband.flip_mem,
    fun i j hij q hq hb ↦ ⟨((hg q.2).2 i j hij q.1 hq.1 hb).1, hq.2⟩,
    fun i j hij q hq hb a ha ↦ ⟨((hg q.2).2 i j hij q.1 hq.1 hb).2.1 a ha, hq.2⟩,
    fun i j hij q hq hb ↦ ?_⟩, hU, g.contMDiff.continuous.continuousOn, fun s _ ↦ (hg s).1.1,
    hband.compact⟩
  rw [hslice j q hq.2, hslice i.succ (B.proj i.succ q.1, q.2) hq.2]
  exact ((hg q.2).2 i j hij q.1 hq.1 hb).2.2

variable {n k l N : ℕ} {X : StructuredSingularityDatum n (k + 1)}
  {u : ExtSimplex l → X.topBundle.Base} {C : Set (ExtSimplex l)}
  {σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ}

variable (X) in
/-- Within the width `ε` of a band a move commutes with the moves along the radial line and with
the projection to the deeper stratum, and outside it stays outside. -/
def IsBandWidth (u : ExtSimplex l → X.topBundle.Base) (C : Set (ExtSimplex l))
    (σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ) (ε : ExtSimplex l → ℝ) : Prop :=
  ∀ s ∈ C, ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ e ∈ doublePoints X j (u s),
    (|e (radialCoord k i)| < ε s →
      ((stratumCoords k ((i : ℕ) + 1)).indicator e ∈ doublePoints X i.succ (u s) ∧
        σ i.succ s ((stratumCoords k ((i : ℕ) + 1)).indicator e) =
          (stratumCoords k ((i : ℕ) + 1)).indicator (σ j s e)) ∧
      ∀ a, |a| < ε s → Function.update e (radialCoord k i) a ∈ doublePoints X j (u s) ∧
        σ j s (Function.update e (radialCoord k i) a) =
          Function.update (σ j s e) (radialCoord k i) a) ∧
    (ε s ≤ |e (radialCoord k i)| → ε s ≤ |σ j s e (radialCoord k i)|)

namespace IsBandWidth

variable {ε : ExtSimplex l → ℝ} (h : IsBandWidth X u C σ ε) {s : ExtSimplex l} (hs : s ∈ C)
  {i : Fin k} {j : Fin (k + 1)} (hij : j ≤ i.castSucc) {e : ℕ → ℝ}
  (he : e ∈ doublePoints X j (u s))
include h hs hij he

/-- Within the band a move keeps the radial coordinate. -/
theorem apply_radial (hb : |e (radialCoord k i)| < ε s) :
    σ j s e (radialCoord k i) = e (radialCoord k i) := by
  have := (((h s hs i j hij e he).1 hb).2 _ hb).2
  rw [Function.update_eq_self] at this
  have h' := congrFun this (radialCoord k i)
  rwa [Function.update_self] at h'

/-- What a move takes into the band was in it. -/
theorem abs_lt (hb : |σ j s e (radialCoord k i)| < ε s) : |e (radialCoord k i)| < ε s :=
  lt_of_not_ge fun h' ↦ not_le.2 hb ((h s hs i j hij e he).2 h')

end IsBandWidth

/-- A smaller width is a width. -/
theorem IsBandWidth.mono {ε ε' : ExtSimplex l → ℝ} (h : IsBandWidth X u C σ ε)
    (hle : ∀ s ∈ C, ε' s ≤ ε s) : IsBandWidth X u C σ ε' := by
  intro s hs i j hij e he
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · have hb' := hb.trans_le (hle s hs)
    exact ⟨((h s hs i j hij e he).1 hb').1,
      fun a ha ↦ ((h s hs i j hij e he).1 hb').2 a (ha.trans_le (hle s hs))⟩
  · rcases lt_or_ge |e (radialCoord k i)| (ε s) with hb' | hb'
    · rwa [h.apply_radial hs hij he hb']
    · exact (hle s hs).trans ((h s hs i j hij e he).2 hb')

/-- The slots left free are body coordinates. -/
theorem le_of_mem_freeSlots {k p : ℕ} (hp : p ∈ freeSlots k) : k ≤ p := by
  obtain ⟨q, rfl⟩ := hp
  exact Nat.le_add_right _ _

variable (X) in
/-- The doubles of the fibres over `u` on a set of parameters of the chart, in `ℝ^M`. -/
def doubleFamily (u : ExtSimplex l → X.topBundle.Base) (M : ℕ) (D : Set (Fin l → ℝ))
    (j : Fin (k + 1)) : Set ((Fin M → ℝ) × (Fin l → ℝ)) :=
  {q | q.2 ∈ D ∧ extendZero M q.1 ∈ doublePoints X j (u ((ExtSimplex.chart l).symm q.2))}

variable (X) in
/-- Wherever they lie in `ℝ^M` over an open set of parameters, the doubles are banded. -/
def HasBandedDoubles (u : ExtSimplex l → X.topBundle.Base) : Prop :=
  ∀ (M : ℕ) (hM : k ≤ M) (D : Set (Fin l → ℝ)), IsOpen D →
    (∀ s ∈ D, ∀ j, ∀ e ∈ doublePoints X j (u ((ExtSimplex.chart l).symm s)),
      ∃ e', e = extendZero M e') →
    ∃ ε, (standardCoords hM ∅ fun _ h ↦ h.elim).IsBanded (fun j : Fin (k + 1) ↦ k - (j : ℕ))
      (doubleFamily X u M D) D ε

/-- **The images of a move are banded**, with a smooth width which is one of its bands. -/
theorem IsMove.exists_isBanded_moveImage (h : IsMove X u univ N σ)
    (hA : HasBandedDoubles X u) :
    ∃ ε : (Fin l → ℝ) → ℝ, ContDiff ℝ ∞ ε ∧ (∀ s, 0 < ε s) ∧
      IsBandWidth X u univ σ (fun s ↦ ε (ExtSimplex.chart l s)) ∧
      (standardCoords h.le (freeSlots k) fun _ ↦ le_of_mem_freeSlots).IsBanded
        (fun j : Fin (k + 1) ↦ k - (j : ℕ)) (moveImage X u N σ) univ ε := by
  obtain ⟨ε₁, hε₁, hε₁0, hbw⟩ := h.bands
  change IsBandWidth X u univ σ ε₁ at hbw
  set ch := ExtSimplex.chart l
  set B := standardCoords h.le (freeSlots k) fun _ ↦ le_of_mem_freeSlots
  have hε₀ : Continuous fun v ↦ ε₁ (ch.symm v) :=
    (continuousOn_univ.1 hε₁).comp ch.symm.continuous
  suffices hloc : ∀ v, ∃ U, IsOpen U ∧ v ∈ U ∧ ∃ ε, B.IsBanded (fun j : Fin (k + 1) ↦ k - (j : ℕ))
      (fun j ↦ moveImage X u N σ j ∩ Prod.snd ⁻¹' U) U ε by
    obtain ⟨ε, hε, hε0, hle, hband⟩ :=
      StrataCoords.exists_smoothWidth hε₀ (fun v ↦ hε₁0 _ trivial) hloc
    refine ⟨ε, hε, hε0, hbw.mono fun s _ ↦ ?_, hband⟩
    simpa using hle (ch s)
  intro v
  choose U hU hvU Mj Ψ hMj hΨ hspec using fun j ↦ h.smooth j (ch.symm v) trivial
  set M := max k (Finset.univ.sup Mj)
  have hM : k ≤ M := le_max_left _ _
  have hMM : ∀ j, Mj j ≤ M := fun j ↦
    (Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)
  let D : Set (Fin l → ℝ) := ch.symm ⁻¹' ⋂ j, U j
  have hD : IsOpen D := (isOpen_iInter_of_finite hU).preimage ch.symm.continuous
  have hDU : ∀ y ∈ D, ∀ j, ch.symm y ∈ U j ∩ univ := fun y hy j ↦ ⟨mem_iInter.1 hy j, trivial⟩
  have hdbl : ∀ y ∈ D, ∀ j, ∀ e ∈ doublePoints X j (u (ch.symm y)),
      ∃ e', e = extendZero M e' := fun y hy j e he ↦ by
    obtain ⟨e', rfl⟩ := (hspec j _ (hDU y hy j)).1 e he
    exact ⟨padTo (Mj j) M e', (extendZero_padTo_of_le (hMM j) e').symm⟩
  obtain ⟨εA, hTA⟩ := hA M hM D hD hdbl
  refine ⟨D, hD, mem_iInter.2 hvU, fun y ↦ min (εA y) (ε₁ (ch.symm y)), ?_⟩
  have hT := hTA.mono_width (ε' := fun y ↦ min (εA y) (ε₁ (ch.symm y)))
    (fun y hy ↦ (hTA.continuous_width y hy).min hε₀.continuousWithinAt)
    (fun y hy ↦ lt_min (hTA.width_pos y hy) (hε₁0 _ trivial)) fun y _ ↦ min_le_left _ _
  let T := doubleFamily X u M D
  let Φ : Fin (k + 1) → (Fin M → ℝ) × (Fin l → ℝ) → (Fin N → ℝ) := fun j q ↦
    Ψ j (ch.symm q.2) (padTo M (Mj j) q.1)
  -- the values of the maps
  have hpad : ∀ j, ∀ q ∈ T j, extendZero (Mj j) (padTo M (Mj j) q.1) = extendZero M q.1 :=
    fun j q hq ↦ by
      obtain ⟨e', he'⟩ := (hspec j _ (hDU _ hq.1 j)).1 _ hq.2
      refine extendZero_padTo fun p hp ↦ ?_
      rw [he']
      exact dif_neg hp.not_gt
  have hval : ∀ j, ∀ q ∈ T j,
      σ j (ch.symm q.2) (extendZero M q.1) = extendZero N (Φ j q) := fun j q hq ↦ by
    rw [← hpad j q hq]
    refine ((hspec j _ (hDU _ hq.1 j)).2 _ ?_).1
    rw [hpad j q hq]
    exact hq.2
  have hrad : ∀ j, ∀ q ∈ T j, ∀ i, B.radial i (Φ j q) =
      σ j (ch.symm q.2) (extendZero M q.1) (radialCoord k i) := fun j q hq i ↦ by
    rw [hval j q hq, standardCoords_radial, extendZero_radialCoord h.le]
  let BM := standardCoords (k := k) hM ∅ fun _ h ↦ h.elim
  have hradM : ∀ (q : (Fin M → ℝ) × (Fin l → ℝ)) i,
      BM.radial i q.1 = extendZero M q.1 (radialCoord k i) := fun q i ↦ by
    rw [standardCoords_radial, extendZero_radialCoord hM]
  have hΦ : ∀ j, IsSmoothAlongFibres (Φ j) (Prod.snd ⁻¹' D) := fun j ↦
    (((isSmoothFamily_iff.1 (hΨ j)).comp_right
      (isOpen_univ.prod ((hU j).inter isOpen_univ)) (padTo M (Mj j))).pullback
        ch.symm.continuous).mono fun q hq ↦ ⟨trivial, hDU q.2 hq j⟩
  -- the derivatives are injective on the tangent spaces
  have hd : ∀ j, ∀ q ∈ T j, InjOn (fibreDeriv (Φ j) q) (StrataCoords.tangent (T j) q) := by
    intro j q hq
    set Pd := padTo M (Mj j)
    set A := Submodule.span ℝ (tangentConeAt ℝ
      {e' | extendZero (Mj j) e' ∈ doublePoints X j (u (ch.symm q.2))} (Pd q.1))
    have hderiv : fibreDeriv (Φ j) q = (fderiv ℝ (Ψ j (ch.symm q.2)) (Pd q.1)).comp Pd :=
      ((((hΨ j).1 _ (hDU _ hq.1 j)).differentiable (by simp) _).hasFDerivAt.comp q.1
        Pd.hasFDerivAt).fderiv
    have hto : StrataCoords.tangent (T j) q ≤ A.comap Pd.toLinearMap := by
      refine Submodule.span_le.2 fun w hw ↦ Submodule.subset_span (tangentConeAt_mono ?_
        (Pd.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hw))
      rintro _ ⟨e, he, rfl⟩
      show extendZero (Mj j) (Pd e) ∈ doublePoints X j (u (ch.symm q.2))
      rw [hpad j (e, q.2) he]
      exact he.2
    let R := (padTo (Mj j) M).comp Pd
    have hfix : ∀ e, (e, q.2) ∈ T j → R e = e := fun e he ↦ by
      refine extendZero_injective M ?_
      show extendZero M (padTo (Mj j) M (Pd e)) = _
      rw [extendZero_padTo_of_le (hMM j), hpad j (e, q.2) he]
    have hR : ∀ w ∈ StrataCoords.tangent (T j) q, R w = w := by
      have heq : EqOn R (ContinuousLinearMap.id ℝ _)
          (tangentConeAt ℝ {e | (e, q.2) ∈ T j} q.1) :=
        (R.hasFDerivAt.hasFDerivWithinAt.congr (fun e he ↦ (hfix e he).symm)
          (hfix q.1 hq).symm).unique_on (hasFDerivWithinAt_id q.1 _)
      exact fun w hw ↦ LinearMap.eqOn_span (f := R.toLinearMap) (g := LinearMap.id) heq hw
    intro w₁ hw₁ w₂ hw₂ hw
    rw [hderiv] at hw
    rw [← sub_eq_zero]
    have hmem := Submodule.sub_mem _ hw₁ hw₂
    have hz : Pd (w₁ - w₂) = 0 := ((hspec j _ (hDU _ hq.1 j)).2 _
      (by rw [hpad j q hq]; exact hq.2)).2 _ (hto hmem) (by
        rw [map_sub, map_sub]
        exact sub_eq_zero.2 hw)
    rw [← hR _ hmem]
    show padTo (Mj j) M (Pd (w₁ - w₂)) = 0
    rw [hz, map_zero]
  have hfree : ∀ j, ∀ q ∈ T j, ∀ p ∈ freeSlots k, extendZero N (Φ j q) p = 0 :=
    fun j q hq p hp ↦ by
      rw [← hval j q hq]
      exact h.support j _ trivial _ hq.2 p (Or.inl fun hp' ↦ hp'.2 hp)
  have hband : B.IsBanded (fun j : Fin (k + 1) ↦ k - (j : ℕ))
      (fun j ↦ (fun q ↦ (Φ j q, q.2)) '' T j) D (fun y ↦ min (εA y) (ε₁ (ch.symm y))) := by
    refine hT.image hT.continuous_width hT.width_pos hΦ ?_ hd ?_ ?_ ?_ ?_ ?_
    · intro j q hq q' hq' he
      obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
      refine Prod.ext (extendZero_injective M ?_) he2
      have hq'' : extendZero M q'.1 ∈ doublePoints X j (u (ch.symm q.2)) := by
        rw [show q.2 = q'.2 from he2]
        exact hq'.2
      refine h.injOn j _ trivial hq.2 hq'' ?_
      rw [hval j q hq, show q.2 = q'.2 from he2, hval j q' hq', show Φ j q = Φ j q' from he1]
    · refine fun j q hq ↦ proj_eq_self h.le _ j fun p hp ↦ ?_
      rw [← hval j q hq]
      exact h.support j _ trivial _ hq.2 p (Or.inl hp)
    · intro i j hij q hq
      refine extendZero_injective N ?_
      rw [← hval j _ (hT.flip_mem i j hij q hq), extendZero_flip, extendZero_flip, ← hval j q hq]
      exact h.flip j _ trivial _ hq.2 _ (radialCoord_lt hij)
    · intro i j hij q hq hb
      rw [hrad j q hq] at hb
      have hb' := hbw.abs_lt (mem_univ _) hij hq.2 (hb.trans_le (min_le_right _ _))
      rwa [hradM, ← hbw.apply_radial (mem_univ _) hij hq.2 hb']
    · intro i j hij q hq hb
      refine extendZero_injective N ?_
      rw [hradM] at hb
      have hq' := hT.proj_mem i j hij q hq (by rwa [hradM])
      rw [← hval i.succ _ hq', extendZero_proj h.le _ _ (hfree j q hq),
        extendZero_proj hM _ _ (fun p hp ↦ hp.elim), ← hval j q hq, Fin.val_succ]
      exact (((hbw _ (mem_univ _) i j hij _ hq.2).1 (hb.trans_le (min_le_right _ _))).1).2
    · intro i j hij q hq hb a ha
      refine ⟨ha, extendZero_injective N ?_⟩
      have hq' := hT.slide_mem i j hij q hq hb a ha
      rw [hradM] at hb
      rw [← hval j _ hq', extendZero_slide, extendZero_slide, ← hval j q hq]
      exact (((hbw _ (mem_univ _) i j hij _ hq.2).1 (hb.trans_le (min_le_right _ _))).2 a
        (ha.trans_le (min_le_right _ _))).2
  convert hband using 1
  funext j
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨e, he, hex⟩, hy⟩
    obtain ⟨e', rfl⟩ := hdbl y hy j e he
    exact ⟨(e', y), ⟨hy, he⟩,
      Prod.ext (extendZero_injective N ((hval j (e', y) ⟨hy, he⟩).symm.trans hex)) rfl⟩
  · rintro ⟨q, hq, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨⟨_, hq.2, hval j q hq⟩, hq.1⟩

end CobordismSingularities.StrataSmoothing

/-
A band in a part of a band with an essential loop.
-/
import Canon.Bridge.Proofs.AnnulusLemma.BandLevel
import Canon.Bridge.Proofs.AnnulusLemma.DualAnnulus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A band in a part of a band

An essential loop of the cylinder separates its ends. So a connected open part of a band of the
boundary with a loop that is not null-homotopic holds a band: a smooth level of a signed distance
to the loop has an essential curve there.

## Main results

* `AnnulusLemma.not_joinedIn_of_loop`: an essential loop of the cylinder separates its ends.
* `AnnulusLemma.exists_band_of_loop`: the band.
-/

open Set Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (manifoldBoundary)
open scoped Real Manifold ContDiff

noncomputable section

namespace AnnulusLemma

/-- **An essential loop of the cylinder separates its ends.** -/
theorem not_joinedIn_of_loop {w : Circle × ℝ} (l : Path w w)
    (hl : qmk l ≠ Quotient.refl w) {M : ℝ} (hM : ∀ u, |(l u).2| < M) :
    ¬ JoinedIn (range l)ᶜ ((1 : Circle), -M) (1, M) := by
  rintro ⟨γ, hγ⟩
  let J : Circle × ℝ → ℂ := fun p => (Real.exp p.2 : ℂ) * (p.1 : ℂ)
  have hJc : Continuous J := by fun_prop
  have hJn : ∀ p, ‖J p‖ = Real.exp p.2 := fun p => by simp [J, Circle.norm_coe]
  have hJi : Injective J := fun p q hpq => by
    have h2 : p.2 = q.2 := Real.exp_injective (by rw [← hJn, ← hJn, hpq])
    refine Prod.ext (Subtype.ext (mul_left_cancel₀ ?_ (hpq.trans (by rw [h2]) :
      (Real.exp p.2 : ℂ) * (p.1 : ℂ) = Real.exp p.2 * (q.1 : ℂ)))) h2
    exact_mod_cast (Real.exp_pos _).ne'
  -- a path from the origin to far out off the loop
  let p : Path (0 : ℂ) (J (1, M)) := (Path.segment 0 (J (1, -M))).trans (γ.map hJc)
  have hp : ∀ t s, p t - J (l s) ≠ 0 := fun t s => by
    rw [sub_ne_zero]
    intro h
    have ht : p t ∈ range p := mem_range_self t
    simp only [p, Path.trans_range] at ht
    rcases ht with ht | ⟨v, hv⟩
    · rw [Path.range_segment] at ht
      have h1 : (p t : ℂ) ∈ Metric.closedBall (0 : ℂ) (Real.exp (-M)) :=
        (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self (Real.exp_pos _).le)
          (mem_closedBall_zero_iff.2 (hJn _).le) ht
      rw [h, mem_closedBall_zero_iff, hJn, Real.exp_le_exp] at h1
      linarith [(abs_lt.1 (hM s)).1]
    · exact hγ v ⟨s, (hJi (show J (γ v) = J (l s) from hv.trans h)).symm⟩
  have hmem : ∀ z : ℂ, z ≠ 0 → z / (‖z‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun z hz =>
    mem_sphere_zero_iff_norm.2 (by simp [hz])
  let v : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun x => p (unitInterval.symm x.1) - J (l x.2),
      (p.continuous.comp (unitInterval.continuous_symm.comp continuous_fst)).sub
        (hJc.comp (l.continuous.comp continuous_snd))⟩
  have hv : ∀ x, v x ≠ 0 := fun x => hp _ _
  have hdir : Continuous fun x => v x / (‖v x‖ : ℂ) :=
    v.continuous.div (Complex.continuous_ofReal.comp v.continuous.norm)
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hv x))
  let H : C(unitInterval × unitInterval, Circle) :=
    ⟨fun x => ⟨v x / (‖v x‖ : ℂ), hmem _ (hv x)⟩, hdir.subtype_mk _⟩
  -- far out the directions have a continuous argument
  have hre : ∀ s, 0 < ((H (0, s) : Circle) : ℂ).re := fun s => by
    show 0 < ((p (unitInterval.symm 0) - J (l s)) /
      ((‖p (unitInterval.symm 0) - J (l s)‖ : ℝ) : ℂ)).re
    rw [unitInterval.symm_zero, p.target, Complex.div_ofReal_re]
    refine div_pos ?_ (norm_pos_iff.2 (by simpa using hp 1 s))
    have h1 := (Complex.re_le_norm (J (l s))).trans_lt ((hJn (l s)).trans_lt
      (Real.exp_lt_exp.2 (abs_lt.1 (hM s)).2))
    rw [Complex.sub_re, show (J (1, M)).re = Real.exp M by simp [J, Complex.exp_ofReal_re]]
    linarith
  let f : C(unitInterval, ℝ) :=
    ⟨fun s => Complex.arg ((H (0, s) : Circle) : ℂ), continuous_iff_continuousAt.2 fun s =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hre s)))).comp
        (f := fun s => ((H (0, s) : Circle) : ℂ)) (by fun_prop)⟩
  have hcov := Circle.isCoveringMap_exp
  have hf : ∀ s, H (0, s) = Circle.exp (f s) := fun s => (Circle.exp_arg _).symm
  set Ĥ := hcov.liftHomotopy H f hf
  have hĤ : ∀ x, Circle.exp (Ĥ x) = H x := congrFun (hcov.liftHomotopy_lifts H f hf)
  have hends : ∀ t, H (t, 0) = H (t, 1) := fun t => Subtype.ext <| by
    show v (t, 0) / (‖v (t, 0)‖ : ℂ) = v (t, 1) / (‖v (t, 1)‖ : ℂ)
    have hv01 : v (t, 0) = v (t, 1) := by
      show p _ - J (l 0) = p _ - J (l 1)
      rw [l.source, l.target]
    rw [hv01]
  have hper : Ĥ (1, 0) = Ĥ (1, 1) := congrFun (hcov.eq_of_comp_eq
    (g₁ := fun t => Ĥ (t, 0)) (g₂ := fun t => Ĥ (t, 1)) (by fun_prop) (by fun_prop)
    (funext fun t => by simp only [comp_apply, hĤ, hends]) 0 (by
      rw [hcov.liftHomotopy_zero, hcov.liftHomotopy_zero]
      show Complex.arg ((H (0, 0) : Circle) : ℂ) = Complex.arg ((H (0, 1) : Circle) : ℂ)
      rw [hends])) 1
  -- the loop lifts to a loop
  have hlift : ∀ s, Circle.exp (Ĥ (1, s) + π) = (l s).1 := fun s => Subtype.ext <| by
    have h : ((Circle.exp (Ĥ (1, s)) : Circle) : ℂ) =
        (p (unitInterval.symm 1) - J (l s)) /
          ((‖p (unitInterval.symm 1) - J (l s)‖ : ℝ) : ℂ) := congrArg Subtype.val (hĤ (1, s))
    rw [unitInterval.symm_one, p.source, zero_sub, norm_neg, hJn] at h
    have he : (Real.exp (l s).2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    rw [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      ← Circle.coe_exp, h]
    simp only [J]
    field_simp
  refine hl ?_
  let P : Path ((Ĥ (1, 0) + π, w.2) : ℝ × ℝ) (Ĥ (1, 0) + π, w.2) :=
    { toFun := fun s => (Ĥ (1, s) + π, (l s).2)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [hper] }
  exact qmk_eq_of_lift P (Path.refl _) (fun s => Prod.ext (hlift s) rfl) fun s =>
    Prod.ext ((hlift 0).trans (congrArg Prod.fst l.source)) rfl

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

/-- **A band in a part of a band**: a connected open part `Q` of the band `b` with a loop `α` that
is not null-homotopic holds a band, to which `α` is carried by a path in `Q` as a non-zero power
of the core, and a path in `b` carries the core of `b` to that core up to sign. -/
theorem exists_band_of_loop (b : C(Circle × ℝ, X)) (hb : IsEmbedding b)
    (hbB : range b ⊆ manifoldBoundary 3 X)
    (hbo : IsOpen (Subtype.val ⁻¹' range b : Set (manifoldBoundary 3 X))) {Q : Set X}
    (hQb : Q ⊆ range b) (hQo : IsOpen (Subtype.val ⁻¹' Q : Set (manifoldBoundary 3 X)))
    (hQc : IsPreconnected Q) {x : X} (α : Path x x) (hα : ∀ u, α u ∈ Q)
    (hne : qmk α ≠ Quotient.refl x) :
    ∃ (η : C(Circle × ℝ, X)) (θ : Path x (η (1, 0))) (n : ℤ) (τ : Path (η (1, 0)) (b (1, 0))),
      IsEmbedding η ∧ range η ⊆ Q ∧
        IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 X)) ∧
        (∀ u, θ u ∈ Q) ∧ n ≠ 0 ∧
        FundamentalGroup.fromPath (((qmk θ).symm.trans (qmk α)).trans (qmk θ)) =
          coreClass η ^ n ∧
        (∀ u, τ u ∈ range b) ∧
        (FundamentalGroup.fromPath (((qmk τ).trans (coreClass b).toPath).trans (qmk τ).symm) =
            coreClass η ∨
          FundamentalGroup.fromPath (((qmk τ).trans (coreClass b).toPath).trans (qmk τ).symm) =
            (coreClass η)⁻¹) := by
  classical
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  obtain ⟨O, hO, hOQ⟩ := isOpen_induced_iff.1 hQo
  set W : Set (Circle × ℝ) := b ⁻¹' Q
  have hW : IsOpen W := by
    have : W = b ⁻¹' O := ext fun z =>
      (Set.ext_iff.1 hOQ ⟨b z, hbB (mem_range_self z)⟩).symm
    exact this ▸ hO.preimage b.continuous
  have hWQ : b '' W = Q := image_preimage_eq_of_subset hQb
  -- the loop in the cylinder
  let pull : C(unitInterval, Circle × ℝ) :=
    ⟨fun u => hb.toHomeomorph.symm ⟨α u, hQb (hα u)⟩, by fun_prop⟩
  have hpull : ∀ u, b (pull u) = α u := fun u =>
    congrArg Subtype.val (hb.toHomeomorph.apply_symm_apply ⟨α u, hQb (hα u)⟩)
  let l : Path (pull 0) (pull 0) :=
    ⟨pull, rfl, hb.injective (show b (pull 1) = b (pull 0) by rw [hpull, hpull, α.source, α.target])⟩
  have hlW : range l ⊆ W := range_subset_iff.2 fun u => show b (pull u) ∈ Q by
    rw [hpull]; exact hα u
  have hl : qmk l ≠ Quotient.refl (pull 0) := fun h => hne <| by
    have h' : qmk (l.map b.continuous) = qmk ((Path.refl (pull 0)).map b.continuous) :=
      congrArg (fun q : Quotient (pull 0) (pull 0) => q.map b) h
    have hx : x = b (pull 0) := by rw [hpull, α.source]
    refine Eq.trans ?_ ((congrArg (Path.Homotopic.Quotient.cast · hx hx) h').trans ?_)
    · exact congrArg qmk (Path.ext (funext fun u => (hpull u).symm))
    · exact congrArg qmk (Path.ext (funext fun _ => hx.symm))
  -- a signed distance to the loop
  have hK : IsCompact (range l) := isCompact_range l.continuous
  obtain ⟨ε, hε, hεW⟩ := hK.exists_thickening_subset_open hW hlW
  obtain ⟨R, hR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall 0
  set M : ℝ := R + ε
  have hM : ∀ u, |(l u).2| ≤ M - ε := fun u => by
    have := hR ⟨l u, mem_range_self u, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this
    linarith
  have hM0 : 0 < M := by linarith [hM 0, abs_nonneg (l 0).2]
  let δ : Circle × ℝ → ℝ := fun z => min 1 (Metric.infDist z (range l) / ε)
  have hδ : Continuous δ := by fun_prop
  have hδfar : ∀ z : Circle × ℝ, M ≤ |z.2| → δ z = 1 ∧ z ∉ range l := fun z hz => by
    have hd : ε ≤ Metric.infDist z (range l) := by
      rw [Metric.le_infDist (range_nonempty l)]
      rintro _ ⟨u, rfl⟩
      have h1 : dist z.2 (l u).2 ≤ dist z (l u) := le_max_right _ _
      have h2 : |z.2| - |(l u).2| ≤ dist z.2 (l u).2 := by
        rw [Real.dist_eq]; exact abs_sub_abs_le_abs_sub _ _
      linarith [hM u]
    refine ⟨min_eq_left ((one_le_div₀ hε).2 hd), ?_⟩
    rintro ⟨u, rfl⟩
    linarith [hM u]
  set Z : Set (Circle × ℝ) := connectedComponentIn (range l)ᶜ (1, -M)
  have hlC : IsOpen (range l)ᶜ := hK.isClosed.isOpen_compl
  have hZo : IsOpen Z := hlC.connectedComponentIn
  have hfr : ∀ z ∈ frontier Z, -δ z = δ z := fun z hz => by
    have hzl : z ∈ range l := by
      by_contra hzl
      obtain ⟨y, hy, hyZ⟩ := mem_closure_iff.1 hz.1 _ hlC.connectedComponentIn
        (mem_connectedComponentIn (F := (range l)ᶜ) hzl)
      refine hz.2 (hZo.interior_eq.symm ▸ show z ∈ Z from ?_)
      show z ∈ connectedComponentIn _ _
      rw [connectedComponentIn_eq hyZ, ← connectedComponentIn_eq hy]
      exact mem_connectedComponentIn hzl
    simp [δ, Metric.infDist_zero_of_mem hzl]
  let F : C(Circle × ℝ, ℝ) :=
    ⟨fun z => if z ∈ Z then -δ z else δ z, continuous_if hfr hδ.neg.continuousOn hδ.continuousOn⟩
  have hbot : ∀ z : Circle, (z, -M) ∈ Z := fun z => by
    refine (isPreconnected_univ.prod (isPreconnected_singleton (x := -M))).subset_connectedComponentIn
      (show ((1 : Circle), -M) ∈ univ ×ˢ {-M} from ⟨trivial, rfl⟩) ?_ ⟨trivial, rfl⟩
    rintro ⟨z, h⟩ ⟨-, (rfl : h = -M)⟩
    exact (hδfar _ (by simp [abs_of_pos hM0])).2
  have htop : ∀ z : Circle, (z, M) ∉ Z := fun z hz => by
    have h1 : ((1 : Circle), M) ∈ Z := by
      show _ ∈ connectedComponentIn _ _
      rw [connectedComponentIn_eq hz]
      refine (isPreconnected_univ.prod (isPreconnected_singleton (x := M))
        ).subset_connectedComponentIn (show (z, M) ∈ univ ×ˢ {M} from ⟨trivial, rfl⟩) ?_
        ⟨trivial, rfl⟩
      rintro ⟨z, h⟩ ⟨-, (rfl : h = M)⟩
      exact (hδfar _ (by simp [abs_of_pos hM0])).2
    refine not_joinedIn_of_loop l hl (fun u => (hM u).trans_lt (sub_lt_self M hε)) ?_
    have hb0 : ((1 : Circle), -M) ∈ (range l)ᶜ := (hδfar _ (by simp [abs_of_pos hM0])).2
    exact ((hlC.connectedComponentIn.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hb0)).joinedIn _ (hbot 1) _ h1).mono
        (connectedComponentIn_subset _ _)
  -- the band rescaled
  let r : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr
    ((Homeomorph.mulLeft₀ (2 * M) (by positivity)).trans (Homeomorph.addRight (-M)))
  let b' : C(Circle × ℝ, X) := b.comp ⟨r, r.continuous⟩
  have hr : range b' = range b := by
    show range (b ∘ r) = _
    rw [range_comp, r.range_coe, image_univ]
  have hr0 : ∀ z : Circle, r (z, 0) = (z, -M) := fun z =>
    Prod.ext rfl (show 2 * M * 0 + -M = -M by ring)
  have hr1 : ∀ z : Circle, r (z, 1) = (z, M) := fun z =>
    Prod.ext rfl (show 2 * M * 1 + -M = M by ring)
  obtain ⟨η, U, σ, φ, α', hη, hsub, hηo, -, -, hclass⟩ := exists_bandLevel_of_height b'
    (hb.comp r.isEmbedding) (hr ▸ hbB) (hr ▸ hbo) (F.comp ⟨r, r.continuous⟩)
    (fun z => by
      show (if r (z, 0) ∈ Z then -δ (r (z, 0)) else δ (r (z, 0))) ≤ -1
      rw [hr0, if_pos (hbot z), (hδfar _ (by simp [abs_of_pos hM0])).1])
    (fun z => by
      show 1 ≤ (if r (z, 1) ∈ Z then -δ (r (z, 1)) else δ (r (z, 1)))
      rw [hr1, if_neg (htop z), (hδfar _ (by simp [abs_of_pos hM0])).1])
  have hηQ : range η ⊆ Q := hsub.trans <| by
    rintro _ ⟨z, hz, rfl⟩
    refine hεW ((Metric.mem_thickening_iff_infDist_lt (range_nonempty l)).2 ?_)
    have hlt : δ (r z) < 1 := by
      have h0 : 0 ≤ δ (r z) := le_min zero_le_one (div_nonneg Metric.infDist_nonneg hε.le)
      change |if r z ∈ Z then -δ (r z) else δ (r z)| < 1 at hz
      split_ifs at hz
      · rwa [abs_neg, abs_of_nonneg h0] at hz
      · rwa [abs_of_nonneg h0] at hz
    rcases min_lt_iff.1 hlt with h | h
    · exact absurd h (lt_irrefl 1)
    · exact (div_lt_one hε).1 h
  -- paths in the band are powers of its core
  have hcb : ∀ {y : X} (ζ : Path y y) (τ : Path y (b (1, 0))), (∀ u, ζ u ∈ range b) →
      (∀ u, τ u ∈ range b) → ∃ k : ℤ, FundamentalGroup.fundamentalGroupMulEquivOfPath τ
        (FundamentalGroup.fromPath (qmk ζ)) = coreClass b ^ k := fun {y} ζ τ hζ hτ => by
    let L : Path (b (1, 0)) (b (1, 0)) := τ.symm.trans (ζ.trans τ)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
      (fromPath_mem_zpowers_of_range b hb (0 : ℝ) L fun u => by
        have hu : L u ∈ range L := mem_range_self u
        simp only [L, Path.trans_range, Path.symm_range] at hu
        rcases hu with ⟨v, hv⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
        exacts [hv ▸ hτ v, hv ▸ hζ v, hv ▸ hτ v])
    refine ⟨k, Eq.trans ?_ hk.symm⟩
    show (qmk τ).symm.trans ((qmk ζ).trans (qmk τ)) = qmk L
    simp only [L, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  -- the core of the band is not null-homotopic
  have hbne : coreClass b ≠ 1 := fun h => hne <| by
    obtain ⟨v, hv⟩ := hQb (hα 0)
    obtain ⟨γ⟩ := PathConnectedSpace.joined v ((1 : Circle), (0 : ℝ))
    let τ : Path x (b (1, 0)) := (γ.map b.continuous).cast (by rw [hv, α.source]) rfl
    obtain ⟨k, hk⟩ := hcb α τ (fun u => hQb (hα u)) fun u => mem_range_self _
    rw [h, one_zpow, ← map_one (FundamentalGroup.fundamentalGroupMulEquivOfPath τ)] at hk
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath τ).injective hk
  -- the core of the new band in the old
  let e : C(Circle, Circle × ℝ) :=
    ⟨fun z => hb.toHomeomorph.symm ⟨η (z, 0), hQb (hηQ (mem_range_self _))⟩, by fun_prop⟩
  have he : ∀ z, b (e z) = η (z, 0) := fun z => congrArg Subtype.val
    (hb.toHomeomorph.apply_symm_apply ⟨η (z, 0), hQb (hηQ (mem_range_self _))⟩)
  have hei : Injective e := fun z w h => congrArg Prod.fst (hη.injective
    (show η (z, 0) = η (w, 0) by rw [← he, ← he, h]))
  have hene : Canon.curveClass e ≠ 1 := fun h => by
    have h' := (congrArg (FundamentalGroup.map b (e 1)) h).trans
      (map_one (FundamentalGroup.map b (e 1)))
    have h2 : ∀ c : C(Circle, X), c = b.comp e → Canon.curveClass c = 1 := by
      rintro _ rfl
      exact h'
    have hη1 : coreClass η = 1 := h2 _ (ContinuousMap.ext fun z => (he z).symm)
    have hb'1 : coreClass b' = 1 := by
      have hc1 : FundamentalGroup.fromPath
          (((qmk α').trans (coreClass η).toPath).trans (qmk α').symm) = 1 :=
        (mulEquivOfPath_symm_apply α' _).symm.trans (by rw [hη1, map_one])
      exact hclass.elim (fun h => h.symm.trans hc1) fun h => inv_eq_one.1 (h.symm.trans hc1)
    refine hbne ((parallelClass_eq b (-M)).symm.trans ?_)
    suffices h1 : Canon.curveClass (parallel b (-M)) = 1 by rw [h1]; exact map_one _
    have h3 : ∀ c : C(Circle, X), c = parallel b' 0 → Canon.curveClass c = 1 := by
      rintro _ rfl
      exact hb'1
    exact h3 _ (ContinuousMap.ext fun z => (congrArg b (hr0 z)).symm)
  obtain ⟨a, ha⟩ := exists_conj_curveClass e hei hene
  let τ : Path (η (1, 0)) (b (1, 0)) := (a.map b.continuous).symm.cast (he 1).symm rfl
  have hτb : ∀ u, τ u ∈ range b := fun u => mem_range_self _
  let conj := FundamentalGroup.fundamentalGroupMulEquivOfPath τ
  have hca : conj (coreClass η) = coreClass b ∨ conj (coreClass η) = (coreClass b)⁻¹ := by
    have key : conj (coreClass η) = FundamentalGroup.map b ((1 : Circle), (0 : ℝ))
        (FundamentalGroup.fromPath
          (((qmk a).trans (Canon.curveClass e).toPath).trans (qmk a).symm)) := by
      have gen : ∀ {y : X} (h : y = b (e 1)) (L : Path y y),
          (∀ u, L u = b (e (Canon.circlePath u))) →
          (qmk ((a.map b.continuous).symm.cast h rfl)).symm.trans
              ((qmk L).trans (qmk ((a.map b.continuous).symm.cast h rfl))) =
            (((qmk a).trans (qmk (Canon.circlePath.map e.continuous))).trans (qmk a).symm).map b := by
        rintro y rfl L hL
        obtain rfl : L = (Canon.circlePath.map e.continuous).map b.continuous :=
          Path.ext (funext hL)
        rw [Path.cast_rfl_rfl, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm,
          ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.map_trans]
        rfl
      exact gen (he 1).symm _ fun u => (he _).symm
    rcases ha with h | h
    · exact Or.inl (key.trans (congrArg (FundamentalGroup.map b ((1 : Circle), (0 : ℝ))) h))
    · exact Or.inr ((key.trans (congrArg (FundamentalGroup.map b ((1 : Circle), (0 : ℝ))) h)).trans
        (map_inv (FundamentalGroup.map b ((1 : Circle), (0 : ℝ))) _))
  obtain ⟨ι, hι, hcι⟩ : ∃ ι : ℤ, ι ≠ 0 ∧ conj (coreClass η ^ ι) = coreClass b := by
    rcases hca with h | h
    exacts [⟨1, one_ne_zero, by rw [zpow_one, h]⟩,
      ⟨-1, by norm_num, by rw [zpow_neg_one, map_inv, h, inv_inv]⟩]
  -- the path in the part
  have hWc : IsPreconnected W := hb.isInducing.isPreconnected_image.1 (hWQ.symm ▸ hQc)
  have hx0 : pull 0 ∈ W := hlW ⟨0, rfl⟩
  have hy0 : e 1 ∈ W := show b (e 1) ∈ Q by rw [he]; exact hηQ (mem_range_self _)
  obtain ⟨γ, hγ⟩ :=
    (hW.isConnected_iff_isPathConnected.1 ⟨⟨_, hx0⟩, hWc⟩).joinedIn _ hx0 _ hy0
  let θ : Path x (η (1, 0)) :=
    (γ.map b.continuous).cast (by rw [hpull, α.source]) (he 1).symm
  obtain ⟨k, hk⟩ := hcb α (θ.trans τ) (fun u => hQb (hα u)) fun u => by
    have hu : θ.trans τ u ∈ range (θ.trans τ) := mem_range_self u
    rw [Path.trans_range] at hu
    rcases hu with ⟨v, hv⟩ | ⟨v, hv⟩
    exacts [hv ▸ mem_range_self _, hv ▸ hτb v]
  refine ⟨η, θ, ι * k, τ, hη, hηQ, hηo, fun u => hγ u, mul_ne_zero hι fun h => ?_,
    conj.injective ?_, hτb, ?_⟩
  · rw [h, zpow_zero, ← map_one (FundamentalGroup.fundamentalGroupMulEquivOfPath (θ.trans τ))] at hk
    exact hne ((FundamentalGroup.fundamentalGroupMulEquivOfPath (θ.trans τ)).injective hk)
  · rw [zpow_mul, map_zpow, hcι, ← hk]
    show (qmk τ).symm.trans ((((qmk θ).symm.trans (qmk α)).trans (qmk θ)).trans (qmk τ)) =
      (qmk (θ.trans τ)).symm.trans ((qmk α).trans (qmk (θ.trans τ)))
    have hst : (qmk (θ.trans τ)).symm = (qmk τ).symm.trans (qmk θ).symm := by
      rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm]
    rw [hst]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  · have hinv : FundamentalGroup.fromPath
        (((qmk τ).trans (coreClass b).toPath).trans (qmk τ).symm) = conj.symm (coreClass b) := by
      refine (conj.symm_apply_eq.2 ?_).symm
      show _ = (qmk τ).symm.trans ((((qmk τ).trans (coreClass b).toPath).trans (qmk τ).symm).trans
        (qmk τ))
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    refine hca.imp (fun h => hinv.trans (by rw [← h, MulEquiv.symm_apply_apply])) fun h =>
      hinv.trans (conj.symm_apply_eq.2 (by rw [map_inv, h, inv_inv]))

end AnnulusLemma

/-
Arcs of a curve homotopic into a disc of a system give returns.
-/
import Canon.Bridge.Proofs.Waldhausen.ReturnNull
import Canon.Lemmas.Topology.DiscCone
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# Arcs homotopic into a disc

Suppose that an arc of a curve of the surface joins two points of a rim and is homotopic, in the
surface with the discs, to a path of the disc.  Prolonged a little and closed up beside the rim it
gives a loop there that bounds and meets the rims only inside the arc; adjacent crossings of this
loop are a return that makes null pairs with all paths of its rim.

## Main results

* `WaldhausenSphere.homotopic_of_mem_spoke`: paths in one thin spoke are homotopic.
* `WaldhausenSphere.DiscSystem.exists_return_of_homotopic`: the return.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace WaldhausenSphere

open DiscSystem (spoke)

/-- Paths that factor through a simply connected space with the same ends there are homotopic. -/
theorem homotopic_of_factor {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (f : C(X, Y)) {y₀ y₁ : Y} {p q : Path y₀ y₁} {p' q' : C(I, X)}
    (h₀ : p' 0 = q' 0) (h₁ : p' 1 = q' 1) (hp : ∀ t, f (p' t) = p t) (hq : ∀ t, f (q' t) = q t) :
    p.Homotopic q := by
  let P : Path (p' 0) (p' 1) := ⟨p', rfl, rfl⟩
  let Q : Path (p' 0) (p' 1) := ⟨q', h₀.symm, h₁.symm⟩
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic P Q
  exact ⟨{
    toFun := fun z => f (K z)
    continuous_toFun := f.continuous.comp K.continuous
    map_zero_left := fun t => by
      rw [K.apply_zero]
      exact hp t
    map_one_left := fun t => by
      rw [K.apply_one]
      exact hq t
    prop' := fun s t ht => (congrArg f (K.prop' s t ht)).trans (hp t) }⟩

/-- A null-homotopic loop bounds a disc, read by the angle. -/
theorem exists_disc_of_homotopic_refl {X : Type*} [TopologicalSpace X] {x : X} {p : Path x x}
    (h : p.Homotopic (Path.refl x)) :
    ∃ F : ℂ → X, Continuous F ∧
      ∀ t ∈ Icc (0 : ℝ) 1, F (Circle.exp (2 * π * t)) = p.extend t := by
  have hn : p.circleCurve.Nullhomotopic := ⟨x, by
    have h1 := homotopic_circleCurve h
    rwa [show (Path.refl x).circleCurve = ContinuousMap.const Circle x from
      ContinuousMap.ext fun z => by
        obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
        simp [Path.circleCurve_exp]] at h1⟩
  obtain ⟨g, hg⟩ := (Circle.nullhomotopic_iff_exists_extension_closedBall _).1 hn
  obtain ⟨hc, hm, hid⟩ := toDisc_spec
  refine ⟨fun z => g ⟨toDisc z, hm z⟩, g.continuous.comp (hc.subtype_mk _), fun t ht => ?_⟩
  show g _ = _
  rw [show (⟨toDisc (Circle.exp (2 * π * t)), hm _⟩ : closedBall (0 : ℂ) 1) =
      Circle.toClosedBall (Circle.exp (2 * π * t)) from
    Subtype.ext (hid _ (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)), hg,
    p.extend_apply ht]
  exact p.circleCurve_exp ⟨t, ht⟩

variable {N : Type*} [TopologicalSpace N]

/-- Two paths that make a null-homotopic loop of a set make a null pair of it. -/
theorem isNullPair_of_homotopic {A : Set N} {x y : A} {p : Path x y} {q : Path y x}
    (h : (p.trans q).Homotopic (Path.refl x)) {γ β : ℝ → N}
    (hγ : ∀ s : I, (p s : N) = γ s) (hβ : ∀ s : I, (q s : N) = β s) : IsNullPair A γ β := by
  obtain ⟨F, hF, hFp⟩ := exists_disc_of_homotopic_refl h
  refine ⟨fun z => (F z : N), (continuous_subtype_val.comp hF).continuousOn,
    fun z _ => (F z).2, fun s hs => ⟨?_, ?_⟩⟩
  · have h1 := hFp (s / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [Circle.coe_exp, show ((2 * π * (s / 2) : ℝ) : ℂ) = ((s * π : ℝ) : ℂ) by push_cast; ring]
      at h1
    show (F _ : N) = γ s
    rw [h1, Path.extend_trans_of_le_half _ _ (by linarith [hs.2]),
      show 2 * (s / 2) = s by ring, p.extend_apply hs]
    exact hγ ⟨s, hs⟩
  · have h1 := hFp ((1 + s) / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [Circle.coe_exp,
      show ((2 * π * ((1 + s) / 2) : ℝ) : ℂ) = ((π + s * π : ℝ) : ℂ) by push_cast; ring] at h1
    show (F _ : N) = β s
    rw [h1, Path.extend_trans_of_half_le _ _ (by linarith [hs.1]),
      show 2 * ((1 + s) / 2) - 1 = s by ring, q.extend_apply hs]
    exact hβ ⟨s, hs⟩

/-- A spoke is contracted first to the disc and then to its centre. -/
theorem contractibleSpace_spoke {τ : ℝ} (hτ : 0 < τ) : ContractibleSpace (spoke τ) := by
  have hmem : ∀ (z : ℂ) (t : ℝ), |t| ≤ τ → (‖z‖ = 1 ∨ (t = 0 ∧ ‖z‖ ≤ 1)) →
      ((z, t) : ℂ × ℝ) ∈ spoke τ := fun z t ht hz =>
    ⟨⟨mem_closedBall_zero_iff.2 (by rcases hz with h | ⟨-, h⟩ <;> linarith), abs_le.1 ht⟩, hz⟩
  have hle : ∀ p : spoke τ, ‖p.1.1‖ ≤ 1 := fun p => p.2.2.elim (fun h => h.le) And.right
  refine (contractible_iff_id_nullhomotopic _).2
    ⟨⟨((0 : ℂ), (0 : ℝ)), hmem _ _ (by simp [hτ.le]) (Or.inr ⟨rfl, by simp⟩)⟩, ?_⟩
  let π₀ : C(spoke τ, spoke τ) :=
    ⟨fun p => ⟨(p.1.1, 0), hmem _ _ (by simp [hτ.le]) (Or.inr ⟨rfl, hle p⟩)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  refine ContinuousMap.Homotopic.trans (g := π₀) ⟨{
    toFun := fun q => ⟨(q.2.1.1, (1 - (q.1 : ℝ)) * q.2.1.2), hmem _ _ (by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.2 q.1.2.2)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [q.1.2.1])).trans
          (abs_le.2 q.2.2.1.2))
      (q.2.2.2.imp id fun h => ⟨by simp [h.1], h.2⟩)⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun p => Subtype.ext (by simp)
    map_one_left := fun p => Subtype.ext (by simp [π₀]) }⟩ ⟨{
    toFun := fun q => ⟨((1 - (q.1 : ℝ)) • q.2.1.1, 0), hmem _ _ (by simp [hτ.le])
      (Or.inr ⟨rfl, by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [q.1.2.1])).trans (hle q.2)⟩)⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun p => Subtype.ext (by simp [π₀])
    map_one_left := fun p => Subtype.ext (by simp) }⟩

/-- Paths of a set in one spoke of it with the same ends are homotopic there. -/
theorem homotopic_of_mem_spoke (e : OpenPartialHomeomorph (ℂ × ℝ) N) {τ : ℝ} (hτ : 0 < τ)
    {A : Set N} (hes : ∀ w ∈ spoke τ, w ∈ e.source ∧ e w ∈ A) {x y : A} {p q : Path x y}
    (hp : ∀ t, (p t : N) ∈ e '' spoke τ) (hq : ∀ t, (q t : N) ∈ e '' spoke τ) :
    p.Homotopic q := by
  have := contractibleSpace_spoke hτ
  have hback : ∀ z ∈ e '' spoke τ, z ∈ e.target ∧ e.symm z ∈ spoke τ ∧ e (e.symm z) = z := by
    rintro _ ⟨w, hw, rfl⟩
    rw [e.left_inv (hes w hw).1]
    exact ⟨e.map_source (hes w hw).1, hw, rfl⟩
  let f : C(spoke τ, A) := ⟨fun w => ⟨e w, (hes w w.2).2⟩,
    (e.continuousOn.comp_continuous continuous_subtype_val fun w => (hes w w.2).1).subtype_mk _⟩
  let lift : ∀ r : Path x y, (∀ t, (r t : N) ∈ e '' spoke τ) → C(I, spoke τ) := fun r hr =>
    ⟨fun t => ⟨e.symm (r t), (hback _ (hr t)).2.1⟩, (e.continuousOn_symm.comp_continuous
      (continuous_subtype_val.comp r.continuous) fun t => (hback _ (hr t)).1).subtype_mk _⟩
  have hlift : ∀ r hr t, f (lift r hr t) = r t := fun r hr t =>
    Subtype.ext (hback _ (hr t)).2.2
  exact homotopic_of_factor f (p' := lift p hp) (q' := lift q hq)
    (Subtype.ext (by simp [lift])) (Subtype.ext (by simp [lift])) (hlift p hp) (hlift q hq)

/-- A function with derivative `d` other than zero at a zero has, times `d`, the sign of the
displacement near it. -/
theorem eventually_sign_of_hasDerivAt {f : ℝ → ℝ} {d t : ℝ} (hd : d ≠ 0) (hf : HasDerivAt f d t)
    (h0 : f t = 0) :
    (∀ᶠ u in 𝓝[>] t, 0 < d * f u) ∧ ∀ᶠ u in 𝓝[<] t, d * f u < 0 := by
  have h : ∀ᶠ u in 𝓝[≠] t, 0 < d * ((u - t)⁻¹ * f u) := by
    have h1 := ((hasDerivAt_iff_tendsto_slope.1 hf).const_mul d).eventually
      (lt_mem_nhds (mul_self_pos.2 hd))
    filter_upwards [h1] with u hu
    simpa [slope, h0] using hu
  constructor
  · filter_upwards [h.filter_mono (nhdsWithin_mono t fun u hu => ne_of_gt hu),
      self_mem_nhdsWithin] with u hu htu
    have h2 : 0 < u - t := sub_pos.2 htu
    have := mul_pos hu h2
    rwa [show d * ((u - t)⁻¹ * f u) * (u - t) = d * f u by field_simp] at this
  · filter_upwards [h.filter_mono (nhdsWithin_mono t fun u hu => ne_of_lt hu),
      self_mem_nhdsWithin] with u hu htu
    have h2 : u - t < 0 := sub_neg.2 htu
    have := mul_neg_of_pos_of_neg hu h2
    rwa [show d * ((u - t)⁻¹ * f u) * (u - t) = d * f u by field_simp [h2.ne]] at this

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h k : N → ℝ}

/-- The core curve as a curve of a set holding the surface. -/
def Band.curveIn (c : Band k) {A : Set N} (hA : {x | k x = 0} ⊆ A) : C(ℝ, A) :=
  ⟨fun t => ⟨c.curve t, hA (c.curve_eq_zero t)⟩, c.continuous_curve.subtype_mk _⟩

/-- The arc of the core between two angles. -/
def Band.arc (c : Band k) {A : Set N} (hA : {x | k x = 0} ⊆ A) (a b : ℝ) :
    Path (c.curveIn hA a) (c.curveIn hA b) :=
  (Path.segment a b).map (c.curveIn hA).continuous

/-- The points of an arc. -/
theorem Band.arc_apply (c : Band k) {A : Set N} (hA : {x | k x = 0} ⊆ A) (a b : ℝ) (s : I) :
    (c.arc hA a b s : N) = c.curve (a + s * (b - a)) := by
  show c.curve (AffineMap.lineMap a b (s : ℝ)) = _
  rw [AffineMap.lineMap_apply_ring']
  congr 1
  ring

/-- Arcs compose up to homotopy. -/
theorem Band.arc_trans_homotopic (c : Band k) {A : Set N} (hA : {x | k x = 0} ⊆ A) (a b d : ℝ) :
    ((c.arc hA a b).trans (c.arc hA b d)).Homotopic (c.arc hA a d) := by
  rw [Band.arc, Band.arc, ← Path.map_trans]
  exact Path.Homotopic.map (SimplyConnectedSpace.paths_homotopic
    ((Path.segment a b).trans (Path.segment b d)) (Path.segment a d)) (c.curveIn hA)

namespace DiscSystem

variable {D : DiscSystem h}

/-- A transverse core meets the rims at finitely many angles of any interval. -/
theorem IsTransverse.finite_Icc {c : Band k} (hc : D.IsTransverse c) (a b : ℝ) :
    {t : ℝ | t ∈ Icc a b ∧ c.curve t ∈ D.rims}.Finite := by
  have hper : Function.Periodic c.curve (2 * π) := c.curve_add_two_pi
  refine ((hc.finite.prod (Set.finite_Icc ⌊a / (2 * π)⌋ ⌊b / (2 * π)⌋)).image
    fun q => q.1 + q.2 * (2 * π)).subset fun t ⟨ht, htr⟩ => ?_
  refine ⟨(t - ⌊t / (2 * π)⌋ * (2 * π), ⌊t / (2 * π)⌋), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩, by simp⟩
  · nlinarith [Int.floor_le (t / (2 * π)), div_mul_cancel₀ t Real.two_pi_pos.ne',
      Real.two_pi_pos]
  · nlinarith [Int.lt_floor_add_one (t / (2 * π)), div_mul_cancel₀ t Real.two_pi_pos.ne',
      Real.two_pi_pos]
  · show c.curve (t - ⌊t / (2 * π)⌋ * (2 * π)) ∈ D.rims
    rwa [hper.sub_int_mul_eq]
  · exact Int.floor_le_floor (div_le_div_of_nonneg_right ht.1 Real.two_pi_pos.le)
  · exact Int.floor_le_floor (div_le_div_of_nonneg_right ht.2 Real.two_pi_pos.le)

/-- Near each angle a transverse core meets the rims at most there. -/
theorem IsTransverse.eventually_notMem {c : Band k} (hc : D.IsTransverse c) (t : ℝ) :
    ∀ᶠ u in 𝓝 t, u ≠ t → c.curve u ∉ D.rims := by
  have hfin := (hc.finite_Icc (t - 1) (t + 1)).subset (sdiff_subset (t := {t}))
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl,
    Icc_mem_nhds (sub_one_lt t) (lt_add_one t)] with u hu hu' hne hr
  exact hu ⟨⟨hu', hr⟩, hne⟩

/-- The height along a core is `0` at the rim. -/
theorem heightAlong_eq_zero {c : Band k} {j : Fin D.card} {t : ℝ} (ht : c.curve t ∈ D.rim j) :
    D.heightAlong c j t = 0 := by
  obtain ⟨z, hz, hzt⟩ := ht
  rw [heightAlong, ← hzt, (D.chart j).left_inv
    (D.disc_subset_source (mem_sphere_zero_iff_norm.1 hz).le)]

/-- A core that leaves a rim and comes back from the same side, meeting no rim in between, does
so within a period. -/
theorem IsTransverse.lt_add_two_pi {c : Band k} (hc : D.IsTransverse c) {i : Fin D.card}
    {x y ζ : ℝ} (hx : c.curve x ∈ D.rim i)
    (hfirst : ∀ᶠ t in 𝓝[>] x, 0 < ζ * D.heightAlong c i t)
    (hlast : ∀ᶠ t in 𝓝[<] y, 0 < ζ * D.heightAlong c i t)
    (hno : ∀ t ∈ Ioo x y, c.curve t ∉ D.rims) : y < x + 2 * π := by
  rcases lt_trichotomy y (x + 2 * π) with h' | h' | h'
  · exact h'
  · exfalso
    obtain ⟨d, hd, hdd⟩ := hc.exists_deriv _ i hx
    obtain ⟨hp, hm⟩ := eventually_sign_of_hasDerivAt hd hdd (heightAlong_eq_zero hx)
    obtain ⟨w, hw1, hw2⟩ := (hp.and hfirst).exists
    have hback : Tendsto (fun t => t - 2 * π) (𝓝[<] y) (𝓝[<] x) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto' _ _
        (by rw [h']; simp)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun v (hv : v < y) => show v - 2 * π < x by linarith⟩
    obtain ⟨v, hv1, hv2⟩ := ((hback.eventually hm).and hlast).exists
    rw [heightAlong, ← c.curve_add_two_pi (v - 2 * π), sub_add_cancel, ← heightAlong] at hv1
    set p := D.heightAlong c i w
    set q := D.heightAlong c i v
    have h1 : 0 < ζ * d * (p * p) := by have := mul_pos hw1 hw2; linarith
    have h2 : ζ * d * (q * q) < 0 := by have := mul_neg_of_neg_of_pos hv1 hv2; linarith
    exact (pos_of_mul_pos_left h1 (mul_self_nonneg p)).not_gt
      (neg_of_mul_neg_left h2 (mul_self_nonneg q))
  · refine absurd (mem_iUnion.2 ⟨i, ?_⟩) (hno (x + 2 * π) ⟨by linarith [Real.two_pi_pos], h'⟩)
    rw [c.curve_add_two_pi]
    exact hx

/-- An arc with ends off the rims that meets one, closed up by a path off the discs to a loop
that bounds in the surface with the discs, holds a return. -/
theorem exists_return_of_loop [T2Space N] (D : DiscSystem h)
    (hkpos : ∀ x, 0 < h x → 0 < k x)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0))
    (c : Band k) (hc : D.IsTransverse c) {a a' b' : ℝ} (ha : a ∈ Icc a' b')
    (har : c.curve a ∈ D.rims) (ha'r : c.curve a' ∉ D.rims) (hb'r : c.curve b' ∉ D.rims)
    (μ : Path (c.curveIn (A := {x | k x = 0} ∪ D.discs) subset_union_left b')
      (c.curveIn (A := {x | k x = 0} ∪ D.discs) subset_union_left a'))
    (hμ : ∀ s, (μ s : N) ∉ D.discs)
    (hnull : ((c.arc subset_union_left a' b').trans μ).Homotopic (Path.refl _)) :
    ∃ R : D.Return c, ∀ β : ℝ → N, ContinuousOn β (Icc 0 1) →
      MapsTo β (Icc 0 1) (D.rim R.index) → β 0 = R.path 1 → β 1 = R.path 0 →
      IsNullPair ({x | k x = 0} ∪ D.discs) R.path β := by
  classical
  set A : Set N := {x | k x = 0} ∪ D.discs
  have hkA : {x | k x = 0} ⊆ A := subset_union_left
  obtain ⟨τ, θ, hτ, hspoke, hrange, hθc, hdisj, hθhalf, hθsupp⟩ :=
    D.exists_discCoordinate hkpos hkh
  have hτ0 := fun j => (hτ j).1
  have hab' : a' < b' := (ha.1.trans ha.2).lt_of_ne fun e => by
    obtain rfl : a = a' := le_antisymm (e ▸ ha.2) ha.1
    exact ha'r har
  set L := (c.arc hkA a' b').trans μ
  set e := D.chart
  set T : Fin D.card → Set N := fun i => e i '' spoke (τ i)
  have hdiscT : ∀ i, D.disc i ⊆ T i := by
    rintro i _ ⟨z, hz, rfl⟩
    have hz' := mem_closedBall_zero_iff.1 hz
    exact ⟨(z, 0), ⟨⟨closedBall_subset_closedBall (by linarith [hτ0 i]) hz,
      by simp [(hτ0 i).le]⟩, Or.inr ⟨rfl, hz'⟩⟩, rfl⟩
  have hdiscS : ∀ j t, c.curve t ∈ D.disc j → c.curve t ∈ D.rim j := fun j t ⟨z, hz, hzt⟩ => by
    refine ⟨z, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1 hz).eq_or_lt.resolve_right
      fun hlt => ?_), hzt⟩
    refine (hkpos _ (((D.isMeridianChart j).pos_iff _ (D.disc_subset_source hlt.le)).2 hlt)).ne' ?_
    rw [show e j (z, 0) = c.curve t from hzt]
    exact c.curve_eq_zero t
  have hnear : ∀ {j : Fin D.card} {t : ℝ}, c.curve t ∈ D.rim j → ∀ᶠ u in 𝓝 t,
      c.curve u ∈ T j ∧ θ j (c.curveIn hkA u) = (D.heightAlong c j u / τ j + 1) / 2 :=
    fun {j t} ht => by
    have hne : θ j (c.curveIn hkA t) ≠ 0 := by
      rw [(hθhalf j _).2 (D.rim_subset_disc j ht)]; norm_num
    filter_upwards [(c.curveIn hkA).continuous.continuousAt.eventually (hθsupp j _ hne).1]
      with u hu
    obtain ⟨p, hp, hpu, hpθ⟩ := (hθsupp j _ hu).2
    refine ⟨⟨p, hp, hpu⟩, hpθ.trans ?_⟩
    rw [heightAlong, show c.curve u = e j p from hpu.symm, (e j).left_inv (hspoke j p hp).1]
  obtain ⟨F, hF, hFL⟩ := exists_disc_of_homotopic_refl hnull
  set ψ : ℝ → ℝ := fun t => a' + 2 * t * (b' - a')
  have hFc : ∀ t ∈ Icc (0 : ℝ) (1 / 2), F (Circle.exp (2 * π * t)) = c.curveIn hkA (ψ t) :=
    fun t ht => by
    rw [hFL t ⟨ht.1, ht.2.trans (by norm_num)⟩]
    rw [Path.extend_trans_of_le_half _ _ ht.2, Path.extend_apply _
      ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact Subtype.ext ((c.arc_apply hkA _ _ _).trans rfl)
  have hFμ : ∀ t ∈ Ioc (1 / 2 : ℝ) 1, ∀ i, (F (Circle.exp (2 * π * t)) : N) ∉ D.disc i :=
    fun t ht i => by
    rw [hFL t ⟨by linarith [ht.1], ht.2⟩]
    rw [Path.extend_trans_of_half_le _ _ ht.1.le, Path.extend_apply _
      ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact fun hi => hμ _ (mem_iUnion.2 ⟨i, hi⟩)
  -- the crossings
  have hψ : ∀ t, HasDerivAt ψ (2 * (b' - a')) t := fun t => by
    simpa [ψ] using (((hasDerivAt_id' t).const_mul 2).mul_const (b' - a')).const_add a'
  have hψmono : StrictMono ψ := fun u v huv => by
    simp only [ψ]; nlinarith
  set φ : ℝ → ℝ := fun u => (u - a') / (2 * (b' - a'))
  have hψφ : ∀ u, ψ (φ u) = u := fun u => by
    have : b' - a' ≠ 0 := by linarith
    simp only [ψ, φ]; field_simp; ring
  set S := ((hc.finite_Icc a' b').image φ).toFinset
  have hS : ∀ {t}, t ∈ S ↔ ψ t ∈ Icc a' b' ∧ c.curve (ψ t) ∈ D.rims := fun {t} => by
    rw [Finite.mem_toFinset]
    exact ⟨fun ⟨u, hu, hut⟩ => by rw [← hut, hψφ]; exact hu,
      fun ht => ⟨ψ t, ht, hψmono.injective (hψφ _)⟩⟩
  have hψ0 : ψ 0 = a' := by simp [ψ]
  have hψ1 : ψ (1 / 2) = b' := by simp [ψ]
  have hSI : ∀ {t}, t ∈ S → 0 < t ∧ t < 1 / 2 := fun {t} ht => by
    obtain ⟨⟨h1, h2⟩, hr⟩ := hS.1 ht
    exact ⟨hψmono.lt_iff_lt.1 (hψ0.symm ▸ h1.lt_of_ne fun h' => ha'r (h' ▸ hr)),
      hψmono.lt_iff_lt.1 (hψ1.symm ▸ h2.lt_of_ne fun h' => hb'r (h' ▸ hr))⟩
  have hne : S.Nonempty := ⟨φ a, hS.2 ⟨by rw [hψφ]; exact ha, by rw [hψφ]; exact har⟩⟩
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1,
      (∃ i, θ i (F (Circle.exp (2 * π * t))) = 1 / 2) ↔ t ∈ S := fun t ht => by
    simp only [hθhalf]
    rcases le_or_gt t (1 / 2) with ht2 | ht2
    · rw [hFc t ⟨ht.1, ht2⟩, hS]
      refine ⟨fun ⟨i, hi⟩ => ⟨⟨hψ0 ▸ hψmono.monotone ht.1, hψ1 ▸ hψmono.monotone ht2⟩,
        mem_iUnion.2 ⟨i, hdiscS i _ hi⟩⟩, fun hr => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hr.2
      exact ⟨i, D.rim_subset_disc i hi⟩
    · exact iff_of_false (fun ⟨i, hi⟩ => hFμ t ⟨ht2, ht.2⟩ i hi)
        fun hs => (hSI hs).2.not_gt ht2
  have hloc : ∀ t i, 0 < t → t < 1 / 2 → c.curve (ψ t) ∈ D.rim i → ∀ᶠ v in 𝓝 t,
      θ i (F (Circle.exp (2 * π * v))) = (D.heightAlong c i (ψ v) / τ i + 1) / 2 :=
    fun t i h1 h2 ht => by
      filter_upwards [(hψ t).continuousAt.eventually (hnear ht), Icc_mem_nhds h1 h2] with v hv hv'
      rw [hFc v hv']
      exact hv.2
  have hcross : ∀ t ∈ S, ∀ i, θ i (F (Circle.exp (2 * π * t))) = 1 / 2 →
      ((∀ᶠ u in 𝓝[>] t, 1 / 2 < θ i (F (Circle.exp (2 * π * u)))) ∧
        ∀ᶠ u in 𝓝[<] t, θ i (F (Circle.exp (2 * π * u))) < 1 / 2) ∨
      ((∀ᶠ u in 𝓝[>] t, θ i (F (Circle.exp (2 * π * u))) < 1 / 2) ∧
        ∀ᶠ u in 𝓝[<] t, 1 / 2 < θ i (F (Circle.exp (2 * π * u)))) := by
    intro t ht i hi
    obtain ⟨h1, h2⟩ := hSI ht
    have hr : c.curve (ψ t) ∈ D.rim i := by
      rw [hθhalf, hFc t ⟨h1.le, h2.le⟩] at hi
      exact hdiscS i _ hi
    obtain ⟨d', hd', hdd⟩ := hc.exists_deriv _ i hr
    have hev := hloc t i h1 h2 hr
    obtain ⟨hp, hm⟩ := eventually_sign_of_hasDerivAt
      (mul_ne_zero hd' (by linarith : 2 * (b' - a') ≠ 0)) (hdd.comp t (hψ t))
      (heightAlong_eq_zero hr)
    have key : ∀ {v : ℝ} {y : ℝ}, y = (D.heightAlong c i (ψ v) / τ i + 1) / 2 →
        (0 < D.heightAlong c i (ψ v) → 1 / 2 < y) ∧ (D.heightAlong c i (ψ v) < 0 → y < 1 / 2) :=
      fun {v y} hy => ⟨fun h' => by rw [hy]; linarith [div_pos h' (hτ0 i)],
        fun h' => by rw [hy]; linarith [div_neg_of_neg_of_pos h' (hτ0 i)]⟩
    have hbpos : 0 < 2 * (b' - a') := by linarith
    rcases hd'.lt_or_gt with hn | hn
    · refine Or.inr ⟨?_, ?_⟩
      · filter_upwards [hp, hev.filter_mono nhdsWithin_le_nhds] with v hv hv'
        exact (key hv').2 (neg_of_mul_pos_right hv (mul_neg_of_neg_of_pos hn hbpos).le)
      · filter_upwards [hm, hev.filter_mono nhdsWithin_le_nhds] with v hv hv'
        exact (key hv').1 (pos_of_mul_neg_right hv (mul_neg_of_neg_of_pos hn hbpos).le)
    · refine Or.inl ⟨?_, ?_⟩
      · filter_upwards [hp, hev.filter_mono nhdsWithin_le_nhds] with v hv hv'
        exact (key hv').1 (pos_of_mul_pos_right hv (mul_pos hn hbpos).le)
      · filter_upwards [hm, hev.filter_mono nhdsWithin_le_nhds] with v hv hv'
        exact (key hv').2 (neg_of_mul_neg_right hv (mul_pos hn hbpos).le)
  obtain ⟨i, x, hx, y, hy, hxy, hgap, hix, hiy, hside, κ, hκc, hκm, hκ0, hκ1, hκθ⟩ :=
    exists_adjacent_return θ hrange hθc hdisj hF.continuousOn S
      (fun t ht => ⟨(hSI ht).1, (hSI ht).2.trans one_half_lt_one⟩) hne hmid hcross
  obtain ⟨hx1, hx2⟩ := hSI hx
  obtain ⟨hy1, hy2⟩ := hSI hy
  have hxr : c.curve (ψ x) ∈ D.rim i := by
    rw [hθhalf, hFc x ⟨hx1.le, hx2.le⟩] at hix
    exact hdiscS i _ hix
  have hyr : c.curve (ψ y) ∈ D.rim i := by
    rw [hθhalf, hFc y ⟨hy1.le, hy2.le⟩] at hiy
    exact hdiscS i _ hiy
  obtain ⟨ζ, hζ, hζx, hζy⟩ : ∃ ζ : ℝ, ζ ≠ 0 ∧
      (∀ᶠ v in 𝓝[>] x, 0 < ζ * D.heightAlong c i (ψ v)) ∧
      ∀ᶠ v in 𝓝[<] y, 0 < ζ * D.heightAlong c i (ψ v) := by
    have hgt := (hloc x i hx1 hx2 hxr).filter_mono (nhdsWithin_le_nhds (s := Ioi x))
    have hlt := (hloc y i hy1 hy2 hyr).filter_mono (nhdsWithin_le_nhds (s := Iio y))
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨1, one_ne_zero, (h1.and hgt).mono fun v hv => ?_,
        (h2.and hlt).mono fun v hv => ?_⟩ <;>
      · rw [one_mul, ← div_pos_iff_of_pos_right (hτ0 i)]
        linarith [hv.2 ▸ hv.1]
    · refine ⟨-1, by norm_num, (h1.and hgt).mono fun v hv => ?_,
        (h2.and hlt).mono fun v hv => ?_⟩ <;>
      · rw [neg_one_mul, ← div_pos_iff_of_pos_right (hτ0 i), neg_div]
        linarith [hv.2 ▸ hv.1]
  have hpull : ∀ {u : ℝ} {S T : Set ℝ} {P : ℝ → Prop}, (∀ w ∈ T, φ w ∈ S) →
      (∀ᶠ v in 𝓝[S] u, P (ψ v)) → ∀ᶠ w in 𝓝[T] ψ u, P w := fun {u S T P} hST hP => by
    have hinv : Tendsto φ (𝓝[T] ψ u) (𝓝[S] u) := tendsto_nhdsWithin_iff.2
      ⟨((by fun_prop : Continuous φ).tendsto' _ _ (hψmono.injective (hψφ _))).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall hST⟩
    exact (hinv.eventually hP).mono fun w hw => by rwa [hψφ] at hw
  have hfirst : ∀ᶠ w in 𝓝[>] ψ x, 0 < ζ * D.heightAlong c i w :=
    hpull (fun w (hw : ψ x < w) => show x < φ w from hψmono.lt_iff_lt.1 (by rwa [hψφ])) hζx
  have hlast : ∀ᶠ w in 𝓝[<] ψ y, 0 < ζ * D.heightAlong c i w :=
    hpull (fun w (hw : w < ψ y) => show φ w < y from hψmono.lt_iff_lt.1 (by rwa [hψφ])) hζy
  have hno : ∀ w ∈ Ioo (ψ x) (ψ y), c.curve w ∉ D.rims := fun w hw hr => by
    refine hgap (φ w) (hS.2 ⟨?_, by rwa [hψφ]⟩) ⟨?_, ?_⟩
    · rw [hψφ]
      exact ⟨(hS.1 hx).1.1.trans hw.1.le, hw.2.le.trans (hS.1 hy).1.2⟩
    · exact hψmono.lt_iff_lt.1 (by rw [hψφ]; exact hw.1)
    · exact hψmono.lt_iff_lt.1 (by rw [hψφ]; exact hw.2)
  have hper := hc.lt_add_two_pi hxr hfirst hlast hno
  let R : D.Return c :=
    { index := i, first := ψ x, last := ψ y, side := ζ
      first_lt_last := hψmono hxy, last_lt := hper, side_ne_zero := hζ
      first_mem := hxr, last_mem := hyr, notMem_rims := hno
      eventually_first := hfirst, eventually_last := hlast }
  refine ⟨R, fun β hβ hβm hβ0 hβ1 => ?_⟩
  have hRp : ∀ s : I, R.path s = c.curve (ψ x + s * (ψ y - ψ x)) := fun s => rfl
  let βp : Path (c.curveIn hkA (ψ y)) (c.curveIn hkA (ψ x)) :=
    { toFun := fun s => ⟨β s, Or.inr (mem_iUnion.2 ⟨i, D.rim_subset_disc i (hβm s.2)⟩)⟩
      continuous_toFun := (hβ.comp_continuous continuous_subtype_val fun s => s.2).subtype_mk _
      source' := Subtype.ext (show β 0 = c.curve (ψ y) by simpa [hβ0] using hRp 1)
      target' := Subtype.ext (show β 1 = c.curve (ψ x) by simpa [hβ1] using hRp 0) }
  have hEn : ∀ v : ℝ, (Circle.exp (2 * π * v) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun v =>
    mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
  let γ : Path (c.curveIn hkA (ψ x)) (c.curveIn hkA (ψ y)) :=
    { toFun := fun s => F (κ s)
      continuous_toFun := hF.comp (hκc.comp_continuous continuous_subtype_val fun s => s.2)
      source' := by rw [Icc.coe_zero, hκ0]; exact hFc x ⟨hx1.le, hx2.le⟩
      target' := by rw [Icc.coe_one, hκ1]; exact hFc y ⟨hy1.le, hy2.le⟩ }
  have harc : (c.arc hkA (ψ x) (ψ y)).Homotopic γ := by
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
    refine homotopic_of_factor
      (⟨fun z => F z, hF.comp continuous_subtype_val⟩ : C(closedBall (0 : ℂ) 1, A))
      (p' := ⟨fun s : I => ⟨_, hEn (x + s * (y - x))⟩, by fun_prop⟩)
      (q' := ⟨fun s : I => ⟨κ s, hκm s.2⟩,
        (hκc.comp_continuous continuous_subtype_val fun s => s.2).subtype_mk _⟩)
      (Subtype.ext (by simp [hκ0])) (Subtype.ext (by simp [hκ1])) (fun s => ?_) fun s => rfl
    show F (Circle.exp (2 * π * (x + s * (y - x)))) = _
    rw [hFc _ ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩]
    refine Subtype.ext ?_
    rw [c.arc_apply]
    show c.curve _ = c.curve _
    congr 1
    simp only [ψ]
    ring
  have hpair : ((c.arc hkA (ψ x) (ψ y)).trans βp).Homotopic (Path.refl _) := by
    refine (harc.hcomp (Path.Homotopic.refl βp)).trans
      (homotopic_of_mem_spoke (e i) (hτ0 i) (hspoke i) (fun t => ?_) fun t => ?_)
    · have := mem_range_self (f := γ.trans βp) t
      simp only [Path.trans_range, mem_union, mem_range] at this
      rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
      · obtain ⟨p, hp, hpy, -⟩ := (hθsupp i _ (hκθ s s.2)).2
        exact ⟨p, hp, hpy⟩
      · exact hdiscT i (D.rim_subset_disc i (hβm s.2))
    · exact hdiscT i (D.rim_subset_disc i hxr)
  exact isNullPair_of_homotopic hpair (fun s => (c.arc_apply hkA _ _ s).trans (hRp s).symm)
    fun s => rfl

/-- An arc of a transverse core joining two points of a rim and homotopic, in the surface with
the discs, to a path of that disc yields a return whose arc makes a null pair with every path of
its rim joining its ends. -/
theorem exists_return_of_homotopic [T2Space N] (D : DiscSystem h)
    (hkpos : ∀ x, 0 < h x → 0 < k x)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0))
    (c : Band k) (hc : D.IsTransverse c) {a b : ℝ} (hab : a < b) {d : Fin D.card}
    (ha : c.curve a ∈ D.rim d) (hb : c.curve b ∈ D.rim d)
    (q : Path (c.curveIn (A := {x | k x = 0} ∪ D.discs) subset_union_left a)
      (c.curveIn (A := {x | k x = 0} ∪ D.discs) subset_union_left b))
    (hq : ∀ s, (q s : N) ∈ D.disc d) (hom : (c.arc subset_union_left a b).Homotopic q) :
    ∃ R : D.Return c, ∀ β : ℝ → N, ContinuousOn β (Icc 0 1) →
      MapsTo β (Icc 0 1) (D.rim R.index) → β 0 = R.path 1 → β 1 = R.path 0 →
      IsNullPair ({x | k x = 0} ∪ D.discs) R.path β := by
  classical
  set A : Set N := {x | k x = 0} ∪ D.discs
  have hkA : {x | k x = 0} ⊆ A := subset_union_left
  obtain ⟨τ, θ, hτ, hspoke, hrange, hθc, hdisj, hθhalf, hθsupp⟩ :=
    D.exists_discCoordinate hkpos hkh
  have hτ0 := fun j => (hτ j).1
  set e := D.chart
  set T : Fin D.card → Set N := fun i => e i '' spoke (τ i)
  have hdiscT : ∀ i, D.disc i ⊆ T i := by
    rintro i _ ⟨z, hz, rfl⟩
    have hz' := mem_closedBall_zero_iff.1 hz
    exact ⟨(z, 0), ⟨⟨closedBall_subset_closedBall (by linarith [hτ0 i]) hz,
      by simp [(hτ0 i).le]⟩, Or.inr ⟨rfl, hz'⟩⟩, rfl⟩
  have hnear : ∀ {j : Fin D.card} {t : ℝ}, c.curve t ∈ D.rim j → ∀ᶠ u in 𝓝 t,
      c.curve u ∈ T j ∧ θ j (c.curveIn hkA u) = (D.heightAlong c j u / τ j + 1) / 2 :=
    fun {j t} ht => by
    have hne : θ j (c.curveIn hkA t) ≠ 0 := by
      rw [(hθhalf j _).2 (D.rim_subset_disc j ht)]; norm_num
    filter_upwards [(c.curveIn hkA).continuous.continuousAt.eventually (hθsupp j _ hne).1]
      with u hu
    obtain ⟨p, hp, hpu, hpθ⟩ := (hθsupp j _ hu).2
    refine ⟨⟨p, hp, hpu⟩, hpθ.trans ?_⟩
    rw [heightAlong, show c.curve u = e j p from hpu.symm, (e j).left_inv (hspoke j p hp).1]
  -- prolong the arc a little to one side of the rim
  obtain ⟨da, hda0, hda⟩ := hc.exists_deriv a d ha
  obtain ⟨db, hdb0, hdb⟩ := hc.exists_deriv b d hb
  have hsa := eventually_sign_of_hasDerivAt hda0 hda (heightAlong_eq_zero ha)
  have hsb := eventually_sign_of_hasDerivAt hdb0 hdb (heightAlong_eq_zero hb)
  obtain ⟨δa, hδa, hδa'⟩ := Metric.eventually_nhds_iff.1
    (((hnear ha).mono fun _ hu => hu.1).and (hc.eventually_notMem a))
  obtain ⟨δb, hδb, hδb'⟩ := Metric.eventually_nhds_iff.1
    (((hnear hb).mono fun _ hu => hu.1).and (hc.eventually_notMem b))
  obtain ⟨δ, hδ, hδab, hδ1, hδ2⟩ : ∃ δ > 0, δ ≤ (b - a) / 2 ∧ δ ≤ δa ∧ δ ≤ δb :=
    ⟨min ((b - a) / 2) (min δa δb), lt_min (by linarith) (lt_min hδa hδb), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨a', ⟨ha'h, ha'lo⟩, ha'a⟩ : ∃ a', (da * D.heightAlong c d a' < 0 ∧ a - δ < a') ∧ a' < a :=
    ((hsa.2.and ((eventually_gt_nhds (show a - δ < a by linarith)).filter_mono
      nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  obtain ⟨b', hb'b, hb'h, hb'd⟩ : ∃ b', b' ≠ b ∧ da * D.heightAlong c d b' < 0 ∧
      dist b' b < δ := by
    have hev : ∀ᶠ u in 𝓝 b, dist u b < δ := ball_mem_nhds b hδ
    rcases (mul_ne_zero hda0 hdb0).lt_or_gt with hs | hs
    · obtain ⟨u, ⟨hu, hu'⟩, hub⟩ :=
        ((hsb.1.and (hev.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
      refine ⟨u, ne_of_gt hub, ?_, hu'⟩
      have h2 := mul_neg_of_neg_of_pos hs hu
      nlinarith [sq_pos_of_ne_zero hdb0]
    · obtain ⟨u, ⟨hu, hu'⟩, hub⟩ :=
        ((hsb.2.and (hev.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
      refine ⟨u, ne_of_lt hub, ?_, hu'⟩
      have h2 := mul_neg_of_pos_of_neg hs hu
      nlinarith [sq_pos_of_ne_zero hdb0]
  have ha'd : dist a' a < δa := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have ha'r : c.curve a' ∉ D.rims := (hδa' ha'd).2 ha'a.ne
  have hb'r : c.curve b' ∉ D.rims := (hδb' (hb'd.trans_le hδ2)).2 hb'b
  have hab' : a' < b' := by
    rw [Real.dist_eq, abs_lt] at hb'd
    linarith
  have hcT : ∀ {u v t₀ δ₀ : ℝ}, (∀ ⦃w⦄, dist w t₀ < δ₀ → c.curve w ∈ T d) →
      dist u t₀ < δ₀ → dist v t₀ < δ₀ → ∀ s, (c.arc hkA u v s : N) ∈ T d :=
    fun {u v t₀ δ₀} hT hu hv s => by
    rw [c.arc_apply]
    refine hT ((convex_ball t₀ δ₀).add_smul_sub_mem (show u ∈ ball t₀ δ₀ from hu) hv s.2)
  have hTa := hcT (fun w hw => (hδa' hw).1) ha'd (show dist a a < δa by simpa using hδa)
  have hTb := hcT (fun w hw => (hδb' hw).1) (show dist b b < δb by simpa using hδb)
    (hb'd.trans_le hδ2)
  -- the path beside the rim
  obtain ⟨pa, hpa, hpa'⟩ : c.curve a' ∈ T d := (hδa' ha'd).1
  obtain ⟨pb, hpb, hpb'⟩ : c.curve b' ∈ T d := (hδb' (hb'd.trans_le hδ2)).1
  have hha : D.heightAlong c d a' = pa.2 := by
    rw [heightAlong, ← hpa', (e d).left_inv (hspoke d pa hpa).1]
  have hhb : D.heightAlong c d b' = pb.2 := by
    rw [heightAlong, ← hpb', (e d).left_inv (hspoke d pb hpb).1]
  rw [hha] at ha'h
  rw [hhb] at hb'h
  have hpa1 : ‖pa.1‖ = 1 := hpa.2.resolve_right fun h' => by simp [h'.1] at ha'h
  have hpb1 : ‖pb.1‖ = 1 := hpb.2.resolve_right fun h' => by simp [h'.1] at hb'h
  set Δ := Complex.arg (pa.1 / pb.1)
  have hΔ : Complex.exp (Δ * Complex.I) = pa.1 / pb.1 := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (pa.1 / pb.1)
    rwa [norm_div, hpa1, hpb1, div_one, Complex.ofReal_one, one_mul] at h1
  set ν : ℝ → ℂ × ℝ := fun s =>
    (pb.1 * Complex.exp ((s * Δ : ℝ) * Complex.I), pb.2 + s * (pa.2 - pb.2))
  have hν : ∀ s : I, ν s ∈ spoke (τ d) ∧ da * (ν s).2 < 0 := fun s => by
    have hn : ‖(ν s).1‖ = 1 := by
      simp only [ν, norm_mul, hpb1, one_mul, Complex.norm_exp_ofReal_mul_I]
    refine ⟨⟨⟨mem_closedBall_zero_iff.2 (by linarith [hτ0 d]),
      (convex_Icc _ _).add_smul_sub_mem hpb.1.2 hpa.1.2 s.2⟩, Or.inl hn⟩, ?_⟩
    show da * (pb.2 + (s : ℝ) * (pa.2 - pb.2)) < 0
    rcases s.2.1.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hb'h
    · nlinarith [mul_pos h0 (neg_pos.2 ha'h),
        mul_nonneg (sub_nonneg.2 s.2.2) (neg_pos.2 hb'h).le]
  let μ : Path (c.curveIn hkA b') (c.curveIn hkA a') :=
    { toFun := fun s => ⟨e d (ν s), (hspoke d _ (hν s).1).2⟩
      continuous_toFun := ((e d).continuousOn.comp_continuous (by simp only [ν]; fun_prop)
        fun s => (hspoke d _ (hν s).1).1).subtype_mk _
      source' := Subtype.ext (show e d (ν ((0 : I) : ℝ)) = c.curve b' by simpa [ν] using hpb')
      target' := Subtype.ext (by
        show e d (ν ((1 : I) : ℝ)) = c.curve a'
        rw [← hpa']
        refine congrArg (e d) (Prod.ext ?_ ?_)
        · show pb.1 * Complex.exp _ = pa.1
          rw [Icc.coe_one, one_mul, hΔ, mul_div_cancel₀]
          intro h0; simp [h0] at hpb1
        · simp [ν]) }
  have hμr : ∀ s i, (μ s : N) ∉ D.disc i := fun s i ⟨z, hz, hzs⟩ => by
    obtain ⟨rfl, he⟩ := D.chart_eq
      (show ((z, (0 : ℝ)) : ℂ × ℝ) ∈ slab (D.height i) from
        ⟨closedBall_subset_closedBall (by linarith [D.height_pos i]) hz,
          by simp [(D.height_pos i).le]⟩)
      (show ν s ∈ slab (D.height d) from
        ⟨closedBall_subset_closedBall (by linarith [(hτ d).2]) (hν s).1.1.1,
          Icc_subset_Icc (by linarith [(hτ d).2]) (hτ d).2 (hν s).1.1.2⟩) hzs
    have := (hν s).2
    rw [← he] at this
    simp at this
  -- the loop
  have hnull : ((c.arc hkA a' b').trans μ).Homotopic (Path.refl _) := by
    have h1 : (c.arc hkA a' b').Homotopic (((c.arc hkA a' a).trans q).trans (c.arc hkA b b')) :=
      ((((Path.Homotopic.refl _).hcomp hom.symm).trans (c.arc_trans_homotopic hkA a' a b)).hcomp
        (Path.Homotopic.refl _)).trans (c.arc_trans_homotopic hkA a' b b') |>.symm
    refine (h1.hcomp (Path.Homotopic.refl μ)).trans
      (homotopic_of_mem_spoke (e d) (hτ0 d) (hspoke d) (fun t => ?_) fun t => ?_)
    · have := mem_range_self (f := (((c.arc hkA a' a).trans q).trans (c.arc hkA b b')).trans μ) t
      simp only [Path.trans_range, mem_union, mem_range] at this
      rcases this with ((⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩) | ⟨s, hs⟩ <;> rw [← hs]
      exacts [hTa s, hdiscT d (hq s), hTb s, mem_image_of_mem _ (hν s).1]
    · exact (hδa' ha'd).1
  refine D.exists_return_of_loop hkpos hkh c hc (a := a) ⟨ha'a.le, ?_⟩ (mem_iUnion.2 ⟨d, ha⟩)
    ha'r hb'r μ (fun s hs => ?_) hnull
  · rw [Real.dist_eq, abs_lt] at hb'd
    linarith
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    exact hμr s i hi

/-- A null curve that crosses the rims transversely returns to one of them, and the returning arc
with any arc of the rim back bounds a disc in the surface and the discs. -/
theorem exists_return [T2Space N] (D : DiscSystem h) (hkpos : ∀ x, 0 < h x → 0 < k x)
    (hkh : ∀ x ∈ D.rims, ∀ᶠ y in 𝓝 x, (0 < k y ↔ 0 < h y) ∧ (k y = 0 ↔ h y = 0))
    (a : Band k) (hT : D.IsTransverse a) (hn : a.IsNullIn ({x | k x = 0} ∪ D.discs))
    (hmeet : ¬Disjoint a.core D.rims) :
    ∃ R : D.Return a, ∀ β : ℝ → N, ContinuousOn β (Icc 0 1) →
      MapsTo β (Icc 0 1) (D.rim R.index) → β 0 = R.path 1 → β 1 = R.path 0 →
        IsNullPair ({x | k x = 0} ∪ D.discs) R.path β := by
  set A : Set N := {x | k x = 0} ∪ D.discs
  have hkA : {x | k x = 0} ⊆ A := subset_union_left
  obtain ⟨x, ⟨z, hz, rfl⟩, hx⟩ := not_disjoint_iff.1 hmeet
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  set t := z.arg
  have hzt : z = Complex.exp (t * Complex.I) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I z
    rwa [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul, eq_comm] at h1
  have ht : a.curve t ∈ D.rim j := by rwa [Band.curve, ← hzt]
  have hper : a.curveIn hkA (t + 2 * π) = a.curveIn hkA t := Subtype.ext (a.curve_add_two_pi t)
  set p : Path (a.curveIn hkA t) (a.curveIn hkA t) :=
    (a.arc hkA t (t + 2 * π)).cast rfl hper.symm
  obtain ⟨F, hF, hFA, hFa⟩ := hn
  have hrot : ∀ w : closedBall (0 : ℂ) 1, (w : ℂ) * z ∈ closedBall (0 : ℂ) 1 := fun w => by
    rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.1 hz, mul_one]
    exact mem_closedBall_zero_iff.1 w.2
  have hp : p.Homotopic (Path.refl _) := homotopic_refl_of_nullhomotopic_circleCurve
    ((Circle.nullhomotopic_iff_exists_extension_closedBall _).2
      ⟨⟨fun w => ⟨F (w * z), hFA (hrot w)⟩, (hF.comp_continuous
        (continuous_subtype_val.mul continuous_const) hrot).subtype_mk _⟩, fun u => by
        obtain ⟨v, rfl⟩ := surjective_exp_two_pi u
        rw [Path.circleCurve_exp]
        refine Subtype.ext ?_
        show F ((Circle.exp (2 * π * v) : ℂ) * z) = (a.arc hkA t (t + 2 * π) v : N)
        rw [a.arc_apply, hFa (mem_sphere_zero_iff_norm.2 (by
          rw [norm_mul, Circle.norm_coe, mem_sphere_zero_iff_norm.1 hz, mul_one])), Band.curve, hzt,
          Circle.coe_exp, ← Complex.exp_add]
        congr 2
        push_cast
        ring⟩)
  refine D.exists_return_of_homotopic hkpos hkh a hT (b := t + 2 * π)
    (by linarith [Real.two_pi_pos]) ht (by rwa [a.curve_add_two_pi])
    ((Path.refl _).cast rfl hper) (fun s => D.rim_subset_disc j ht) ?_
  obtain ⟨K⟩ := hp
  exact ⟨⟨⟨K.toContinuousMap, K.apply_zero, K.apply_one⟩, K.prop'⟩⟩

end DiscSystem

end WaldhausenSphere

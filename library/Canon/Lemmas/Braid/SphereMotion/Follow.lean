/-
Isotopies of the sphere that follow motions of finitely many points of the plane.
-/
import Canon.Lemmas.ConfigurationSpace.Transport
import Canon.Lemmas.Topology.DiscPush
import Canon.Surface.MappingClassGroup
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Isotopies of the sphere that follow motions of points of the plane

An *isotopy of the sphere* `OnePoint ℂ` follows a path of configurations of `n` distinct points
of the plane when it starts at the identity, fixes `∞` at all times and carries the points of the
initial configuration along the path. Every motion with compact parameters is followed, by
composing pushes over short steps of time, and the end of a following isotopy depends, up to
isotopy rel the set of points, on the homotopy class of the path alone.

## Main definitions

* `Braid.SphereMotion.planeGroup S`: the homeomorphisms of the sphere that fix `∞` and map the
  set `S` of points of the plane onto itself.
* `Braid.SphereMotion.Follows A γ`: the isotopy `A` follows the path `γ`.

## Main results

* `Braid.SphereMotion.exists_follower`: motions with compact parameters are followed.
* `Braid.SphereMotion.Follows.isotopicThrough_of_homotopic`: isotopies that follow homotopic
  paths have ends that are isotopic through `planeGroup S`.
-/

open OnePoint Set Filter Topology ConfigurationSpace
open scoped unitInterval

namespace ConfigurationSpace

variable {n : ℕ}

/-- A push moves no point further than the sum of the displacements. -/
theorem norm_push_sub_le {ε : ℝ} (hε : 0 < ε) (q q' : Fin n → ℂ) (z : ℂ) :
    ‖push ε q q' z - z‖ ≤ ∑ j, ‖q' j - q j‖ := by
  rw [push, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  refine mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one ?_)
  linarith [div_nonneg (norm_nonneg (z - q j)) hε.le]

/-- A push by small displacements is surjective. -/
theorem push_surjective {ε : ℝ} (hε : 0 < ε) {q q' : Fin n → ℂ}
    (h : ∑ j, ‖q' j - q j‖ < ε) : Function.Surjective (push ε q q') := by
  intro w
  let K : NNReal := ⟨(∑ j, ‖q' j - q j‖) / ε, by positivity⟩
  have hK : K < 1 := by
    rw [← NNReal.coe_lt_coe]
    exact (div_lt_one hε).2 h
  have hT : ContractingWith K fun z : ℂ => w - (push ε q q' z - z) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have he : w - (push ε q q' z - z) - (w - (push ε q q' z' - z')) =
        ∑ j, (max 0 (1 - ‖z' - q j‖ / ε) - max 0 (1 - ‖z - q j‖ / ε)) • (q' j - q j) := by
      simp only [push, sub_smul, Finset.sum_sub_distrib]
      ring
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    show ∑ j, ‖(max 0 (1 - ‖z' - q j‖ / ε) - max 0 (1 - ‖z - q j‖ / ε)) • (q' j - q j)‖ ≤
      (∑ j, ‖q' j - q j‖) / ε * ‖z - z'‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hε, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_right_comm, mul_comm ‖q' j - q j‖]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← le_div_iff₀ hε]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
    rw [show 1 - ‖z' - q j‖ / ε - (1 - ‖z - q j‖ / ε) = (‖z - q j‖ - ‖z' - q j‖) / ε by ring,
      abs_div, abs_of_pos hε]
    refine div_le_div_of_nonneg_right ?_ hε.le
    simpa using abs_norm_sub_norm_le (z - q j) (z' - q j)
  refine ⟨ContractingWith.fixedPoint _ hT, ?_⟩
  linear_combination hT.fixedPoint_isFixedPt.eq.symm

end ConfigurationSpace

/-- An isotopy through a group is one through every larger group. -/
theorem Homeomorph.IsotopicThrough.mono_group {X : Type*} [TopologicalSpace X]
    {G G' : Subgroup (X ≃ₜ X)} {f g : X ≃ₜ X} (h : Homeomorph.IsotopicThrough G f g)
    (hle : G ≤ G') :
    Homeomorph.IsotopicThrough G' f g :=
  Nonempty.map (fun F => ⟨F.toHomotopy, fun t =>
    let ⟨k, hk, hk'⟩ := F.prop t; ⟨k, hle hk, hk'⟩⟩) h

namespace Braid

namespace SphereMotion

variable {n : ℕ}

/-- A family of maps of the plane that move all points by a bounded amount extends continuously
to the sphere, with `∞` fixed. -/
theorem continuous_map_of_norm_sub_le {T : Type*} [TopologicalSpace T] {G : T × ℂ → ℂ}
    (hG : Continuous G) {C : ℝ} (hC : ∀ p, ‖G p - p.2‖ ≤ C) :
    Continuous fun p : T × OnePoint ℂ => OnePoint.map (fun z => G (p.1, z)) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, OnePoint.map_infty, hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall (0 : ℂ)
    have hU : (univ : Set T) ×ˢ ((↑) '' (Metric.closedBall (0 : ℂ) (R + C))ᶜ ∪ {∞} :
        Set (OnePoint ℂ)) ∈ 𝓝 (t₀, (∞ : OnePoint ℂ)) :=
      prod_mem_nhds univ_mem (hasBasis_nhds_infty.mem_of_mem
        ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩)
    filter_upwards [hU] with p hp
    obtain ⟨-, hp2⟩ := hp
    rcases hp2 with ⟨z, hz, hzp⟩ | hp2
    · refine Or.inl ⟨G (p.1, z), fun hmem => ?_, by rw [← hzp]; rfl⟩
      have h1 : R + C < ‖z‖ := by simpa using hz
      have h2 : ‖G (p.1, z)‖ ≤ R := by simpa using hR hmem
      have h3 := hC (p.1, z)
      have h4 : ‖z‖ ≤ ‖G (p.1, z)‖ + ‖G (p.1, z) - z‖ := by
        have := norm_sub_le (G (p.1, z)) (G (p.1, z) - z)
        rwa [sub_sub_cancel] at this
      dsimp only at h3
      linarith
    · refine Or.inr ?_
      rw [mem_singleton_iff] at hp2 ⊢
      rw [hp2]
      rfl
  | coe z₀ =>
    have hemb : IsOpenEmbedding (Prod.map id (↑) : T × ℂ → T × OnePoint ℂ) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    refine (hemb.continuousAt_iff (x := (t₀, z₀))).1 ?_
    exact (OnePoint.continuous_coe.comp hG).continuousAt

/-- Small pushes extend to a continuous family of homeomorphisms of the sphere fixing `∞`. -/
theorem exists_pushFamily {T : Type*} [TopologicalSpace T] {ε : ℝ} (hε : 0 < ε)
    {q q' : T → Fin n → ℂ} (hq : Continuous q) (hq' : Continuous q')
    (hsep : ∀ t i j, i ≠ j → ε ≤ ‖q t i - q t j‖) (h : ∀ t, ∑ j, ‖q' t j - q t j‖ < ε) :
    ∃ Ψ : T → OnePoint ℂ ≃ₜ OnePoint ℂ, Continuous (fun p : T × OnePoint ℂ => Ψ p.1 p.2) ∧
      (∀ t, Ψ t ∞ = ∞) ∧ (∀ t, q' t = q t → Ψ t = 1) ∧
      ∀ t k, Ψ t (q t k : OnePoint ℂ) = (q' t k : OnePoint ℂ) := by
  have hP : Continuous fun p : T × OnePoint ℂ =>
      OnePoint.map (fun z => push ε (q p.1) (q' p.1) z) p.2 :=
    continuous_map_of_norm_sub_le (G := fun p : T × ℂ => push ε (q p.1) (q' p.1) p.2)
      (continuous_push ε (hq.comp continuous_fst) (hq'.comp continuous_fst) continuous_snd)
      (C := ε) fun p => (norm_push_sub_le hε _ _ _).trans (h p.1).le
  have hbij : ∀ t, Function.Bijective (OnePoint.map (push ε (q t) (q' t))) := fun t => by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · induction x using OnePoint.rec <;> induction y using OnePoint.rec
      · rfl
      · exact absurd hxy.symm (coe_ne_infty _)
      · exact absurd hxy (coe_ne_infty _)
      · exact congrArg _ (push_injective hε (h t) (coe_injective hxy))
    · induction y using OnePoint.rec with
      | infty => exact ⟨∞, rfl⟩
      | coe w =>
        obtain ⟨z, hz⟩ := push_surjective hε (h t) w
        exact ⟨(z : OnePoint ℂ), congrArg _ hz⟩
  refine ⟨fun t => Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hbij t))
    (hP.comp (Continuous.prodMk_right t)), hP, fun t => rfl, fun t ht => ?_, fun t k => ?_⟩
  · ext x
    show OnePoint.map (push ε (q t) (q' t)) x = x
    rw [ht]
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg _ (push_self ε (q t) z)
  · exact congrArg _ (push_apply hε (q' t) (hsep t) k)

/-- **Isotopy extension for points of the plane.**  A motion of `n` distinct points of the plane,
with compact parameters `Y`, is followed by homeomorphisms of the sphere that fix `∞` and start
at the identity. -/
theorem exists_follower {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (H : C(I × Y, Tuples n)) :
    ∃ Φ : I × Y → OnePoint ℂ ≃ₜ OnePoint ℂ,
      Continuous (fun p : (I × Y) × OnePoint ℂ => Φ p.1 p.2) ∧ (∀ y, Φ (0, y) = 1) ∧
      (∀ p, Φ p ∞ = ∞) ∧
      ∀ p k, Φ p ((H (0, p.2)).1 k : OnePoint ℂ) = ((H p).1 k : OnePoint ℂ) := by
  obtain ⟨ε, hε, δ, hδ, hsep, hstep⟩ := exists_steps H
  obtain ⟨m, hm⟩ := exists_nat_gt δ⁻¹
  have hm0 : (0 : ℝ) < m := (inv_pos.2 hδ).trans hm
  have hmδ : (1 : ℝ) / m < δ := by
    rw [one_div]
    exact inv_lt_of_inv_lt₀ hδ hm
  let t : ℕ → I := fun i => projIcc (0 : ℝ) 1 zero_le_one ((i : ℝ) / m)
  have hH : Continuous fun p => (H p).1 := continuous_subtype_val.comp H.continuous
  have key : ∀ i : ℕ, i ≤ m → ∃ Φ : I × Y → OnePoint ℂ ≃ₜ OnePoint ℂ,
      Continuous (fun p : (I × Y) × OnePoint ℂ => Φ p.1 p.2) ∧ (∀ y, Φ (0, y) = 1) ∧
      (∀ p, Φ p ∞ = ∞) ∧
      ∀ p k, Φ p ((H (0, p.2)).1 k : OnePoint ℂ) = ((H (min p.1 (t i), p.2)).1 k : OnePoint ℂ) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨fun _ => 1, continuous_snd, fun _ => rfl, fun _ => rfl, fun p k => ?_⟩
      have : min p.1 (t 0) = 0 := by simp [t]
      rw [this]
      rfl
    | succ i ih =>
      obtain ⟨Φ, hΦ, hΦ0, hΦi, hΦk⟩ := ih (by omega)
      have hle : ((i : ℝ) + 1) / m ≤ 1 := by
        rw [div_le_one hm0]
        exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ (i : ℝ) / m := by positivity
      have hlt : (i : ℝ) / m ≤ ((i : ℝ) + 1) / m :=
        div_le_div_of_nonneg_right (by linarith) hm0.le
      have hti : (t i : ℝ) = (i : ℝ) / m := by
        simp only [t, projIcc_of_mem zero_le_one ⟨hi0, hlt.trans hle⟩]
      have htj : (t (i + 1) : ℝ) = ((i : ℝ) + 1) / m := by
        simp only [t, Nat.cast_succ, projIcc_of_mem zero_le_one ⟨hi0.trans hlt, hle⟩]
      have hmono : t i ≤ t (i + 1) := by
        rw [← Subtype.coe_le_coe, hti, htj]
        exact hlt
      let c : I × Y → I × Y := fun p => (max (t i) (min p.1 (t (i + 1))), p.2)
      obtain ⟨Ψ, hΨ, hΨi, hΨ1, hΨk⟩ := exists_pushFamily hε
        (q := fun p : I × Y => (H (t i, p.2)).1) (q' := fun p => (H (c p)).1)
        (hH.comp (by fun_prop)) (hH.comp (by fun_prop)) (fun p => hsep _) (fun p => hstep _ _ _ (by
          refine lt_of_le_of_lt ?_ hmδ
          have h1 : t i ≤ (c p).1 := le_max_left _ _
          have h2 : ((c p).1 : ℝ) ≤ t (i + 1) := max_le hmono (min_le_right _ _)
          rw [htj, add_div] at h2
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 h1)), hti]
          linarith))
      refine ⟨fun p => Ψ p * Φ p, hΨ.comp (continuous_fst.prodMk hΦ), fun y => ?_, fun p => ?_,
        fun p k => ?_⟩
      · show Ψ (0, y) * Φ (0, y) = 1
        rw [hΦ0, mul_one, hΨ1]
        simp only [c, min_eq_left (unitInterval.nonneg' (t := t (i + 1))),
          max_eq_left (unitInterval.nonneg' (t := t i))]
      · show Ψ p (Φ p ∞) = ∞
        rw [hΦi, hΨi]
      · show Ψ p (Φ p _) = _
        rw [hΦk]
        rcases le_total p.1 (t i) with h | h
        · rw [hΨ1 p (by simp only [c, min_eq_left (h.trans hmono), max_eq_left h]),
            min_eq_left h, min_eq_left (h.trans hmono)]
          rfl
        · rw [min_eq_right h, hΨk]
          simp only [c, max_eq_right (le_min h hmono)]
  obtain ⟨Φ, hΦ, hΦ0, hΦi, hΦk⟩ := key m le_rfl
  refine ⟨Φ, hΦ, hΦ0, hΦi, fun p k => ?_⟩
  have h1 : (t m : ℝ) = 1 := by simp [t, div_self hm0.ne']
  have h2 : p.1 ≤ t m := Subtype.coe_le_coe.1 (h1.symm ▸ p.1.2.2)
  rw [hΦk, min_eq_left h2]

/-- The homeomorphisms of the sphere that fix `∞` and map the set `S` of points of the plane onto
itself. -/
noncomputable def planeGroup (S : Set ℂ) : Subgroup (OnePoint ℂ ≃ₜ OnePoint ℂ) :=
  Homeomorph.fixing {∞} ⊓ Homeomorph.preserving (((↑) : ℂ → OnePoint ℂ) '' S)

/-- Membership in `planeGroup S`. -/
theorem mem_planeGroup {S : Set ℂ} {g : OnePoint ℂ ≃ₜ OnePoint ℂ} :
    g ∈ planeGroup S ↔ g ∞ = ∞ ∧
      g '' (((↑) : ℂ → OnePoint ℂ) '' S) = ((↑) : ℂ → OnePoint ℂ) '' S := by
  refine ⟨fun h => ⟨h.1 ∞ rfl, h.2⟩, fun h => ⟨fun x hx => ?_, h.2⟩⟩
  rw [mem_singleton_iff.1 hx, h.1]

/-- The isotopy `A` of the sphere follows the path `γ` of configurations: it starts at the
identity, fixes `∞` and carries the points of the initial configuration along `γ`. -/
structure Follows (A : I → OnePoint ℂ ≃ₜ OnePoint ℂ) {a b : Tuples n} (γ : Path a b) : Prop where
  /-- The family is jointly continuous. -/
  continuous : Continuous fun p : I × OnePoint ℂ => A p.1 p.2
  /-- The family starts at the identity. -/
  zero : A 0 = 1
  /-- Every stage fixes `∞`. -/
  infty : ∀ t, A t ∞ = ∞
  /-- The points move along the path. -/
  apply : ∀ t k, A t (a.1 k : OnePoint ℂ) = ((γ t).1 k : OnePoint ℂ)

namespace Follows

variable {a b : Tuples n} {γ γ' : Path a b} {A B : I → OnePoint ℂ ≃ₜ OnePoint ℂ}

/-- An isotopy carries the initial set of points to the set of points at each time. -/
theorem image_range (hA : Follows A γ) (t : I) :
    A t '' (((↑) : ℂ → OnePoint ℂ) '' range a.1) = ((↑) : ℂ → OnePoint ℂ) '' range (γ t).1 := by
  simp only [← range_comp]
  exact congrArg range (funext fun k => hA.apply t k)

/-- The end of an isotopy that follows a path between two labellings of `S` lies in the group of
`S`. -/
theorem mem_planeGroup (hA : Follows A γ) {S : Set ℂ} (ha : range a.1 = S) (hb : range b.1 = S) :
    A 1 ∈ planeGroup S := by
  refine SphereMotion.mem_planeGroup.2 ⟨hA.infty 1, ?_⟩
  have h := hA.image_range 1
  rwa [γ.target, ha, hb] at h

/-- Two isotopies that follow the same path have isotopic ends. -/
theorem isotopicThrough (hA : Follows A γ) (hB : Follows B γ) {S : Set ℂ} (ha : range a.1 = S)
    (hb : range b.1 = S) : Homeomorph.IsotopicThrough (planeGroup S) (B 1) (A 1) := by
  obtain ⟨G, hG, hG1, -⟩ := DiscPush.exists_continuous_inverse hB.continuous
    fun t => (B t).bijective
  have hGs : ∀ t x, G (t, x) = (B t).symm x := fun t x => by
    have h := hG1 t ((B t).symm x)
    rwa [Homeomorph.apply_symm_apply] at h
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => B 1 (G (p.1, A p.1 p.2)),
    (B 1).continuous.comp (hG.comp (continuous_fst.prodMk hA.continuous))⟩, fun x => ?_,
    fun x => ?_, fun t => ⟨B 1 * ((B t)⁻¹ * A t), ?_, fun x => ?_⟩⟩
  · show B 1 (G (0, A 0 x)) = B 1 x
    rw [hGs, hA.zero, hB.zero]
    rfl
  · show B 1 (G (1, A 1 x)) = A 1 x
    rw [hGs, Homeomorph.apply_symm_apply]
  · refine mul_mem (hB.mem_planeGroup ha hb) (SphereMotion.mem_planeGroup.2 ⟨?_, ?_⟩)
    · show (B t).symm (A t ∞) = ∞
      rw [hA.infty, Homeomorph.symm_apply_eq, hB.infty]
    · show ((B t).symm ∘ A t) '' _ = _
      rw [image_comp, ← ha, hA.image_range, ← hB.image_range, ← image_comp,
        Homeomorph.symm_comp_self, image_id]
  · exact congrArg (B 1) (hGs t _).symm

end Follows

/-- **Every path of configurations of the plane is followed by an isotopy of the sphere.** -/
theorem exists_follows {a b : Tuples n} (γ : Path a b) :
    ∃ A : I → OnePoint ℂ ≃ₜ OnePoint ℂ, Follows A γ := by
  obtain ⟨Φ, hΦ, hΦ0, hΦi, hΦk⟩ :=
    exists_follower (⟨fun p : I × Unit => γ p.1, by fun_prop⟩ : C(I × Unit, Tuples n))
  refine ⟨fun t => Φ (t, ⟨⟩), ?_, hΦ0 _, fun t => hΦi _, fun t k => ?_⟩
  · exact hΦ.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  · have h := hΦk (t, ⟨⟩) k
    simpa using h

/-- **Homotopic motions.**  Isotopies of the sphere that follow homotopic paths between two
labellings of `S` have ends that are isotopic through the group of `S`. -/
theorem Follows.isotopicThrough_of_homotopic {a b : Tuples n} {γ γ' : Path a b}
    {A B : I → OnePoint ℂ ≃ₜ OnePoint ℂ} (hA : Follows A γ) (hB : Follows B γ')
    (h : γ.Homotopic γ') {S : Set ℂ} (ha : range a.1 = S) (hb : range b.1 = S) :
    Homeomorph.IsotopicThrough (planeGroup S) (A 1) (B 1) := by
  obtain ⟨F⟩ := h
  obtain ⟨Φ, hΦ, hΦ0, hΦi, hΦk⟩ :=
    exists_follower (⟨fun p : I × I => F (p.2, p.1), by fun_prop⟩ : C(I × I, Tuples n))
  have hk : ∀ s t k, Φ (t, s) (a.1 k : OnePoint ℂ) = ((F (s, t)).1 k : OnePoint ℂ) := by
    intro s t k
    have h1 := hΦk (t, s) k
    simpa using h1
  have hfol : ∀ s, Follows (fun t => Φ (t, s)) (F.eval s) := fun s =>
    ⟨hΦ.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd), hΦ0 s,
      fun t => hΦi _, fun t k => hk s t k⟩
  have h0 : Follows (fun t => Φ (t, 0)) γ :=
    ⟨(hfol 0).continuous, hΦ0 0, fun t => hΦi _, fun t k => by rw [hk, F.apply_zero]; rfl⟩
  have h1 : Follows (fun t => Φ (t, 1)) γ' :=
    ⟨(hfol 1).continuous, hΦ0 1, fun t => hΦi _, fun t k => by rw [hk, F.apply_one]; rfl⟩
  have hmid : Homeomorph.IsotopicThrough (planeGroup S) (Φ (1, 0)) (Φ (1, 1)) :=
    Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => Φ (1, p.1) p.2,
      hΦ.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)⟩, fun _ => rfl,
      fun _ => rfl, fun s => ⟨Φ (1, s), (hfol s).mem_planeGroup ha hb, fun _ => rfl⟩⟩
  exact ((h0.isotopicThrough hA ha hb).trans hmid).trans (hB.isotopicThrough h1 ha hb)

/-- Following two paths one after the other: first `A`, then `B` after the end of `A`. -/
theorem Follows.trans {a b c : Tuples n} {γ : Path a b} {γ' : Path b c}
    {A B : I → OnePoint ℂ ≃ₜ OnePoint ℂ} (hA : Follows A γ) (hB : Follows B γ') :
    Follows (fun t : I => B (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) *
      A (projIcc 0 1 zero_le_one (2 * (t : ℝ)))) (γ.trans γ') := by
  have h1 : Continuous fun p : I × OnePoint ℂ =>
      A (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ))) p.2 :=
    hA.continuous.comp
      (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp (by fun_prop)).prodMk
        continuous_snd)
  refine ⟨hB.continuous.comp
    (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp (by fun_prop)).prodMk h1),
    ?_, fun t => ?_,
    fun t k => ?_⟩
  · have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ) - 1) = 0 :=
      projIcc_of_le_left zero_le_one (by norm_num)
    simp only [h2]
    simp [hA.zero, hB.zero]
  · show B _ (A _ ∞) = ∞
    rw [hA.infty, hB.infty]
  · show B _ (A _ _) = _
    rw [hA.apply]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [projIcc_of_le_left zero_le_one (by linarith : 2 * (t : ℝ) - 1 ≤ 0)]
      have h2 : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith⟩
      rw [show B ⟨0, _⟩ = 1 from hB.zero, projIcc_of_mem zero_le_one h2]
      simp only [Path.trans_apply, dif_pos h]
      rfl
    · have h2 : 1 ≤ 2 * (t : ℝ) := by linarith [not_le.1 h]
      have h3 : 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
      rw [projIcc_of_right_le zero_le_one h2, projIcc_of_mem zero_le_one h3]
      simp only [Path.trans_apply, dif_neg h]
      have h4 : (γ (⟨1, right_mem_Icc.2 zero_le_one⟩ : I)) = b := γ.target
      rw [h4]
      exact hB.apply _ k

end SphereMotion

end Braid

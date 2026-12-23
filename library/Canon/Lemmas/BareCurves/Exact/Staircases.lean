/-
Lemmas only: staircase functions for the labels of exact families of perturbations.
-/
import Canon.Lemmas.BareCurves.Exact.HeldSolutions
import Canon.Lemmas.BareCurves.Exact.LabelValues
import Canon.Lemmas.BareCurves.Exact.Partition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Staircases for labels

The labels of an exact family of perturbations are locally constant at the solutions.  Smooth
functions near the identity that are locally constant near the finitely many values of the labels of
one solution turn the labels of all maps near it into labels with finitely many values.

## Main results

* `BareCurves.exists_staircase`: such functions of one number.
* `BareCurves.Family.IsExact.exists_staircases`: finitely many of them are enough for all solutions.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Staircases**: a smooth function near the identity that has finitely many values near the
points of a finite set. -/
theorem exists_staircase {F : Set ℝ} (hF : F.Finite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, |f x - x| ≤ δ) ∧
      ∃ U, IsOpen U ∧ F ⊆ U ∧ (f '' U).Finite := by
  obtain ⟨η, ⟨hη, hηδ⟩, h1⟩ : ∃ η : ℝ, (0 < η ∧ η < δ) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 * η < |a - b| := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ a ∈ F, ∀ b ∈ F, a ≠ b → 2 * η < |a - b| :=
      (eventually_all_finite hF).2 fun a _ => (eventually_all_finite hF).2 fun b _ =>
        eventually_imp_distrib_left.2 fun hab => by
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
            (half_pos (abs_pos.2 (sub_ne_zero.2 hab))))] with η (hη : η < _)
          linarith
    exact ((show ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ η < δ from Ioo_mem_nhdsGT hδ).and h1).exists
  let t (x : ℝ) : Set ℝ := {y | |y - x| ≤ δ ∧ ∀ a ∈ F, |x - a| ≤ η → y = a}
  have ht (x) : Convex ℝ (t x) := by
    have h2 : t x = closedBall x δ ∩ ⋂ a ∈ F, {y | |x - a| ≤ η → y = a} := by
      ext y
      simp [t, Real.dist_eq]
    rw [h2]
    refine (convex_closedBall x δ).inter (convex_iInter₂ fun a _ => ?_)
    by_cases ha : |x - a| ≤ η
    · simp [ha]
    · simp [ha, convex_univ]
  have hc (b) : Continuous fun y : ℝ => |y - b| := by fun_prop
  have h2 (x) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    obtain ⟨c, hcx, h3⟩ : ∃ c, |x - c| < δ ∧ ∀ b ∈ F, b = c ∨ η < |x - b| := by
      by_cases hx : ∃ a ∈ F, |x - a| ≤ η
      · obtain ⟨a, ha, hxa⟩ := hx
        refine ⟨a, hxa.trans_lt hηδ, fun b hb => or_iff_not_imp_left.2 fun hab => ?_⟩
        linarith [h1 b hb a ha hab, abs_sub_le b x a, abs_sub_comm b x]
      · push Not at hx
        exact ⟨x, by simpa using hδ, fun b hb => .inr (hx b hb)⟩
    have h4 : ∀ᶠ y in 𝓝 x, ∀ b ∈ F, b = c ∨ η < |y - b| := (eventually_all_finite hF).2
      fun b hb => (h3 b hb).elim (fun h => .of_forall fun _ => .inl h) fun h =>
        ((hc b).continuousAt.eventually_const_lt h).mono fun y hy => .inr hy
    refine ⟨c, ?_⟩
    filter_upwards [(hc c).continuousAt.eventually_lt_const hcx, h4] with y h5 h6
    exact ⟨by rw [abs_sub_comm]; exact h5.le, fun b hb hyb =>
      ((h6 b hb).resolve_right hyb.not_gt).symm⟩
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ, ℝ) (n := ⊤) ht h2
  refine ⟨f, f.contMDiff.contDiff, fun x => (hf x).1, ⋃ a ∈ F, ball a η,
    isOpen_biUnion fun _ _ => isOpen_ball, fun a ha => mem_biUnion ha (mem_ball_self hη),
    hF.subset ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
  rw [(hf x).2 a ha (by rw [← Real.dist_eq]; exact (mem_ball.1 hxa).le)]
  exact ha

/-- Locally constant functions have finitely many values on compact sets. -/
theorem finite_image_of_eventually_eq {S F : Type*} [TopologicalSpace S] {K : Set S}
    (hK : IsCompact K) {f : S → F} (hf : ∀ p ∈ K, ∀ᶠ p' in 𝓝 p, f p' = f p) : (f '' K).Finite := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun p => {p' | f p' = f p}) hf
  refine (t.finite_toSet.image f).subset ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht hp)
  exact ⟨q, hq, hpq.symm⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {ε₁ : ℝ} (h : IsTamedFamily w σ J J₀ i) (hlim : HasCurveLimits σ J 𝒜 m A ε₁)
  {Λ : Family σ J J₀ (range i)} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < ε₁)
  (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
  {ρ : T → BareMap (range i) → ℝ} (hρ : IsMapContinuous σ J (range i) ρ)
include h hlim hε₀ hε hΛ hρ

/-- **Staircases for the labels** of an exact family: smooth functions near the identity, and
functions of maps with the sum one near the solutions.  Each staircase has finitely many values on
the labels near a solution, unless its function of maps is zero there.  The same holds for the
curves for labels near those of the family. -/
theorem Family.IsExact.exists_staircases (hA : IsCompact A) {O : Set X} {N : ℕ}
    {R : Fin N → EndoField E X} {W : Fin N → Set X}
    {D : Labels σ J (range i) Λ.number (Fin N → ℝ)} (he : Λ.IsExact 𝒜 m A O ρ R W D)
    {C : Fin N → Set X} (hC : ∀ j, IsCompact (C j) ∧ C j ⊆ W j) {α : Fin N → X → ℝ}
    (hα : ∀ j, Continuous (α j)) (hα0 : ∀ j, ∀ x ∈ range i, 0 ≤ α j x)
    (hαR : ∀ j x, R j x ≠ 0 → α j x ≤ -1) {c : ℝ} (hc : 0 < c) :
    ∃ s > 0, ∀ δ > 0, ∃ (r : ℕ) (φ : T → BareMap (range i) → Fin r → ℝ) (f : Fin r → Fin N → ℝ → ℝ),
      IsMapContinuous σ J (range i) φ ∧ (∀ t u b, 0 ≤ φ t u b) ∧ (∀ t u, ∑ b, φ t u b ≤ 1) ∧
      (∀ b j, ContDiff ℝ ∞ (f b j) ∧ ∀ x, |f b j x - x| ≤ δ) ∧
      ∀ t ∈ A, ∀ u : BareMap (range i), m ≤ eulerCharacteristic u.carrier →
        (∃ a ∈ 𝒜, HasClass (range i) u.toFun a) → c ≤ ρ t u → ∀ k g,
          IsHeldCurve (J₀ t) R α s u (D.label t u k) g →
            (∀ᶠ q in nearLevel σ J t u, ∑ b, φ q.1 q.2 b = 1) ∧
            ∀ b, (∀ᶠ q in nearLevel σ J t u, φ q.1 q.2 b = 0) ∨ ∀ j, ∃ F : Set ℝ, F.Finite ∧
              ∀ᶠ q in nearLevel σ J t u, ∀ k p, q.2.toFun p ∈ C j →
                f b j (D.label q.1 q.2 k p j) ∈ F := by
  let P (q : T × BareMap (range i)) : Prop := ∀ᶠ q' in nearLevel σ J q.1 q.2, ∀ k j p,
    q'.2.toFun p ∈ W j → ∀ᶠ p' in 𝓝 p, D.label q'.1 q'.2 k p' j = D.label q'.1 q'.2 k p j
  obtain ⟨s, hs, S, hS, hSP, hSmem⟩ := he.exists_heldCurves h hlim hε₀ hε hΛ hρ hA hα hα0 hαR hc
    (p := P) fun t ht u hu hcu => by
      let := levelTopology σ J (range i)
      exact (eventually_eventually_nhds (x := (t, u))).2
        (eventually_nearLevel_iff.2 (he.exists_isMapOpen t ht u hu (hc.trans_le hcu)))
  refine ⟨s, hs, fun δ hδ => ?_⟩
  have hP (x) (hx : x ∈ S) : P x := (hSP x hx).2.2.2
  -- the values of the labels
  have hfin (x) (hx : x ∈ S) (j) :
      (⋃ k, (fun p => D.label x.1 x.2 k p j) '' (x.2.toFun ⁻¹' C j)).Finite :=
    finite_iUnion fun k => finite_image_of_eventually_eq
      ((hC j).1.isClosed.preimage x.2.continuous_toFun).isCompact fun p hp =>
        self_of_nearLevel (hP x hx) k j p ((hC j).2 hp)
  choose! f hf hfδ U hU hFU hfU using fun x hx j => exists_staircase (hfin x hx j) hδ
  let G (x : T × BareMap (range i)) : Set (T × BareMap (range i)) :=
    {q | ∀ᶠ q' in nearLevel σ J q.1 q.2, ∀ j k p, q'.2.toFun p ∈ C j →
      D.label q'.1 q'.2 k p j ∈ U x j}
  obtain ⟨r, v, φ, hv, hφ, hφ0, hφ1, hφ2⟩ := h.exists_partition hS (fun x hx => (hSP x hx).1)
    (fun x hx => (hSP x hx).2.1) (fun x hx => (hSP x hx).2.2.1) (G := G) fun x hx => by
      refine ⟨?_, ?_⟩
      · let := levelTopology σ J (range i)
        exact isOpen_setOfPred_eventually_nhds (p := fun q : T × BareMap (range i) => ∀ j k p,
          q.2.toFun p ∈ C j → D.label q.1 q.2 k p j ∈ U x j)
      · filter_upwards [h.eventually_label_mem he.isWindowed.isOpen hC (B := univ) (t := x.1)
          (u := x.2) (a := D) ((hP x hx).mono fun q hq j _ k p => hq k j p) (hU x hx)
          fun j _ k p hp => hFU x hx j (mem_iUnion.2 ⟨k, mem_image_of_mem _ hp⟩)] with q hq j k p
          using hq j (mem_univ j) k p
  refine ⟨r, φ, fun b => f (v b), hφ, hφ0, hφ1, fun b j => ⟨hf _ (hv b) j, hfδ _ (hv b) j⟩,
    fun t ht u hu1 hu2 hcu k g hg => ?_⟩
  have hx := hSmem t ht u hu1 hu2 hcu k g hg
  refine ⟨(hφ2 _ hx).1, fun b => ((hφ2 _ hx).2 b).symm.imp_right fun hb j =>
    ⟨_, hfU _ (hv b) j, ?_⟩⟩
  filter_upwards [hb] with q hq k p hp using mem_image_of_mem _ (hq j k p hp)

end BareCurves

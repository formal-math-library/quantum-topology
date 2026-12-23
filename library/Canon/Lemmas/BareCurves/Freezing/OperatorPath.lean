/-
Paths of injective normal operators with terms of finite rank.
-/
import Canon.Lemmas.BareCurves.Freezing.InjectivePath
import Canon.Lemmas.BareCurves.Freezing.PointFunctionals
import Canon.Lemmas.BareCurves.Linear.SimpleKernel

/-!
# Paths of normal operators

Let the normal operator of a curve be injective after a change by a term of finite rank, which
depends on the values of the section at finitely many points.  Then it is joined with an injective
operator without such a term, by injective operators of the same kind.

## Main definition

* `BareCurves.pointTerm`: terms of finite rank.

## Main result

* `BareCurves.exists_operatorPath`: paths of injective normal operators.
-/

open FloerAnalysis.Orientation Function Manifold Set SkeinCount Submodule
open ContinuousLinearMap (IsFredholm smulRight)
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type}

/-- The forms `h`, with coefficients that depend on the values of `w` at the points `q`. -/
def pointTerm {k n : ℕ} (q : Fin k → S) (a : Fin k → E →L[ℝ] ℝ)
    (h : Fin n → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (B : (Fin k → ℝ) →L[ℝ] Fin n → ℝ)
    (w : S → E) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  ∑ l, B (fun j => a j (w (q j))) l • h l p

variable [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {I : S → E →L[ℝ] E} {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ}

/-- **Paths of normal operators.**  The normal operator of a curve, injective with a term of finite
rank, is joined with an injective operator without such a term. -/
theorem exists_operatorPath [CompactSpace S] [Nonempty S] (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (hΩ : IsRealVolume J i u Ω) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {k₀ n₀ : ℕ} {q₀ : Fin k₀ → S}
    {a₀ : Fin k₀ → E →L[ℝ] ℝ} {h₀ : Fin n₀ → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hq₀ : ∀ j, q₀ j ∈ (𝓡∂ 2).interior S ∧ ∀ b, a₀ j (curveDeriv u (q₀ j) b) = 0)
    (hh₀ : ∀ l, h₀ l ∈ bundleForms J u (fun p => -(I p).comp (I p)) ∧ tsupport (h₀ l) ⊆ O)
    {B₀ : (Fin k₀ → ℝ) →L[ℝ] Fin n₀ → ℝ} (hB₀ : ∀ w ∈ normalSections u i I, (∀ p,
      bundleOperator J u (fun p => -(I p).comp (I p)) 0 w p + pointTerm q₀ a₀ h₀ B₀ w p = 0) →
        w = 0) :
    ∃ R : Fin 2 → S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E,
      (∀ k, R k ∈ bundlePotentials J u (fun p => -(I p).comp (I p)) ∧ tsupport (R k) ⊆ O) ∧
      ∃ (k n : ℕ) (q : Fin k → S) (a : Fin k → E →L[ℝ] ℝ)
        (h : Fin n → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
        (∀ j, q j ∈ (𝓡∂ 2).interior S ∧ ∀ b, a j (curveDeriv u (q j) b) = 0) ∧
        (∀ l, h l ∈ bundleForms J u (fun p => -(I p).comp (I p)) ∧ tsupport (h l) ⊆ O) ∧
        ∃ (c : ℝ → Fin 2 → ℝ) (B : ℝ → (Fin k → ℝ) →L[ℝ] Fin n → ℝ), Continuous c ∧ Continuous B ∧
          c 0 = 0 ∧ B 1 = 0 ∧ (∀ t k, |c t k| ≤ 1) ∧
          (∀ w ∈ normalSections u i I, pointTerm q a h (B 0) w = pointTerm q₀ a₀ h₀ B₀ w) ∧
          ∀ t, ∀ w ∈ normalSections u i I, (∀ p,
            bundleOperator J u (fun p => -(I p).comp (I p)) (fun p => ∑ k, c t k • R k p) w p +
              pointTerm q a h (B t) w p = 0) → w = 0 := by
  obtain ⟨R, hR, κ, hκ, hκ0, hκR, hR1⟩ := exists_simpleKernel_of_forall hu hI hΩ hO hne
  obtain ⟨hπ, hs, -⟩ := isSubbundle_normal hu hI
  rw [hs] at hB₀ hκ hκR hR1 ⊢
  refine ⟨R, hR, ?_⟩
  have hker := neg_comp_apply_eq_zero_iff hI
  have hindex {A} := index_eq_zero (A := A) hu hI hΩ
  set π : S → E →L[ℝ] E := fun p => -(I p).comp (I p)
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, F, L, hU, hT, hL, -⟩ := exists_bundleRealisation hu hπ
  obtain rfl : U0 = sectionSpace hu π := SetLike.coe_injective hU
  obtain rfl : T0 = formSpace hu π := SetLike.coe_injective hT
  -- the operators with terms of order zero
  have hP (x : Fin 2 → ℝ) : (fun p => ∑ k, x k • R k p) ∈ bundlePotentials J u π := by
    simp_rw [Fin.sum_univ_two]
    exact fun w hw => (formSpace hu π).add_mem ((formSpace hu π).smul_mem (x 0) ((hR 0).1 w hw))
      ((formSpace hu π).smul_mem (x 1) ((hR 1).1 w hw))
  have h0 : 0 ∈ bundlePotentials J u π := fun _ _ => (formSpace hu π).zero_mem
  let N := operatorMap hu hπ h0
  let T (k) (w : sectionSpace hu π) : formSpace hu π := ⟨_, (hR k).1 w.1 w.2.1⟩
  let D (x : Fin 2 → ℝ) : W →L[ℝ] V := L ⟨_, hP x⟩
  have hDF (x) : IsFredholm (D x) ∧ (D x).toLinearMap.index = 0 :=
    ⟨(hL ⟨_, hP x⟩).2, hindex (hP x) hs.symm rfl F (hL ⟨_, hP x⟩).1 (hL ⟨_, hP x⟩).2⟩
  have hreg (x w f) (h : D x w = F.tgt f) : ∃ w', F.emb w' = w := (hL ⟨_, hP x⟩).1.regular w f h
  have hN (x w) : operatorMap hu hπ (hP x) w = N w + (x 0 • T 0 w + x 1 • T 1 w) := by
    refine Subtype.ext (funext fun p => ?_)
    change _ + (∑ k, x k • R k p) (w.1 p) = _ + (0 : _ →L[ℝ] _) (w.1 p) + (_ + _)
    simp [T]
  have hD (x w) : D x (F.emb w) = F.tgt (N w + (x 0 • T 0 w + x 1 • T 1 w)) :=
    ((hL ⟨_, hP x⟩).1.comm w).trans (congrArg F.tgt (hN x w))
  have hDx (x y : ℝ) : D 0 + x • (D ![1, 0] - D 0) + y • (D ![0, 1] - D 0) = D ![x, y] := by
    refine DFunLike.coe_injective ((denseRange_emb F (hL ⟨_, hP 0⟩).1 (hL ⟨_, hP 0⟩).2).equalizer
      (by fun_prop) (by fun_prop) (funext fun w => ?_))
    simp [hD, add_assoc]
  clear_value D
  -- the functionals and the values
  let G := pointFunctionals F
  let H : Set V := F.tgt '' {f | tsupport f.1 ⊆ O}
  have hQ (x w) (hw : D x w = 0) (h : ∀ q ∈ span ℝ G, q w = 0) : w = 0 := by
    obtain ⟨w, rfl⟩ := hreg x w 0 (by rw [hw, map_zero])
    rw [eq_zero_of_forall_mem_pointFunctionals hker fun q hq => h q (subset_span hq), map_zero]
  have hV (x) (l : V →L[ℝ] ℝ) (hl : ∀ v ∈ span ℝ H, l v = 0) (h : l.comp (D x) ∈ span ℝ G) :
      l = 0 := by
    obtain ⟨P, hP', hPl⟩ :=
      exists_finite_of_mem_span (fun ℓ => exists_finite_of_mem_pointFunctionals) h
    refine eq_zero_of_forall_apply_operatorMap_eq_zero hπ (hP x) hO hne
      (fun f hf => hl _ (subset_span ⟨_, hf, rfl⟩)) hP' fun w hw => ?_
    rw [hN, ← hD]
    exact hPl w hw
  -- the given term of finite rank
  have hpt {k n : ℕ} (q : Fin k → S) (a) (h : Fin n → formSpace hu π) (B) (w : S → E) :
      pointTerm q a (fun l => (h l).1) B w = (∑ l, B (fun j => a j (w (q j))) l • h l).1 :=
    funext fun p => by simp [pointTerm]
  choose ℓ hℓ using fun j => F.exists_form (fun w => a₀ j (w (q₀ j))) ⟨_, _, rfl⟩
  let f₀ (l) : formSpace hu π := ⟨h₀ l, (hh₀ l).1⟩
  let K₀ : W →L[ℝ] V := ∑ l, smulRight (((ContinuousLinearMap.proj l).comp B₀).comp (.pi ℓ))
    (F.tgt (f₀ l))
  have hK₀ : K₀ ∈ finiteRank (span ℝ G) (span ℝ H) := by
    refine sum_mem fun l _ => smulRight_mem_finiteRank ?_ (subset_span ⟨_, (hh₀ l).2, rfl⟩)
    have h1 : ((ContinuousLinearMap.proj l).comp B₀).comp (.pi ℓ) =
        ∑ j, B₀ (Pi.single j 1) l • ℓ j := by
      ext w
      have h2 := congrFun (congrArg B₀ (pi_eq_sum_univ' fun j => ℓ j w)) l
      simpa [← Pi.single_apply, mul_comm] using h2
    rw [h1]
    exact sum_mem fun j _ => smul_mem _ _ (subset_span ⟨_, (hq₀ j).1, _, (hq₀ j).2,
      fun w => (hℓ j w).symm⟩)
  have hK (w) : K₀ w = F.tgt (∑ l, B₀ (fun j => ℓ j w) l • f₀ l) := by simp [K₀]
  have hinj : Injective (D 0 + K₀) := (injective_iff_map_eq_zero _).2 fun w hw => by
    rw [add_apply, hK] at hw
    obtain ⟨w, rfl⟩ := hreg 0 w _ ((eq_neg_of_add_eq_zero_left hw).trans (map_neg _ _).symm)
    simp_rw [hD, ← hℓ, ← map_add] at hw
    have h1 := congrArg Subtype.val (F.tgt_injective (hw.trans (map_zero _).symm))
    rw [show w = 0 from Subtype.ext (hB₀ w w.2 fun p => ?_), map_zero]
    refine Eq.trans ?_ (congrFun h1 p)
    rw [hpt q₀ a₀ f₀]
    simp [N, operatorMap]
  -- the path
  have hDx0 (x : ℝ) : D 0 + x • (D ![1, 0] - D 0) = D ![x, 0] := by simpa using hDx x 0
  have hR0 (w) : (N w + ((![1, 0] : Fin 2 → ℝ) 0 • T 0 w + (![1, 0] : Fin 2 → ℝ) 1 • T 1 w)).1 =
      bundleOperator J u π (R 0) w := funext fun p => by simp [N, T, operatorMap, bundleOperator]
  have hκD (w) : D ![1, 0] (F.emb w) = 0 ↔ ∃ c : ℝ, w.1 = c • κ := by
    rw [hD, map_eq_zero_iff F.tgt F.tgt_injective, ← hκR w w.2, ← hR0]
    exact Subtype.ext_iff
  have h1 := eventually_exists_joinedIn (A := D 0) (B := D ![1, 0] - D 0) (C := D ![0, 1] - D 0)
    (Q := span ℝ G) (V₁ := span ℝ H) (κ := F.emb ⟨κ, hκ⟩) (fun x y => by rw [hDx]; exact hDF _)
    (fun h => hκ0 (congrArg Subtype.val (F.emb_injective (h.trans (map_zero _).symm))))
    (fun w => ?_) (fun w h => ?_) (fun x => by rw [hDx0]; exact hQ _)
    (fun x => by rw [hDx0]; exact hV _) hK₀ hinj
  · obtain ⟨r, ⟨s, -, 𝒦, h𝒦, _, γ, hγ⟩, hr⟩ := (h1.and (Ioc_mem_nhdsGT zero_lt_one)).exists
    obtain ⟨x, hxc, hx0, hx1, hx⟩ : ∃ x : ℝ → ℝ × ℝ × (W →L[ℝ] V), Continuous x ∧
        x 0 = (0, 0, K₀) ∧ x 1 = (1, s, 0) ∧ ∀ t, |(x t).1| ≤ 1 ∧ |(x t).2.1| ≤ 1 ∧
          (x t).2.2 ∈ 𝒦 ∧ Injective (D ![(x t).1, (x t).2.1] + (x t).2.2) := by
      refine ⟨γ.extend, γ.continuous_extend, γ.extend_zero, γ.extend_one, fun t => ?_⟩
      obtain ⟨h2, h3, h4, h5⟩ := hγ (projIcc 0 1 zero_le_one t)
      exact ⟨(abs_of_nonneg h2.1).trans_le h2.2, h3.trans hr.2, h4, hDx _ _ ▸ h5⟩
    obtain ⟨n, q, v, c, hq, hv, hc⟩ := exists_forall_apply_eq_sum h𝒦
    choose p hp a ha hpa using hq
    choose f hf hfv using hv
    have hx' (t) (w : sectionSpace hu π) : (x t).2.2 (F.emb w) =
        F.tgt (∑ l, (c ⟨_, (hx t).2.2.1⟩ l * a l (w.1 (p l))) • f l) := by
      rw [hc ⟨_, (hx t).2.2.1⟩]
      simp [hpa, hfv]
    refine ⟨n, n, p, a, fun j => (f j).1, fun j => ⟨hp j, ha j⟩, fun j => ⟨(f j).2, hf j⟩,
      fun t => ![(x t).1, (x t).2.1],
      fun t => ContinuousLinearMap.mul ℝ (Fin n → ℝ) (c ⟨_, (hx t).2.2.1⟩),
      continuous_pi (Fin.forall_fin_two.2 ⟨hxc.fst, hxc.snd.fst⟩),
      (ContinuousLinearMap.mul ℝ (Fin n → ℝ)).continuous.comp
        (c.continuous.comp (hxc.snd.snd.subtype_mk _)),
      funext (Fin.forall_fin_two.2 ⟨by simp [hx0], by simp [hx0]⟩), ?_,
      fun t => Fin.forall_fin_two.2 ⟨(hx t).1, (hx t).2.1⟩, fun w hw => ?_, fun t w hw h => ?_⟩
    · have h2 : (⟨_, (hx 1).2.2.1⟩ : 𝒦) = 0 := Subtype.ext (congrArg (fun x => x.2.2) hx1)
      exact (congrArg (fun K => ContinuousLinearMap.mul ℝ (Fin n → ℝ) (c K)) h2).trans (by simp)
    · rw [hpt p a f, hpt q₀ a₀ f₀]
      refine congrArg Subtype.val (F.tgt_injective ((hx' 0 ⟨w, hw⟩).symm.trans ?_))
      simp_rw [hx0, hK, ← hℓ]
    · refine congrArg Subtype.val (F.emb_injective (a₁ := ⟨w, hw⟩) (a₂ := 0) ((hx t).2.2.2 ?_))
      rw [map_zero, map_zero, add_apply, hD, hx', ← hN, ← map_add]
      refine (congrArg F.tgt (Subtype.ext (funext fun p' => ?_))).trans (map_zero _)
      refine Eq.trans ?_ (h p')
      rw [hpt p a f]
      rfl
  · rw [add_sub_cancel]
    refine ⟨fun h => ?_, fun ⟨c, h⟩ => ?_⟩
    · obtain ⟨w, rfl⟩ := hreg _ w 0 (by rw [h, map_zero])
      obtain ⟨c, hc⟩ := (hκD w).1 h
      exact ⟨c, (congrArg F.emb (Subtype.ext hc)).trans (map_smul F.emb c ⟨κ, hκ⟩)⟩
    · rw [h, ← map_smul]
      exact (hκD _).2 ⟨c, rfl⟩
  · have h2 : (D ![0, 1] - D 0) (F.emb ⟨κ, hκ⟩) = F.tgt (T 1 ⟨κ, hκ⟩) := by simp [hD]
    rw [add_sub_cancel, h2] at h
    obtain ⟨w, rfl⟩ := hreg _ w _ h
    exact hR1 w w.2 ((hR0 w).symm.trans (congrArg Subtype.val (F.tgt_injective
      ((hD _ w).symm.trans h))))

end BareCurves

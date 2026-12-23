/-
Independence of the class of a generator from the balls.
-/
import Canon.HeegaardFloer.SpinClass
import Canon.Lemmas.FloerAnalysis.SpinClass.BallExtension
import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The balls do not matter

Let `w` be a compatible field of a closed manifold, `x` a tuple with one point on each lower and
one on each upper circle and `z` a point of the surface.  The closure of the trajectory of `x k`
holds the saddle of its lower and that of its upper circle, and the closure of that of `z` holds
a zero below and one above the surface; as the balls are disjoint these are the source and the
sink, so each ball holds just the two zeros of its trajectory.  Hence two systems of balls and
two extensions over them give one class: inside the intersections of the balls about a trajectory
there is room for a third extension.

## Main results

* `FloerAnalysis.SpinBalls.zero_mem_closure`: each zero of `w` in a ball is on the closed
  trajectory of that ball.
* `FloerAnalysis.SpinBalls.class_eq`: one class for one field.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FloerAnalysis.SpinBalls

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {w : ∀ q : M, TangentSpace (𝓡 3) q}

open HeegaardFloer.IsGeneratorSpinClass

/-- The field `v` is equal to `w` off disjoint closed balls about the trajectories of `w` through
`z` and the points of `x`. Nothing is asked of `v` in the balls: that it has no zeros is a condition
apart, `SmoothEulerStructure.IsRelativeVectorField`. -/
def IsBallChange (w : ∀ q : M, TangentSpace (𝓡 3) q) (z : M) (x : Fin g → M)
    (v : ∀ q : M, TangentSpace (𝓡 3) q) : Prop :=
  ∃ (B₀ : Set M) (B : Fin g → Set M) (γ₀ : ℝ → M) (γ : Fin g → ℝ → M),
    IsChartBall B₀ ∧ (∀ k, IsChartBall (B k)) ∧
    (∀ k, Disjoint B₀ (B k)) ∧ Pairwise (fun k l => Disjoint (B k) (B l)) ∧
    (IsMIntegralCurve γ₀ w ∧ γ₀ 0 = z ∧ closure (range γ₀) ⊆ interior B₀) ∧
    (∀ k, IsMIntegralCurve (γ k) w ∧ γ k 0 = x k ∧ closure (range (γ k)) ⊆ interior (B k)) ∧
    ∀ q ∉ B₀ ∪ ⋃ k, B k, v q = w q

variable {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {z : M} {x : Fin g → M}

omit [T2Space M] in
/-- A class is that of a generator exactly when some compatible field and balls give it. -/
theorem isGeneratorSpinClass_iff {s : Manifold.VectorFieldClass (𝓡 3) M} :
    HeegaardFloer.IsGeneratorSpinClass H₁ H₂ α β z x s ↔
      ∃ w, IsCompatibleField H₁ H₂ α β w ∧ ∃ (v : ∀ q : M, TangentSpace (𝓡 3) q)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
        IsBallChange w z x v ∧ Manifold.VectorFieldClass.mk v hv = s := by
  constructor
  · rintro ⟨w, hw, B₀, B, γ₀, γ, h1, h2, h3, h4, h5, h6, v, hv, h7, h8⟩
    exact ⟨w, hw, v, hv, ⟨B₀, B, γ₀, γ, h1, h2, h3, h4, h5, h6, h7⟩, h8⟩
  · rintro ⟨w, hw, v, hv, ⟨B₀, B, γ₀, γ, h1, h2, h3, h4, h5, h6, h7⟩, h8⟩
    exact ⟨w, hw, B₀, B, γ₀, γ, h1, h2, h3, h4, h5, h6, v, hv, h7, h8⟩

/-- Trajectories of a `C¹` field that meet at time `0` are equal. -/
theorem curve_eq (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)))
    {γ γ' : ℝ → M} (h : IsMIntegralCurve γ w) (h' : IsMIntegralCurve γ' w) (h0 : γ 0 = γ' 0) :
    γ = γ' :=
  isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (hw.of_le (by simp)) h h' h0

/-- The trajectory of a point that is not a zero meets no zero. -/
theorem ne_zero_of_ne_zero (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)))
    {γ : ℝ → M} (h : IsMIntegralCurve γ w) (h0 : w (γ 0) ≠ 0) (t : ℝ) : w (γ t) ≠ 0 := fun ht => by
  have : γ = fun _ => γ t :=
    isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (hw.of_le (by simp)) h
      (isMIntegralCurve_const ht) (t₀ := t) rfl
  exact h0 (by rw [this]; exact ht)

variable [CompactSpace M] {f : M → ℝ}

/-- In either direction of time a trajectory through a point which is not a zero comes near a
zero where the function is less, respectively greater, than at the point. -/
theorem exists_zero_mem_closure (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hinc : ∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) (h0 : w (γ 0) ≠ 0) :
    (∃ p ∈ closure (range γ), w p = 0 ∧ f p < f (γ 0)) ∧
      ∃ p ∈ closure (range γ), w p = 0 ∧ f (γ 0) < f p := by
  set φ : M → ℝ := fun q => (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)) with hφ
  have hφc : Continuous φ := by
    have h := (hf.continuous_tangentMap (by simp)).comp hw.continuous
    exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp h).snd
  have hd : ∀ t, HasDerivAt (fun t => f (γ t)) (φ (γ t)) t := fun t => by
    have h := (hf.mdifferentiableAt (by simp) (x := γ t)).hasMFDerivAt.comp t (hγ t)
    have h1 : HasFDerivAt (fun t => f (γ t))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ (γ t))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 (h.congr_mfderiv (by
        refine ContinuousLinearMap.ext fun (r : ℝ) => ?_
        exact ContinuousLinearMap.map_smul _ r (w (γ t))))
    simpa using h1.hasDerivAt
  have hpos : ∀ t, 0 < φ (γ t) := fun t => hinc _ (ne_zero_of_ne_zero hw hγ h0 t)
  have hcont : Continuous fun t => f (γ t) :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hmono : StrictMono fun t => f (γ t) := strictMono_of_hasDerivAt_pos hd hpos
  obtain ⟨lo, hlo⟩ := (isCompact_univ.image hf.continuous).bddBelow
  obtain ⟨hi, hhi⟩ := (isCompact_univ.image hf.continuous).bddAbove
  -- along a sequence of times the derivative tends to `0`
  have key : ∀ (a : ℕ → ℝ) (L : ℝ), Tendsto (fun n => f (γ (a n))) atTop (𝓝 L) →
      Tendsto (fun n => f (γ (a n + 1))) atTop (𝓝 L) →
      ∃ p ∈ closure (range γ), w p = 0 ∧ f p = L := by
    intro a L ha ha'
    choose t ht hte using fun n => exists_hasDerivAt_eq_slope (fun t => f (γ t))
      (fun t => φ (γ t)) (show a n < a n + 1 by linarith) hcont.continuousOn fun t _ => hd t
    have hlim : Tendsto (fun n => φ (γ (t n))) atTop (𝓝 0) := by
      simp only [hte, add_sub_cancel_left, div_one]
      simpa using ha'.sub ha
    have hfl : Tendsto (fun n => f (γ (t n))) atTop (𝓝 L) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le ha ha' (fun n => (hmono (ht n).1).le)
        fun n => (hmono (ht n).2).le
    obtain ⟨p, hp⟩ := exists_clusterPt_of_compactSpace (map (fun n => γ (t n)) atTop)
    have huniq : ∀ {F : M → ℝ} {a : ℝ}, Continuous F →
        Tendsto (fun n => F (γ (t n))) atTop (𝓝 a) → F p = a := fun hF h =>
      eq_of_nhds_neBot (ClusterPt.mono (MapClusterPt.continuousAt_comp hF.continuousAt
        (show MapClusterPt p atTop fun n => γ (t n) from hp)) h).neBot
    refine ⟨p, mem_closure_iff_clusterPt.2 (hp.mono (le_principal_iff.2 ?_)), ?_, huniq hf.continuous hfl⟩
    · exact mem_map.2 (univ_mem' fun n => mem_range_self (t n))
    · by_contra hne
      exact (hinc p hne).ne' (huniq hφc hlim)
  have hanti : Antitone fun n : ℕ => f (γ (-(n : ℝ) - 1)) := fun m n hmn =>
    hmono.monotone (by simp [hmn])
  have hLlo : BddBelow (range fun n : ℕ => f (γ (-(n : ℝ) - 1))) :=
    ⟨lo, forall_mem_range.2 fun n => hlo ⟨_, trivial, rfl⟩⟩
  have hmon : Monotone fun n : ℕ => f (γ ((n : ℝ) + 1)) := fun m n hmn =>
    hmono.monotone (by simp [hmn])
  have hLhi : BddAbove (range fun n : ℕ => f (γ ((n : ℝ) + 1))) :=
    ⟨hi, forall_mem_range.2 fun n => hhi ⟨_, trivial, rfl⟩⟩
  have hl := tendsto_atTop_ciInf hanti hLlo
  have hu := tendsto_atTop_ciSup hmon hLhi
  constructor
  · obtain ⟨p, hp, hp0, hpL⟩ := key (fun n : ℕ => -(n : ℝ) - 2) _
      ((hl.comp (tendsto_add_atTop_nat 1)).congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf)
      (hl.congr fun n => by ring_nf)
    refine ⟨p, hp, hp0, hpL ▸ (ciInf_le hLlo 0).trans_lt ?_⟩
    simpa using hmono (show (-1 : ℝ) < 0 by norm_num)
  · obtain ⟨p, hp, hp0, hpL⟩ := key (fun n : ℕ => (n : ℝ) + 1) _ hu
      ((hu.comp (tendsto_add_atTop_nat 1)).congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one])
    refine ⟨p, hp, hp0, hpL ▸ lt_of_lt_of_le ?_ (le_ciSup hLhi 0)⟩
    simpa using hmono (show (0 : ℝ) < 1 by norm_num)

variable {v v' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- Each zero of the field is on the closed trajectory of its ball. -/
theorem zero_mem_closure (hw : IsCompatibleField H₁ H₂ α β w) {B₀ : Set M} {B : Fin g → Set M}
    {γ₀ : ℝ → M} {γ : Fin g → ℝ → M} (hd : ∀ k, Disjoint B₀ (B k))
    (h₀ : IsMIntegralCurve γ₀ w ∧ γ₀ 0 = z ∧ closure (range γ₀) ⊆ interior B₀)
    (h : ∀ k, IsMIntegralCurve (γ k) w ∧ γ k 0 = x k ∧ closure (range (γ k)) ⊆ interior (B k))
    (σ τ : Equiv.Perm (Fin g)) (hxα : ∀ k, x k ∈ range (α (σ k)))
    (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂) {p : M} (hp : w p = 0) :
    p ∈ closure (range γ₀) ∪ ⋃ k, closure (range (γ k)) := by
  obtain ⟨hwc, a₀, b₀, a, b, f, c, ha, hb, -, -, -, -, hzero, -, hf, hinc, ⟨hc, hlt, hgt⟩, hα, hβ⟩ :=
    hw
  -- the saddles are on the trajectories of the tuple
  have hsa : ∀ k, a (σ k) ∈ closure (range (γ k)) := fun k => by
    obtain ⟨-, δ, hδ, hδ0, hlim⟩ := (hα (σ k)).subset (hxα k)
    rw [← curve_eq hwc hδ (h k).1 (hδ0.trans (h k).2.1.symm)]
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun t => mem_range_self t)
  have hsb : ∀ k, b (τ k) ∈ closure (range (γ k)) := fun k => by
    obtain ⟨-, δ, hδ, hδ0, hlim⟩ := (hβ (τ k)).subset (hxβ k)
    rw [← curve_eq hwc hδ (h k).1 (hδ0.trans (h k).2.1.symm)]
    exact mem_closure_of_tendsto hlim (Eventually.of_forall fun t => mem_range_self t)
  have hB₀ : ∀ k, ∀ q ∈ closure (range (γ k)), q ∉ closure (range γ₀) := fun k q hq hq₀ =>
    disjoint_left.1 (hd k) (interior_subset (h₀.2.2 hq₀)) (interior_subset ((h k).2.2 hq))
  have hwz : w (γ₀ 0) ≠ 0 := fun h' => by
    rw [h₀.2.1] at h'
    rcases (hzero z).1 h' with hza | hzb
    exacts [(ha hza).2 hz.2, (hb hzb).2 hz.1]
  obtain ⟨⟨p₁, hp₁, hw₁, hf₁⟩, p₂, hp₂, hw₂, hf₂⟩ := exists_zero_mem_closure hwc hf hinc h₀.1 hwz
  rw [h₀.2.1, hc z hz] at hf₁ hf₂
  have ha₀ : a₀ ∈ closure (range γ₀) := by
    rcases (hzero p₁).1 hw₁ with (rfl | ⟨i, rfl⟩) | h'
    · exact hp₁
    · exact absurd hp₁ (hB₀ (σ.symm i) _ (by simpa using hsa (σ.symm i)))
    · exact absurd (hgt _ (hb h')) hf₁.asymm
  have hb₀ : b₀ ∈ closure (range γ₀) := by
    rcases (hzero p₂).1 hw₂ with h' | (rfl | ⟨j, rfl⟩)
    · exact absurd (hlt _ (ha h')) hf₂.asymm
    · exact hp₂
    · exact absurd hp₂ (hB₀ (τ.symm j) _ (by simpa using hsb (τ.symm j)))
  rcases (hzero p).1 hp with (rfl | ⟨i, rfl⟩) | (rfl | ⟨j, rfl⟩)
  · exact Or.inl ha₀
  · exact Or.inr (mem_iUnion.2 ⟨σ.symm i, by simpa using hsa (σ.symm i)⟩)
  · exact Or.inl hb₀
  · exact Or.inr (mem_iUnion.2 ⟨τ.symm j, by simpa using hsb (τ.symm j)⟩)

/-- **The balls and the extensions do not matter.**  For one compatible field, a point of the
surface and a tuple with a point on each lower and on each upper circle, any two systems of balls
and fields without zeros equal to it off them give one class. -/
theorem class_eq (hw : IsCompatibleField H₁ H₂ α β w) (σ τ : Equiv.Perm (Fin g))
    (hxα : ∀ k, x k ∈ range (α (σ k))) (hxβ : ∀ k, x k ∈ range (β (τ k))) (hz : z ∈ H₁ ∩ H₂)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v')
    (h : IsBallChange w z x v) (h' : IsBallChange w z x v') :
    Manifold.VectorFieldClass.mk v hv = Manifold.VectorFieldClass.mk v' hv' := by
  obtain ⟨B₀, B, γ₀, γ, hB₀, hB, hd, hdd, hγ₀, hγ, hvw⟩ := h
  obtain ⟨B₀', B', γ₀', γ', hB₀', hB', hd', hdd', hγ₀', hγ', hvw'⟩ := h'
  obtain rfl : γ₀' = γ₀ := curve_eq hw.1 hγ₀'.1 hγ₀.1 (hγ₀'.2.1.trans hγ₀.2.1.symm)
  obtain rfl : γ' = γ :=
    funext fun k => curve_eq hw.1 (hγ' k).1 (hγ k).1 ((hγ' k).2.1.trans (hγ k).2.1.symm)
  set A : Option (Fin g) → Set M := fun i => i.elim B₀ B with hA
  set A' : Option (Fin g) → Set M := fun i => i.elim B₀' B' with hA'
  set δ : Option (Fin g) → ℝ → M := fun i => i.elim γ₀' γ' with hδ
  have hAball : ∀ i, IsChartBall (A i) := fun i => i.rec hB₀ hB
  have hAball' : ∀ i, IsChartBall (A' i) := fun i => i.rec hB₀' hB'
  have hAd : Pairwise fun i j => Disjoint (A i) (A j) := by
    rintro (_ | k) (_ | l) hkl
    exacts [absurd rfl hkl, hd l, (hd k).symm, hdd fun h => hkl (congrArg some h)]
  have hAd' : Pairwise fun i j => Disjoint (A' i) (A' j) := by
    rintro (_ | k) (_ | l) hkl
    exacts [absurd rfl hkl, hd' l, (hd' k).symm, hdd' fun h => hkl (congrArg some h)]
  have hiU : ∀ (X : Set M) (Y : Fin g → Set M),
      (⋃ i : Option (Fin g), i.elim X Y) = X ∪ ⋃ k, Y k := fun X Y => iUnion_option _
  have hsub : ∀ i, closure (range (δ i)) ⊆ interior (A i) ∩ interior (A' i) := fun i =>
    i.rec (subset_inter hγ₀.2.2 hγ₀'.2.2) fun k => subset_inter (hγ k).2.2 (hγ' k).2.2
  have hδc : ∀ i, Continuous (δ i) := fun i => i.rec
    (continuous_iff_continuousAt.2 fun t => (hγ₀.1 t).1)
    fun k => continuous_iff_continuousAt.2 fun t => ((hγ k).1 t).1
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  set N : Option (Fin g) → Set M := fun i =>
    connectedComponentIn (interior (A i) ∩ interior (A' i)) (δ i 0) with hN
  have hmem : ∀ i, δ i 0 ∈ interior (A i) ∩ interior (A' i) := fun i =>
    hsub i (subset_closure (mem_range_self _))
  have hNsub : ∀ i, closure (range (δ i)) ⊆ N i := fun i =>
    (isPreconnected_range (hδc i)).closure.subset_connectedComponentIn
      (subset_closure (mem_range_self _)) (hsub i)
  have hfin : {q | w q = 0}.Finite := by
    obtain ⟨-, a₀, b₀, a, b, f, c, -, -, -, -, -, -, hzero, -⟩ := hw
    exact (((finite_range a).insert a₀).union ((finite_range b).insert b₀)).subset
      fun q hq => (hzero q).1 hq
  have hzero : ∀ i, {q ∈ A i | w q = 0} ⊆ N i := fun i q hq => by
    have hq' := zero_mem_closure hw hd hγ₀ hγ σ τ hxα hxβ hz hq.2
    rw [← hiU] at hq'
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq'
    have hjδ : q ∈ closure (range (δ j)) := by cases j <;> exact hj
    obtain rfl : j = i := not_ne_iff.1 fun hne =>
      disjoint_left.1 (hAd hne) (interior_subset (hsub j hjδ).1) hq.1
    exact hNsub j hjδ
  obtain ⟨u, hu, hue⟩ := BallExtension.exists_isRelativeVectorField_eq_off hw.1.continuous hv
    hAball hAd (fun q hq => hvw q (by rwa [hA, hiU] at hq))
    (fun i => (isOpen_interior.inter isOpen_interior).connectedComponentIn)
    (fun i => isPreconnected_connectedComponentIn)
    (fun i => (connectedComponentIn_subset _ _).trans (inter_subset_left.trans interior_subset))
    (fun i => ⟨_, mem_connectedComponentIn (hmem i)⟩) hfin hzero
  refine Quotient.sound ?_
  refine (SmoothEulerStructure.homologous_of_eqOn_compl_balls hv hu A hAball hAd
    fun q hq => ?_).trans
    (SmoothEulerStructure.homologous_of_eqOn_compl_balls hu hv' A' hAball' hAd' fun q hq => ?_)
  · rw [hvw q (by rwa [hA, hiU] at hq), hue q fun h => hq ?_]
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, interior_subset (connectedComponentIn_subset _ _ hi).1⟩
  · show u q = v' q
    rw [hvw' q (by rwa [hA', hiU] at hq), hue q fun h => hq ?_]
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨i, interior_subset (connectedComponentIn_subset _ _ hi).2⟩

end FloerAnalysis.SpinBalls

/-
The composite frames of long length count the composite of the two continuation maps.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BrokenPieces
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CompositeLimit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CountPersistence
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPath
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLineData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MatrixCount
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RigidCount

/-!
# The composite count

A solution of interpolating data followed by one of the reversed data from the same class gives,
at each length, a spliced path.  For large lengths let each such pair have exactly one rigid
solution of the composite data near its spliced path, with the product of the signs, and let the
rigid solutions have velocities decaying away from the two interpolations and no positive value.
As the values of the two pieces of a limit are nonnegative they vanish, so the limits are such
pairs, and the count of the rigid solutions is the matrix of the composite continuation map.

* `FarTopology.InstantonClosed.compositePath`: the spliced path of a pair.
* `FarTopology.InstantonClosed.exists_compositePair_of_limit`: the pieces of a limit of value at
  most zero are a pair.
* `FarTopology.InstantonClosed.eventually_rigidMap_composite`: the count.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π')
  (K : Homotopy P' π' P π) (d : OrientationData P π) (d' : OrientationData P' π')

/-- The solution `L` spliced at the half length `T` to the transform by `h` of the solution `L'` of
the reversed data from the representative of `b`. -/
def compositePath (b : IrreducibleCriticalClass P' π') (h : M → ℍ[ℝ]) (L L' : ℝ → Form M)
    (T : ℝ) : ℝ → Form M :=
  preglue (gaugeTransform e' h (d'.rep b)) L (fun t => gaugeTransform (K.frame t) h (L' t)) T

variable [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- The end of a solution of interpolating data is critical. -/
theorem right_mem_criticalSet_of_isFlowLine {α η : Form M} {L : ℝ → Form M}
    (hη : IsConnection η) (hL : H.IsFlowLine α η L) : η ∈ criticalSet P' π' :=
  mem_criticalSet_of_isExpSmall (s := fun n : ℕ => (n : ℝ) + 2) hL.1 hη
    (fun n => mem_Ici.2 (by positivity))
    (tendsto_abs_atTop_atTop.comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    (fun n => (funext fun a => funext fun x => hL.2.2.1 _ a x).trans
      (flowField_of_one_lt H (by have := Nat.cast_nonneg (α := ℝ) n; linarith) _))
    (isExpSmall_frame e' hL.2.1 hη hL.2.2.2.2)

omit [CompactSpace M] [T2Space M] in
/-- **The spliced paths of distinct pairs stay apart.** -/
theorem exists_pos_le_norm_compositePath_sub {a : IrreducibleCriticalClass P π}
    {b b' : IrreducibleCriticalClass P' π'} {h h' : M → ℍ[ℝ]} {L L₂ L' L₂' : ℝ → Form M}
    (hL : (L, h) ∈ H.indexZeroSolutions d d' a b)
    (hL₂ : (L₂, h') ∈ H.indexZeroSolutions d d' a b') (hne : (b, L, L') ≠ (b', L₂, L₂')) :
    ∃ c > 0, ∀ᶠ T in atTop, ∃ t i x,
      c ≤ ‖compositePath K d' b h L L' T t i x - compositePath K d' b' h' L₂ L₂' T t i x‖ := by
  by_cases hLe : L = L₂
  · subst hLe
    have hne' : (fun t => gaugeTransform (K.frame t) h (L' t)) ≠
        fun t => gaugeTransform (K.frame t) h' (L₂' t) := fun heq => by
      have hend := (homotopy_ends_eq H hL.2.1 hL₂.2.1).2
      obtain rfl : b = b' := eq_of_gauge_reps_eq d' hL.1 hL₂.1 hend
      refine hne (Prod.ext rfl (Prod.ext rfl (funext fun t => ?_)))
      have h1 := congrFun heq t
      rw [gaugeTransform_eq_of_rep_eq d' hL.1 hL₂.1 hend] at h1
      have h2 := congrArg (gaugeTransform (K.frame t) fun x => star (h' x)) h1
      simpa [gaugeTransform_star_gaugeTransform hL₂.1] using h2
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hne'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hi
    refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 hx), ?_⟩
    filter_upwards [eventually_ge_atTop (1 - t)] with T hT
    refine ⟨t + T, i, x, ?_⟩
    simp only [compositePath, preglue_of_ge _ _ _ _ (show 1 ≤ t + T by linarith),
      add_sub_cancel_right, le_refl]
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 hLe
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hi
    refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 hx), ?_⟩
    filter_upwards [eventually_ge_atTop (t + 1)] with T hT
    refine ⟨t - T, i, x, ?_⟩
    simp only [compositePath, preglue_of_le _ _ _ _ (show t - T ≤ -1 by linarith),
      sub_add_cancel, le_refl]

variable [ConnectedSpace M]

omit [ConnectedSpace M] in
/-- **The pieces of a limit are a pair.**  Solutions from the representative of `a` which, with
their ends in the class `z`, have value at most zero and converge to a solution of interpolating
data followed by one of the reversed data have as limit a pair of solutions of index zero through
an irreducible class, when values are nonnegative, those of value zero have no kernel and those to
reducible ends value at least one. -/
theorem exists_compositePair_of_limit {f f' : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hnonneg' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P π, ∀ w, K.IsFlowLine p q w →
      0 ≤ f' p - f q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P π q))
    (hkernel : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
      IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
        f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) = 0 →
          ∀ v ∈ sections e, H.linearizedOperator w v = 0 → v = 0)
    (hkernel' : ∀ p ∈ criticalSet P' π', IsIrreducible e' p → ∀ q ∈ criticalSet P π,
      IsIrreducible e q → ∀ w, K.IsFlowLine p q w →
        f' p - f q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P π q) = 0 →
          ∀ v ∈ sections e', K.linearizedOperator w v = 0 → v = 0)
    (hred : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
      ¬ IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
        1 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    {a z : IrreducibleCriticalClass P π} {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup M)
    (hval : ∀ n, pathValue P π f (d.rep a) (gaugeTransform e (g n) (d.rep z)) ≤ 0)
    {L L' : ℝ → Form M} {η γ : Form M} (hη : IsConnection η) (hγ : IsConnection γ)
    (hL : H.IsFlowLine (d.rep a) η L) (hL' : K.IsFlowLine η γ L')
    (hlim : ∀ i, TendstoUniformly (fun n => gaugeTransform e (g n) (d.rep z) i) (γ i) atTop) :
    ∃ b h k A', (L, h) ∈ H.indexZeroSolutions d d' a b ∧
      (A', k) ∈ K.indexZeroSolutions d' d b z ∧ η = gaugeTransform e' h (d'.rep b) ∧
      (fun t => gaugeTransform (K.frame t) h (A' t)) = L' := by
  have hnear : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i x,
      ‖gaugeTransform e (g n) (d.rep z) i x - γ i x‖ ≤ ε := fun ε hε => by
    filter_upwards [eventually_all.2 fun i => Metric.tendstoUniformly_iff.1 (hlim i) ε hε]
      with n hn i x
    rw [← dist_eq_norm, dist_comm]
    exact (hn i x).le
  have hz := isConnection_rep d z
  have hpt : GaugeSpace.point (e := e) γ hγ = GaugeSpace.point (d.rep z) hz :=
    eq_of_forall_dist_le fun ε hε => by
      obtain ⟨n, hn⟩ := (hnear ε hε).exists
      rw [← GaugeSpace.point_gaugeTransform hz (hg n), dist_comm]
      exact GaugeSpace.dist_point_le _ hγ hε.le hn
  obtain ⟨k, hk, rfl⟩ := exists_gauge_of_point_eq hz hγ hpt.symm
  obtain ⟨r, hr, heq⟩ := exists_radius_perturbedChernSimons_eq P π
  obtain ⟨n, hn⟩ := (hnear r hr).exists
  have hcs := heq _ (rep_mem_criticalSet d z) _ (hg n) _ hk hn
  have hv := hval n
  rw [pathValue, hcs, hinv _ (hg n) _ hz] at hv
  have ha := rep_mem_criticalSet d a
  have hia := isIrreducible_rep d a
  have hηc := right_mem_criticalSet_of_isFlowLine H hη hL
  have hγc := gaugeTransform_mem_criticalSet P π hk (rep_mem_criticalSet d z)
  have h₁ := hnonneg _ ha _ hηc L hL
  have h₂ := hnonneg' _ hηc _ hγc L' hL'
  rw [hinv _ hk _ hz] at h₂
  have hirr : IsIrreducible e' η := by_contra fun hn' => by
    linarith [hred _ ha hia _ hηc hn' L hL]
  have hker := hkernel _ ha hia _ hηc hirr L hL (by linarith)
  have hker' := hkernel' _ hηc hirr _ hγc
    (isIrreducible_gaugeTransform (isIrreducible_rep d z) hk) L' hL'
    (by rw [hinv _ hk _ hz]; linarith)
  obtain ⟨b, h, hh, rfl⟩ := exists_rep_gauge_eq d' hηc hirr
  have hs := star_mem_gaugeGroup hh
  have hA := homotopy_isFlowLine_gaugeTransform K hs hη hγ hL'
  rw [gaugeTransform_star_gaugeTransform hh, ← gaugeTransform_mul e hk hs] at hA
  refine ⟨b, h, fun x => k x * star (h x),
    fun t => gaugeTransform (K.frame t) (fun x => star (h x)) (L' t), ⟨hh, hL, hker⟩,
    ⟨mul_mem_gaugeGroup hk hs, hA, kernel_gaugeTransform_eq_zero K hs hL'.1 hker'⟩, rfl,
    funext fun t => ?_⟩
  simpa using gaugeTransform_star_gaugeTransform (e := K.frame t) hs (L' t)

/-- **The count between two classes**: that of the pairs through the classes of the middle. -/
theorem eventually_signedSum_composite [Finite (IrreducibleCriticalClass P' π')] {f : Form M → ℝ}
    {a z : IrreducibleCriticalClass P π}
    (hpieces : ∀ (g : ℕ → M → ℍ[ℝ]), (∀ n, g n ∈ gaugeGroup M) →
      (∀ n, pathValue P π f (d.rep a) (gaugeTransform e (g n) (d.rep z)) ≤ 0) →
      ∀ (L L' : ℝ → Form M) (η γ : Form M), IsConnection η → IsConnection γ →
        H.IsFlowLine (d.rep a) η L → K.IsFlowLine η γ L' →
        (∀ i, TendstoUniformly (fun n => gaugeTransform e (g n) (d.rep z) i) (γ i) atTop) →
        ∃ b h k A', (L, h) ∈ H.indexZeroSolutions d d' a b ∧
          (A', k) ∈ K.indexZeroSolutions d' d b z ∧ η = gaugeTransform e' h (d'.rep b) ∧
          (fun t => gaugeTransform (K.frame t) h (A' t)) = L')
    (hfin : ∀ b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite)
    (hfin' : ∀ b, (Prod.fst '' K.indexZeroSolutions d' d b z).Finite)
    {S S' : IrreducibleCriticalClass P' π' → (ℝ → Form M) → ℤ}
    (hS : ∀ b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      H.IsSolutionSign d d' a b A (S b A))
    (hS' : ∀ b, ∀ A ∈ Prod.fst '' K.indexZeroSolutions d' d b z,
      K.IsSolutionSign d' d b z A (S' b A))
    (hdec : ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ᶠ T in atTop,
      ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
        (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z, ∀ j w t i x,
          ‖e.iteratedDeriv w (formVelocity^[j + 1] u t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)))
    (hrigid : ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ g ∈ gaugeGroup M, ∀ u,
          IsPathSolution e F (concatGradient H K T) (d.rep a) (gaugeTransform e g (d.rep z)) u →
          (∀ v ∈ sections e, pathLinearization e F (concatGradient H K T) u v = 0 → v = 0) →
            pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0)
    (hexist : ∀ b L L' h k, (L, h) ∈ H.indexZeroSolutions d d' a b →
      (L', k) ∈ K.indexZeroSolutions d' d b z → ∀ ε > 0, ∀ᶠ T in atTop,
        ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
          (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
          ∃ u ∈ rigidSolutions F (concatGradient H K T) d a z,
            ∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε)
    (huniq : ∀ b L L' h k, (L, h) ∈ H.indexZeroSolutions d d' a b →
      (L', k) ∈ K.indexZeroSolutions d' d b z → ∃ ε > 0, ∀ᶠ T in atTop,
        ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
          (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
          ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z,
          ∀ u' ∈ rigidSolutions F (concatGradient H K T) d a z,
            (∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) →
            (∀ t i x, ‖u' t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) → u = u')
    (hsign : ∀ b L L' h k, (L, h) ∈ H.indexZeroSolutions d d' a b →
      (L', k) ∈ K.indexZeroSolutions d' d b z → ∀ s s', H.IsSolutionSign d d' a b L s →
        K.IsSolutionSign d' d b z L' s' → ∃ ε > 0, ∀ᶠ T in atTop,
        ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
          (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
          ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z,
            (∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) →
              ∀ σ, IsRigidSign F (concatGradient H K T) d a z u σ ↔ σ = s * s') :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
      (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      (rigidSolutions F (concatGradient H K T) d a z).Finite ∧
        signedSum (rigidSolutions F (concatGradient H K T) d a z)
            (IsRigidSign F (concatGradient H K T) d a z) =
          ∑ p ∈ (finite_pairsOver hfin hfin').toFinset, S p.1 p.2.1 * S' p.1 p.2.2 := by
  classical
  -- the composite frames of each length
  let Fc : ℝ → ℝ → OrientedFrame o := fun T t =>
    if t ≤ 0 then H.frame (t + T) else K.frame (t - T)
  have hFl : ∀ T, ∀ t ≤ 0, Fc T t = H.frame (t + T) := fun T t ht => if_pos ht
  have hFr : ∀ T, 1 ≤ T → ∀ t, 0 ≤ t → Fc T t = K.frame (t - T) := fun T hT t ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [hFl T 0 le_rfl, H.frame_right _ (by linarith), K.frame_left _ (by linarith)]
    · exact if_neg h.not_ge
  suffices hcount : ∀ᶠ T in atTop,
      (rigidSolutions (Fc T) (concatGradient H K T) d a z).Finite ∧
        signedSum (rigidSolutions (Fc T) (concatGradient H K T) d a z)
            (IsRigidSign (Fc T) (concatGradient H K T) d a z) =
          ∑ p ∈ (finite_pairsOver hfin hfin').toFinset, S p.1 p.2.1 * S' p.1 p.2.2 by
    filter_upwards [hcount, eventually_ge_atTop (1 : ℝ)] with T hT hT1 F hl hr
    obtain rfl : F = Fc T := funext fun t => by
      rcases le_total t 0 with ht | ht
      · rw [hl t ht, hFl T t ht]
      · rw [hr t ht, hFr T hT1 t ht]
    exact hT
  have := (finite_pairsOver hfin hfin').fintype
  set ι := pairsOver (fun b => Prod.fst '' H.indexZeroSolutions d d' a b)
    fun b => Prod.fst '' K.indexZeroSolutions d' d b z
  have hex : ∀ p : ι, ∃ h k, (p.1.2.1, h) ∈ H.indexZeroSolutions d d' a p.1.1 ∧
      (p.1.2.2, k) ∈ K.indexZeroSolutions d' d p.1.1 z := fun p => by
    obtain ⟨⟨⟨A, h⟩, hA, hAe⟩, ⟨A', k⟩, hA', hAe'⟩ := p.2
    exact ⟨h, k, by simpa [← hAe] using hA, by simpa [← hAe'] using hA'⟩
  choose h k hmem hmem' using hex
  set W : ι → ℝ → ℝ → Form M := fun p => compositePath K d' p.1.1 (h p) p.1.2.1 p.1.2.2
  choose r₁ hr₁ hu₁ using fun p : ι => huniq _ _ _ _ _ (hmem p) (hmem' p)
  choose r₂ hr₂ hu₂ using fun p : ι => hsign _ _ _ _ _ (hmem p) (hmem' p) _ _
    (hS _ _ p.2.1) (hS' _ _ p.2.2)
  -- the spliced paths of two pairs are far apart
  have hfar : ∀ p q : ι, p ≠ q → ∃ c > 0, ∀ᶠ T in atTop, ∃ t i x,
      c ≤ ‖W p T t i x - W q T t i x‖ := fun p q hpq =>
    exists_pos_le_norm_compositePath_sub H K d d' (hmem p) (hmem q)
      fun he => hpq (Subtype.ext he)
  choose c hc hcT using hfar
  -- one radius for all pairs
  obtain ⟨ε, ⟨hε₁, hε₂, hεc⟩, hε⟩ := (((eventually_all.2 fun p : ι =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hr₁ p))).and
    ((eventually_all.2 fun p : ι =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hr₂ p))).and
    (eventually_all.2 fun p : ι => eventually_all.2 fun q : ι => show
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hpq : p ≠ q, ε < c p q hpq / 2 by
      by_cases hpq : p = q
      · exact .of_forall fun _ h => absurd hpq h
      · exact (eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (half_pos (hc p q hpq)))).mono fun _ h _ => h))).and
    self_mem_nhdsWithin).exists
  have hev := eventually_signedSum_eq (l := (atTop : Filter ℝ)) (ι := ι)
    (Sol := fun T => rigidSolutions (Fc T) (concatGradient H K T) d a z)
    (Near := fun p T u => ∀ t i x, ‖u t i x - W p T t i x‖ ≤ ε)
    (R := fun T => IsRigidSign (Fc T) (concatGradient H K T) d a z)
    (s := fun p : ι => S p.1.1 p.1.2.1 * S' p.1.1 p.1.2.2)
    (fun p => ?_) (fun p => ?_) (fun p q hpq => ?_) (fun T u hT hu => ?_) fun p => ?_
  · filter_upwards [hev] with T hT
    refine ⟨hT.1, hT.2.trans ?_⟩
    rw [finsum_eq_sum_of_fintype]
    exact (Finset.sum_subtype _ (fun p => (finite_pairsOver hfin hfin').mem_toFinset)
      fun p => S p.1 p.2.1 * S' p.1 p.2.2).symm
  · filter_upwards [hexist _ _ _ _ _ (hmem p) (hmem' p) ε hε, eventually_ge_atTop 1]
      with T hT hT1
    exact hT _ (hFl T) (hFr T hT1)
  · filter_upwards [hu₁ p, eventually_ge_atTop 1] with T hT hT1 u hu u' hu' hn hn'
    exact hT _ (hFl T) (hFr T hT1) u hu u' hu' (fun t i x => (hn t i x).trans (hε₁ p))
      fun t i x => (hn' t i x).trans (hε₁ p)
  · filter_upwards [hcT p q hpq] with T ⟨t, i, x, hT⟩ u _ hn hn'
    have hle := norm_sub_le (u t i x - W q T t i x) (u t i x - W p T t i x)
    rw [sub_sub_sub_cancel_left] at hle
    linarith [hn t i x, hn' t i x, hεc p q hpq]
  · -- the limits are pairs
    obtain ⟨δ, hδ, C, hC⟩ := hdec
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hT.eventually ((hC.and hrigid).and (eventually_ge_atTop (1 : ℝ))))
    have hN' := fun n => hN (n + N) (Nat.le_add_left N n)
    choose g hg hsol hker using fun n => hu (n + N)
    obtain ⟨φ, L, L', η, γ, hφ, hη, hγ, hL, hL', hlim, hnear⟩ :=
      exists_subseq_composite_of_decay H K (T := fun n => T (n + N))
        (F := fun n _ => Fc (T (n + N))) (c := fun _ => 0) (α := d.rep a)
        (β := fun n => gaugeTransform e (g n) (d.rep z)) (A := fun n => u (n + N))
        (fun n => (hN' n).2) (hT.comp (tendsto_add_atTop_nat N)) (fun n => hFl _)
        (fun n => hFr _ (hN' n).2) (fun _ => rfl) (isConnection_rep d a)
        (fun n => by rw [funext (contractionGradient_zero H K (c := 0) rfl)]; exact hsol n) hδ
        fun n => (hN' n).1.1 _ (hFl _) (hFr _ (hN' n).2) _ (hu _)
    obtain ⟨b, h₀, k₀, A', hA, hA', rfl, rfl⟩ := hpieces (fun n => g (φ n))
      (fun n => hg (φ n))
      (fun n => (hN' (φ n)).1.2 _ (hFl _) (hFr _ (hN' (φ n)).2) _ (hg _) _ (hsol _) (hker _))
      L L' η γ hη hγ hL hL' hlim
    refine ⟨⟨(b, L, A'), ⟨_, hA, rfl⟩, _, hA', rfl⟩, ?_⟩
    set p : ι := ⟨(b, L, A'), ⟨_, hA, rfl⟩, _, hA', rfl⟩
    have hend := (homotopy_ends_eq H (hmem p).2.1 hA.2.1).2
    have hW : ∀ T', W p T' = preglue (gaugeTransform e' h₀ (d'.rep b)) L
        (fun t => gaugeTransform (K.frame t) h₀ (A' t)) T' := fun T' => by
      simp only [W, compositePath, p]
      simp only [p] at hend
      rw [hend]
      congr 1
      exact funext fun t => gaugeTransform_eq_of_rep_eq d' (hmem p).1 hA.1 hend _ _
    refine frequently_atTop.2 fun m => ?_
    obtain ⟨n, hn, hnm⟩ := ((hnear 0 [] ε hε).and (eventually_ge_atTop m)).exists
    refine ⟨φ n + N, hnm.trans ((hφ.id_le n).trans (Nat.le_add_right _ _)), fun t i x => ?_⟩
    rw [hW]
    exact hn t i x
  · filter_upwards [hu₂ p, eventually_ge_atTop 1] with T hT hT1 u hu hn σ
    exact hT _ (hFl T) (hFr T hT1) u hu (fun t i x => (hn t i x).trans (hε₂ p)) σ


/-- **The composite count.**  For large lengths the composite data have finitely many rigid
solutions between classes, and their counts are the matrix of the composite continuation map,
from: one rigid solution near each spliced pair, with the product of the signs, decay away from
the interpolations and values at most zero of rigid solutions, and the values of the two data. -/
theorem eventually_rigidMap_composite [Finite (IrreducibleCriticalClass P π)]
    [Finite (IrreducibleCriticalClass P' π')] {f f' : Form M → ℝ}
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hnonneg : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P' π', ∀ w, H.IsFlowLine p q w →
      0 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hnonneg' : ∀ p ∈ criticalSet P' π', ∀ q ∈ criticalSet P π, ∀ w, K.IsFlowLine p q w →
      0 ≤ f' p - f q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P π q))
    (hkernel : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
      IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
        f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q) = 0 →
          ∀ v ∈ sections e, H.linearizedOperator w v = 0 → v = 0)
    (hkernel' : ∀ p ∈ criticalSet P' π', IsIrreducible e' p → ∀ q ∈ criticalSet P π,
      IsIrreducible e q → ∀ w, K.IsFlowLine p q w →
        f' p - f q + 8 * (perturbedChernSimons P' π' p - perturbedChernSimons P π q) = 0 →
          ∀ v ∈ sections e', K.linearizedOperator w v = 0 → v = 0)
    (hred : ∀ p ∈ criticalSet P π, IsIrreducible e p → ∀ q ∈ criticalSet P' π',
      ¬ IsIrreducible e' q → ∀ w, H.IsFlowLine p q w →
        1 ≤ f p - f' q + 8 * (perturbedChernSimons P π p - perturbedChernSimons P' π' q))
    (hfin : ∀ a b, (Prod.fst '' H.indexZeroSolutions d d' a b).Finite)
    (hfin' : ∀ b z, (Prod.fst '' K.indexZeroSolutions d' d b z).Finite)
    (hone : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      ∃! σ, H.IsSolutionSign d d' a b A σ)
    (hone' : ∀ b z, ∀ A ∈ Prod.fst '' K.indexZeroSolutions d' d b z,
      ∃! σ, K.IsSolutionSign d' d b z A σ)
    (hdec : ∀ a z, ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ᶠ T in atTop,
      ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
        (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z, ∀ j w t i x,
          ‖e.iteratedDeriv w (formVelocity^[j + 1] u t i) x‖ ≤
            C j w * (Real.exp (-δ * |t + T|) + Real.exp (-δ * |t - T|)))
    (hrigid : ∀ a z, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
        ∀ g ∈ gaugeGroup M, ∀ u,
          IsPathSolution e F (concatGradient H K T) (d.rep a) (gaugeTransform e g (d.rep z)) u →
          (∀ v ∈ sections e, pathLinearization e F (concatGradient H K T) u v = 0 → v = 0) →
            pathValue P π f (d.rep a) (gaugeTransform e g (d.rep z)) ≤ 0)
    (hexist : ∀ a b z L L' h k, (L, h) ∈ H.indexZeroSolutions d d' a b →
      (L', k) ∈ K.indexZeroSolutions d' d b z → ∀ ε > 0, ∀ᶠ T in atTop,
        ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
          (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
          ∃ u ∈ rigidSolutions F (concatGradient H K T) d a z,
            ∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε)
    (huniq : ∀ a b z L L' h k, (L, h) ∈ H.indexZeroSolutions d d' a b →
      (L', k) ∈ K.indexZeroSolutions d' d b z → ∃ ε > 0, ∀ᶠ T in atTop,
        ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
          (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
          ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z,
          ∀ u' ∈ rigidSolutions F (concatGradient H K T) d a z,
            (∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) →
            (∀ t i x, ‖u' t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) → u = u')
    (hsign : ∀ a b z L L' h k, (L, h) ∈ H.indexZeroSolutions d d' a b →
      (L', k) ∈ K.indexZeroSolutions d' d b z → ∀ s s', H.IsSolutionSign d d' a b L s →
        K.IsSolutionSign d' d b z L' s' → ∃ ε > 0, ∀ᶠ T in atTop,
        ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
          (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
          ∀ u ∈ rigidSolutions F (concatGradient H K T) d a z,
            (∀ t i x, ‖u t i x - compositePath K d' b h L L' T t i x‖ ≤ ε) →
              ∀ σ, IsRigidSign F (concatGradient H K T) d a z u σ ↔ σ = s * s') :
    ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o, (∀ t ≤ 0, F t = H.frame (t + T)) →
      (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      (∀ a z, (rigidSolutions F (concatGradient H K T) d a z).Finite) ∧
        rigidMap F (concatGradient H K T) d =
          K.continuationMap d' d ∘ₗ H.continuationMap d d' := by
  classical
  choose s hs hs₁ using hone
  choose s' hs' hs₁' using hone'
  let S := fun a b A => if h : A ∈ Prod.fst '' H.indexZeroSolutions d d' a b then s a b A h else 0
  let S' := fun b z A =>
    if h : A ∈ Prod.fst '' K.indexZeroSolutions d' d b z then s' b z A h else 0
  have hS : ∀ a b, ∀ A ∈ Prod.fst '' H.indexZeroSolutions d d' a b,
      H.IsSolutionSign d d' a b A (S a b A) ∧
        ∀ σ, H.IsSolutionSign d d' a b A σ → σ = S a b A := fun a b A hA => by
    simp only [S, dif_pos hA]
    exact ⟨hs a b A hA, hs₁ a b A hA⟩
  have hS' : ∀ b z, ∀ A ∈ Prod.fst '' K.indexZeroSolutions d' d b z,
      K.IsSolutionSign d' d b z A (S' b z A) ∧
        ∀ σ, K.IsSolutionSign d' d b z A σ → σ = S' b z A := fun b z A hA => by
    simp only [S', dif_pos hA]
    exact ⟨hs' b z A hA, hs₁' b z A hA⟩
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun z =>
    eventually_signedSum_composite H K d d' (fun g hg hv L L' η γ hη hγ hL hL' hlim =>
        exists_compositePair_of_limit H K d d' hinv hnonneg hnonneg' hkernel hkernel' hred hg hv
          hη hγ hL hL' hlim)
      (hfin a) (fun b => hfin' b z) (fun b A hA => (hS a b A hA).1)
      (fun b A hA => (hS' b z A hA).1) (hdec a z) (hrigid a z)
      (fun b => hexist a b z) (fun b => huniq a b z) fun b => hsign a b z] with T hT F hl hr
  refine ⟨fun a z => (hT a z F hl hr).1, ?_⟩
  rw [rigidMap, Homotopy.continuationMap, Homotopy.continuationMap, matrixMap_comp]
  refine congrArg matrixMap (funext fun a => funext fun z => (hT a z F hl hr).2.trans ?_)
  exact (finsum_signedSum_mul_eq (hfin a) (fun b => hfin' b z) (hS a) (fun b => hS' b z)).symm

end FarTopology.InstantonClosed

end

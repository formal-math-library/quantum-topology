/-
The incidence of the tautological map at two points with its push.
-/
import Canon.Lemmas.BorderedFloer.CurveProjection
import Canon.Lemmas.BorderedFloer.CurvePunctures
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Push
import Canon.Lemmas.FloerAnalysis.IND.PairDegree

/-!
# The incidence at two points

The resultant of the tuple over `z` with the pushed tuple over `z'` glues to one function of two
points of the closed disc.  On the pairs of one arc it has no zeros but where both tuples contain
the puncture.  At `∓i` it winds as the domain says at the pushes of the two generators, and along
an inner circle on which the self-incidence has no zero, as much as that, for small times.

## Main results

* `BorderedFloer.Strips.Adjunction.eventually_twoPoint_ends`: zeros on the circle and the windings
  at the ends.
* `BorderedFloer.Strips.Adjunction.eventually_hasWinding_diag`: the winding along an inner circle.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {Φ : ℝ → S → S} {V : S → ℂ}

/-- The function `G` of two points is glued from the resultants of the tuple of `f` over the
first with the push by `s` of that over the second. -/
abbrev IsTwoPoint (f : ℂ → SymmetricProductSpace S d) (Φ : ℝ → S → S) (s : ℝ) (G : ℂ × ℂ → ℂ) :
    Prop :=
  IsGlued (closedBall 0 1 ×ˢ closedBall 0 1) (fun a : ℂ × ℂ => f a.1)
    (fun a => map (Φ s) (f a.2))
    (fun φ a => resultant φ.1 (f a.1) (map (Φ s) (f a.2))) G

variable {f : ℂ → SymmetricProductSpace S d} {s : ℝ} {G : ℂ × ℂ → ℂ}

/-- The resultants glue to a continuous function of two points. -/
theorem exists_twoPoint (hΦ : Continuous fun x : ℝ × S => Φ x.1 x.2)
    (hf : ContinuousOn f (closedBall 0 1)) (s : ℝ) :
    ∃ G, ContinuousOn G (closedBall 0 1 ×ˢ closedBall 0 1) ∧ IsTwoPoint f Φ s G := by
  have hD : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hconv := convex_closedBall (0 : ℂ) 1
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  exact exists_isGlued_resultant (hD.prod hD)
    (fun z hz t ht => (hconv.prod hconv).smul_mem_of_zero_mem (mk_mem_prod h0 h0) hz ht)
    (hf.comp continuous_fst.continuousOn fun _ h => h.1)
    (((continuous_map_param hΦ).comp (continuous_const.prodMk continuous_id)).comp_continuousOn
      (hf.comp continuous_snd.continuousOn fun _ h => h.2))

/-- It has no zero where no point of the first tuple is the push of one of the second. -/
theorem IsTwoPoint.ne_zero (hG : IsTwoPoint f Φ s G) {z z' : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1)
    (hne : ∀ p ∈ points (f z), ∀ q ∈ points (f z'), p ≠ Φ s q) : G (z, z') ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_chart_two (f z) (map (Φ s) (f z'))
  obtain ⟨p, hp, hp'⟩ := (resultant_eq_zero_iff (φ := φ) h₁ h₂).1 ((hG.eq_zero_iff
    (φ := ⟨φ, hφ⟩) (a := (z, z'))
    ⟨mem_closedBall_zero_iff.2 hz, mem_closedBall_zero_iff.2 hz'⟩ ⟨h₁, h₂⟩).1 h0)
  simp only [points_map, Multiset.mem_map] at hp'
  obtain ⟨q, hq, he⟩ := hp'
  exact hne p hp q hq he.symm

variable {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {n : S → ℤ}

/-- The winding with the second point fixed. -/
theorem IsTwoPoint.hasWinding_fst (hG : IsTwoPoint (diskExtension w) Φ s G) {z₀ : ℂ}
    (hz₀ : ‖z₀‖ ≤ 1) {p : Fin d → S} (hp : mk p = diskExtension w z₀)
    (hn : ∀ k, HasWindingAt (Φ s (p k)) w (n (Φ s (p k)))) :
    HasWinding (fun z => G (z, z₀)) (∑ k, n (Φ s (p k))) := by
  have h := hG.comp (h := fun z : ℂ => (z, z₀))
    (continuous_id.prodMk continuous_const).continuousOn
    fun z hz => mk_mem_prod hz (mem_closedBall_zero_iff.2 hz₀)
  have hgx : ∀ z : ℂ, mk (Φ s ∘ p) = map (Φ s) (diskExtension w (z, z₀).2) := fun z => by
    rw [← hp, map_mk]
  refine hasWinding_of_isGlued_mk
    (h.congr (fun _ _ => rfl) (fun z _ => hgx z) (fun φ z _ _ => ?_) fun _ _ => rfl) hn
  show resultant φ.1 (diskExtension w z) (mk (Φ s ∘ p)) = _
  rw [hgx z]
  rfl

/-- The winding with the first point fixed: that of the push by the opposite time, when the push
can be slid to the other side without a zero. -/
theorem IsTwoPoint.hasWinding_snd (hG : IsTwoPoint (diskExtension w) Φ s G)
    (hΦ : IsPush Φ V) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ 1) {p : Fin d → S} (hp : mk p = diskExtension w z₀)
    (hn : ∀ k, HasWindingAt (Φ (-s) (p k)) w (n (Φ (-s) (p k))))
    (hsep : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → ∀ q ∈ points (diskExtension w z), ∀ k,
      Φ (r * s) q ≠ Φ (-((1 - r) * s)) (p k)) :
    HasWinding (fun z => G (z₀, z)) (∑ k, n (Φ (-s) (p k))) := by
  set g := diskExtension w
  have hg : ContinuousOn g (closedBall (0 : ℂ) 1) :=
    MultiplicityUnique.continuousOn_diskExtension w
  have hΦ0 : Φ 0 = fun q => q := funext hΦ.apply_zero
  have hmap := continuous_map_param (d := d) hΦ.continuous
  have hconv := convex_closedBall (0 : ℂ) 1
  have h0D : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  set K := closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1
  have hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K := fun z hz t ht =>
    (hconv.prod (convex_Icc (0 : ℝ) 1)).smul_mem_of_zero_mem
      (mk_mem_prod h0D (left_mem_Icc.2 zero_le_one)) hz ht
  have hf₃ : ContinuousOn (fun a : ℂ × ℝ => map (Φ (a.2 * s)) (g a.1)) K :=
    hmap.comp_continuousOn ((by fun_prop : Continuous fun a : ℂ × ℝ => a.2 * s).continuousOn.prodMk
      (hg.comp continuous_fst.continuousOn fun _ h => h.1))
  have hg₃ : ContinuousOn (fun a : ℂ × ℝ => map (Φ (-((1 - a.2) * s))) (mk p)) K :=
    hmap.comp_continuousOn ((by fun_prop : Continuous fun a : ℂ × ℝ =>
      -((1 - a.2) * s)).continuousOn.prodMk continuousOn_const)
  obtain ⟨F, hFc, hF⟩ :=
    exists_isGlued_resultant ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc) hray hf₃ hg₃
  have hat : ∀ r ∈ Icc (0 : ℝ) 1, ContinuousOn (fun z : ℂ => (z, r)) (closedBall 0 1) ∧
      MapsTo (fun z : ℂ => (z, r)) (closedBall 0 1) K := fun r hr =>
    ⟨(continuous_id.prodMk continuous_const).continuousOn, fun z hz => mk_mem_prod hz hr⟩
  have h30 : HasWinding (fun z => F (z, 0)) (∑ k, n (Φ (-s) (p k))) := by
    have h := hF.comp (hat 0 (left_mem_Icc.2 zero_le_one)).1 (hat 0 (left_mem_Icc.2 zero_le_one)).2
    have e1 : ∀ z : ℂ, g z = map (Φ ((z, (0 : ℝ)).2 * s)) (g (z, (0 : ℝ)).1) := fun z => by
      rw [zero_mul, hΦ0, SymmetricProductSpace.map_id']
    have e2 : ∀ z : ℂ, mk (Φ (-s) ∘ p) = map (Φ (-((1 - (z, (0 : ℝ)).2) * s))) (mk p) := fun z => by
      rw [sub_zero, one_mul, map_mk]
    refine hasWinding_of_isGlued_mk
      (h.congr (fun z _ => e1 z) (fun z _ => e2 z) (fun φ z _ _ => ?_) fun _ _ => rfl) hn
    show resultant φ.1 (g z) (mk (Φ (-s) ∘ p)) = _
    rw [e1 z, e2 z]
    rfl
  have h31 : HasWinding (fun z => F (z, 1)) (∑ k, n (Φ (-s) (p k))) := by
    refine MultiplicityUnique.hasWinding_of_homotopy (F := fun r z => F (z, r))
      (hFc.comp (continuous_snd.prodMk continuous_fst).continuousOn fun a ha =>
        mk_mem_prod (sphere_subset_closedBall ha.2) ha.1) (fun r hr z hz h0 => ?_) h30
    obtain ⟨φ, hφ, h₁, h₂⟩ := exists_chart_two (map (Φ (r * s)) (g z))
      (map (Φ (-((1 - r) * s))) (mk p))
    obtain ⟨q, hq, hq'⟩ := (resultant_eq_zero_iff (φ := φ) h₁ h₂).1 ((hF.eq_zero_iff
      (φ := ⟨φ, hφ⟩) (a := (z, r)) (mk_mem_prod (mem_closedBall_zero_iff.2 hz.le) hr)
        ⟨h₁, h₂⟩).1 h0)
    simp only [points_map, Multiset.mem_map, mem_points_mk] at hq hq'
    obtain ⟨a, ha, rfl⟩ := hq
    obtain ⟨_, ⟨k, rfl⟩, he⟩ := hq'
    exact hsep r hr z hz a ha k he.symm
  have hz₀' : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz₀
  have h := hG.comp (h := fun z : ℂ => (z₀, z))
    (continuous_const.prodMk continuous_id).continuousOn fun z hz => mk_mem_prod hz₀' hz
  have h' := (h.congr (f' := fun _ => mk p) (g' := fun z => map (Φ s) (g z))
    (loc' := fun φ z => resultant φ.1 (mk p) (map (Φ s) (g z))) (fun _ _ => hp) (fun _ _ => rfl)
    (fun φ z _ _ => by simp only [Function.comp_apply, hp]) (fun _ _ => rfl)).swap_resultant
  have h₃ := hF.comp (hat 1 (right_mem_Icc.2 zero_le_one)).1
    (hat 1 (right_mem_Icc.2 zero_le_one)).2
  refine (IsGlued.hasWinding_iff ((hmap.comp (continuous_const.prodMk
    continuous_id)).comp_continuousOn hg) continuousOn_const (h₃.congr (fun z _ => ?_)
      (fun z _ => ?_) (fun φ z _ _ => ?_) fun _ _ => rfl) h').1 h31
  · simp
  · simp [hΦ0, SymmetricProductSpace.map_id']
  · simp [hΦ0, SymmetricProductSpace.map_id']

/-- **The winding along an inner circle.**  For small times the incidence of the tuples over one
point winds there as often as the self-incidence along the field. -/
theorem eventually_hasWinding_diag (hΦ : IsPush Φ V) (hf : ContinuousOn f (closedBall 0 1))
    {FR : ℂ → ℂ} (hFR : IsGlued (closedBall 0 1) f f (fun φ z => selfIncidence V φ.1 (f z)) FR)
    {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) {W : ℤ} (hW : HasWinding (fun z => FR (ρ * z)) W) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ G, IsTwoPoint f Φ s G →
      HasWinding (fun z => G (ρ * z, ρ * z)) W := by
  have hm : MapsTo (fun z : ℂ => (ρ : ℂ) * z) (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.1]
    exact mul_le_one₀ hρ.2 (norm_nonneg z) hz
  have hmc : ContinuousOn (fun z : ℂ => (ρ : ℂ) * z) (closedBall 0 1) :=
    (continuous_const.mul continuous_id).continuousOn
  set g : ℂ → SymmetricProductSpace S d := fun z => f (ρ * z) with hg'
  have hg : ContinuousOn g (closedBall (0 : ℂ) 1) := hf.comp hmc hm
  have hΦ0 : Φ 0 = fun q => q := funext hΦ.apply_zero
  have hmap := continuous_map_param (d := d) hΦ.continuous
  set K := closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc
  have hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K := fun z hz t ht =>
    ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc (-1 : ℝ) 1)).smul_mem_of_zero_mem
      (mk_mem_prod (mem_closedBall_self zero_le_one) (by simp)) hz ht
  have hfst : ContinuousOn (fun a : ℂ × ℝ => g a.1) K :=
    hg.comp continuous_fst.continuousOn fun _ h => h.1
  obtain ⟨F, hFc, hF⟩ := exists_isGlued hK hray hfst
    (hmap.comp_continuousOn (continuous_snd.continuousOn.prodMk hfst))
    (loc := fun φ a => pushIncidence Φ V φ.1 a.2 (g a.1))
    (fun φ a ha hdom => by
      have hmem : ∀ p ∈ points (g a.1), p ∈ φ.1.source ∧ Φ a.2 p ∈ φ.1.source :=
        fun p hp => ⟨hdom.1 p hp, hdom.2 _ (by
          simp only [Function.comp_apply, points_map]
          exact Multiset.mem_map_of_mem _ hp)⟩
      have hU : IsOpen {x : ℝ × S | x.2 ∈ φ.1.source ∧ Φ x.1 x.2 ∈ φ.1.source} :=
        (φ.1.open_source.preimage continuous_snd).inter (φ.1.open_source.preimage hΦ.continuous)
      exact ((continuousOn_pushIncidence hΦ φ.2).continuousAt
        ((isOpen_setOf_forall_mem_param hU).mem_nhds (x := (a.2, g a.1)) hmem)
        ).comp_continuousWithinAt (f := fun a : ℂ × ℝ => (a.2, g a.1))
          (continuous_snd.continuousWithinAt.prodMk (hfst a ha)))
    (fun φ ψ a _ hi hj => pushIncidence_change hΦ φ ψ _
      (fun p hp => ⟨hi.1 p hp, hi.2 _ (by
        simp only [Function.comp_apply, points_map]
        exact Multiset.mem_map_of_mem _ hp)⟩) hj.1)
  have hat : ∀ t ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun z : ℂ => (z, t)) (closedBall 0 1) ∧
      MapsTo (fun z : ℂ => (z, t)) (closedBall 0 1) K := fun t ht =>
    ⟨(continuous_id.prodMk continuous_const).continuousOn, fun z hz => mk_mem_prod hz ht⟩
  have h0t : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hF0 : IsGlued (closedBall 0 1) g g (fun φ z => selfIncidence V φ.1 (g z))
      (fun z => F (z, 0)) :=
    (hF.comp (hat 0 h0t).1 (hat 0 h0t).2).congr (fun _ _ => rfl)
      (fun z _ => by simp [hΦ0, SymmetricProductSpace.map_id'])
        (fun φ z _ _ => by simp [pushIncidence_zero hΦ])
      fun _ _ => rfl
  have hW0 : HasWinding (fun z => F (z, 0)) W :=
    (IsGlued.hasWinding_iff hg hg hF0 (hFR.comp hmc hm)).2 hW
  -- the times at which there are no zeros on the circle
  obtain ⟨ε, hε, hne⟩ : ∃ ε > (0 : ℝ), ∀ t : ℝ, |t| < ε → ∀ z : ℂ, ‖z‖ = 1 → F (z, t) ≠ 0 := by
    set A := F ⁻¹' {0} ∩ K
    have hA : IsClosed A := by
      rw [show A = K ∩ F ⁻¹' {0} from inter_comm _ _]
      exact hFc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
    have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ sphere (0 : ℂ) 1, (z, t) ∈ Aᶜ := by
      refine (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually fun z hz => ?_
      refine ((hA.isOpen_compl.preimage (continuous_snd.prodMk continuous_fst)).mem_nhds
        (x := ((0 : ℝ), z)) ?_)
      exact fun h => hW0.ne_zero (mem_sphere_zero_iff_norm.1 hz) h.1
    obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min ε 1, lt_min hε one_pos, fun t ht z hz h0 => ?_⟩
    exact he (by simpa using ht.trans_le (min_le_left _ _)) z (mem_sphere_zero_iff_norm.2 hz)
      ⟨h0, mem_closedBall_zero_iff.2 hz.le,
        abs_le.1 ((ht.trans_le (min_le_right _ _)).le)⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hε one_pos)),
    self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0) G hG
  have hs' : |s| < min ε 1 := by simpa using hs
  have hsK : ∀ r ∈ Icc (0 : ℝ) 1, |r * s| < min ε 1 := fun r hr => by
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg s) hr.2).trans_lt hs'
  have hWs : HasWinding (fun z => F (z, s)) W := by
    have := MultiplicityUnique.hasWinding_of_homotopy (F := fun r z => F (z, r * s))
      (hFc.comp (continuous_snd.prodMk (continuous_fst.mul continuous_const)).continuousOn
        fun a ha => mk_mem_prod (sphere_subset_closedBall ha.2)
          (abs_le.1 ((hsK _ ha.1).trans_le (min_le_right _ _)).le))
      (fun r hr z hz => hne _ ((hsK r hr).trans_le (min_le_left _ _)) z hz)
      (hW0.congr fun z _ => by rw [zero_mul])
    exact this.congr fun z _ => by rw [one_mul]
  have hsI : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((hs'.trans_le (min_le_right _ _)).le)
  have hpow : (s : ℂ) ^ d ≠ 0 := pow_ne_zero d (Complex.ofReal_ne_zero.2 hs0)
  have h₂ := ((hF.comp (hat s hsI).1 (hat s hsI).2).congr (f' := g)
    (g' := fun z => map (Φ s) (g z)) (loc' := fun φ z => pushIncidence Φ V φ.1 s (g z))
    (fun _ _ => rfl) (fun z _ => rfl) (fun φ z _ _ => rfl) fun _ _ => rfl).smul_loc
      (u := fun _ => ((s : ℂ) ^ d)⁻¹)
      (loc' := fun φ z => resultant φ.1 (g z) (map (Φ s) (g z))) continuousOn_const
      (fun _ _ => inv_ne_zero hpow) fun φ z _ _ => by
        rw [← pushIncidence_mul_pow hΦ, inv_mul_cancel_left₀ hpow]
  exact (IsGlued.hasWinding_iff hg ((hmap.comp (continuous_const.prodMk
    continuous_id)).comp_continuousOn hg) h₂
      (hG.comp (hmc.prodMk hmc) fun z hz => mk_mem_prod (hm hz) (hm hz))).1 hWs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {V : H.Surface → ℂ} {x y : H.Generator}
  {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)} {n : H.Surface → ℤ}

/-- A tuple without repetition with the points of a generator sums as the generator. -/
theorem exists_tuple_generator {g : ℕ} (A : SymmetricProductSpace H.Surface g)
    (hA : (points A).Nodup) (hx : ∀ a, a ∈ points A ↔ a ∈ x.1) :
    ∃ p : Fin g → H.Surface, mk p = A ∧ (∀ k, p k ∈ x.1) ∧
      ∀ h : H.Surface → ℤ, ∑ k, h (p k) = ∑ᶠ a ∈ x.1, h a := by
  classical
  obtain ⟨p, rfl⟩ := mk_surjective A
  refine ⟨p, rfl, fun i => (hx _).1 (mem_points_mk.2 ⟨i, rfl⟩), fun h => ?_⟩
  rw [points_mk] at hA
  have hinj : Function.Injective p := List.nodup_ofFn.1 (Multiset.coe_nodup.1 hA)
  have hr : x.1 = range p := Set.ext fun a => by rw [← hx, mem_points_mk]; rfl
  rw [hr, finsum_mem_range hinj, finsum_eq_sum_of_fintype]

/-- **The incidence on the circle.**  For small times it has no zero at the pairs of the left arc,
none at those of the right arc but over the puncture, and at `∓i` it winds as the pushed
generators say. -/
theorem eventually_twoPoint_ends (P : RotatingPush H V) (hV : IsAngularField H V)
    (hbd : ∀ z : ℂ, ‖z‖ = 1 → (0 ≤ z.re → ∀ a ∈ points (diskExtension w z), a ∈ H.alphaSet) ∧
      (z.re ≤ 0 → ∀ a ∈ points (diskExtension w z), a ∈ H.betaSet))
    (hx : (points (diskExtension w (-Complex.I))).Nodup ∧
      ∀ a, a ∈ points (diskExtension w (-Complex.I)) ↔ a ∈ x.1)
    (hy : (points (diskExtension w Complex.I)).Nodup ∧
      ∀ a, a ∈ points (diskExtension w Complex.I) ↔ a ∈ y.1)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, HasWindingAt a w (n a)) :
    ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ G, IsTwoPoint (diskExtension w) P.map s G →
      (∀ z z' : ℂ, ‖z‖ = 1 → ‖z'‖ = 1 → z.re ≤ 0 → z'.re ≤ 0 → G (z, z') ≠ 0) ∧
      (∀ z z' : ℂ, ‖z‖ = 1 → ‖z'‖ = 1 → 0 ≤ z.re → 0 ≤ z'.re →
        (H.puncture ∉ points (diskExtension w z) ∨ H.puncture ∉ points (diskExtension w z')) →
          G (z, z') ≠ 0) ∧
      HasWinding (fun z => G (z, -Complex.I)) (∑ᶠ a ∈ x.1, n (P.map s a)) ∧
      HasWinding (fun z => G (Complex.I, z)) (∑ᶠ a ∈ y.1, n (P.map (-s) a)) := by
  classical
  obtain ⟨ε, hε, hev⟩ := Metric.eventually_nhds_iff.1
    ((P.eventually_alpha_separated hV).and (P.eventually_beta_separated hV))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hε),
    self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0) G hG
  have hs' : |s| < ε := by simpa using hs
  have hsep : ∀ t t' : ℝ, |t| ≤ |s| → |t'| ≤ |s| → _ := fun t t' h h' =>
    hev (y := (t, t')) (by
      simpa [Prod.dist_eq] using max_lt (h.trans_lt hs') (h'.trans_lt hs'))
  have h0 : ∀ t : ℝ, |t| = |s| → t ≠ 0 := fun t h e =>
    hs0 (abs_eq_zero.1 (by rw [← h, e, abs_zero]))
  have hgen : ∀ {g : H.Generator} {a : H.Surface}, a ∈ g.1 →
      (a ∈ H.alphaSet ∧ a ∈ H.betaSet) ∧ a ≠ H.puncture := fun {g a} ha => by
    refine ⟨⟨(g.2.1 ha).1.1, (g.2.1 ha).2⟩, fun e => ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, a ∈ range (H.beta j) := by
      simpa [AnalyticBorderedDiagram.betaSet] using (g.2.1 ha).2
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj (e ▸ H.endChart_spec.1)
  have hoff : ∀ {g : H.Generator} {a : H.Surface}, a ∈ g.1 → ∀ t : ℝ, |t| = |s| →
      P.map t a ∉ H.alphaSet ∪ H.betaSet := fun {g a} ha t ht hmem => by
    obtain ⟨⟨haα, haβ⟩, hne⟩ := hgen ha
    obtain ⟨hα, hβ⟩ := hsep t 0 ht.le (by simp)
    rcases hmem with h | h
    · exact hne (hα (a, P.map t a) ⟨haα, h⟩ (by simp) (Or.inl (h0 t ht))
        (by simp [P.isPush.apply_zero])).1
    · exact hβ (a, P.map t a) ⟨haβ, h⟩ (by simp) (Or.inl (h0 t ht)) (by simp [P.isPush.apply_zero])
  obtain ⟨hα, hβ⟩ := hsep 0 s (by simp) le_rfl
  refine ⟨fun z z' hz hz' hr hr' => hG.ne_zero hz.le hz'.le fun p hp q hq e => ?_,
    fun z z' hz hz' hr hr' hp0 => hG.ne_zero hz.le hz'.le fun p hp q hq e => ?_, ?_, ?_⟩
  · exact hβ (p, q) ⟨(hbd z hz).2 hr p hp, (hbd z' hz').2 hr' q hq⟩ (by simp) (Or.inr hs0)
      (by rw [P.isPush.apply_zero]; exact e)
  · obtain ⟨h1, h2⟩ := hα (p, q) ⟨(hbd z hz).1 hr p hp, (hbd z' hz').1 hr' q hq⟩ (by simp)
      (Or.inr hs0) (by rw [P.isPush.apply_zero]; exact e)
    exact hp0.elim (fun h => h (h1 ▸ hp)) fun h => h (h2 ▸ hq)
  · obtain ⟨p, hp, hpm, hsum⟩ := exists_tuple_generator _ hx.1 hx.2
    rw [← hsum fun a => n (P.map s a)]
    exact hG.hasWinding_fst (by simp) hp fun i => hn _ (hoff (hpm i) s rfl)
  · obtain ⟨p, hp, hpm, hsum⟩ := exists_tuple_generator _ hy.1 hy.2
    rw [← hsum fun a => n (P.map (-s) a)]
    refine hG.hasWinding_snd P.isPush (by simp) hp (fun i => hn _ (hoff (hpm i) _ (abs_neg s)))
      fun r hr z hz q hq i e => ?_
    have hA : |r * s| ≤ |s| ∧ |-((1 - r) * s)| ≤ |s| := by
      simp only [abs_neg, abs_mul, abs_of_nonneg hr.1, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact ⟨mul_le_of_le_one_left (abs_nonneg s) hr.2,
        mul_le_of_le_one_left (abs_nonneg s) (by linarith [hr.1])⟩
    obtain ⟨hα, hβ⟩ := hsep _ _ hA.1 hA.2
    have hsign : r * s * -((1 - r) * s) ≤ 0 := by
      nlinarith [mul_nonneg hr.1 (sub_nonneg.2 hr.2), mul_self_nonneg s]
    have hnz : r * s ≠ 0 ∨ -((1 - r) * s) ≠ 0 := by
      rcases eq_or_ne r 0 with h | h
      · exact Or.inr (by simp [h, hs0])
      · exact Or.inl (mul_ne_zero h hs0)
    obtain ⟨⟨haα, haβ⟩, hne⟩ := hgen (hpm i)
    rcases le_total 0 z.re with hr' | hr'
    · exact hne (hα (q, p i) ⟨(hbd z hz).1 hr' q hq, haα⟩ hsign hnz e).2
    · exact hβ (q, p i) ⟨(hbd z hz).2 hr' q hq, haβ⟩ hsign hnz e

end BorderedFloer.Strips.Adjunction

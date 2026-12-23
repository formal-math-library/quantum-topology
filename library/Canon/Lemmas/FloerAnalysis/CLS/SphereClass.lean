/-
Disks from a point to itself with multiplicity one at a point.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiskFilling
import Canon.Lemmas.HeegaardFloer.Degree

/-!
# Disks round a small circle

Let a small circle round a point `o` of a surface be invisible to the additive invariants of
paths of the punctured surface, as it is on a closed surface.  With two or more entries it is
then null homotopic in the symmetric product away from the divisor of `o`.  Capped with the small
disk it gives a Whitney disk from any point of both tori to itself that is constant on the
boundary and has multiplicity one at `o`.

## Main results

* `FloerAnalysis.smallLoop`: the small circle as a loop of the punctured surface.
* `FloerAnalysis.exists_isWhitneyDisk_self_one`: the disk of multiplicity one.
-/

noncomputable section

namespace FloerAnalysis

open Set Topology HeegaardFloer Metric
open scoped Real

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {d : ℕ}

/-- The small circle of coordinate radius `ε` round `o`, as a map into the punctured surface. -/
def smallCircle (o : S) (ε : ℝ) (hε : 0 < ε)
    (hball : closedBall (chartAt ℂ o o) ε ⊆ (chartAt ℂ o).target) : C(Circle, puncture o) where
  toFun ζ := ⟨(chartAt ℂ o).symm (chartAt ℂ o o + ε * ζ), fun h => by
    have h1 : chartAt ℂ o o + ε * (ζ : ℂ) ∈ (chartAt ℂ o).target :=
      hball (by simp [abs_of_pos hε, Circle.norm_coe])
    have h2 := (chartAt ℂ o).right_inv h1
    rw [mem_singleton_iff.1 h] at h2
    simp [hε.ne', Circle.coe_ne_zero] at h2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((chartAt ℂ o).continuousOn_symm.comp_continuous (by fun_prop)
      fun ζ => hball ?_) _
    simp [abs_of_pos hε, Circle.norm_coe]

/-- The small circle as a loop. -/
def smallLoop (o : S) (ε : ℝ) (hε : 0 < ε)
    (hball : closedBall (chartAt ℂ o o) ε ⊆ (chartAt ℂ o).target) :
    Path (smallCircle o ε hε hball 1) (smallCircle o ε hε hball 1) where
  toFun t := smallCircle o ε hε hball (Circle.exp (2 * π * t))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The direction of a complex number, with a default at zero. -/
def direction (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by
    simp [norm_ne_zero_iff.2 h])⟩

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] in
/-- A family of loops over the circle and an interval, as an extension to the annulus. -/
theorem exists_continuousOn_annulus {X : Type*} [TopologicalSpace X]
    (F : C(unitInterval × Circle, X)) {c : C(Circle, X)} (hF : ∀ ζ, F (0, ζ) = c ζ)
    {g : ℂ → X} (hg : ContinuousOn g (closedBall 0 (1 / 2)))
    (hgc : ∀ ζ : Circle, g ((ζ : ℂ) / 2) = c ζ) :
    ∃ f : C(closedBall (0 : ℂ) 1, X),
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 / 2 → f z = g z) ∧
      ∀ z : closedBall (0 : ℂ) 1, 1 / 2 < ‖(z : ℂ)‖ →
        f z = F (Set.projIcc 0 1 zero_le_one (2 * ‖(z : ℂ)‖ - 1), direction z) := by
  let h : ℂ → X := fun z => F (Set.projIcc 0 1 zero_le_one (2 * ‖z‖ - 1), direction z)
  have hdir : ContinuousOn direction {z : ℂ | 1 / 2 ≤ ‖z‖} := by
    refine (Topology.IsInducing.subtypeVal : IsInducing ((↑) : Circle → ℂ)).continuousOn_iff.2 ?_
    refine ContinuousOn.congr (f := fun z : ℂ => z / (‖z‖ : ℂ)) ?_ fun z hz => ?_
    · exact continuousOn_id.div (by fun_prop) fun z hz => by
        have : (1 : ℝ) / 2 ≤ ‖z‖ := hz
        exact_mod_cast (by linarith : (‖z‖ : ℝ) ≠ 0)
    · have : z ≠ 0 := fun h0 => by simp [h0] at hz; linarith
      change ((direction z : Circle) : ℂ) = _
      simp [direction, this]
  have hh : ContinuousOn h {z : ℂ | 1 / 2 ≤ ‖z‖} :=
    F.continuous.comp_continuousOn
      (((continuous_projIcc.comp (by fun_prop)).continuousOn).prodMk hdir)
  have hagree : ∀ z : ℂ, ‖z‖ = 1 / 2 → h z = g z := fun z hz => by
    have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hz
    have hdz : ((direction z : Circle) : ℂ) / 2 = z := by
      simp [direction, hz0, hz]
    change F _ = _
    rw [show Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ‖z‖ - 1) = 0 by rw [hz]; simp, hF, ← hgc,
      hdz]
  have hcl : IsClosed {z : ℂ | 1 / 2 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
  let k : ℂ → X := fun z => if ‖z‖ ≤ 1 / 2 then g z else h z
  have hk : ContinuousOn k (closedBall (0 : ℂ) (1 / 2) ∪ {z : ℂ | 1 / 2 ≤ ‖z‖}) := by
    refine ContinuousOn.union_of_isClosed (hg.congr fun z hz => if_pos ?_) (hh.congr fun z hz => ?_)
      isClosed_closedBall hcl
    · exact mem_closedBall_zero_iff.1 hz
    · have hz' : (1 : ℝ) / 2 ≤ ‖z‖ := hz
      by_cases h' : ‖z‖ ≤ 1 / 2
      · simp only [k, if_pos h', hagree z (le_antisymm h' hz')]
      · simp only [k, if_neg h']
  have hall : closedBall (0 : ℂ) (1 / 2) ∪ {z : ℂ | 1 / 2 ≤ ‖z‖} = univ := by
    ext z
    simp only [mem_union, mem_closedBall_zero_iff, mem_ofPred_eq, mem_univ, iff_true]
    exact le_total _ _
  rw [hall, continuousOn_univ] at hk
  exact ⟨⟨fun z => k z, hk.comp continuous_subtype_val⟩, fun z hz => if_pos hz,
    fun z hz => if_neg (not_le.2 hz)⟩

omit [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] in
/-- A null homotopy of a loop of a space gives a free homotopy to a constant, then along a path
to any point. -/
theorem exists_free_homotopy {X : Type*} [TopologicalSpace X] (c : C(Circle, X))
    {γ : Path (c 1) (c 1)} (hγ : ∀ t, γ t = c (Circle.exp (2 * π * t)))
    (h : γ.Homotopic (Path.refl _)) {x : X} (lam : Path (c 1) x) :
    ∃ F : C(unitInterval × Circle, X), (∀ ζ, F (0, ζ) = c ζ) ∧ ∀ ζ, F (1, ζ) = x := by
  obtain ⟨H⟩ := h
  let e : C(unitInterval × unitInterval, unitInterval × Circle) :=
    ⟨fun st => (st.1, Circle.exp (2 * π * st.2)), by fun_prop⟩
  have hsurj : Function.Surjective e := fun ⟨s, ζ⟩ => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    refine ⟨(s, ⟨Int.fract (θ / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩), ?_⟩
    refine Prod.ext rfl (Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩)
    have : (2 * π) * (θ / (2 * π)) = θ := by field_simp
    simp only [Int.fract]
    push_cast
    linear_combination this
  have hq : IsQuotientMap e := e.continuous.isClosedMap.isQuotientMap e.continuous hsurj
  let g : C(unitInterval × unitInterval, X) := H.toContinuousMap
  have hfib : Function.FactorsThrough g e := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ he
    obtain ⟨rfl, he'⟩ : s = s' ∧ Circle.exp (2 * π * t) = Circle.exp (2 * π * t') :=
      Prod.ext_iff.1 he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he'
    have hm' : (t : ℝ) = t' + m := by
      have : (2 * π) * ((t : ℝ) - t' - m) = 0 := by linear_combination hm
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (by positivity)
      · linarith
    rcases lt_trichotomy m 0 with hm0 | rfl | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      have ht : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1, t'.2.2])
      have ht' : t' = 1 := Subtype.ext (show (t' : ℝ) = 1 by linarith [t.2.1, t'.2.2])
      subst ht ht'
      exact (H.source s).trans (H.target s).symm
    · exact congrArg (fun r => g (s, r)) (Subtype.ext (by simpa using hm'))
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have ht : t = 1 := Subtype.ext (show (t : ℝ) = 1 by linarith [t.2.2, t'.2.1])
      have ht' : t' = 0 := Subtype.ext (show (t' : ℝ) = 0 by linarith [t.2.2, t'.2.1])
      subst ht ht'
      exact (H.target s).trans (H.source s).symm
  let K : C(unitInterval × Circle, X) := hq.lift g hfib
  have hK : ∀ st, K (e st) = g st := fun st =>
    DFunLike.congr_fun (hq.lift_comp g hfib) st
  have hK' : ∀ ζ, ∃ t, ∀ s, K (s, ζ) = H (s, t) := fun ζ => by
    obtain ⟨⟨s₀, t⟩, hst⟩ := hsurj (0, ζ)
    refine ⟨t, fun s => ?_⟩
    have h1 := hK (s, t)
    rw [show e (s, t) = (s, ζ) from Prod.ext rfl (congrArg Prod.snd hst :)] at h1
    exact h1
  let F₁ : (c).Homotopy (ContinuousMap.const Circle (c 1)) :=
    { toContinuousMap := K
      map_zero_left := fun ζ => by
        obtain ⟨⟨s₀, t⟩, hst⟩ := hsurj (0, ζ)
        obtain ⟨rfl, rfl⟩ : s₀ = 0 ∧ Circle.exp (2 * π * t) = ζ := Prod.ext_iff.1 hst
        exact (hK (0, t)).trans ((H.apply_zero t).trans (hγ t))
      map_one_left := fun ζ => by
        obtain ⟨⟨s₀, t⟩, hst⟩ := hsurj (1, ζ)
        obtain ⟨rfl, rfl⟩ : s₀ = 1 ∧ Circle.exp (2 * π * t) = ζ := Prod.ext_iff.1 hst
        exact (hK (1, t)).trans (H.apply_one t) }
  let F := F₁.trans lam.toHomotopyConst
  exact ⟨F.toContinuousMap, fun ζ => F.apply_zero ζ, fun ζ => F.apply_one ζ⟩

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [ConnectedSpace S] {d : ℕ}

/-- If a small circle round `o` is invisible to additive invariants of paths of the punctured
surface, every point of both tori off the divisor of `o` has a Whitney disk to itself, constant
on the boundary, of multiplicity one at `o`, for two or more entries. -/
theorem exists_isWhitneyDisk_self_one (hd : 2 ≤ d) {o : S} {ε : ℝ} (hε : 0 < ε)
    (hball : closedBall (chartAt ℂ o o) ε ⊆ (chartAt ℂ o).target)
    (hloop : ∀ (G : Type u) [AddCommGroup G] (Θ : ∀ x y : puncture o, Path x y → G),
      (∀ x y z (γ : Path x y) (δ : Path y z), Θ x z (γ.trans δ) = Θ x y γ + Θ y z δ) →
      (∀ x y (γ γ' : Path x y), γ.Homotopic γ' → Θ x y γ = Θ x y γ') →
      Θ _ _ (smallLoop o ε hε hball) = 0)
    {a b : Fin d → Set S} {x : SymmetricProductSpace S d} (hxa : x ∈ torus a) (hxb : x ∈ torus b)
    (p : Fin d → puncture o) (hp : SymmetricProductSpace.mk (fun k => (p k : S)) = x) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk (torus a) (torus b) x x u ∧
        (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = x) ∧
        HasMultiplicity SymmetricProductSpace.mk o u 1 := by
  classical
  have := pathConnectedSpace_puncture o
  have : Nonempty (puncture o) := this.nonempty
  have : NeZero d := ⟨by omega⟩
  set q₁ := smallCircle o ε hε hball 1 with hq₁
  set p₁ : Fin d → puncture o := Function.update p 0 q₁ with hp₁
  have hP : ∀ k, ∃ P : Path (p₁ k) (p₁ k), ∀ t,
      P t = Function.update p 0 (smallLoop o ε hε hball t) k := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨(smallLoop o ε hε hball).cast (by simp [hp₁, hq₁]) (by simp [hp₁, hq₁]),
        fun t => by simp⟩
    · exact ⟨Path.refl _, fun t => by simp [hp₁, hk]⟩
  choose P hP using hP
  have hhom := PathHomotopy.homotopic_of_forall_additive hd P (fun k => Path.refl (p₁ k)) rfl rfl
    fun G _ Θ hadd hinv => by
      have h0 : ∀ z : puncture o, Θ z z (Path.refl z) = 0 := fun z => by
        have h2 := hadd z z z (Path.refl z) (Path.refl z)
        rw [Path.refl_trans_refl] at h2
        exact left_eq_add.1 h2
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h0]
      rcases eq_or_ne k 0 with rfl | hk
      · have heq : p₁ 0 = q₁ := Function.update_self ..
        rw [← hloop G Θ hadd hinv]
        have hcongr : ∀ z (e : z = q₁), Θ z z ((smallLoop o ε hε hball).cast e e) =
            Θ q₁ q₁ (smallLoop o ε hε hball) := by rintro z rfl; rfl
        rw [show P 0 = (smallLoop o ε hε hball).cast heq heq from
          Path.ext (funext fun t => by rw [hP 0 t]; simp)]
        exact hcongr _ heq
      · have : P k = Path.refl (p₁ k) := Path.ext (funext fun t => by
          rw [hP k t]; simp [hp₁, hk])
        rw [this, h0]
  let c : C(Circle, SymmetricProductSpace (puncture o) d) :=
    ⟨fun ζ => SymmetricProductSpace.mk (Function.update p 0 (smallCircle o ε hε hball ζ)),
      SymmetricProductSpace.mk.continuous.comp
        (continuous_const.update 0 (smallCircle o ε hε hball).continuous)⟩
  have hc1 : c 1 = SymmetricProductSpace.mk p₁ := rfl
  obtain ⟨F, hF0, hF1⟩ := exists_free_homotopy c (γ := (PathHomotopy.tuplePath P).cast hc1 hc1)
    (fun t => by
      change SymmetricProductSpace.mk (fun k => P k t) = _
      exact congrArg SymmetricProductSpace.mk (funext fun k => hP k t))
    (by
      obtain ⟨H⟩ := hhom
      exact ⟨H.cast (Path.ext rfl) (Path.ext
        (funext fun t => by simp [PathHomotopy.tuplePath, hc1]))⟩)
    (PathConnectedSpace.somePath q₁ (p 0) |>.map
      (f := fun z => SymmetricProductSpace.mk (Function.update p 0 z))
      (SymmetricProductSpace.mk.continuous.comp (continuous_const.update 0 continuous_id)))
  simp only [Function.update_eq_self] at hF1
  let ι : C(SymmetricProductSpace (puncture o) d, SymmetricProductSpace S d) :=
    ⟨SymmetricProductSpace.map Subtype.val, continuous_map_subtype _⟩
  have hι : ∀ r : Fin d → puncture o,
      ι (SymmetricProductSpace.mk r) = SymmetricProductSpace.mk fun k => (r k : S) :=
    fun r => SymmetricProductSpace.map_mk _ r
  set pS : Fin d → S := fun k => (p k : S) with hpS
  let g : ℂ → SymmetricProductSpace S d := fun z => SymmetricProductSpace.mk
    (Function.update pS 0 ((chartAt ℂ o).symm (chartAt ℂ o o + (2 * ε : ℝ) * z)))
  have hgball : ∀ z ∈ closedBall (0 : ℂ) (1 / 2),
      chartAt ℂ o o + (2 * ε : ℝ) * z ∈ (chartAt ℂ o).target := fun z hz => hball (by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    nlinarith)
  have hg : ContinuousOn g (closedBall 0 (1 / 2)) :=
    SymmetricProductSpace.mk.continuous.comp_continuousOn
      (((continuous_const.update 0 continuous_id).comp_continuousOn
        ((chartAt ℂ o).continuousOn_symm.comp (by fun_prop) hgball)))
  obtain ⟨u, hu_in, hu_out⟩ := exists_continuousOn_annulus (ι.comp F) (c := ι.comp c)
    (fun ζ => congrArg ι (hF0 ζ)) hg fun ζ => by
      change _ = ι (SymmetricProductSpace.mk _)
      rw [hι]
      refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
      rcases eq_or_ne k 0 with rfl | hk
      · simp [smallCircle]
        congr 2
        ring
      · simp [hk, hpS]
  have hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = x := fun z hz => by
    rw [hu_out z (by rw [hz]; norm_num)]
    change ι (F _) = x
    rw [show Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ‖(z : ℂ)‖ - 1) = 1 by rw [hz]; norm_num,
      hF1, hι, hp]
  have hI : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I ∨ (z : ℂ) = Complex.I →
      ‖(z : ℂ)‖ = 1 := by rintro z (h | h) <;> simp [h]
  refine ⟨u, ⟨fun z hz => hbd z (hI z (Or.inl hz)), fun z hz => hbd z (hI z (Or.inr hz)),
    fun z hz _ => hbd z hz ▸ hxa, fun z hz _ => hbd z hz ▸ hxb⟩, hbd, {0}, fun _ => 1,
    fun z hz => ⟨?_, ?_⟩, fun z₀ hz₀ => ?_, by simp⟩
  · rintro ⟨r, hr, k, hk⟩
    rw [Finset.mem_singleton]
    rw [diskExtension, dif_pos hz] at hr
    have hmem : o ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk r) :=
      SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩
    rw [hr] at hmem
    by_cases hn : ‖z‖ ≤ 1 / 2
    · rw [hu_in ⟨z, hz⟩ hn, SymmetricProductSpace.mem_points_mk] at hmem
      obtain ⟨j, hj⟩ := hmem
      rcases eq_or_ne j 0 with rfl | hj0
      · rw [Function.update_self] at hj
        have := (chartAt ℂ o).right_inv (hgball z (mem_closedBall_zero_iff.2 hn))
        rw [hj] at this
        simpa [hε.ne'] using this
      · rw [Function.update_of_ne hj0] at hj
        exact absurd hj (p j).2
    · rw [hu_out ⟨z, hz⟩ (not_le.1 hn)] at hmem
      obtain ⟨s', hs'⟩ := SymmetricProductSpace.mk_surjective
        (F (Set.projIcc 0 1 zero_le_one (2 * ‖z‖ - 1), direction z))
      rw [ContinuousMap.comp_apply, ← hs', hι, SymmetricProductSpace.mem_points_mk] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact absurd hj (s' j).2
  · intro h0
    rw [Finset.mem_singleton.1 h0]
    refine ⟨Function.update pS 0 o, ?_, 0, Function.update_self ..⟩
    rw [diskExtension, dif_pos (mem_closedBall_self zero_le_one), hu_in _ (by simp)]
    simp [g]
  · rw [Finset.mem_singleton.1 hz₀]
    have hnear : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 / 2 := by
      have := (continuous_norm.tendsto (0 : ℂ)).eventually (eventually_lt_nhds
        (show ‖(0 : ℂ)‖ < 1 / 2 by simp))
      exact this
    refine ⟨by simp, fun r hr => ?_, fun z => (chartAt ℂ o).symm (chartAt ℂ o o + (2 * ε : ℝ) * z),
      ((2 * ε : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ, by simp, ?_, ?_, ?_, Or.inl rfl, ?_⟩
    · rw [diskExtension, dif_pos (mem_closedBall_self zero_le_one), hu_in _ (by simp)] at hr
      obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ r).1 hr.symm
      refine ⟨τ.symm 0, by simp, fun k hk => ?_⟩
      rcases eq_or_ne (τ k) 0 with hk0 | hk0
      · rw [← hk0]; simp
      · simp only [Function.comp_apply, Function.update_of_ne hk0] at hk
        exact absurd hk (p (τ k)).2
    · refine ((chartAt ℂ o).continuousAt_symm ?_).comp (by fun_prop)
      simp
    · filter_upwards [hnear] with z hz
      have hz1 : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by linarith)
      exact ⟨_, (by rw [diskExtension, dif_pos hz1, hu_in ⟨z, hz1⟩ hz.le]), 0,
        Function.update_self ..⟩
    · have hd1 : HasFDerivAt (fun z : ℂ => chartAt ℂ o o + (2 * ε : ℝ) * z)
          (((2 * ε : ℝ) : ℂ) • ContinuousLinearMap.id ℝ ℂ) 0 := by
        simpa using ((hasFDerivAt_id (0 : ℂ)).const_smul (((2 * ε : ℝ) : ℂ))).const_add
          (chartAt ℂ o o)
      refine hd1.congr_of_eventuallyEq ?_
      filter_upwards [hnear] with z hz
      exact (chartAt ℂ o).right_inv (hgball z (mem_closedBall_zero_iff.2 hz.le))
    · rw [HeegaardFloer.ModelDisk.clm_det_smul]
      simp [hε.ne', ContinuousLinearMap.det]

end FloerAnalysis

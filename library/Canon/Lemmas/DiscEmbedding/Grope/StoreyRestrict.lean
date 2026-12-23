/-
Storeys on some of their circles.
-/
import Canon.Lemmas.DiscEmbedding.Grope.DualMeridians
import Canon.Lemmas.DiscEmbedding.Grope.StoreyBase

/-!
# Restriction of a storey to a subfamily of its circles

The stages and caps of a storey cross only themselves, so a storey splits into parts, one on each
circle, and the parts over any of the circles form a storey by themselves: its stages and caps are
those of the storey on some of the discs.

## Main definitions and results

* `DiscEmbedding.PlumbedDiscs.comap`, `DiscEmbedding.TubedDiscs.comap`: some discs of a family.
* `DiscEmbedding.TubedDiscs.isPreconnected_stage`: stages are connected.
* `DiscEmbedding.IsStorey.restrict`: the storey on some of the circles.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι κ : Type*}

/-- The map of pairs of preimages induced by a map of indices. -/
def pairMap (f : κ → ι) (pq : (κ × ℂ) × (κ × ℂ)) : (ι × ℂ) × (ι × ℂ) :=
  ((f pq.1.1, pq.1.2), (f pq.2.1, pq.2.2))

/-- An injective map of indices gives an injective map of pairs. -/
theorem pairMap_injective {f : κ → ι} (hf : Injective f) : Injective (pairMap f) := by
  rintro ⟨⟨i, x⟩, ⟨j, y⟩⟩ ⟨⟨i', x'⟩, ⟨j', y'⟩⟩ h
  simp only [pairMap, Prod.mk.injEq] at h ⊢
  exact ⟨⟨hf h.1.1, h.1.2⟩, hf h.2.1, h.2.2⟩

/-- The discs `f k` of a family, with their plumbings among one another. -/
def PlumbedDiscs.comap (D : PlumbedDiscs J M ι) (f : κ → ι) (hf : Injective f) :
    PlumbedDiscs J M κ where
  toFun k := D.toFun (f k)
  radius := D.radius
  pairs := D.pairs.preimage (pairMap f) (pairMap_injective hf).injOn
  sign pq := D.sign (pairMap f pq)
  radius_pos := D.radius_pos
  contMDiffOn k := D.contMDiffOn (f k)
  bijective_mfderiv k := D.bijective_mfderiv (f k)
  mem_interior k := D.mem_interior (f k)
  norm_pairs pq h := D.norm_pairs _ (Finset.mem_preimage.1 h)
  separated pq h pq' h' :=
    have := D.separated _ (Finset.mem_preimage.1 h) _ (Finset.mem_preimage.1 h')
    ⟨fun e hne => this.1 (congrArg f e) fun he => hne (pairMap_injective hf he),
      fun e hne => this.2.1 (congrArg f e) fun he => hne (pairMap_injective hf he),
      fun e => this.2.2 (congrArg f e)⟩
  plumbed pq h := D.plumbed _ (Finset.mem_preimage.1 h)
  eq_imp i j x hx y hy v w hv hw he := by
    obtain ⟨e, hxy, hvw⟩ | ⟨⟨⟨a, p⟩, b, q⟩, hpq, h⟩ := D.eq_imp (f i) (f j) x hx y hy v w hv hw he
    · exact Or.inl ⟨hf e, hxy, hvw⟩
    rcases h with ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, h1, h2⟩
    · exact Or.inr ⟨((i, p), (j, q)), Finset.mem_preimage.2 hpq, Or.inl ⟨rfl, rfl, h1, h2⟩⟩
    · exact Or.inr ⟨((j, p), (i, q)), Finset.mem_preimage.2 hpq, Or.inr ⟨rfl, rfl, h1, h2⟩⟩

/-- The plumbings of some of the discs are plumbings of the family. -/
theorem PlumbedDiscs.mem_pairs_comap {D : PlumbedDiscs J M ι} {f : κ → ι} {hf : Injective f}
    {pq : (κ × ℂ) × (κ × ℂ)} : pq ∈ (D.comap f hf).pairs ↔ pairMap f pq ∈ D.pairs :=
  Finset.mem_preimage (hf := (pairMap_injective hf).injOn)

/-- Discs attached to a set are so with any of them left out. -/
theorem PlumbedDiscs.AttachedTo.comap {D : PlumbedDiscs J M ι} {X : Set M} (h : D.AttachedTo X)
    (f : κ → ι) (hf : Injective f) : (D.comap f hf).AttachedTo X :=
  fun k => h (f k)

/-- Balanced self crossing discs stay so with any of them left out. -/
theorem PlumbedDiscs.IsBalancedSelf.comap {D : PlumbedDiscs J M ι} (h : D.IsBalancedSelf)
    (f : κ → ι) (hf : Injective f) : (D.comap f hf).IsBalancedSelf := by
  refine ⟨fun pq hpq => hf (h.1 _ (mem_pairs_comap.1 hpq)), fun k => ?_⟩
  have hset : ∀ b, pairMap f '' {pq ∈ ((D.comap f hf).pairs : Set ((κ × ℂ) × (κ × ℂ))) |
      pq.1.1 = k ∧ (D.comap f hf).sign pq = b} =
      {pq ∈ (D.pairs : Set ((ι × ℂ) × (ι × ℂ))) | pq.1.1 = f k ∧ D.sign pq = b} := by
    intro b
    ext pq
    constructor
    · rintro ⟨q, ⟨hq, hk, hb⟩, rfl⟩
      exact ⟨mem_pairs_comap.1 hq, congrArg f hk, hb⟩
    · obtain ⟨⟨i, x⟩, j, y⟩ := pq
      rintro ⟨hq, rfl : i = f k, hb⟩
      obtain rfl : f k = j := h.1 _ hq
      exact ⟨((k, x), (k, y)), ⟨mem_pairs_comap.2 hq, rfl, hb⟩, rfl⟩
  have := h.2 (f k)
  rwa [← hset, ← hset, Set.ncard_image_of_injective _ (pairMap_injective hf),
    Set.ncard_image_of_injective _ (pairMap_injective hf)] at this

/-- Self crossing discs keep the loops of their crossings when some discs are left out. -/
theorem PlumbedDiscs.HasNullDoubleLoops.comap {D : PlumbedDiscs J M ι} {W : Set M}
    {f : κ → ι} {hf : Injective f}
    (h : ∀ pq ∈ D.pairs, pq.1.1 = pq.2.1 → pq.1.1 ∈ range f → ∀ (x : ↥W) (γ : Path x x),
      (∀ t : unitInterval, (γ t : M) =
        D.toFun pq.1.1 ((1 - (t : ℝ)) • pq.1.2 + (t : ℝ) • pq.2.2, 0)) →
      γ.Homotopic (Path.refl x)) :
    (D.comap f hf).HasNullDoubleLoops W :=
  fun pq hpq he => h (pairMap f pq) (mem_pairs_comap.1 hpq) (congrArg f he) (mem_range_self _)

/-- The discs `f k` of a family of tubed discs, with their plumbings and tori. -/
def TubedDiscs.comap (T : TubedDiscs J M ι) (f : κ → ι) (hf : Injective f) :
    TubedDiscs J M κ where
  toPlumbedDiscs := T.toPlumbedDiscs.comap f hf
  torus pq := T.torus (pairMap f pq)
  height := T.height
  tubeRadius := T.tubeRadius
  height_pos := T.height_pos
  tubeRadius_pos := T.tubeRadius_pos
  isTube_torus _ h := T.isTube_torus _ (PlumbedDiscs.mem_pairs_comap.1 h)
  torus_eq _ h := T.torus_eq _ (PlumbedDiscs.mem_pairs_comap.1 h)
  torus_mem pq h z hz := T.torus_mem _ (PlumbedDiscs.mem_pairs_comap.1 h) z
    (iUnion_subset (fun k => subset_iUnion T.toPlumbedDiscs.disc (f k)) hz)
  torus_mem_tube pq h pq' h' z a t ht ha he := by
    obtain ⟨e, h1, h2⟩ := T.torus_mem_tube _ (PlumbedDiscs.mem_pairs_comap.1 h) _
      (PlumbedDiscs.mem_pairs_comap.1 h') z a t ht ha he
    exact ⟨pairMap_injective hf e, h1, h2⟩
  torus_disjoint pq h pq' h' hne :=
    T.torus_disjoint _ (PlumbedDiscs.mem_pairs_comap.1 h) _ (PlumbedDiscs.mem_pairs_comap.1 h')
      fun e => hne (pairMap_injective hf e)

/-- The plumbings of some tubed discs are plumbings of the family. -/
theorem TubedDiscs.mem_pairs_comap {T : TubedDiscs J M ι} {f : κ → ι} {hf : Injective f}
    {pq : (κ × ℂ) × (κ × ℂ)} : pq ∈ (T.comap f hf).pairs ↔ pairMap f pq ∈ T.pairs :=
  PlumbedDiscs.mem_pairs_comap (hf := hf)

private theorem TubedDiscs.exists_mem_pairs_comap {T : TubedDiscs J M ι}
    (hself : ∀ pq ∈ T.pairs, pq.1.1 = pq.2.1) {f : κ → ι} {hf : Injective f} {k : κ}
    {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) (he : pq.1.1 = f k) :
    ∃ q ∈ (T.comap f hf).pairs, q.1.1 = k ∧ pairMap f q = pq := by
  obtain ⟨⟨i, x⟩, j, y⟩ := pq
  obtain rfl : i = f k := he
  obtain rfl : f k = j := hself _ h
  exact ⟨((k, x), (k, y)), TubedDiscs.mem_pairs_comap.2 h, rfl, rfl⟩

/-- The kept points of some self crossing discs are their kept points in the family. -/
theorem TubedDiscs.kept_comap (T : TubedDiscs J M ι) (hself : ∀ pq ∈ T.pairs, pq.1.1 = pq.2.1)
    (f : κ → ι) (hf : Injective f) (k : κ) : (T.comap f hf).kept k = T.kept (f k) := by
  ext x
  refine ⟨fun hx => ⟨hx.1, fun pq h he => ?_⟩, fun hx => ⟨hx.1, fun pq h he =>
    hx.2 _ (TubedDiscs.mem_pairs_comap.1 h) (congrArg f he)⟩⟩
  obtain ⟨q, hq, hqk, rfl⟩ := TubedDiscs.exists_mem_pairs_comap (hf := hf) hself h he
  exact hx.2 q hq hqk

/-- The stages of some self crossing discs are their stages in the family. -/
theorem TubedDiscs.stage_comap (T : TubedDiscs J M ι) (hself : ∀ pq ∈ T.pairs, pq.1.1 = pq.2.1)
    (f : κ → ι) (hf : Injective f) (k : κ) : (T.comap f hf).stage k = T.stage (f k) := by
  have hkept := T.kept_comap hself f hf k
  have hlift : ∀ pq ∈ T.pairs, pq.1.1 = f k →
      ∃ q ∈ (T.comap f hf).pairs, q.1.1 = k ∧ pairMap f q = pq :=
    fun pq h he => TubedDiscs.exists_mem_pairs_comap hself h he
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · rw [hkept]
    rfl
  · ext y
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨q, hq, hqk, hy⟩
      exact ⟨_, TubedDiscs.mem_pairs_comap.1 hq, congrArg f hqk, hy⟩
    · rintro ⟨pq, h, he, hy⟩
      obtain ⟨q, hq, hqk, rfl⟩ := hlift pq h he
      exact ⟨q, hq, hqk, hy⟩

/-- Stages attached to a set are so with some of the discs left out. -/
theorem TubedDiscs.StagesAttachedTo.comap {T : TubedDiscs J M ι} {X : Set M}
    (h : T.StagesAttachedTo X) (hself : ∀ pq ∈ T.pairs, pq.1.1 = pq.2.1) (f : κ → ι)
    (hf : Injective f) : (T.comap f hf).StagesAttachedTo X :=
  fun k x hx => h (f k) x (T.kept_comap hself f hf k ▸ hx)

/-- A punctured torus is connected: every point runs outwards to one of the two middle lines. -/
private theorem TubedDiscs.isPreconnected_punctured (T : TubedDiscs J M ι)
    {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) : IsPreconnected (T.punctured pq) := by
  set r := T.tubeRadius
  have hr : 0 < r := T.tubeRadius_pos.1
  have hr4 : r ≤ 1 / 4 := T.tubeRadius_pos.2.2.le
  set f : ℂ → M := fun z => T.torus pq (z, 0)
  have hfc : Continuous f := (T.isTube_torus pq h).contMDiff.continuous.comp (by fun_prop)
  have hper : ∀ z, ∀ l ∈ gaussLattice, f (z + l) = f z := fun z l hl =>
    (T.isTube_torus pq h).apply_add hl z 0
  set c : ℂ := ⟨-(1 / 2), -(1 / 2)⟩
  set U : Set M := range (fun y : ℝ => f ⟨-(1 / 2), y⟩) ∪ range (fun x : ℝ => f ⟨x, -(1 / 2)⟩)
  have hline : Continuous (fun y : ℝ => (⟨-(1 / 2), y⟩ : ℂ)) ∧
      Continuous (fun x : ℝ => (⟨x, -(1 / 2)⟩ : ℂ)) :=
    ⟨Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id),
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hU : IsPreconnected U := IsPreconnected.union (f c)
    ⟨-(1 / 2), rfl⟩ ⟨-(1 / 2), rfl⟩ (isPreconnected_range (hfc.comp hline.1))
    (isPreconnected_range (hfc.comp hline.2))
  have hUP : U ⊆ T.punctured pq := by
    rintro _ (⟨y, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨_, mem_puncturedPlane_of_re hr4 rfl, rfl⟩
    · exact ⟨_, mem_puncturedPlane_of_im hr4 rfl, rfl⟩
  refine isPreconnected_of_forall (f c) ?_
  rintro _ ⟨z, hz, rfl⟩
  set l : ℂ := ⟨⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋⟩
  have hl : l ∈ gaussLattice := mem_gaussLattice.2 ⟨⟨_, rfl⟩, _, rfl⟩
  set w : ℂ := z - l with hw
  have hfl : ∀ a : ℝ, |a - ⌊a + 1 / 2⌋| ≤ 1 / 2 := fun a => abs_le.2
    ⟨by linarith [Int.floor_le (a + 1 / 2)], by linarith [Int.lt_floor_add_one (a + 1 / 2)]⟩
  have hwr : |w.re| ≤ 1 / 2 := hfl z.re
  have hwi : |w.im| ≤ 1 / 2 := hfl z.im
  have hwn : r ≤ ‖w‖ := hz l hl
  set m : ℝ := max |w.re| |w.im| with hm
  have hm0 : 0 < m := by
    by_contra! h0
    have h1 := max_le_iff.1 h0
    linarith [Complex.norm_le_abs_re_add_abs_im w]
  set s : ℝ := (2 * m)⁻¹
  have hs1 : 1 ≤ s := (one_le_inv₀ (by positivity)).2 (by linarith [max_le hwr hwi])
  have hsm : s * m = 1 / 2 := by simp only [s]; field_simp
  have hray : ∀ t ∈ Icc (1 : ℝ) s, t • w ∈ puncturedPlane r := fun t ht => by
    have ht0 : 0 ≤ t := zero_le_one.trans ht.1
    have htm : t * m ≤ 1 / 2 := hsm ▸ mul_le_mul_of_nonneg_right ht.2 hm0.le
    refine mem_puncturedPlane hr4 ?_ ?_
    · rw [norm_smul, Real.norm_of_nonneg ht0]
      exact hwn.trans (le_mul_of_one_le_left (norm_nonneg w) ht.1)
    · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have h1 : |t * w.re| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg ht0]
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0).trans htm
      have h2 : |t * w.im| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg ht0]
        exact (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0).trans htm
      rw [abs_le] at h1 h2
      nlinarith
  have hend : f (s • w) ∈ U := by
    rcases max_choice |w.re| |w.im| with he | he
    · refine Or.inl ⟨(s • w).im, ?_⟩
      rcases abs_cases w.re with ⟨ha, -⟩ | ⟨ha, -⟩
      · refine (hper _ 1 (mem_gaussLattice.2 ⟨⟨1, by simp⟩, 0, by simp⟩)).symm.trans ?_
        exact congrArg f (Complex.ext (by
          have : s * w.re = 1 / 2 := by rw [← ha, ← he]; exact hsm
          simp
          linarith) (by simp))
      · exact congrArg f (Complex.ext (by
          have : s * -w.re = 1 / 2 := by rw [← ha, ← he]; exact hsm
          simp
          linarith) (by simp))
    · refine Or.inr ⟨(s • w).re, ?_⟩
      rcases abs_cases w.im with ⟨ha, -⟩ | ⟨ha, -⟩
      · refine (hper _ Complex.I (mem_gaussLattice.2 ⟨⟨0, by simp⟩, 1, by simp⟩)).symm.trans ?_
        exact congrArg f (Complex.ext (by simp) (by
          have : s * w.im = 1 / 2 := by rw [← ha, ← he]; exact hsm
          simp
          linarith))
      · exact congrArg f (Complex.ext (by simp) (by
          have : s * -w.im = 1 / 2 := by rw [← ha, ← he]; exact hsm
          simp
          linarith))
  set R : Set M := (fun t : ℝ => f (t • w)) '' Icc 1 s
  refine ⟨R ∪ U, union_subset ?_ hUP, Or.inr (Or.inl ⟨-(1 / 2), rfl⟩), Or.inl ⟨1,
    left_mem_Icc.2 hs1, ?_⟩, IsPreconnected.union _ ⟨s, right_mem_Icc.2 hs1, rfl⟩ hend
      (isPreconnected_Icc.image _ (hfc.comp (by fun_prop)).continuousOn) hU⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, hray t ht, rfl⟩
  · simp only [one_smul]
    have := hper w l hl
    rw [hw, sub_add_cancel] at this
    exact this.symm

/-- A stage is connected. -/
theorem TubedDiscs.isPreconnected_stage (T : TubedDiscs J M ι) (i : ι) :
    IsPreconnected (T.stage i) := by
  obtain ⟨_, -⟩ := T.pathConnected_kept i
  have hkept : IsPreconnected ((fun x => T.toFun i (x, 0)) '' T.kept i) :=
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance).isConnected.isPreconnected.image _
      ((T.continuousOn_toFun i).comp (by fun_prop) fun x hx =>
        T.mk_mem_domain (T.kept_subset_closedBall i hx) (by simpa using T.radius_pos))
  have hr := T.tubeRadius_pos.1
  have htube : ∀ pq ∈ T.pairs, IsPreconnected (T.tube pq) := fun pq h => by
    refine ((isPreconnected_sphere (by simp) 0 _).prod isPreconnected_Icc).image _ ?_
    refine (T.continuousOn_toFun _).comp (by fun_prop) fun p hp =>
      T.mk_mem_domain (PlumbedDiscs.add_mem_closedBall_fst h ?_) (T.norm_ofReal_lt_radius hp.2)
    rw [mem_sphere_zero_iff_norm.1 hp.1]
    exact T.tubeRadius_lt_radius
  have hpunct : ∀ pq ∈ T.pairs, IsPreconnected (T.punctured pq) := fun _ h =>
    T.isPreconnected_punctured h
  have hmeet : ∀ pq ∈ T.pairs, (T.tube pq ∩ T.punctured pq).Nonempty := fun pq h => by
    have hn : ‖(T.tubeRadius : ℂ)‖ = T.tubeRadius := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨T.toFun pq.1.1 (pq.1.2 + (T.tubeRadius : ℂ), (T.height : ℂ)),
      ⟨((T.tubeRadius : ℂ), T.height), ⟨mem_sphere_zero_iff_norm.2 hn, T.height_pos.1.le, le_rfl⟩,
        rfl⟩, (T.tubeRadius : ℂ), fun l hl => ?_, ?_⟩
    · exact mem_puncturedPlane T.tubeRadius_pos.2.2.le hn.ge
        (by linarith [T.tubeRadius_pos.2.2]) l hl
    · have := T.torus_eq pq h (T.tubeRadius : ℂ) 0 hn.le (by simpa using hr.le)
      simpa using this
  have hfoot : ∀ pq ∈ T.pairs, pq.1.1 = i →
      ((fun x => T.toFun i (x, 0)) '' T.kept i ∩ T.tube pq).Nonempty := fun pq h he => by
    have hn : ‖(T.tubeRadius : ℂ)‖ = T.tubeRadius := by
      rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine ⟨T.toFun i (pq.1.2 + (T.tubeRadius : ℂ), 0), mem_image_of_mem _ ⟨?_, fun q hq hqi => ?_⟩,
      ((T.tubeRadius : ℂ), 0), ⟨mem_sphere_zero_iff_norm.2 hn, le_rfl, T.height_pos.1.le⟩,
      by simp [he]⟩
    · linarith [norm_add_le pq.1.2 (T.tubeRadius : ℂ), (T.norm_pairs pq h).1, T.tubeRadius_lt_radius]
    · by_cases hqp : q = pq
      · simp [hqp, abs_of_pos hr]
      · have := (T.separated q hq pq h).1 (hqi.trans he.symm) hqp
        have h' := norm_sub_le_norm_sub_add_norm_sub q.1.2 (pq.1.2 + (T.tubeRadius : ℂ)) pq.1.2
        rw [add_sub_cancel_left, hn, norm_sub_rev q.1.2 (pq.1.2 + (T.tubeRadius : ℂ))] at h'
        linarith [T.tubeRadius_lt_radius]
  set K : Set M := (fun x => T.toFun i (x, 0)) '' T.kept i
  have hbase : T.toFun i (1, 0) ∈ K := mem_image_of_mem _ (T.mem_kept_of_norm_eq_one norm_one)
  refine isPreconnected_of_forall (T.toFun i (1, 0)) fun y hy => ?_
  rcases T.mem_stage_iff.1 hy with hy | ⟨pq, h, he, hy⟩
  · exact ⟨K, fun z hz => T.mem_stage_iff.2 (Or.inl hz), hbase, hy, hkept⟩
  obtain ⟨a, ha, ha'⟩ := hfoot pq h he
  obtain ⟨b, hb, hb'⟩ := hmeet pq h
  refine ⟨K ∪ (T.tube pq ∪ T.punctured pq), union_subset (fun z hz => T.mem_stage_iff.2 (Or.inl hz))
    (fun z hz => T.mem_stage_iff.2 (Or.inr ⟨pq, h, he, hz⟩)), Or.inl hbase, Or.inr hy, ?_⟩
  exact hkept.union a ha (Or.inl ha') ((htube pq h).union b hb hb' (hpunct pq h))

/-- The insides of the caps lie in the storey and miss what it is built on. -/
theorem IsStorey.mem_of_mem_cap_inside {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S) :
    ∀ y ∈ ⋃ d ∈ P, ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1, y ∈ S ∧ y ∉ X := by
  induction h with
  | caps D hX hC hD =>
    intro y hy
    obtain ⟨d, rfl, i, x, hx, rfl⟩ := by simpa only [mem_iUnion, exists_prop] using hy
    exact ⟨mem_iUnion.2 ⟨i, x, ball_subset_closedBall hx, rfl⟩, fun h =>
      (mem_ball_zero_iff.1 hx).ne ((hX i x (ball_subset_closedBall hx)).1 h)⟩
  | stage T hX hC hoff hself _ _ ihA ihB =>
    intro y hy
    rw [biUnion_union] at hy
    rcases hy with hy | hy
    · exact ⟨Or.inl (Or.inr (ihA y hy).1), fun h => (ihA y hy).2 (Or.inl h)⟩
    · exact ⟨Or.inr (ihB y hy).1, fun h => (ihB y hy).2 (Or.inl (Or.inl h))⟩

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- Connected parts of a storey, one through each circle, any of which form a storey. -/
private theorem IsStorey.exists_restrictable {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S) :
    ∃ K : κ → Set M, S = (⋃ k, K k) ∧
      (∀ k, IsPreconnected (K k) ∧ C k (((0 : ℝ) : ℂ), 0) ∈ K k) ∧
      ∀ {κ' : Type u} (f : κ' → κ), Injective f →
        ∃ P' : Set (Σ ι : Type u, PlumbedDiscs J M ι),
          IsStorey J X (C ∘ f) n P' (⋃ k', K (f k')) ∧
          (∀ d' ∈ P', ∃ d ∈ P, ∃ (g : d'.1 → d.1) (hg : Injective g), d'.2 = d.2.comap g hg) ∧
          (⋃ k', K (f k')) ∩ (⋃ d ∈ P, ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1) ⊆
            ⋃ d ∈ P', ⋃ i, (fun x : ℂ => d.2.toFun i (x, 0)) '' ball 0 1 := by
  induction h with
  | @caps X κ _ C D hX hC hD =>
    refine ⟨D.disc, rfl, fun k => ⟨?_, ?_⟩, fun {κ'} f hf => ?_⟩
    · exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ fun x hx =>
        (D.contMDiffAt_disc k ((mem_closedBall_zero_iff.1 hx).trans_lt one_lt_two)).1
          |>.continuousAt.continuousWithinAt
    · obtain ⟨x, hx, he⟩ := (hC k).rim_eq.superset (mem_range_self (0 : ℝ))
      exact ⟨x, sphere_subset_closedBall hx, he⟩
    · have : Finite κ' := Finite.of_injective f hf
      have hS : IsStorey J X (C ∘ f) 0 {⟨κ', D.comap f hf⟩} (⋃ k', D.disc (f k')) :=
        IsStorey.caps (C := C ∘ f) (D.comap f hf) (hX.comap f hf) (fun k => hC (f k))
          (hD.comap f hf)
      refine ⟨{⟨κ', D.comap f hf⟩}, hS, fun d' hd' => ?_, ?_⟩
      · rw [mem_singleton_iff] at hd'
        subst hd'
        exact ⟨_, rfl, f, hf, rfl⟩
      · rintro y ⟨hy, hy'⟩
        obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hy
        obtain ⟨d, rfl, j, z, hz, he⟩ := by simpa only [mem_iUnion, exists_prop] using hy'
        simp only [mem_iUnion, exists_prop]
        refine ⟨_, rfl, k, ?_⟩
        dsimp only at he ⊢
        have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
        rcases PlumbedDiscs.eq_cases (ball_subset_closedBall hz) hx h0 h0 he with
          ⟨rfl, rfl, -⟩ | ⟨pq, hpq, ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩⟩
        · exact ⟨z, hz, rfl⟩
        · obtain rfl : j = f k := h1.symm.trans ((hD.1 pq hpq).trans h2)
          exact ⟨z, hz, he⟩
        · obtain rfl : j = f k := h1.symm.trans ((hD.1 pq hpq).symm.trans h2)
          exact ⟨z, hz, he⟩
  | @stage X κ _ C n A B PA PB T hX hC hoff hself hA hB ihA ihB =>
    obtain ⟨KA, hAeq, hAK, hAr⟩ := ihA
    obtain ⟨KB, hBeq, hBK, hBr⟩ := ihB
    have hsock : ∀ s (q : {pq // pq ∈ T.pairs}) (t : ℝ),
        T.socket s q ((t : ℂ), 0) ∈ T.stage q.1.1.1 := fun s q t =>
      T.mem_stage_iff.2 (Or.inr ⟨_, q.2, rfl, Or.inr (T.core_socket_subset s q ⟨t, rfl⟩).1⟩)
    refine ⟨fun k => T.stage k ∪ ⋃ q : {q : {pq // pq ∈ T.pairs} // q.1.1.1 = k}, KA q ∪ KB q,
      ?_, fun k => ?_, fun {κ'} f hf => ?_⟩
    · rw [hAeq, hBeq]
      ext y
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro ((⟨k, hk⟩ | ⟨q, hq⟩) | ⟨q, hq⟩)
        exacts [⟨k, Or.inl hk⟩, ⟨q.1.1.1, Or.inr ⟨⟨q, rfl⟩, Or.inl hq⟩⟩,
          ⟨q.1.1.1, Or.inr ⟨⟨q, rfl⟩, Or.inr hq⟩⟩]
      · rintro ⟨k, hk | ⟨q, hq | hq⟩⟩
        exacts [Or.inl (Or.inl ⟨k, hk⟩), Or.inl (Or.inr ⟨_, hq⟩), Or.inr ⟨_, hq⟩]
    · have hbase : C k (((0 : ℝ) : ℂ), 0) ∈ T.stage k := by
        obtain ⟨x, hx, he⟩ := (hC k).rim_eq.superset (mem_range_self (0 : ℝ))
        exact T.mem_stage_iff.2
          (Or.inl ⟨x, T.mem_kept_of_norm_eq_one (mem_sphere_zero_iff_norm.1 hx), he⟩)
      have hst := T.isPreconnected_stage k
      refine ⟨isPreconnected_of_forall (C k (((0 : ℝ) : ℂ), 0)) fun y hy => ?_, Or.inl hbase⟩
      rcases hy with hy | hy
      · exact ⟨T.stage k, subset_union_left, hbase, hy, hst⟩
      obtain ⟨⟨q, hq⟩, hy | hy⟩ := mem_iUnion.1 hy
      · refine ⟨T.stage k ∪ KA q, union_subset_union_right _ fun z hz =>
          mem_iUnion.2 ⟨⟨q, hq⟩, Or.inl hz⟩, Or.inl hbase, Or.inr hy, ?_⟩
        exact hst.union _ (hq ▸ hsock true q 0) (hAK q).2 (hAK q).1
      · refine ⟨T.stage k ∪ KB q, union_subset_union_right _ fun z hz =>
          mem_iUnion.2 ⟨⟨q, hq⟩, Or.inr hz⟩, Or.inl hbase, Or.inr hy, ?_⟩
        exact hst.union _ (hq ▸ hsock false q 0) (hBK q).2 (hBK q).1
    have : Finite κ' := Finite.of_injective f hf
    set T' := T.comap f hf
    let g : {pq // pq ∈ T'.pairs} → {pq // pq ∈ T.pairs} := fun q =>
      ⟨pairMap f q.1, TubedDiscs.mem_pairs_comap.1 q.2⟩
    have hg : Injective g := fun q q' e =>
      Subtype.ext (pairMap_injective hf (congrArg Subtype.val e))
    obtain ⟨PA', hA', hAsub, hAin⟩ := hAr g hg
    obtain ⟨PB', hB', hBsub, hBin⟩ := hBr g hg
    have hstage : ∀ k, T'.stage k = T.stage (f k) := T.stage_comap hself f hf
    have hsub : (⋃ k, T'.stage k) ⊆ ⋃ k, T.stage k := iUnion_subset fun k =>
      (hstage k).trans_subset (subset_iUnion T.stage (f k))
    have hrim : ∀ s (q : {pq // pq ∈ T'.pairs}) (t : ℝ),
        T.socket s (g q) ((t : ℂ), 0) ∈ ⋃ k, T'.stage k := fun s q t =>
      mem_iUnion.2 ⟨q.1.1.1, (hstage _).superset (hsock s (g q) t)⟩
    have hAsub' : (⋃ q, KA (g q)) ⊆ A := hAeq ▸ iUnion_subset fun q => subset_iUnion KA (g q)
    have hB'' := hB'.of_base (X := (X ∪ ⋃ k, T'.stage k) ∪ ⋃ q, KA (g q))
      (union_subset_union (union_subset_union_right _ hsub) hAsub')
      fun q t => Or.inl (Or.inr (hrim false q t))
    have hS' : (⋃ k', T.stage (f k') ∪
        ⋃ q : {q : {pq // pq ∈ T.pairs} // q.1.1.1 = f k'}, KA q ∪ KB q) =
          (⋃ k, T'.stage k) ∪ (⋃ q, KA (g q)) ∪ ⋃ q, KB (g q) := by
      ext y
      simp only [mem_union, mem_iUnion, hstage]
      constructor
      · rintro ⟨k, hk | ⟨⟨⟨⟨⟨i, x⟩, j, z⟩, hpq⟩, rfl : i = f k⟩, hy⟩⟩
        · exact Or.inl (Or.inl ⟨k, hk⟩)
        obtain rfl : f k = j := hself _ hpq
        refine hy.elim (fun hy => Or.inl (Or.inr ⟨⟨((k, x), (k, z)), ?_⟩, hy⟩))
          fun hy => Or.inr ⟨⟨((k, x), (k, z)), ?_⟩, hy⟩ <;>
        exact TubedDiscs.mem_pairs_comap.2 hpq
      · rintro ((⟨k, hk⟩ | ⟨q, hy⟩) | ⟨q, hy⟩)
        exacts [⟨k, Or.inl hk⟩, ⟨q.1.1.1, Or.inr ⟨⟨g q, rfl⟩, Or.inl hy⟩⟩,
          ⟨q.1.1.1, Or.inr ⟨⟨g q, rfl⟩, Or.inr hy⟩⟩]
    refine ⟨PA' ∪ PB', ?_, fun d' hd' => ?_, ?_⟩
    · rw [hS']
      exact .stage T' (hX.comap hself f hf) (fun k => hC (f k))
        (fun q hq => hoff _ (TubedDiscs.mem_pairs_comap.1 hq))
        (fun q hq => hf (hself _ (TubedDiscs.mem_pairs_comap.1 hq)))
        (hA'.of_base (union_subset_union_right _ hsub) fun q t => Or.inr (hrim true q t)) hB''
    · rcases hd' with hd' | hd'
      · obtain ⟨d, hd, h⟩ := hAsub d' hd'
        exact ⟨d, Or.inl hd, h⟩
      · obtain ⟨d, hd, h⟩ := hBsub d' hd'
        exact ⟨d, Or.inr hd, h⟩
    · rw [hS']
      rintro y ⟨hy, hin⟩
      rw [biUnion_union] at hin ⊢
      rcases hin with hin | hin
      · obtain ⟨hyA, hoffA⟩ := hA.mem_of_mem_cap_inside y hin
        rcases hy with (hy | hy) | hy
        · exact absurd (Or.inr (hsub hy)) hoffA
        · exact Or.inl (hAin ⟨hy, hin⟩)
        · obtain ⟨q, hq⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset
            ⟨hBeq ▸ iUnion_mono' (fun q => ⟨g q, subset_rfl⟩) hy, Or.inr hyA⟩)
          obtain ⟨t, rfl⟩ := hq
          exact absurd (Or.inr (mem_iUnion.2 ⟨_, hsock false q t⟩)) hoffA
      · obtain ⟨-, hoffB⟩ := hB.mem_of_mem_cap_inside y hin
        rcases hy with (hy | hy) | hy
        · exact absurd (Or.inl (Or.inr (hsub hy))) hoffB
        · exact absurd (Or.inr (hAsub' hy)) hoffB
        · exact Or.inr (hBin ⟨hy, hin⟩)

/-- **A storey restricts to any of its circles**: the parts on them form a storey, whose caps are
those of the storey on some of their discs and whose body is what these parts have of its body. -/
theorem IsStorey.restrict {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    [Finite κ] {K : κ → Set M} (hS : S = ⋃ k, K k) (hd : Pairwise (Disjoint on K))
    (hc : ∀ k, IsCompact (K k)) (hX : ∀ k, K k ∩ X = range fun s : ℝ => C k ((s : ℂ), 0))
    {κ' : Type u} (f : κ' → κ) (hf : Injective f) :
    ∃ P' : Set (Σ ι : Type u, PlumbedDiscs J M ι),
      IsStorey J X (C ∘ f) n P' (⋃ k', K (f k')) ∧
      (∀ d' ∈ P', ∃ d ∈ P, ∃ (g : d'.1 → d.1) (hg : Injective g), d'.2 = d.2.comap g hg) ∧
      storeyBody P' (⋃ k', K (f k')) = storeyBody P S ∩ ⋃ k', K (f k') := by
  obtain ⟨L, hL, hLK, hr⟩ := h.exists_restrictable
  have hcore : ∀ k, C k (((0 : ℝ) : ℂ), 0) ∈ K k := fun k =>
    ((hX k).superset (mem_range_self (0 : ℝ))).1
  have hle : ∀ k, L k ⊆ K k := fun k y hy => by
    have hsub : L k ⊆ K k ∪ ⋃ l : {l // l ≠ k}, K l := fun z hz => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 ((hS.symm.trans hL).superset (mem_iUnion.2 ⟨k, hz⟩))
      by_cases hlk : l = k
      · exact Or.inl (hlk ▸ hl)
      · exact Or.inr (mem_iUnion.2 ⟨⟨l, hlk⟩, hl⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (hLK k).1 _ _ (hc k).isClosed
      (isClosed_iUnion_of_finite fun l : {l // l ≠ k} => (hc l).isClosed) hsub
      (by rw [(disjoint_iUnion_right.2 fun l : {l // l ≠ k} => hd (Ne.symm l.2)).inter_eq,
        inter_empty]) with h' | h'
    · exact h' hy
    · obtain ⟨l, hl⟩ := mem_iUnion.1 (h' (hLK k).2)
      exact absurd hl (disjoint_left.1 (hd (Ne.symm l.2)) (hcore k))
  have hKL : ∀ k, K k = L k := fun k => Subset.antisymm (fun y hy => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hL.subset (hS.superset (mem_iUnion.2 ⟨k, hy⟩)))
    obtain rfl : l = k := by_contra fun hne => disjoint_left.1 (hd hne) (hle l hl) hy
    exact hl) (hle k)
  obtain ⟨P', hP', hsub, hin⟩ := hr f hf
  simp only [← hKL] at hP' hin
  refine ⟨P', hP', hsub, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hy, hno⟩
    exact ⟨⟨hS ▸ iUnion_mono' (fun k => ⟨f k, subset_rfl⟩) hy, fun h' => hno (hin ⟨hy, h'⟩)⟩, hy⟩
  · rintro y ⟨⟨-, hno⟩, hy⟩
    refine ⟨hy, fun h' => hno ?_⟩
    simp only [mem_iUnion, exists_prop] at h' ⊢
    obtain ⟨d', hd', i, hi⟩ := h'
    obtain ⟨d, hdP, g, hg, he⟩ := hsub d' hd'
    rw [he] at hi
    exact ⟨d, hdP, g i, hi⟩

end DiscEmbedding

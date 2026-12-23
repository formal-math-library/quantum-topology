/-
Path transports on a space with attached balls.
-/
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FiniteGauge.SimplyConnectedTransport
import Canon.Lemmas.Topology.AttachedBalls
import Mathlib.Analysis.Convex.Contractible

/-!
# Path transports on a space with attached balls

Balls are attached to a space `A`.  The paths of the new space are composites, up to homotopy, of
paths in `A` and of paths in the balls.  A path transport on `A` extends to the balls if it is the
increment of a function along the attaching maps.

## Main results

* `AttachedBalls.exists_invariant`: a function that is invariant under a path transport along the
  paths in `A` and in the balls extends to a function that is invariant along all paths.
* `AttachedBalls.exists_pathTransport`: the extension of path transports.
-/

open Metric Set Topology unitInterval

universe u v

/-- A function that is invariant under a path transport along the paths inside each set of an open
cover is invariant along all paths. -/
theorem PathTransport.eq_smul_of_isOpen_cover {X : Type u} [TopologicalSpace X] {H : Type v}
    [Group H] (τ : PathTransport X H) {S : Type*} [MulAction H S] (k : X → S) {ι : Type*}
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (h : ∀ i {x y : X} (γ : Path x y), (∀ t, γ t ∈ U i) → k x = τ.toFun γ • k y)
    {x y : X} (γ : Path x y) : k x = τ.toFun γ • k y := by
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (hU i).preimage γ.continuous) fun t _ => mem_iUnion.2 (hcov (γ t))
  have key (m : ℕ) : k (γ 0) = τ.toFun (γ.subpath 0 (t m)) • k (γ (t m)) := by
    induction m with
    | zero => rw [ht0, Path.subpath_self, τ.map_refl, one_smul]
    | succ m ih =>
      obtain ⟨i, hi⟩ := ht m
      have hs : k (γ (t m)) = τ.toFun (γ.subpath (t m) (t (m + 1))) • k (γ (t (m + 1))) := by
        refine h i _ fun s => ?_
        have hm : γ.subpath (t m) (t (m + 1)) s ∈ range (γ.subpath (t m) (t (m + 1))) := ⟨s, rfl⟩
        rw [Path.range_subpath_of_le γ _ _ (htmono m.le_succ)] at hm
        obtain ⟨r, hr, hrs⟩ := hm
        exact hrs ▸ hi hr
      rw [← τ.map_subpath_mul γ 0 (t m) (t (m + 1)), mul_smul, ← hs, ih]
  have h1 := key n
  rw [hn n le_rfl, Path.subpath_zero_one, τ.map_cast] at h1
  simpa using h1

namespace AttachedBalls

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A J : Type u} [TopologicalSpace A]
  {f : J → C(sphere (0 : E) 1, A)} {H : Type v} [Group H]

variable (E) in
/-- The closed unit ball is contractible. -/
theorem contractibleSpace_closedBall : ContractibleSpace (closedBall (0 : E) 1) :=
  (convex_closedBall (0 : E) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

/-- Let a path transport on a space with attached balls have values in a group that acts on a
set `S`.  A function on `A` with values in `S` that is invariant along the paths in `A`, and along
the paths in one ball between boundary points, extends to a function on the space that is invariant
along all paths. -/
theorem exists_invariant [Nontrivial E] (τ : PathTransport (AttachedBalls f) H) {S : Type*}
    [MulAction H S] (k₀ : A → S)
    (hA : ∀ {a b : A} (p : Path a b), k₀ a = τ.toFun (p.map (base f).continuous) • k₀ b)
    (hB : ∀ (j : J) {z w : sphere (0 : E) 1} (p : Path (sphereToBall z) (sphereToBall w)),
      k₀ (f j z) = τ.toFun (p.map (cell f j).continuous) • k₀ (f j w)) :
    ∃ k : AttachedBalls f → S, (∀ a, k (base f a) = k₀ a) ∧
      ∀ {x y : AttachedBalls f} (γ : Path x y), k x = τ.toFun γ • k y := by
  have := contractibleSpace_closedBall E
  obtain ⟨z₀⟩ : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  let c (b : closedBall (0 : E) 1) : Path b (sphereToBall z₀) := PathConnectedSpace.somePath _ _
  let k : AttachedBalls f → S := Quot.lift (Sum.elim k₀ fun x =>
    τ.toFun ((c x.2).map (cell f x.1).continuous) • k₀ (f x.1 z₀)) (by
      rintro _ _ ⟨j, z⟩
      exact (hB j (c (sphereToBall z))).symm)
  -- the paths in one ball
  have hcell (j : J) {b b' : closedBall (0 : E) 1} (p : Path b b') :
      k (cell f j b) = τ.toFun (p.map (cell f j).continuous) • k (cell f j b') := by
    change τ.toFun ((c b).map _) • k₀ (f j z₀) = _ • τ.toFun ((c b').map _) • k₀ (f j z₀)
    rw [← mul_smul, ← τ.map_trans, ← Path.map_trans]
    rw [τ.map_homotopic ((SimplyConnectedSpace.paths_homotopic (c b) (p.trans (c b'))).map _)]
  -- the paths in the open balls
  have hopen {x y : AttachedBalls f} (γ : Path x y) (hγ : ∀ t, radius f (γ t) < 1) :
      k x = τ.toFun γ • k y := by
    obtain ⟨j, p, hp⟩ := exists_cell_comp γ.toContinuousMap hγ
    obtain rfl : cell f j (p 0) = x := (hp 0).trans γ.source
    obtain rfl : cell f j (p 1) = y := (hp 1).trans γ.target
    exact (hcell j (⟨p, rfl, rfl⟩ : Path (p 0) (p 1))).trans
      (congrArg (· • k (cell f j (p 1))) (τ.toFun_congr _ _ hp))
  -- the tracks of the radial push
  have hpush (x : AttachedBalls f) : k x = τ.toFun ((push f).evalAt x) • k (enlarge f x) := by
    induction x using cases with
    | hA a =>
      have h : τ.toFun ((push f).evalAt (base f a)) = 1 :=
        (τ.toFun_congr _ (Path.refl (base f a)) fun t => rfl).trans (τ.map_refl _)
      rw [h, one_smul]
      rfl
    | hB j b =>
      let p : Path b (grow (b, 1)) :=
        ⟨grow.comp (.prodMk (.const _ b) (.id _)), grow_zero b, rfl⟩
      exact (hcell j p).trans
        (congrArg (· • k (cell f j (grow (b, 1)))) (τ.toFun_congr _ _ fun t => rfl))
  -- the paths off the centres
  have houter {x y : AttachedBalls f} (γ : Path x y) (hγ : ∀ t, 1 / 2 < radius f (γ t)) :
      k x = τ.toFun γ • k y := by
    obtain ⟨p, hp⟩ := exists_base_comp ((enlarge f).comp γ.toContinuousMap) fun t =>
      enlarge_mem_range (hγ t).le
    have hx : base f (p 0) = enlarge f x := (hp 0).trans (congrArg (enlarge f) γ.source)
    have hy : base f (p 1) = enlarge f y := (hp 1).trans (congrArg (enlarge f) γ.target)
    have h1 : k (enlarge f x) = τ.toFun (γ.map (enlarge f).continuous) • k (enlarge f y) :=
      (congrArg k hx).symm.trans ((hA (⟨p, rfl, rfl⟩ : Path (p 0) (p 1))).trans
        (congrArg₂ (· • ·) (τ.toFun_congr _ _ hp) (congrArg k hy)))
    have h2 := τ.map_homotopic (Path.Homotopic.map_trans_evalAt (push f) γ)
    rw [τ.map_trans, τ.map_trans] at h2
    rw [hpush x, h1, ← mul_smul, ← h2, mul_smul, ← hpush y]
    rfl
  refine ⟨k, fun _ => rfl, fun {x y} => τ.eq_smul_of_isOpen_cover k (ι := Bool)
    (U := fun i => radius f ⁻¹' cond i (Iio 1) (Ioi (1 / 2))) (fun i => ?_) (fun x => ?_)
    fun i => ?_⟩
  · cases i
    exacts [isOpen_Ioi.preimage (radius f).continuous, isOpen_Iio.preimage (radius f).continuous]
  · rcases lt_or_ge (radius f x) 1 with h | h
    exacts [⟨true, h⟩, ⟨false, lt_of_lt_of_le (by norm_num) h⟩]
  · cases i
    exacts [houter, hopen]

/-- The outer half of a ray is enlarged to its end. -/
theorem grow_smul (z : sphere (0 : E) 1) {b : closedBall (0 : E) 1} {c : ℝ} (hc : 1 / 2 ≤ c)
    (hb : (b : E) = c • (z : E)) : grow (b, 1) = sphereToBall z := by
  have hn : ‖(b : E)‖ = c := by
    rw [hb, norm_smul, mem_sphere_zero_iff_norm.1 z.2, mul_one, Real.norm_of_nonneg (by linarith)]
  have h2 : max 1 ((1 + 1) * c) = 2 * c := by
    rw [max_eq_right (by linarith)]
    norm_num
  refine Subtype.ext ?_
  change ((1 + ((1 : I) : ℝ)) / max 1 ((1 + ((1 : I) : ℝ)) * ‖(b : E)‖)) • (b : E) = z
  rw [hn, Icc.coe_one, h2, hb, smul_smul]
  have : (1 + 1) / (2 * c) * c = 1 := by
    have : c ≠ 0 := by linarith
    field_simp
    norm_num
  rw [this, one_smul]

/-- **Extension of path transports over balls.**  A path transport on `A` which has a potential
`h j` along each attaching map `f j` extends to the space with the balls, so that its value on the
paths in the `j`-th ball between boundary points is the increment of `h j`. -/
theorem exists_pathTransport (ρ : PathTransport A H) (h : J → sphere (0 : E) 1 → H)
    (hρ : ∀ (j : J) {z w : sphere (0 : E) 1} (q : Path z w),
      ρ.toFun (q.map (f j).continuous) = (h j z)⁻¹ * h j w) :
    ∃ τ : PathTransport (AttachedBalls f) H, τ.comap (base f) = ρ ∧
      ∀ (j : J) {z w : sphere (0 : E) 1} (p : Path (sphereToBall z) (sphereToBall w)),
        τ.toFun (p.map (cell f j).continuous) = (h j z)⁻¹ * h j w := by
  classical
  let U : Set (AttachedBalls f) := {x | 1 / 2 < radius f x}
  let V : Set (AttachedBalls f) := {x | radius f x < 1}
  have hU : IsOpen U := isOpen_lt continuous_const (radius f).continuous
  have hV : IsOpen V := isOpen_lt (radius f).continuous continuous_const
  have hUV : U ∪ V = univ := eq_univ_of_forall fun x => by
    rcases lt_or_ge (radius f x) 1 with h | h
    exacts [.inr h, .inl (lt_of_lt_of_le (by norm_num) h)]
  -- the retraction of the outer part to `A`
  obtain ⟨r, hr⟩ := exists_base_comp
    ((enlarge f).comp (⟨Subtype.val, continuous_subtype_val⟩ : C(U, AttachedBalls f)))
    fun x => enlarge_mem_range (le_of_lt x.2)
  -- the potential on the open balls
  let v (x : A ⊕ (Σ _ : J, closedBall (0 : E) 1)) : H := x.elim (fun _ => 1) fun x =>
    if hb : (grow (x.2, 1) : E) ∈ sphere (0 : E) 1 then h x.1 ⟨_, hb⟩ else 1
  have hv (j : J) (b : closedBall (0 : E) 1) (z : sphere (0 : E) 1) (hb : ‖(b : E)‖ < 1)
      (hz : grow (b, 1) = sphereToBall z) : v (normalForm (cell f j b)) = h j z := by
    have hz' : (grow (b, 1) : E) = z := congrArg Subtype.val hz
    rw [normalForm_cell hb]
    change (if hb : (grow (b, 1) : E) ∈ sphere (0 : E) 1 then h j ⟨_, hb⟩ else 1) = h j z
    rw [dif_pos (hz' ▸ z.2)]
    exact congrArg (h j) (Subtype.ext hz')
  obtain ⟨τ, ⟨hτU, hτV⟩, -⟩ := PathTransport.existsUnique_of_isOpen_union hU hV hUV (ρ.comap r)
    ((PathTransport.trivial V H).gauge fun x => v (normalForm x.1)) (by
      intro x y γ hγ hγ'
      obtain ⟨j, p, hp⟩ := exists_cell_comp γ.toContinuousMap hγ'
      obtain rfl : cell f j (p 0) = x := (hp 0).trans γ.source
      obtain rfl : cell f j (p 1) = y := (hp 1).trans γ.target
      have hp' (t : I) : ‖(p t : E)‖ = radius f (γ t) := congrArg (radius f) (hp t)
      let q : C(I, sphere (0 : E) 1) := ⟨fun t => ⟨grow (p t, 1), mem_sphere_zero_iff_norm.2
        (norm_grow_one ((hγ t).le.trans_eq (hp' t).symm))⟩, (continuous_subtype_val.comp
          (grow.continuous.comp (p.continuous.prodMk continuous_const))).subtype_mk _⟩
      have hq (t : I) : r ((γ.subtypeMk hγ) t) = f j (q t) := base_injective ((hr _).trans
        ((congrArg (enlarge f) (hp t)).symm.trans (cell_sphereToBall j (q t))))
      have h1 := ρ.toFun_congr ((γ.subtypeMk hγ).map r.continuous)
        ((⟨q, rfl, rfl⟩ : Path (q 0) (q 1)).map (f j).continuous) hq
      change ρ.toFun ((γ.subtypeMk hγ).map r.continuous) = _
      rw [h1, hρ, PathTransport.trivial_gauge_toFun]
      change _ = (v (normalForm (cell f j (p 0))))⁻¹ * v (normalForm (cell f j (p 1)))
      rw [hv j (p 0) (q 0) ((hp' 0).trans_lt (hγ' 0)) rfl,
        hv j (p 1) (q 1) ((hp' 1).trans_lt (hγ' 1)) rfl])
  have hbase : τ.comap (base f) = ρ := by
    refine PathTransport.ext' fun {a b} p => ?_
    have hp (t : I) : base f (p t) ∈ U := by
      change 1 / 2 < (1 : ℝ)
      norm_num
    have h1 := congrArg (fun τ => τ.toFun ((p.map (base f).continuous).subtypeMk hp)) hτU
    refine (τ.toFun_congr _ _ fun t => rfl).trans (h1.trans (ρ.toFun_congr _ _ fun t => ?_))
    exact base_injective (hr _)
  refine ⟨τ, hbase, fun j z w p => ?_⟩
  have := contractibleSpace_closedBall E
  -- the ends of the path are moved into the open ball
  let K : C(I × closedBall (0 : E) 1, closedBall (0 : E) 1) :=
    ⟨fun x => ⟨(1 - (x.1 : ℝ) / 4) • (x.2 : E), by
      have h0 : 0 ≤ 1 - (x.1 : ℝ) / 4 := by linarith [x.1.2.2]
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg h0]
      exact mul_le_one₀ (by linarith [x.1.2.1]) (norm_nonneg _) (mem_closedBall_zero_iff.1 x.2.2)⟩,
      by fun_prop⟩
  let s (b : closedBall (0 : E) 1) : Path b (K (1, b)) :=
    ⟨K.comp (.prodMk (.id _) (.const _ b)), Subtype.ext (by simp [K]), rfl⟩
  let q : Path (K (1, sphereToBall z)) (K (1, sphereToBall w)) :=
    p.map (K.comp (.prodMk (.const _ 1) (.id _))).continuous
  have hgrow (t : I) (z : sphere (0 : E) 1) : grow (K (t, sphereToBall z), 1) = sphereToBall z :=
    grow_smul z (c := 1 - (t : ℝ) / 4) (by linarith [t.2.2]) rfl
  have hnorm (b : closedBall (0 : E) 1) : ‖(K (1, b) : E)‖ < 1 := by
    change ‖(1 - ((1 : I) : ℝ) / 4) • (b : E)‖ < 1
    rw [norm_smul, Icc.coe_one]
    have := mem_closedBall_zero_iff.1 b.2
    norm_num
    linarith
  have hs (z : sphere (0 : E) 1) :
      τ.toFun ((s (sphereToBall z)).map (cell f j).continuous) = 1 := by
    have hm (t : I) : (s (sphereToBall z)).map (cell f j).continuous t ∈ U := by
      change 1 / 2 < ‖(1 - (t : ℝ) / 4) • (z : E)‖
      rw [norm_smul, mem_sphere_zero_iff_norm.1 z.2, mul_one, Real.norm_of_nonneg]
      · linarith [t.2.2]
      · linarith [t.2.2]
    have h1 := congrArg (fun τ => τ.toFun
      (((s (sphereToBall z)).map (cell f j).continuous).subtypeMk hm)) hτU
    refine (τ.toFun_congr _ _ fun t => rfl).trans (h1.trans ?_)
    refine (ρ.toFun_congr _ (Path.refl (f j z)) fun t => ?_).trans (ρ.map_refl _)
    exact base_injective ((hr _).trans
      ((congrArg (cell f j) (hgrow t z)).trans (cell_sphereToBall j z)))
  have hq : τ.toFun (q.map (cell f j).continuous) = (h j z)⁻¹ * h j w := by
    have hm (t : I) : q.map (cell f j).continuous t ∈ V := hnorm _
    have h1 := congrArg (fun τ => τ.toFun ((q.map (cell f j).continuous).subtypeMk hm)) hτV
    refine (τ.toFun_congr _ _ fun t => rfl).trans (h1.trans ?_)
    rw [PathTransport.trivial_gauge_toFun]
    exact congrArg₂ (fun a b => a⁻¹ * b) (hv j _ z (hnorm _) (hgrow 1 z))
      (hv j _ w (hnorm _) (hgrow 1 w))
  have hp := τ.map_homotopic ((SimplyConnectedSpace.paths_homotopic (p.trans (s (sphereToBall w)))
    ((s (sphereToBall z)).trans q)).map (cell f j))
  rw [Path.map_trans, Path.map_trans, τ.map_trans, τ.map_trans, hs, hs, mul_one, one_mul, hq] at hp
  exact hp

/-- Every point is joined to a point of `A`. -/
theorem exists_joined_base [Nontrivial E] (x : AttachedBalls f) : ∃ a, Joined (base f a) x := by
  induction x using cases with
  | hA a => exact ⟨a, .refl _⟩
  | hB j b =>
    obtain ⟨z⟩ : Nonempty (sphere (0 : E) 1) :=
      (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    have := contractibleSpace_closedBall E
    exact ⟨f j z, ⟨((PathConnectedSpace.somePath (sphereToBall z) b).map
      (cell f j).continuous).cast (cell_sphereToBall j z).symm rfl⟩⟩

end AttachedBalls

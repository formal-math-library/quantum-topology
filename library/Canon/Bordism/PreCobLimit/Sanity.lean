/-
Tests for the simplicial space of non-compact bordisms with unbounded ambient dimension.
-/
import Canon.Bordism.PreCobLimit
import Canon.Bordism.PreCob.Sanity
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# Tests for non-compact bordisms with unbounded ambient dimension

Every simplex of the colimit comes from a finite-dimensional subspace, two of them agree exactly
when they have the same levels and the same submanifold of the big space, and a set is open when
its parts in all the subspaces are. Each finite set of points of `W × ℝ` off a level is the
manifold of a simplex of dimension zero, also in the colimit; for `ℝ^∞` no single stage
exhausts the colimit. Missing a slab is open in the colimit: points pushed to infinity along
the line tend to the empty manifold, points that run off through new directions of `ℝ^∞` do
not. What lies between the levels depends continuously on the simplex: simplices of dimension zero
with different numbers of points there are not joined by a path.
-/

noncomputable section

namespace HigherBord

namespace PreCobLimitSanity

open Set Function CategoryTheory Limits Opposite
open scoped ContDiff Topology Simplicial

universe u

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}

instance : IsDirectedOrder (FiniteSubspace W) :=
  ⟨fun V V' => by
    have := V.2
    have := V'.2
    exact ⟨⟨V.1 ⊔ V'.1, inferInstance⟩, le_sup_left (α := Submodule ℝ W), le_sup_right (α := Submodule ℝ W)⟩⟩

instance : Nonempty (FiniteSubspace W) := ⟨⟨⊥, inferInstance⟩⟩

/-- The submanifold of a simplex of a stage, seen in `W × ℝ`. -/
def shadow {V : FiniteSubspace W} {k : SimplexCategoryᵒᵖ} (x : PreCobPoint V.space n k.unop.len) :
    Set (W × ℝ) :=
  (fun z => ((z.1 : W), z.2)) '' PreCobPair.manifold x.1

theorem shadow_push {V U : FiniteSubspace W} (h : V ≤ U) {k : SimplexCategoryᵒᵖ}
    (x : PreCobPoint V.space n k.unop.len) :
    shadow (PreCobPoint.push (FiniteSubspace.incl h) (FiniteSubspace.injective_incl h) x) =
      shadow x :=
  Set.image_image (fun z : U.space × ℝ => ((z.1 : W), z.2))
    ((FiniteSubspace.incl h).prodMap (ContinuousLinearMap.id ℝ ℝ)) (PreCobPair.manifold x.1)

/-- Every simplex of the colimit lies in some finite-dimensional stage. -/
theorem exists_rep (k : SimplexCategoryᵒᵖ) (z : (preCobLimit n).obj k) :
    ∃ (V : FiniteSubspace RInfty) (x : PreCobPoint V.space n k.unop.len),
      ((preCobLimit.incl n V).app k).hom x = z :=
  Concrete.isColimit_exists_rep (preCobFunctor RInfty n ⋙ (evaluation _ _).obj k)
    (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (preCobFunctor RInfty n))) z

/-- Two simplices of stages agree in the colimit exactly when they have the same levels and the
same submanifold in `ℝ^∞ × ℝ`. -/
theorem incl_eq_iff (k : SimplexCategoryᵒᵖ) {V V' : FiniteSubspace RInfty}
    (x : PreCobPoint V.space n k.unop.len) (y : PreCobPoint V'.space n k.unop.len) :
    ((preCobLimit.incl n V).app k).hom x = ((preCobLimit.incl n V').app k).hom y ↔
      x.1.1 = y.1.1 ∧ shadow x = shadow y := by
  have h := Concrete.isColimit_rep_eq_iff_exists (preCobFunctor RInfty n ⋙ (evaluation _ _).obj k)
    (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (preCobFunctor RInfty n))) x y
  refine h.trans ⟨?_, fun ⟨ht, hs⟩ => ?_⟩
  · rintro ⟨U, f, g, hfg⟩
    have hfg' : PreCobPoint.push (FiniteSubspace.incl f.le) (FiniteSubspace.injective_incl _) x =
        PreCobPoint.push (FiniteSubspace.incl g.le) (FiniteSubspace.injective_incl _) y := hfg
    refine ⟨congrArg (fun z => z.1.1) hfg', ?_⟩
    exact (shadow_push f.le x).symm.trans ((congrArg shadow hfg').trans (shadow_push g.le y))
  · obtain ⟨U, hVU, hV'U⟩ := exists_ge_ge V V'
    refine ⟨U, homOfLE hVU, homOfLE hV'U, Subtype.ext (Prod.ext ht (Subtype.ext ?_))⟩
    have hinj : Injective fun w : U.space × ℝ => ((w.1 : RInfty), w.2) :=
      Subtype.coe_injective.prodMap injective_id
    refine (Set.image_eq_image hinj).1 ?_
    exact (shadow_push hVU x).trans (hs.trans (shadow_push hV'U y).symm)

/-- The topology is the final one for the stages. -/
theorem isOpen_iff (k : SimplexCategoryᵒᵖ) (s : Set ((preCobLimit n).obj k)) :
    IsOpen s ↔ ∀ V : FiniteSubspace RInfty, IsOpen (((preCobLimit.incl n V).app k).hom ⁻¹' s) :=
  TopCat.isOpen_iff_of_isColimit _
    (isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit (preCobFunctor RInfty n))) s

/-- A finite set of points of `W × ℝ` off the level `0` is the manifold of a simplex of every
stage that contains its first coordinates. -/
theorem exists_finite_simplex_of_mem (F : Finset (W × ℝ)) (hF : ∀ p ∈ F, p.2 ≠ 0)
    (V : FiniteSubspace W) (hV : ∀ p ∈ F, p.1 ∈ V.space) :
    ∃ x : PreCobPoint V.space 0 0, x.1.1 = 0 ∧ shadow (k := op ⦋0⦌) x = (F : Set (W × ℝ)) := by
  let ι : V.space × ℝ → W × ℝ := fun w => ((w.1 : W), w.2)
  have hinj : Injective ι := Subtype.coe_injective.prodMap injective_id
  have hfin : (ι ⁻¹' (F : Set (W × ℝ))).Finite := F.finite_toSet.preimage hinj.injOn
  let c := Module.finrank ℝ (V.space × ℝ)
  let e : (V.space × ℝ) ≃L[ℝ] (Fin c → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hsub : IsSubmanifold 0 (ι ⁻¹' (F : Set (W × ℝ))) := by
    intro p hp
    refine ⟨c, fun y => e y - e p, by simp [c], e.contDiff.sub contDiff_const, fun z => ?_,
      ((ι ⁻¹' (F : Set (W × ℝ))) \ {p})ᶜ, (hfin.sdiff).isClosed.isOpen_compl, by simp, ?_⟩
    · refine ⟨e.symm z, ?_⟩
      rw [(e.hasFDerivAt.sub_const (e p)).fderiv]
      simp
    · ext y
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff, mem_singleton_iff, mem_preimage,
        sub_eq_zero, e.injective.eq_iff, not_and, not_not]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h2 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
      rw [h1]
      exact hp
  let M : ClosedSubmanifold (univ : Set (V.space × ℝ)) 0 :=
    ⟨ι ⁻¹' (F : Set (W × ℝ)), subset_univ _, by simp [hfin.isClosed.closure_eq], hsub⟩
  refine ⟨⟨(0, M), monotone_const, ?_, fun i y hy hi => absurd hi (hF _ hy)⟩, rfl, ?_⟩
  · have : CompactSpace (PreCobPair.manifold ((0, M) : PreCobPair V.space 0 0)) :=
      isCompact_iff_compactSpace.1 hfin.isCompact
    exact (continuous_snd.comp continuous_subtype_val).isProperMap
  · refine Set.image_preimage_eq_of_subset fun p hp => ?_
    exact ⟨(⟨p.1, hV p hp⟩, p.2), rfl⟩

/-- Any finite set of points of `W × ℝ` off the level `0` is the manifold of a simplex of
dimension zero and degree zero. -/
theorem exists_finite_simplex (F : Finset (W × ℝ)) (hF : ∀ p ∈ F, p.2 ≠ 0) :
    ∃ (V : FiniteSubspace W) (x : PreCobPoint V.space 0 0),
      x.1.1 = 0 ∧ shadow (k := op ⦋0⦌) x = (F : Set (W × ℝ)) := by
  classical
  exact ⟨⟨Submodule.span ℝ ((F.image Prod.fst : Finset W) : Set W), inferInstance⟩,
    exists_finite_simplex_of_mem F hF _
      fun p hp => Submodule.subset_span (Finset.mem_image_of_mem _ hp)⟩

/-- Any finite set of points of `ℝ^∞ × ℝ` off the level `0` is the manifold of a vertex of the
colimit with that level, whatever stage it is seen in. -/
theorem exists_finite_simplex_limit (F : Finset (RInfty × ℝ)) (hF : ∀ p ∈ F, p.2 ≠ 0) :
    ∃ z : (preCobLimit 0).obj (op ⦋0⦌),
      ∀ (V : FiniteSubspace RInfty) (x : PreCobPoint V.space 0 0),
        ((preCobLimit.incl 0 V).app (op ⦋0⦌)).hom x = z →
          x.1.1 = 0 ∧ shadow (k := op ⦋0⦌) x = (F : Set (RInfty × ℝ)) := by
  obtain ⟨V, x, hx, hs⟩ := exists_finite_simplex F hF
  refine ⟨((preCobLimit.incl 0 V).app (op ⦋0⦌)).hom x, fun U y hy => ?_⟩
  obtain ⟨ht, hsh⟩ := (incl_eq_iff (op ⦋0⦌) y x).1 hy
  exact ⟨ht.trans hx, hsh.trans hs⟩

/-- The `m`th unit sequence, in `ℝ^∞`. -/
def unit (m : ℕ) : RInfty :=
  ⟨lp.single 2 m (1 : ℝ), Submodule.subset_span ⟨m, rfl⟩⟩

/-- The vectors of `ℝ^∞` are the finitely supported ones, so its dimension is countable: no vector
has all its coordinates non-zero. -/
theorem finite_support (v : RInfty) : {i : ℕ | (v.1 : lp (fun _ : ℕ => ℝ) 2) i ≠ 0}.Finite := by
  obtain ⟨v, hv⟩ := v
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact (Set.finite_singleton m).subset fun i hi => by
      by_contra h
      exact hi (by simp [lp.single_apply, show i ≠ m from h])
  | zero => simp
  | add x y _ _ hx hy =>
    refine (hx.union hy).subset fun i hi => ?_
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    exact hi (by simp [h.1, h.2])
  | smul c x _ hx =>
    refine hx.subset fun i hi (h : x i = 0) => hi ?_
    simp [h]

/-- `ℝ^∞` is not complete: the partial sums of a geometric series of unit sequences have no limit
with finitely many non-zero coordinates. -/
theorem not_completeSpace : ¬ CompleteSpace RInfty := by
  intro hc
  let s : ℕ → RInfty := fun m => ∑ i ∈ Finset.range m, ((1 : ℝ) / 2) ^ i • unit i
  have hunit : ∀ m, ‖unit m‖ = 1 := fun m =>
    (lp.norm_single (p := 2) (E := fun _ : ℕ => ℝ) (by norm_num) m (1 : ℝ)).trans norm_one
  have hs : CauchySeq s := cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun m => by
    have h : s (m + 1) - s m = ((1 : ℝ) / 2) ^ m • unit m := by
      simp [s, Finset.sum_range_succ]
    rw [dist_eq_norm', h, norm_smul, hunit]
    simp
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hs
  refine Set.infinite_univ ((finite_support L).subset fun i _ => ?_)
  have hi : Filter.Tendsto (fun m => ((s m).1 : lp (fun _ : ℕ => ℝ) 2) i) Filter.atTop
      (𝓝 ((L.1 : lp (fun _ : ℕ => ℝ) 2) i)) :=
    (((continuous_apply i).comp lp.uniformContinuous_coe.continuous).comp
      continuous_subtype_val).tendsto L |>.comp hL
  have hif : ∀ m, ((s m).1 : lp (fun _ : ℕ => ℝ) 2) i = if i < m then ((1 : ℝ) / 2) ^ i else 0 :=
    fun m => by
    induction m with
    | zero => simp only [s, Finset.range_zero, Finset.sum_empty]; rfl
    | succ m ih =>
      have h : s (m + 1) = s m + ((1 : ℝ) / 2) ^ m • unit m := Finset.sum_range_succ _ m
      rw [h]
      show ((s m).1 : lp (fun _ : ℕ => ℝ) 2) i +
        ((1 : ℝ) / 2) ^ m * (lp.single 2 m (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) i = _
      rw [ih, lp.single_apply]
      by_cases him : i = m
      · subst him; simp
      · rw [Pi.single_eq_of_ne him, mul_zero, add_zero]
        exact if_congr (by omega) rfl rfl
  have he : ∀ m, i < m → ((s m).1 : lp (fun _ : ℕ => ℝ) 2) i = ((1 : ℝ) / 2) ^ i := fun m hm => by
    rw [hif m, if_pos hm]
  show (L.1 : lp (fun _ : ℕ => ℝ) 2) i ≠ 0
  rw [tendsto_nhds_unique hi (tendsto_const_nhds.congr' ((Filter.eventually_gt_atTop i).mono
    fun m hm => (he m hm).symm))]
  positivity

/-- For each finite-dimensional stage of `ℝ^∞` there is a point off that stage, so no stage has
all the vertices of the colimit. -/
theorem not_surjective_incl (V : FiniteSubspace RInfty) :
    ¬ Surjective fun x : PreCobPoint V.space 0 0 =>
      ((preCobLimit.incl 0 V).app (op ⦋0⦌)).hom x := by
  intro h
  obtain ⟨m, hm⟩ : ∃ m, unit m ∉ V.space := by
    by_contra hc
    push Not at hc
    have hli : LinearIndependent ℝ fun m : ℕ => (⟨unit m, hc m⟩ : V.space) := by
      refine LinearIndependent.of_comp ((Submodule.subtype (Submodule.span ℝ _)).comp V.space.subtype) ?_
      refine linearIndependent_iff'.2 fun t g hg i hi => ?_
      have h2 : ∑ j ∈ t, (g j • lp.single 2 j (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2) i = 0 := by
        have h3 := congrArg (fun f : lp (fun _ : ℕ => ℝ) 2 => f i) hg
        simp only [lp.coeFn_sum, lp.coeFn_zero, Pi.zero_apply, comp_apply] at h3
        exact (Finset.sum_apply i t _).symm.trans h3
      simpa [lp.single_apply, hi, Pi.single_apply] using h2
    have := hli.finite
    exact not_finite ℕ
  classical
  obtain ⟨z, hz⟩ := exists_finite_simplex_limit {(unit m, (1 : ℝ))} (by simp)
  obtain ⟨x, hx⟩ := h z
  have hmem : (unit m, (1 : ℝ)) ∈ shadow (k := op ⦋0⦌) x := by
    rw [(hz V x hx).2]
    simp
  obtain ⟨q, -, hq⟩ := hmem
  have h1 : (q.1 : RInfty) = unit m := congrArg Prod.fst hq
  exact hm (h1 ▸ q.1.2)

/-- In each stage, simplices with constant levels whose manifolds leave every slab tend to the
simplex with the empty manifold. -/
theorem tendsto_of_leaves_slabs {V : FiniteSubspace W} (x : ℕ → PreCobPoint V.space 0 0)
    (e : PreCobPoint V.space 0 0) (ht : ∀ m, (x m).1.1 = e.1.1)
    (he : PreCobPair.manifold e.1 = ∅)
    (hx : ∀ R : ℝ, ∀ᶠ m in Filter.atTop,
      PreCobPair.manifold (x m).1 ∩ Prod.snd ⁻¹' Icc (-R) R = ∅) :
    Filter.Tendsto x Filter.atTop (𝓝 e) := by
  refine tendsto_subtype_rng.2 ?_
  rw [show (fun m => (x m).1) = fun m => (e.1.1, (x m).1.2) from
    funext fun m => Prod.ext (ht m) rfl]
  refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds (tendsto_nhds.2 fun s hs hmem => ?_)
  obtain ⟨R, j, ε, -, -, hsub⟩ := hs _ hmem
  have : IsEmpty (e.1.2.1 : Set (V.space × ℝ)) := Set.isEmpty_coe_sort.2 he
  filter_upwards [hx R] with m hm
  refine hsub ⟨fun z => z.1,
    ⟨Topology.IsEmbedding.subtypeVal, fun _ ⟨z, _⟩ => isEmptyElim z, isEmptyElim⟩,
    fun z => isEmptyElim z, ?_⟩
  have h : (x m).1.2.1 ∩ Prod.snd ⁻¹' Icc (-R) R = ∅ := hm
  rw [h]
  simp [show e.1.2.1 = ∅ from he]

/-- In the colimit the points `(0, m + 1)`, pushed to infinity along the line, tend to the empty
manifold. -/
theorem exists_tendsto_push_off :
    ∃ (z : ℕ → (preCobLimit 0).obj (op ⦋0⦌)) (e : (preCobLimit 0).obj (op ⦋0⦌)),
      (∀ m, z m ≠ e) ∧ Filter.Tendsto z Filter.atTop (𝓝 e) := by
  classical
  let V : FiniteSubspace RInfty := ⟨⊥, inferInstance⟩
  obtain ⟨e, het, he⟩ := exists_finite_simplex_of_mem (∅ : Finset (RInfty × ℝ)) (by simp) V
    (by simp)
  have hex (m : ℕ) := exists_finite_simplex_of_mem
    ({((0 : RInfty), (m : ℝ) + 1)} : Finset (RInfty × ℝ))
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact m.cast_add_one_ne_zero)
    V (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact zero_mem _)
  choose x hxt hxs using hex
  have hempty : PreCobPair.manifold e.1 = ∅ := by
    simpa [shadow] using he
  refine ⟨fun m => ((preCobLimit.incl 0 V).app (op ⦋0⦌)).hom (x m),
    ((preCobLimit.incl 0 V).app (op ⦋0⦌)).hom e, fun m hm => ?_,
    ((((preCobLimit.incl 0 V).app (op ⦋0⦌)).hom.continuous.tendsto e).comp
      (tendsto_of_leaves_slabs x e (fun m => (hxt m).trans het.symm) hempty fun R => ?_))⟩
  · have h := ((incl_eq_iff (op ⦋0⦌) (x m) e).1 hm).2
    rw [hxs, he] at h
    simp at h
  · filter_upwards [Filter.eventually_gt_atTop ⌈R⌉₊] with m hm
    refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨hq, hqR⟩ => ?_
    have h : ((q.1 : RInfty), q.2) ∈ shadow (k := op ⦋0⦌) (x m) := ⟨q, hq, rfl⟩
    rw [hxs, Finset.coe_singleton, mem_singleton_iff] at h
    have h2 : q.2 = (m : ℝ) + 1 := congrArg Prod.snd h
    have h3 : (⌈R⌉₊ : ℝ) < m := by exact_mod_cast hm
    linarith [Nat.le_ceil R, hqR.2]

/-- Missing the slab `ℝ^∞ × [-R, R]` is an open condition in the colimit. -/
theorem isOpen_setOf_misses_slab (k : SimplexCategoryᵒᵖ) (R : ℝ) :
    IsOpen {z : (preCobLimit n).obj k | ∀ (V : FiniteSubspace RInfty)
      (x : PreCobPoint V.space n k.unop.len), ((preCobLimit.incl n V).app k).hom x = z →
        shadow x ∩ Prod.snd ⁻¹' Icc (-R) R = ∅} := by
  refine (isOpen_iff k _).2 fun V => ?_
  have h : IsOpen {x : PreCobPoint V.space n k.unop.len |
      PreCobPair.manifold x.1 ∩ Prod.snd ⁻¹' Icc (-R) R = ∅} :=
    (PreCobSanity.isOpen_setOf_misses_slab R).preimage
      (continuous_snd.comp continuous_subtype_val)
  refine (Eq.subst ?_ h :)
  refine Set.ext fun (x : PreCobPoint V.space n k.unop.len) => ⟨fun hx U y hy => ?_, fun hx => ?_⟩
  rotate_left
  · refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨hq, hqR⟩ => ?_
    exact Set.eq_empty_iff_forall_notMem.1 (hx V x rfl) _ ⟨⟨q, hq, rfl⟩, hqR⟩
  · rw [((incl_eq_iff k y x).1 hy).2]
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨q, hq, rfl⟩, hqR⟩
    exact Set.eq_empty_iff_forall_notMem.1 hx q ⟨hq, hqR⟩

/-- Points that stay at height `1` and run off through ever new directions of `ℝ^∞` do not tend to
the empty manifold: pieces are lost along the line only. -/
theorem exists_not_tendsto_escape :
    ∃ (z : ℕ → (preCobLimit 0).obj (op ⦋0⦌)) (e : (preCobLimit 0).obj (op ⦋0⦌)),
      (∀ (m : ℕ) (V : FiniteSubspace RInfty) (x : PreCobPoint V.space 0 0),
        ((preCobLimit.incl 0 V).app (op ⦋0⦌)).hom x = z m →
          shadow (k := op ⦋0⦌) x = {(unit m, (1 : ℝ))}) ∧
      (∀ (V : FiniteSubspace RInfty) (x : PreCobPoint V.space 0 0),
        ((preCobLimit.incl 0 V).app (op ⦋0⦌)).hom x = e → shadow (k := op ⦋0⦌) x = ∅) ∧
      ¬ Filter.Tendsto z Filter.atTop (𝓝 e) := by
  classical
  have hex (m : ℕ) := exists_finite_simplex_limit {(unit m, (1 : ℝ))} (by simp)
  choose z hz using hex
  obtain ⟨e, he⟩ := exists_finite_simplex_limit (∅ : Finset (RInfty × ℝ)) (by simp)
  refine ⟨z, e, fun m V x hx => by simpa using (hz m V x hx).2,
    fun V x hx => by simpa using (he V x hx).2, fun h => ?_⟩
  obtain ⟨m, hm⟩ := (h.eventually_mem ((isOpen_setOf_misses_slab (op ⦋0⦌) 2).mem_nhds
    fun V x hx => by simp [(he V x hx).2])).exists
  obtain ⟨V, x, hx⟩ := exists_rep (op ⦋0⦌) (z m)
  refine Set.eq_empty_iff_forall_notMem.1 (hm V x hx) (unit m, 1) ⟨?_, ?_⟩
  · rw [(hz m V x hx).2]
    simp
  · show (1 : ℝ) ∈ Icc (-2 : ℝ) 2
    norm_num

/-! ### What lies between the levels -/

section Stage

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Having no point at a height near `a` or `b` and `m` points between is an open condition on a
closed submanifold of dimension zero. -/
theorem isOpen_setOf_ncard_slab (m : ℕ) {a b δ : ℝ} (hδ : 0 < δ) :
    IsOpen {N : slabSubmanifoldSpace V n |
      (∀ q ∈ Subtype.val N, δ < |q.2 - a| ∧ δ < |q.2 - b|) ∧
        (Subtype.val N ∩ Prod.snd ⁻¹' Icc a b).ncard = m} := by
  rintro M ⟨hM, hm⟩
  have hpos : ∀ x : M.1, 0 < min (|(x : V × ℝ).2 - a| - δ) (|(x : V × ℝ).2 - b| - δ) := fun x =>
    lt_min (sub_pos.2 (hM x.1 x.2).1) (sub_pos.2 (hM x.1 x.2).2)
  have hsnd : Continuous fun x : M.1 => (x : V × ℝ).2 := continuous_snd.comp continuous_subtype_val
  refine ⟨max |a| |b| + δ, 0, fun x => min (|(x : V × ℝ).2 - a| - δ) (|(x : V × ℝ).2 - b| - δ),
    (((hsnd.sub continuous_const).abs).sub continuous_const).min
      (((hsnd.sub continuous_const).abs).sub continuous_const), hpos, ?_⟩
  rintro N ⟨j, hj, hnear, hN⟩
  have hmove : ∀ x : M.1, |(j x).2 - (x : V × ℝ).2| <
      min (|(x : V × ℝ).2 - a| - δ) (|(x : V × ℝ).2 - b| - δ) := fun x => by
    obtain ⟨g, -, hgj, hb⟩ := hnear x
    have h := hb 0 le_rfl
    rw [norm_iteratedFDeriv_zero, hgj.self_of_nhds] at h
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le (j x - (x : V × ℝ))).trans_lt h
  have hab : ∀ r ∈ Icc a b, |r| ≤ max |a| |b| + δ := fun r hr =>
    (abs_le_max_abs_abs hr.1 hr.2).trans (le_add_of_nonneg_right hδ.le)
  have hmem : ∀ q ∈ N.1, |q.2| ≤ max |a| |b| + δ → ∃ x, j x = q := fun q hq hR => by
    have h : q ∈ N.1 ∩ Prod.snd ⁻¹' Icc (-(max |a| |b| + δ)) (max |a| |b| + δ) := ⟨hq, abs_le.1 hR⟩
    rw [hN] at h
    exact h.1
  refine ⟨fun q hq => ?_, ?_⟩
  · refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
    · obtain ⟨x, rfl⟩ := hmem q hq (by
        have := abs_sub_abs_le_abs_sub q.2 a
        linarith [le_max_left |a| |b|])
      have h1 := lt_min_iff.1 (hmove x)
      have h2 := abs_sub_le (x : V × ℝ).2 (j x).2 a
      rw [abs_sub_comm (x : V × ℝ).2 (j x).2] at h2
      linarith
    · obtain ⟨x, rfl⟩ := hmem q hq (by
        have := abs_sub_abs_le_abs_sub q.2 b
        linarith [le_max_right |a| |b|])
      have h1 := lt_min_iff.1 (hmove x)
      have h2 := abs_sub_le (x : V × ℝ).2 (j x).2 b
      rw [abs_sub_comm (x : V × ℝ).2 (j x).2] at h2
      linarith
  · have hiff : ∀ x : M.1, (j x).2 ∈ Icc a b ↔ (x : V × ℝ).2 ∈ Icc a b := fun x => by
      obtain ⟨h1, h2⟩ := lt_min_iff.1 (hmove x)
      obtain ⟨h3, h4⟩ := abs_lt.1 h1
      obtain ⟨h5, h6⟩ := abs_lt.1 h2
      refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
      · by_contra hc
        rw [abs_of_neg (by linarith)] at h4
        linarith
      · rw [abs_of_nonneg (by linarith)] at h3
        linarith
      · by_contra hc
        rw [abs_of_pos (by linarith)] at h5
        linarith
      · rw [abs_of_nonpos (by linarith)] at h6
        linarith
    have hset : N.1 ∩ Prod.snd ⁻¹' Icc a b = j '' {x | (x : V × ℝ).2 ∈ Icc a b} := by
      ext q
      refine ⟨fun ⟨hq, hqab⟩ => ?_, ?_⟩
      · obtain ⟨x, rfl⟩ := hmem q hq (hab _ hqab)
        exact ⟨x, (hiff x).1 hqab, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        have hx' := (hiff x).2 hx
        have h : j x ∈ range j ∩ Prod.snd ⁻¹' Icc (-(max |a| |b| + δ)) (max |a| |b| + δ) :=
          ⟨⟨x, rfl⟩, abs_le.1 (hab _ hx')⟩
        rw [← hN] at h
        exact ⟨h.1, hx'⟩
    have hM' : Subtype.val M ∩ Prod.snd ⁻¹' Icc a b =
        Subtype.val '' {x : M.1 | (x : V × ℝ).2 ∈ Icc a b} := by
      ext q
      exact ⟨fun h => ⟨⟨q, h.1⟩, h.2, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩⟩
    rw [← hm, hM', ncard_image_of_injective _ Subtype.val_injective]
    exact (congrArg ncard hset).trans (ncard_image_of_injective _ hj.1.injective)

/-- A manifold of dimension zero has no tangent vectors, so a simplex has no point at a level. -/
theorem ne_level [FiniteDimensional ℝ V] {k : ℕ} (x : PreCobPoint V 0 k) (i : Fin (k + 1))
    {q : V × ℝ} (hq : q ∈ PreCobPair.manifold x.1) : q.2 ≠ x.1.1 i := by
  intro h
  obtain ⟨v, hv, hv2⟩ := x.2.2.2 i q hq h
  obtain ⟨c, F, hc, hF⟩ := x.1.2.2.2.2 q hq
  have h0 := tangentSpace_le_ker hF hv
  have hinj : Injective (fderiv ℝ F q) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using hc.symm)).2 hF.2.1
  exact hv2 (by rw [hinj (a₁ := v) (a₂ := 0) (by simpa using h0)]; rfl)

/-- **The part of a simplex between its levels depends continuously on it**: in dimension zero
the number of its points is locally constant. -/
theorem isOpen_setOf_ncard_between [FiniteDimensional ℝ V] (k m : ℕ) :
    IsOpen {x : PreCobPoint V 0 k |
      (PreCobPair.manifold x.1 ∩ Prod.snd ⁻¹' Icc (x.1.1 0) (x.1.1 (Fin.last k))).ncard = m} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hcl : IsClosed (Prod.snd '' PreCobPair.manifold x.1 : Set ℝ) := by
    have h := x.2.2.1.isClosedMap.isClosed_range
    rwa [← image_eq_range] at h
  have hout (i) : ∃ δ > 0, ∀ q ∈ PreCobPair.manifold x.1, δ < |q.2 - x.1.1 i| := by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl (x.1.1 i)
      fun ⟨q, hq, h⟩ => ne_level x i hq h
    refine ⟨δ / 2, half_pos hδ, fun q hq => ?_⟩
    have h : ¬ |q.2 - x.1.1 i| < δ := fun h => hb (by rwa [Metric.mem_ball, Real.dist_eq] :
      q.2 ∈ Metric.ball (x.1.1 i) δ) ⟨q, hq, rfl⟩
    linarith
  obtain ⟨δ₁, h₁, hd₁⟩ := hout 0
  obtain ⟨δ₂, h₂, hd₂⟩ := hout (Fin.last k)
  have hδ := lt_min h₁ h₂
  set δ := min δ₁ δ₂
  have hS := (isOpen_setOf_ncard_slab (V := V) (n := 0) m (a := x.1.1 0)
    (b := x.1.1 (Fin.last k)) hδ).preimage
    (continuous_snd.comp (continuous_subtype_val (p := IsPreCobPair V 0 (k := k))))
  have hlev (i) : {y : PreCobPoint V 0 k | |y.1.1 i - x.1.1 i| < δ} ∈ 𝓝 x :=
    (isOpen_lt (((continuous_apply i).comp (continuous_fst.comp
      continuous_subtype_val)).sub continuous_const).abs continuous_const).mem_nhds (by simpa)
  filter_upwards [hlev 0, hlev (Fin.last k), hS.mem_nhds ⟨fun q hq =>
    ⟨(min_le_left _ _).trans_lt (hd₁ q hq), (min_le_right _ _).trans_lt (hd₂ q hq)⟩, hx⟩]
    with y hy₁ hy₂ ⟨hy, hm⟩
  refine (congrArg ncard (ext fun q => and_congr_right fun hq => ?_)).trans hm
  obtain ⟨ha, hb⟩ := hy q hq
  rw [abs_lt] at hy₁ hy₂
  rw [lt_abs] at ha hb
  show _ ≤ _ ∧ _ ≤ _ ↔ _ ≤ _ ∧ _ ≤ _
  refine and_congr ?_ ?_ <;> constructor <;> intro h <;>
    first | (rcases ha with ha | ha <;> linarith) | (rcases hb with hb | hb <;> linarith)

end Stage

/-- The number of points of a simplex of dimension zero between its first and its last level. -/
def numBetween {V : FiniteSubspace RInfty} {k : ℕ} (x : PreCobPoint V.space 0 k) : ℕ :=
  (shadow (k := op ⦋k⦌) x ∩ Prod.snd ⁻¹' Icc (x.1.1 0) (x.1.1 (Fin.last k))).ncard

/-- Having `m` points between the levels is an open condition in the colimit. -/
theorem isOpen_setOf_numBetween (k m : ℕ) :
    IsOpen {z : (preCobLimit 0).obj (op ⦋k⦌) | ∀ (V : FiniteSubspace RInfty)
      (x : PreCobPoint V.space 0 k), ((preCobLimit.incl 0 V).app (op ⦋k⦌)).hom x = z →
        numBetween x = m} := by
  refine (isOpen_iff _ _).2 fun V => ?_
  refine (Eq.subst ?_ (isOpen_setOf_ncard_between (V := V.space) k m) :)
  have h (x : PreCobPoint V.space 0 k) : numBetween x = (PreCobPair.manifold x.1 ∩
      Prod.snd ⁻¹' Icc (x.1.1 0) (x.1.1 (Fin.last k))).ncard :=
    (congrArg ncard (image_inter_preimage (fun z : V.space × ℝ => ((z.1 : RInfty), z.2)) _ _)).symm.trans
      (ncard_image_of_injective _ (Subtype.coe_injective.prodMap injective_id))
  refine Set.ext fun (x : PreCobPoint V.space 0 k) =>
    ⟨fun hx U y hy => ?_, fun hx => (h x).symm.trans (hx V x rfl)⟩
  obtain ⟨ht, hs⟩ := (incl_eq_iff (op ⦋k⦌) y x).1 hy
  rw [numBetween, hs, ht]
  exact (h x).trans hx

/-- **The colimit keeps what lies between the levels**: simplices of dimension zero with different
numbers of points there are not joined by a path, although points may leave along the line. -/
theorem not_joined_of_numBetween_ne {k : ℕ} {V V' : FiniteSubspace RInfty}
    {x : PreCobPoint V.space 0 k} {y : PreCobPoint V'.space 0 k}
    (h : numBetween x ≠ numBetween y) :
    ¬ Joined (((preCobLimit.incl 0 V).app (op ⦋k⦌)).hom x)
      (((preCobLimit.incl 0 V').app (op ⦋k⦌)).hom y) := by
  let S (m : ℕ) := {z : (preCobLimit 0).obj (op ⦋k⦌) | ∀ (V : FiniteSubspace RInfty)
      (x : PreCobPoint V.space 0 k), ((preCobLimit.incl 0 V).app (op ⦋k⦌)).hom x = z →
        numBetween x = m}
  have hmem {V : FiniteSubspace RInfty} (x : PreCobPoint V.space 0 k) :
      ((preCobLimit.incl 0 V).app (op ⦋k⦌)).hom x ∈ S (numBetween x) := fun U y hy => by
    obtain ⟨ht, hs⟩ := (incl_eq_iff (op ⦋k⦌) y x).1 hy
    rw [numBetween, hs, ht]
    rfl
  have hcl (m : ℕ) : IsClopen (S m) := by
    refine ⟨isOpen_compl_iff.1 ?_, isOpen_setOf_numBetween k m⟩
    have hc : (S m)ᶜ = ⋃ m' ∈ {m' | m' ≠ m}, S m' := by
      ext z
      obtain ⟨U, u, rfl⟩ := exists_rep (op ⦋k⦌) z
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      refine ⟨fun hz => ⟨numBetween u, fun hu => hz (hu ▸ hmem u), hmem u⟩, ?_⟩
      rintro ⟨m', hm', hu⟩ hz
      exact hm' ((hu U u rfl).symm.trans (hz U u rfl))
    rw [hc]
    exact isOpen_biUnion fun m' _ => isOpen_setOf_numBetween k m'
  rintro ⟨γ⟩
  have h0 := (isClopen_iff.1 ((hcl (numBetween x)).preimage γ.continuous)).resolve_left
    fun he => (he ▸ (by simpa using hmem x : (0 : unitInterval) ∈ γ ⁻¹' S (numBetween x)) :)
  have h1 : (1 : unitInterval) ∈ γ ⁻¹' S (numBetween x) := h0 ▸ mem_univ _
  rw [mem_preimage, γ.target] at h1
  exact h (h1 V' y rfl).symm

end PreCobLimitSanity

end HigherBord

end

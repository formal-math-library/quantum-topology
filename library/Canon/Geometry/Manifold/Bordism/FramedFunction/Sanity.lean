import Canon.Geometry.Manifold.Bordism.FramedFunction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff

open Set CategoryTheory Simplicial Manifold Bordism Filter Topology
open scoped Manifold ContDiff

noncomputable section

universe u w

namespace FramedFunctionBordismSanity

variable {EM HM EX HX EB HB : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IM : ModelWithCorners ℝ EM HM} {M : Type u} [TopologicalSpace M] [ChartedSpace HM M]
  {IX : ModelWithCorners ℝ EX HX} {IB : ModelWithCorners ℝ EB HB}
  {X X' : BoundedManifold.{u} IM M IX}

/-- An object of `B(∅)` is a closed manifold. Catches an object whose boundary merely contains the
image of `M` (an embedding into `∂X` rather than onto it), which lets `X` have boundary over `∅`.
Catalogue: qt-con-1-category-b-m-of-n-1-manifolds-with-boundary-m. -/
theorem boundedManifold_boundary_eq_empty [IsEmpty M] (Y : BoundedManifold.{u} IM M IX) :
    IX.boundary Y.carrier = ∅ := by
  rw [← Y.range_boundaryMap, range_eq_empty]

/-- The incoming and outgoing boundaries of a bordism never meet. Catches a bordism that does not
embed `X` and `X'` disjointly (e.g. the degenerate ⸢bordism⸣ `X` glued to itself).
Catalogue: qt-con-1-category-b-m-of-n-1-manifolds-with-boundary-m. -/
theorem relBordism_incoming_ne_outgoing (W : RelBordism IB X X') (x : X.carrier)
    (x' : X'.carrier) : W.incoming x ≠ W.outgoing x' :=
  fun h => disjoint_left.1 W.disjoint_range (mem_range_self x) ⟨x', h.symm⟩

/-- The collar `M × [0,1]` ends on the outgoing boundary `X'` at `t = 1`. Catches a collar glued to
`X` at both ends (a basepoint fixed at one end only).
Catalogue: qt-con-1-category-b-m-of-n-1-manifolds-with-boundary-m. -/
theorem relBordism_collar_one_mem (W : RelBordism IB X X') (m : M) :
    W.collar (m, 1) ∈ range W.outgoing := by
  rw [W.collar_one]
  exact mem_range_self _

/-- The collar `M × [0,1]` lies in `∂B`. Catches `∂B = X ⊔ X'`, which leaves the collar in the
interior (a bordism not trivial along `M`).
Catalogue: qt-con-1-category-b-m-of-n-1-manifolds-with-boundary-m. -/
theorem relBordism_collar_mem_boundary (W : RelBordism IB X X') (p : M × unitInterval) :
    W.collar p ∈ IB.boundary W.carrier := by
  rw [W.boundary_eq]
  exact Or.inl (Or.inr (mem_range_self p))

/-- A function in `Fun(B)` vanishes on the incoming boundary. Catches source and target exchanged.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem isAdapted_apply_incoming {W : RelBordism IB X X'} {f : W.carrier → ℝ}
    (hf : W.IsAdapted f) (x : X.carrier) : f (W.incoming x) = 0 := by
  have h : W.incoming x ∈ f ⁻¹' {0} := by rw [hf.2.1]; exact mem_range_self x
  exact h

/-- A function in `Fun(B)` is `1` on the outgoing boundary. Catches source and target exchanged.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem isAdapted_apply_outgoing {W : RelBordism IB X X'} {f : W.carrier → ℝ}
    (hf : W.IsAdapted f) (x' : X'.carrier) : f (W.outgoing x') = 1 := by
  have h : W.outgoing x' ∈ f ⁻¹' {1} := by rw [hf.2.2.1]; exact mem_range_self x'
  exact h

/-- A function in `Fun(B)` is the collar coordinate on the collar. Catches the reversed collar
coordinate `1 − t`.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem isAdapted_apply_collar {W : RelBordism IB X X'} {f : W.carrier → ℝ}
    (hf : W.IsAdapted f) (m : M) (t : unitInterval) : f (W.collar (m, t)) = t :=
  hf.2.2.2.1 (m, t)

/-- Non-instance: the zero function is not in `Fun(B)` when `X' ≠ ∅`. Catches a `Fun(B)` that drops
the level conditions `f⁻¹{0} = X`, `f⁻¹{1} = X'`.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem not_isAdapted_zero {W : RelBordism IB X X'} [Nonempty X'.carrier] :
    ¬ W.IsAdapted (fun _ => 0) := fun hf => by
  simpa using isAdapted_apply_outgoing hf (Classical.arbitrary X'.carrier)

variable [FiniteDimensional ℝ EB]

/-- At a critical point `b`, the `i`-th framing vector of `F` (for `i` below the index) is the
`i`-th vector of the frame of `F` at `b`. Catches a framing read with an index shift or a sign.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem framingVector_apply {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    (F : FramedFunction IB B) (b : B) (hb : ¬ IsRegularPoint IB 𝓘(ℝ) F.toFun b)
    (i : Fin (morseIndex IB F.toFun b)) : F.framingVector b i = F.frame b hb i := by
  unfold FramedFunction.framingVector
  exact dif_pos ⟨hb, i.2⟩

/-- The constant family at a framed function in `Fun(B)` with isolated critical points and no
birth-death point is a simplex of Igusa's simplicial set in every degree; in degree `0` it is a
vertex. Catches a simplex condition that excludes the constant families, such as continuity of the
framing vectors on all of `Δ^k × B` rather than along the critical locus.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem framedFunctionSSet_const (W : RelBordism IB X X') (F : W.FramedFunctions)
    (hiso : ∀ b, ∀ᶠ b' in 𝓝[≠] b, IsRegularPoint IB 𝓘(ℝ) F.1.toFun b')
    (hbd : ∀ b m, ¬ IsBirthDeathPoint IB F.1.toFun b m) (n : ℕ) :
    ∃ σ : W.framedFunctionSSet _⦋n⦌, ∀ t, σ.1 t = F := by
  refine ⟨⟨fun _ => F, ⟨fun p => F.1.toFun p.2, F.1.toFun.contMDiff.comp contMDiff_snd,
    fun _ _ => rfl⟩, fun i p hp => ?_, fun _ b m h => (hbd b m h).elim⟩, fun _ => rfl⟩
  have h₁ : ∀ᶠ b' in 𝓝 p.2, b' ∈ ({p.2}ᶜ : Set W.carrier) → IsRegularPoint IB 𝓘(ℝ) F.1.toFun b' :=
    eventually_nhdsWithin_iff.1 (hiso p.2)
  have h₂ := (continuous_snd.tendsto p).eventually h₁
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds h₂, self_mem_nhdsWithin] with q hq hqS
  obtain ⟨t', b'⟩ := q
  by_cases hb' : b' = p.2
  · subst hb'
    rfl
  · exact (hqS.1 (hq hb')).elim

/-- Non-instance: a family on `Δ¹` equal to `F₀` at the vertex `(1, 0)` and to `F₁` elsewhere, with
`F₀ b ≠ F₁ b`, is not a `1`-simplex. Catches all families of framed functions as simplices (a
codiscrete simplicial set, whose realization is contractible for the wrong reason).
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem framedFunctionSSet_jump (W : RelBordism IB X X') (F₀ F₁ : W.FramedFunctions)
    (b : W.carrier) (hb : F₀.1.toFun b ≠ F₁.1.toFun b) (σ : W.framedFunctionSSet _⦋1⦌)
    (hσ : ∀ t : stdSimplex ℝ (Fin 2), σ.1 t = if t.1 1 = 0 then F₀ else F₁) : False := by
  obtain ⟨⟨G, hG, hφ⟩, -⟩ := σ.2
  have val : ∀ s ∈ Icc (0 : ℝ) 1,
      G (![1 - s, s], b) = (if s = 0 then F₀ else F₁).1.toFun b := fun s hs => by
    have := hφ ⟨![1 - s, s], Fin.forall_fin_two.2 ⟨by simp [hs.2], by simp [hs.1]⟩, by simp⟩ b
    rw [hσ] at this
    exact this.trans (by simp)
  have h := EqOn.of_subset_closure (f := fun s : ℝ => G (![1 - s, s], b))
    (g := fun _ => F₁.1.toFun b) (s := Ioo 0 1) (t := Icc 0 1)
    (fun s hs => by simpa [hs.1.ne'] using val s (Ioo_subset_Icc_self hs))
    (hG.continuous.comp (by fun_prop)).continuousOn continuousOn_const Ioo_subset_Icc_self
    (closure_Ioo zero_ne_one).ge (left_mem_Icc.2 zero_le_one)
  exact hb (by simpa using (val 0 (left_mem_Icc.2 zero_le_one)).symm.trans h)

/-- Non-instance: the constant function with a frame that jumps is not a `1`-simplex. A family on
`Δ¹` equal to `F` at the vertex `(1, 0)` and to `F'` elsewhere, where `F'` has the function of `F`
and, at a critical point `b` of index `≥ 1`, another first framing vector (e.g. `F'` is `F` with
its frame negated), is not a `1`-simplex. Catches a simplex condition that constrains only the
functions, so that the framing vectors may jump in `t` (the frames of a fixed function then form a
codiscrete, contractible simplicial set instead of one of the homotopy type of `O(i)`).
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem framedFunctionSSet_frame_jump (W : RelBordism IB X X') (F F' : W.FramedFunctions)
    (hF : F'.1.toFun = F.1.toFun) (b : W.carrier) (hb : ¬ IsRegularPoint IB 𝓘(ℝ) F.1.toFun b)
    (hi : 0 < morseIndex IB F.1.toFun b) (hne : F'.1.framingVector b 0 ≠ F.1.framingVector b 0)
    (σ : W.framedFunctionSSet _⦋1⦌)
    (hσ : ∀ t : stdSimplex ℝ (Fin 2), σ.1 t = if t.1 1 = 0 then F else F') : False := by
  obtain ⟨-, hc, -⟩ := σ.2
  let π : ℝ → ℝ := fun s => (projIcc 0 1 zero_le_one s : ℝ)
  have hπ : ∀ s, 0 ≤ π s ∧ π s ≤ 1 := fun s => (projIcc 0 1 zero_le_one s).2
  let g : ℝ → stdSimplex ℝ (Fin 2) := fun s =>
    ⟨![1 - π s, π s], Fin.forall_fin_two.2 ⟨by simp [(hπ s).2], by simp [(hπ s).1]⟩, by simp⟩
  have hg : Continuous g := Continuous.subtype_mk (by
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)
    · exact continuous_subtype_val.comp continuous_projIcc) _
  have hg₀ : σ.1 (g 0) = F := by
    rw [hσ, if_pos (by simp [g, π])]
  have hg₁ : ∀ s ∈ Ioo (0 : ℝ) 1, σ.1 (g s) = F' := fun s hs => by
    rw [hσ, if_neg]
    simp [g, π, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs), hs.1.ne']
  have hS : ∀ s ∈ Ioo (0 : ℝ) 1, ¬ IsRegularPoint IB 𝓘(ℝ) (σ.1 (g s)).1.toFun b ∧
      0 < morseIndex IB (σ.1 (g s)).1.toFun b := fun s hs => by
    rw [hg₁ s hs, hF]
    exact ⟨hb, hi⟩
  have h₀ : ¬ IsRegularPoint IB 𝓘(ℝ) (σ.1 (g 0)).1.toFun b ∧
      0 < morseIndex IB (σ.1 (g 0)).1.toFun b := by
    rw [hg₀]
    exact ⟨hb, hi⟩
  have hlim := ((hc 0 (g 0, b) h₀).comp (hg.prodMk continuous_const).continuousWithinAt
    (s := Ioo (0 : ℝ) 1) fun s hs => hS s hs).tendsto
  have := left_nhdsWithin_Ioo_neBot (zero_lt_one (α := ℝ))
  have hconst : Tendsto (fun _ : ℝ => (⟨b, F'.1.framingVector b 0⟩ : TangentBundle IB W.carrier))
      (𝓝[Ioo 0 1] 0) (𝓝 ⟨b, F.1.framingVector b 0⟩) := by
    refine (hlim.congr' ?_).trans (by rw [Function.comp_apply, hg₀])
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply, hg₁ s hs]
  have hv := (tendsto_const_nhds_iff (X := EB)).1
    (((FiberBundle.totalSpaceMk_isInducing EB (TangentSpace IB) b).tendsto_nhds_iff).2 hconst)
  exact hne hv

open Classical in
/-- A `1`-simplex `σ` of Igusa's simplicial set whose two vertices differ gives a path in
`Fun^fr(B)` between two distinct points: its realization `|Δ¹| → Fun^fr(B)` separates the vertices
of `|Δ¹|`. Distinctness is read off through the adjunction `sSetTopAdj`, from the continuous
barycentric coordinate `|K| → ℝ` of the vertex `σ(1)`. Catches a carrier that records the set of
framed functions (e.g. with the discrete topology) instead of the realization: a continuous
map from the connected `|Δ¹|` to a discrete space is constant.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem framedFunctionSpace_exists_path_ne (W : RelBordism IB X X')
    (σ : W.framedFunctionSSet _⦋1⦌) (hσ : σ.1 (stdSimplex.vertex 0) ≠ σ.1 (stdSimplex.vertex 1)) :
    ∃ γ : C(SimplexCategory.toTop.{u}.obj ⦋1⦌, W.framedFunctionSpace),
      γ (ULift.up (stdSimplex.vertex 0)) ≠ γ (ULift.up (stdSimplex.vertex 1)) ∧
        Joined (γ (ULift.up (stdSimplex.vertex 0))) (γ (ULift.up (stdSimplex.vertex 1))) := by
  let ι := SSet.toTopSimplex.inv.app ⦋1⦌ ≫ SSet.toTop.map (SSet.yonedaEquiv.symm σ)
  refine ⟨ι.hom, fun h => ?_,
    (PathConnectedSpace.joined (X := SimplexCategory.toTop.{u}.obj ⦋1⦌) _ _).map ι.hom.continuous⟩
  let g : W.FramedFunctions → ℝ := fun F => if F = σ.1 (stdSimplex.vertex 1) then 1 else 0
  let bary : W.framedFunctionSSet ⟶ TopCat.toSSet.obj (TopCat.of (ULift.{u} ℝ)) :=
    { app n := TypeCat.ofHom fun x => (TopCat.toSSetObjEquiv _ n).symm
        ⟨fun t => ULift.up (∑ i, t.1 i * g (x.1 (stdSimplex.vertex i))),
          continuous_uliftUp.comp (continuous_finsetSum _ fun i _ =>
            ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)⟩
      naturality n m θ := by
        ext x
        apply (TopCat.toSSetObjEquiv _ _).injective
        ext t
        change ∑ i, t.1 i * g (x.1 (stdSimplex.map θ.unop.toOrderHom (stdSimplex.vertex i))) =
          ∑ j, (stdSimplex.map θ.unop.toOrderHom t).1 j * g (x.1 (stdSimplex.vertex j))
        simp only [stdSimplex.map_vertex]
        rw [← Finset.sum_fiberwise Finset.univ θ.unop.toOrderHom]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (stdSimplex.map θ.unop.toOrderHom t).1 j = _ from
          FunOnFinite.linearMap_apply_apply ℝ ℝ _ t.1 j, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.1 hi).2] }
  let e := (sSetTopAdj.homEquiv _ _).symm bary
  have key : ∀ z, e (ι (ULift.up z)) = ULift.up (∑ i, z.1 i * g (σ.1 (stdSimplex.vertex i))) := by
    intro z
    have h₁ := congr_arg (fun φ => (TopCat.toSSetObjEquiv _ _ (φ.app (Opposite.op ⦋1⦌) σ)) z)
      ((sSetTopAdj.homEquiv _ _).apply_symm_apply bary)
    rw [Adjunction.homEquiv_unit] at h₁
    rw [show ι = ((sSetTopAdj.unit.app _).app _ σ).down from
      (sSetTopAdj_unit_app_app_down _ _ σ).symm]
    exact h₁
  have h₂ := congr_arg ULift.down ((key (stdSimplex.vertex 0)).symm.trans
    ((congr_arg e.hom h).trans (key (stdSimplex.vertex 1))))
  simp [g, Fin.sum_univ_two, hσ] at h₂

/-- For `k < 0` a `k`-typical framed function in `Fun(B)` has no critical point (Example 3.4.11).
Catches typicality shifted by one (`(k+1)`-typical), which allows minima for `k = −1`.
Catalogue: qt-def-the-1-category-b-k-m-of-bordisms-with-k-typical-framed-funct. -/
theorem typicalFramedFunctions_isRegularPoint_of_neg {W : RelBordism IB X X'} {k : ℤ}
    (hk : k < 0) (F : W.TypicalFramedFunctions k) (b : W.carrier) :
    IsRegularPoint IB 𝓘(ℝ) F.1.toFun b := by
  by_contra hb
  rcases F.2.2 b hb with ⟨-, h⟩ | ⟨m, hm, -⟩ <;> omega

/-- A framed function in `Fun(B)` whose critical points are all nondegenerate of index `≤ k` is
`k`-typical (Definition 3.4.9 (i), index exactly `k` admitted). Catches typicality with a strict
bound on the nondegenerate index, or with a condition beyond `Fun(B)` and (i)-(ii).
Catalogue: qt-def-the-1-category-b-k-m-of-bordisms-with-k-typical-framed-funct. -/
theorem exists_typicalFramedFunctions_of_nondegenerate {W : RelBordism IB X X'} {k : ℤ}
    (F : W.FramedFunctions)
    (hF : ∀ b, ¬ IsRegularPoint IB 𝓘(ℝ) F.1.toFun b →
      IsNondegenerateCriticalPoint IB F.1.toFun b ∧ (morseIndex IB F.1.toFun b : ℤ) ≤ k) :
    ∃ G : W.TypicalFramedFunctions k, G.1 = F.1 :=
  ⟨⟨F.1, F.2, fun b hb => Or.inl (hF b hb)⟩, rfl⟩

/-- A `k`-typical framed function lies in `Fun(B)`: it vanishes on the incoming boundary `X`.
Catches `k`-typical framed functions on `B` not required to be adapted to the bordism.
Catalogue: qt-def-the-1-category-b-k-m-of-bordisms-with-k-typical-framed-funct. -/
theorem typicalFramedFunctions_apply_incoming {W : RelBordism IB X X'} {k : ℤ}
    (F : W.TypicalFramedFunctions k) (x : X.carrier) : F.1.toFun (W.incoming x) = 0 :=
  isAdapted_apply_incoming F.2.1 x

/-- Regarding a `k`-typical framed function as `k'`-typical keeps the framed function (function and
framing). Catches an identification that reframes (e.g. negates the framing vectors).
Catalogue: qt-not-identifying-alpha-k-with-its-image-in-b-k-for-k-k-and-the-k. -/
theorem toTypical_val {W : RelBordism IB X X'} {k k' : ℤ} (hk : k ≤ k')
    (F : W.TypicalFramedFunctions k) : (F.toTypical hk).1 = F.1 :=
  rfl

/-- Identifying in `B_{k'}` and then in `B_{k''}` is identifying in `B_{k''}`. Catches a reframing
identification (negating the frame twice is not negating it once).
Catalogue: qt-not-identifying-alpha-k-with-its-image-in-b-k-for-k-k-and-the-k. -/
theorem toTypical_trans {W : RelBordism IB X X'} {k k' k'' : ℤ} (h₁ : k ≤ k') (h₂ : k' ≤ k'')
    (F : W.TypicalFramedFunctions k) :
    (F.toTypical h₁).toTypical h₂ = F.toTypical (h₁.trans h₂) :=
  rfl

/-- The extended chart of `[0, 1]` at `⊥ = 0` sends `⊥` to `0`. -/
theorem extend_chartAt_bot :
    (chartAt (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)).extend (𝓡∂ 1) ⊥ = 0 := by
  rw [Icc_chartedSpaceChartAt_of_le_top (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 from zero_lt_one)]
  exact IccLeftChart_extend_bot

/-- The extended chart of `[0, 1]` at `⊤ = 1` sends `⊤` to `0`. -/
theorem extend_chartAt_top :
    (chartAt (EuclideanHalfSpace 1) (⊤ : Icc (0 : ℝ) 1)).extend (𝓡∂ 1) ⊤ = 0 := by
  rw [Icc_chartedSpaceChartAt_of_top_le le_rfl]
  exact IccRightChart_extend_top

/-- A continuous injection `f` of a compact `0`-manifold `P` (charted on `ℝ⁰`) into
`[0, 1]` whose values are sent to `0` by their extended charts (i.e. `f` takes only the values `0`
and `1`) is a smooth embedding: at each point it is the inclusion `ℝ⁰ → ℝ⁰ × ℝ¹ ≃ ℝ¹` in charts,
and a continuous injection of a compact space into a Hausdorff space is a closed embedding. -/
theorem isSmoothEmbedding_toIcc {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) P] [IsManifold (𝓡 0) ∞ P] [CompactSpace P]
    (f : P → Icc (0 : ℝ) 1) (hf : Continuous f) (hinj : Function.Injective f)
    (hend : ∀ p, (chartAt (EuclideanHalfSpace 1) (f p)).extend (𝓡∂ 1) (f p) = 0) :
    IsSmoothEmbedding (𝓡 0) (𝓡∂ 1) ∞ f :=
  ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun p =>
    IsImmersionAtOfComplement.mk_of_continuousAt hf.continuousAt
      (ContinuousLinearEquiv.uniqueProd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 0)))
      (chartAt _ p) (chartAt _ (f p)) (mem_chart_source _ _) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) fun u _ => by
        obtain rfl : u = (chartAt (EuclideanSpace ℝ (Fin 0)) p).extend (𝓡 0) p :=
          Subsingleton.elim _ _
        simp only [Function.comp_apply]
        rw [(chartAt _ p).extend_left_inv (mem_chart_source _ _), hend p]
        simp,
    (hf.isClosedEmbedding hinj).isEmbedding⟩

/-- The empty `(-1)`-manifold `M = ∅` as a charted space on `ℝ⁰`. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) PEmpty.{1} := ChartedSpace.empty _ _

/-- Degenerate (`M = ∅`): the point `ℝ⁰` as an object of `B(∅)`, a closed `0`-manifold (`n = 1`).
An `abbrev` so that `pointBounded.carrier` unfolds to `ℝ⁰` for instance search. -/
abbrev pointBounded : BoundedManifold (𝓡 0) PEmpty.{1} (𝓡 0) where
  carrier := EuclideanSpace ℝ (Fin 0)
  compactSpace := Finite.compactSpace
  boundaryMap := fun m => m.elim
  isSmoothEmbedding :=
    ⟨IsImmersionOfComplement.isImmersion (F := Unit) fun m => m.elim, .of_subsingleton _⟩
  range_boundaryMap := by
    rw [range_eq_empty, ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- Degenerate witness of `RelBordism` (the file's degenerate case `M = ∅`, `n = 1`): the interval
`[0, 1]` as a bordism `pt → pt` in `B(∅)`, in at `0`, out at `1`, with the empty collar
`∅ × [0, 1] → [0, 1]`; its boundary `{0, 1}` is `X ⊔ X'`. It shows the fields are jointly
satisfiable and clears nothing else: the genuine case (`M = pt ⊔ pt`, the square
`[0, 1]² : [0, 1] → [0, 1]`) needs a compact manifold with corners, which Mathlib lacks. -/
def intervalRelEmpty : RelBordism (𝓡∂ 1) pointBounded pointBounded where
  carrier := Icc (0 : ℝ) 1
  incoming := fun _ => ⊥
  outgoing := fun _ => ⊤
  collar := fun p => p.1.elim
  isSmoothEmbedding_incoming := isSmoothEmbedding_toIcc _ continuous_const
    (fun _ _ _ => Subsingleton.elim _ _) fun _ => extend_chartAt_bot
  isSmoothEmbedding_outgoing := isSmoothEmbedding_toIcc _ continuous_const
    (fun _ _ _ => Subsingleton.elim _ _) fun _ => extend_chartAt_top
  isSmoothEmbedding_collar :=
    ⟨IsImmersionOfComplement.isImmersion (F := Unit) fun p => p.1.elim, .of_subsingleton _⟩
  disjoint_range := by
    rw [range_const, range_const, disjoint_singleton]
    intro h
    have := congrArg Subtype.val h
    norm_num at this
  collar_zero := fun m => m.elim
  collar_one := fun m => m.elim
  boundary_eq := by
    rw [boundary_Icc, range_const, range_const, range_eq_empty, union_empty, singleton_union]

/-- The degenerate bordism's total space is the interval. -/
theorem intervalRelEmpty_carrier : intervalRelEmpty.carrier = Icc (0 : ℝ) 1 := rfl

namespace PrepWitness

/-- The closed `0`-manifold `M = pt ⊔ pt = ℝ⁰ ⊕ ℝ⁰` (Mathlib's `ChartedSpace.sum` and
`IsManifold.disjointUnion`). -/
abbrev TwoPts : Type := EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)

/-- `ℝ⁰` is compact (it is a point). -/
instance instCompactSpaceEuclideanFinZero : CompactSpace (EuclideanSpace ℝ (Fin 0)) :=
  Finite.compactSpace

/-- `pt ⊔ pt` has two points. -/
theorem natCard_twoPts : Nat.card TwoPts = 2 := by
  rw [Nat.card_sum, Nat.card_unique (α := EuclideanSpace ℝ (Fin 0))]

/-- The identification `pt ⊔ pt ≃ ∂[0, 1]`: the first point to `0`, the second to `1`. -/
def ends : TwoPts → Icc (0 : ℝ) 1 :=
  Sum.elim (fun _ => ⊥) (fun _ => ⊤)

theorem continuous_ends : Continuous ends := by
  unfold ends
  exact continuous_const.sumElim continuous_const

theorem ends_injective : Function.Injective ends := by
  rintro (p | p) (q | q) h
  · exact congrArg Sum.inl (Subsingleton.elim p q)
  · have := congrArg Subtype.val h
    norm_num [ends] at this
  · have := congrArg Subtype.val h
    norm_num [ends] at this
  · exact congrArg Sum.inr (Subsingleton.elim p q)

/-- The two ends are exactly the boundary of `[0, 1]`. -/
theorem range_ends : range ends = (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) := by
  unfold ends
  rw [Sum.elim_range, range_const, range_const, boundary_Icc, singleton_union]

/-- `pt ⊔ pt → [0, 1]` is a smooth embedding onto the boundary. -/
theorem isSmoothEmbedding_ends : IsSmoothEmbedding (𝓡 0) (𝓡∂ 1) ∞ ends :=
  isSmoothEmbedding_toIcc ends continuous_ends ends_injective <| by
    rintro (p | p)
    · exact extend_chartAt_bot
    · exact extend_chartAt_top

/-- At an end point `c` of `[0, 1]` (its extended chart sends it to `0`), the slice
`x ↦ (x, c)` is a smooth embedding `[0, 1] → [0, 1]²`: in product charts it is `u ↦ (u, 0)`. -/
theorem isSmoothEmbedding_slice (c : Icc (0 : ℝ) 1)
    (hc : (chartAt (EuclideanHalfSpace 1) c).extend (𝓡∂ 1) c = 0) :
    IsSmoothEmbedding (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ (fun x : Icc (0 : ℝ) 1 => (x, c)) :=
  ⟨IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun x =>
    IsImmersionAtOfComplement.mk_of_continuousAt (by fun_prop) (ContinuousLinearEquiv.refl ℝ _)
      (chartAt _ x) ((chartAt _ x).prod (chartAt _ c)) (mem_chart_source _ _)
      ⟨mem_chart_source _ _, mem_chart_source _ _⟩
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas (x, c))
      fun u hu => by
        rw [Function.comp_apply, Function.comp_apply, OpenPartialHomeomorph.extend_prod,
          PartialEquiv.prod_coe]
        dsimp only
        rw [((chartAt _ x).extend (𝓡∂ 1)).right_inv hu, hc]
        rfl,
    ((continuous_id.prodMk continuous_const).isClosedEmbedding
      fun a b h => (Prod.ext_iff.1 h).1).isEmbedding⟩

end PrepWitness

/-- The interval `[0, 1]` as an object of `B(pt ⊔ pt)` (`n = 2`): a compact `1`-manifold with
boundary with the diffeomorphism `∂[0, 1] = {0, 1} ≃ pt ⊔ pt` (Lurie, §3.4 (i), p. 70). The
`𝓡 0 = ℝ⁰` in its type is the model of the `0`-manifold `M = pt ⊔ pt` (dimension `n − 2 = 0`),
not a degenerate parameter: `M` has two points (`PrepWitness.natCard_twoPts`) and `X` has
non-empty boundary.
Catalogue: qt-con-1-category-b-m-of-n-1-manifolds-with-boundary-m. -/
def intervalBounded_prepWitness : BoundedManifold (𝓡 0) PrepWitness.TwoPts (𝓡∂ 1) where
  carrier := Icc (0 : ℝ) 1
  boundaryMap := PrepWitness.ends
  isSmoothEmbedding := PrepWitness.isSmoothEmbedding_ends
  range_boundaryMap := PrepWitness.range_ends

/-- The boundary of the object `[0, 1]` has two points (`∂X ≃ M = pt ⊔ pt`).
Catalogue: qt-con-1-category-b-m-of-n-1-manifolds-with-boundary-m. -/
theorem natCard_boundary_intervalBounded_prepWitness :
    Nat.card ((𝓡∂ 1).boundary intervalBounded_prepWitness.carrier) = 2 := by
  rw [← intervalBounded_prepWitness.range_boundaryMap,
    Nat.card_range_of_injective (f := intervalBounded_prepWitness.boundaryMap)
      PrepWitness.ends_injective, PrepWitness.natCard_twoPts]

/-- The square `[0, 1]² : [0, 1] → [0, 1]`, a 1-morphism of `B(pt ⊔ pt)` (`n = 2`, Lurie, §3.4
(ii), p. 70): the compact manifold with corners `[0, 1] × [0, 1]` on `(𝓡∂ 1).prod (𝓡∂ 1)`, in
along the bottom edge `[0, 1] × {0}`, out along the top edge `[0, 1] × {1}`, and trivial along
`M = pt ⊔ pt`: the collar `(pt ⊔ pt) × [0, 1] ≃ {0, 1} × [0, 1]` is the two vertical edges, so
`∂B = X ∪ (M × [0, 1]) ∪ X'`.
Catalogue: qt-con-1-category-b-m-of-n-1-manifolds-with-boundary-m. -/
def squareRel_prepWitness :
    RelBordism ((𝓡∂ 1).prod (𝓡∂ 1)) intervalBounded_prepWitness intervalBounded_prepWitness where
  carrier := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1
  incoming := fun x => (x, ⊥)
  outgoing := fun x => (x, ⊤)
  collar := Prod.map PrepWitness.ends id
  isSmoothEmbedding_incoming := PrepWitness.isSmoothEmbedding_slice ⊥ extend_chartAt_bot
  isSmoothEmbedding_outgoing := PrepWitness.isSmoothEmbedding_slice ⊤ extend_chartAt_top
  isSmoothEmbedding_collar := PrepWitness.isSmoothEmbedding_ends.prodMap IsSmoothEmbedding.id
  disjoint_range := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    have := congrArg (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => (p.2 : ℝ)) h
    norm_num at this
  collar_zero := fun _ => rfl
  collar_one := fun _ => rfl
  boundary_eq := by
    rw [ModelWithCorners.boundary_prod, range_prodMap, PrepWitness.range_ends, range_id,
      boundary_Icc]
    ext ⟨a, b⟩
    change (a ∈ univ ∧ b ∈ ({⊥, ⊤} : Set _)) ∨ (a ∈ ({⊥, ⊤} : Set _) ∧ b ∈ univ) ↔ _
    simp only [mem_union, Set.mem_prod, mem_univ, mem_insert_iff, mem_singleton_iff, mem_range,
      true_and, and_true]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl))
      · exact Or.inl (Or.inl ⟨a, rfl⟩)
      · exact Or.inr ⟨a, rfl⟩
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
    · rintro ((⟨y, h⟩ | h | h) | ⟨y, h⟩)
      · exact Or.inl (Or.inl (congrArg Prod.snd h).symm)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr (congrArg Prod.snd h).symm)

/-- The collar of the square sends the first point of `M` to the left edge and the second
to the right edge, so the collar is not empty (unlike `intervalRelEmpty`).
Catalogue: qt-con-1-category-b-m-of-n-1-manifolds-with-boundary-m. -/
theorem squareRel_prepWitness_collar (x y : EuclideanSpace ℝ (Fin 0)) (t : unitInterval) :
    squareRel_prepWitness.collar (Sum.inl x, t) = (⊥, t) ∧
      squareRel_prepWitness.collar (Sum.inr y, t) = (⊤, t) :=
  ⟨rfl, rfl⟩

end FramedFunctionBordismSanity

namespace FramedFunctionBordismSanity

/-- The height `(x, y) ↦ y` on the square, as a smooth function.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
def squareHeight : C^∞⟮(𝓡∂ 1).prod (𝓡∂ 1), Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun q => (q.2 : ℝ), contMDiff_subtypeVal_Icc.comp contMDiff_snd⟩

/-- Every point of the square, boundary and corners included, is a regular point of the height:
its derivative sends the vertical unit vector `(0, 1)` to `1`.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem isRegularPoint_squareHeight (p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) :
    IsRegularPoint ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ)
      (squareHeight : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → ℝ) p := by
  have h₁ : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have h₂ : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) p := mdifferentiableAt_snd
  have hd : mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) (Subtype.val ∘ Prod.snd) p
      (((0 : TangentSpace (𝓡∂ 1) p.1), (1 : TangentSpace (𝓡∂ 1) p.2)) :
        TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) p) = 1 := by
    rw [mfderiv_comp p h₁ h₂, mfderiv_snd]
    exact mfderiv_subtypeVal_Icc_one p.2
  refine ⟨h₁.comp p h₂, fun (r : ℝ) => ⟨r •
    (((0 : TangentSpace (𝓡∂ 1) p.1), (1 : TangentSpace (𝓡∂ 1) p.2)) :
      TangentSpace ((𝓡∂ 1).prod (𝓡∂ 1)) p), ?_⟩⟩
  change mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) (Subtype.val ∘ Prod.snd) p _ = r
  exact ((mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) (Subtype.val ∘ Prod.snd) p).map_smul r _).trans
    ((congrArg (fun x => r • x) hd).trans (mul_one r))

/-- The height on the square as a framed function (Igusa): a generalized Morse function without
critical points, so its framing is empty.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
def squareHeightFramed : FramedFunction ((𝓡∂ 1).prod (𝓡∂ 1)) squareRel_prepWitness.carrier where
  toFun := squareHeight
  isGeneralizedMorse b := Or.inl (isRegularPoint_squareHeight b)
  frame b hb := (hb (isRegularPoint_squareHeight b)).elim
  hessian_frame b hb := (hb (isRegularPoint_squareHeight b)).elim

/-- The height lies in `Fun(B)` for the square: values in `[0, 1]`, `0` exactly on the incoming
edge, `1` exactly on the outgoing edge, the collar coordinate on the vertical edges, and no
critical point on `∂B`.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem isAdapted_squareHeightFramed :
    squareRel_prepWitness.IsAdapted squareHeightFramed.toFun := by
  refine ⟨?_, ?_, ?_, fun _ => rfl, fun b _ => isRegularPoint_squareHeight b⟩
  · rintro _ ⟨q, rfl⟩
    exact q.2.2
  · ext q
    constructor
    · intro h
      exact ⟨q.1, Prod.ext rfl (Subtype.ext (show (0 : ℝ) = q.2 from h.symm))⟩
    · rintro ⟨y, rfl⟩
      exact rfl
  · ext q
    constructor
    · intro h
      exact ⟨q.1, Prod.ext rfl (Subtype.ext (show (1 : ℝ) = q.2 from h.symm))⟩
    · rintro ⟨y, rfl⟩
      exact rfl

/-- The height `(x, y) ↦ y` as an element of `Fun^fr(B)`'s vertex set for the square
`[0, 1]² : [0, 1] → [0, 1]`, a genuine 1-morphism of `B(pt ⊔ pt)`.
Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
def squareHeightFramedFunction : RelBordism.FramedFunctions squareRel_prepWitness :=
  ⟨squareHeightFramed, isAdapted_squareHeightFramed⟩

/-- The framed functions in `Fun(B)` on the square `[0, 1]² : [0, 1] → [0, 1]` include the
height `(x, y) ↦ y` (the explicit element `squareHeightFramedFunction`), so the type is not the
empty fallback. Catalogue: qt-con-space-of-framed-functions-fun-fr-b-igusa. -/
theorem framedFunctions_squareRel_height :
    ∃ F : RelBordism.FramedFunctions squareRel_prepWitness,
      ∀ q : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1, F.1.toFun q = (q.2 : ℝ) :=
  ⟨squareHeightFramedFunction, fun _ => rfl⟩

end FramedFunctionBordismSanity

import Canon.AlgebraicTopology.Spectrum.DiagramSpace
import Canon.AlgebraicTopology.Spectrum.DiagramSpace.Sanity
import Mathlib.Analysis.InnerProductSpace.Adjoint

universe u

open CategoryTheory MonoidalCategory Topology

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.DiagramSpace

/-- The first-summand inclusion `ℝ → ℝ ⊕ ℝ`, `x ↦ (x, 0)`, as a morphism of `I_c`: a linear
isometry which is not an isomorphism. -/
def realLineInl : LinearIsometryCat.Hom LinearIsometryCat.realLine
    (LinearIsometryCat.realLine ⊗ LinearIsometryCat.realLine) :=
  ⟨{ toLinearMap := (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ ℝ ℝ
     norm_map' := fun x => WithLp.norm_toLp_fst 2 ℝ ℝ x }⟩

/-- An inner product space with its colimit topology (helper type synonym). -/
def Colim (V : Type u) : Type u := V

variable {V W : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The colimit topology on `Colim V`. -/
instance : TopologicalSpace (Colim V) := CoordinateFree.colimitTopology V

/-- `V → Colim V`. -/
def ofV (x : V) : Colim V := x

/-- `Colim V → V`. -/
def toV (x : Colim V) : V := x

/-- The colimit topology is finer than the norm topology. -/
theorem continuous_toV : Continuous (toV : Colim V → V) :=
  continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 continuous_subtype_val

/-- A finite-dimensional subspace maps continuously into the colimit topology. -/
theorem continuous_ofV_val (U : Submodule ℝ V) [FiniteDimensional ℝ U] :
    Continuous fun u : U => ofV (u : V) :=
  continuous_iSup_rng (i := ⟨U, inferInstance⟩) continuous_coinduced_rng

/-- A norm-continuous map into a finite-dimensional subspace is continuous into the colimit
topology. -/
theorem continuous_ofV_comp {S : Type*} [TopologicalSpace S] (h : S → V) (hc : Continuous h)
    (U : Submodule ℝ V) [FiniteDimensional ℝ U] (hr : ∀ s, h s ∈ U) :
    Continuous fun s => ofV (h s) :=
  (continuous_ofV_val U).comp (hc.subtype_mk hr)

/-- Closed sets of the colimit topology. -/
theorem isClosed_colim_iff {s : Set (Colim V)} :
    IsClosed s ↔ ∀ U : Submodule ℝ V, FiniteDimensional ℝ U →
      IsClosed ((fun u : U => ofV (u : V)) ⁻¹' s) := by
  have key := isClosed_iSup_iff (s := (show Set V from s)) (t := fun U :
    {U : Submodule ℝ V // FiniteDimensional ℝ U} =>
      TopologicalSpace.coinduced ((↑) : U.1 → V) inferInstance)
  refine key.trans ⟨fun h U hU => isClosed_coinduced.1 (h ⟨U, hU⟩),
    fun h U => isClosed_coinduced.2 (h U.1 U.2)⟩

/-- A compact subset of the colimit topology lies in a finite-dimensional subspace. -/
theorem exists_finiteDimensional_of_isCompact {K : Set (Colim V)} (hK : IsCompact K) :
    ∃ U : Submodule ℝ V, FiniteDimensional ℝ U ∧ ∀ x ∈ K, toV x ∈ U := by
  obtain ⟨B, hBK, hspan, hli⟩ := exists_linearIndependent ℝ (show Set V from K)
  have hB : ∀ A ⊆ B, IsClosed (show Set (Colim V) from A) := by
    intro A hA
    rw [isClosed_colim_iff]
    intro U hU
    have hli' : LinearIndependent ℝ
        (fun a : ((fun u : U => ofV (u : V)) ⁻¹' (show Set (Colim V) from A)) => (a : U)) := by
      apply LinearIndependent.of_comp U.subtype
      exact hli.comp (fun a : ((fun u : U => ofV (u : V)) ⁻¹' (show Set (Colim V) from A)) =>
        (⟨(a.1 : V), hA a.2⟩ : B)) fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun c : B => (c : V)) h))
    have := hli'.finite
    exact (Set.toFinite _).isClosed
  have hBc : IsCompact (show Set (Colim V) from B) := hK.of_isClosed_subset (hB B le_rfl) hBK
  have hBfin : B.Finite := hBc.finite
    (isDiscrete_iff_forall_mem_exists_isClosed.2 fun s hs => ⟨s, hB s hs, Set.inter_eq_left.2 hs⟩)
  refine ⟨Submodule.span ℝ B, FiniteDimensional.span_of_finite ℝ hBfin, fun x hx => ?_⟩
  rw [hspan]
  exact Submodule.subset_span hx

/-- On a finite-dimensional space the colimit topology is the norm topology. -/
theorem colimitTopology_eq_of_finiteDimensional [FiniteDimensional ℝ V] :
    CoordinateFree.colimitTopology V = (inferInstance : TopologicalSpace V) := by
  refine le_antisymm (iSup_le fun _ => continuous_iff_coinduced_le.1 continuous_subtype_val)
    (le_iSup_of_le ⟨⊤, inferInstance⟩ fun s hs => ?_)
  rw [isOpen_coinduced, isOpen_induced_iff] at hs
  obtain ⟨o, ho, hos⟩ := hs
  have hsurj : Function.Surjective ((↑) : (⊤ : Submodule ℝ V) → V) :=
    fun x => ⟨⟨x, Submodule.mem_top⟩, rfl⟩
  rwa [← hsurj.preimage_injective hos]

/-- A linear isometry as a continuous map of colimit topologies. -/
def isoMap (f : V →ₗᵢ[ℝ] W) : C(Colim V, Colim W) :=
  ⟨fun x => ofV (f (toV x)), @ContinuousMap.continuous_toFun V W (CoordinateFree.colimitTopology V)
    (CoordinateFree.colimitTopology W) (CoordinateFree.LinearIsometrySpace.toContinuousMap ⟨f⟩)⟩

/-- `J(V, W) → C(V, W)` is continuous. -/
theorem continuous_isoMap :
    Continuous fun f : CoordinateFree.LinearIsometrySpace V W => isoMap f.toLinearIsometry :=
  continuous_induced_dom

/-- A linear isometry is a closed embedding of colimit topologies. -/
theorem isClosedEmbedding_isoMap (f : V →ₗᵢ[ℝ] W) : IsClosedEmbedding (isoMap f) := by
  refine .of_continuous_injective_isClosedMap (isoMap f).continuous f.injective fun C hC => ?_
  rw [isClosed_colim_iff]
  intro U hU
  let U' : Submodule ℝ V := U.comap f.toLinearMap
  let ψ : U' →ₗ[ℝ] U := f.toLinearMap.restrict fun x hx => hx
  have hψ : Function.Injective ψ := fun a b h =>
    Subtype.ext (f.injective (congrArg Subtype.val h))
  have : FiniteDimensional ℝ U' := Module.Finite.of_injective ψ hψ
  have hC' := isClosed_colim_iff.1 hC U' inferInstance
  have hcl := (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hψ)).isClosedMap _
    hC'
  convert hcl using 1
  ext u
  constructor
  · rintro ⟨c, hc, hcu⟩
    have hmem : toV c ∈ U' := by
      change f (toV c) ∈ U
      rw [show f (toV c) = (u : W) from hcu]
      exact u.2
    exact ⟨⟨toV c, hmem⟩, hc, Subtype.ext hcu⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨ofV (c : V), hc, rfl⟩

/-- The functor `V ↦ V` (colimit topology), `f ↦ f`, from `I_c` to `Top`. -/
def identityFunctor : LinearIsometryCat.{u} ⥤ TopCat.{u} where
  obj V := TopCat.of (Colim V)
  map f := TopCat.ofHom (isoMap f.hom)

/-- The Whitney sum `V × W → V ⊕ W`, `(v, w) ↦ (v, w)`, and unit `0` of `V ↦ V`. -/
instance identityFunctorLaxBraided : (identityFunctor.{u} ⋙ forget TopCat.{u}).LaxBraided where
  ε := TypeCat.ofHom fun _ => ofV (V := PUnit.{u + 1}) PUnit.unit
  μ V W := TypeCat.ofHom fun p => ofV (V := WithLp 2 (V × W)) (WithLp.toLp 2 (toV p.1, toV p.2))
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl
  braided _ _ := rfl

/-- The `I_c`-FCP `V ↦ V`: each inner product space with its colimit topology, linear
isometries acting by themselves, Whitney sum `V × W → V ⊕ W` the identity of the orthogonal
sum, unit `0`. It is a commutative monoid in `I_c`-spaces (strong symmetric monoidal), every
structure map is a closed embedding, and each `W` is the union (with the colimit topology) of
its finite-dimensional subspaces. -/
def identityFCP : IcFCP.{u} where
  toFunctor := identityFunctor
  laxBraided := inferInstance
  continuous_μ U V := continuous_from_compactlyGenerated _ fun S g => by
    obtain ⟨U0, hU0, hU⟩ := exists_finiteDimensional_of_isCompact (V := U.carrier)
      (isCompact_range (continuous_fst.comp g.continuous))
    obtain ⟨V0, hV0, hV⟩ := exists_finiteDimensional_of_isCompact (V := V.carrier)
      (isCompact_range (continuous_snd.comp g.continuous))
    let L : (U0 × V0) →ₗ[ℝ] WithLp 2 (U × V) :=
      (WithLp.linearEquiv 2 ℝ (U × V)).symm.toLinearMap ∘ₗ U0.subtype.prodMap V0.subtype
    exact continuous_ofV_comp (V := WithLp 2 (U × V))
      (fun s => WithLp.toLp 2 (toV (V := U.carrier) (g s).1, toV (V := V.carrier) (g s).2))
      ((WithLp.prod_continuous_toLp 2 U V).comp
        (((continuous_toV (V := U.carrier)).comp (continuous_fst.comp g.continuous)).prodMk
          ((continuous_toV (V := V.carrier)).comp (continuous_snd.comp g.continuous))))
      (LinearMap.range L) fun s => ⟨(⟨_, hU _ ⟨s, rfl⟩⟩, ⟨_, hV _ ⟨s, rfl⟩⟩), rfl⟩
  isContinuousFunctor V W := continuous_from_compactlyGenerated _ fun S g => by
    obtain ⟨V0, hV0, hV⟩ := exists_finiteDimensional_of_isCompact (V := V.carrier)
      (isCompact_range (continuous_snd.comp g.continuous))
    let i0 : C(V0, Colim V) := ⟨fun u => ofV (u : V), continuous_ofV_val V0⟩
    have h1 : Continuous fun s => (isoMap (g s).1.toLinearIsometry).comp i0 :=
      (ContinuousMap.continuous_precomp i0).comp
        (continuous_isoMap.comp (continuous_fst.comp g.continuous))
    have h2 : Continuous fun s => (⟨toV (V := V.carrier) (g s).2, hV _ ⟨s, rfl⟩⟩ : V0) :=
      ((continuous_toV (V := V.carrier)).comp (continuous_snd.comp g.continuous)).subtype_mk _
    exact continuous_eval.comp (h1.prodMk h2)
  isClosedEmbedding_map f := isClosedEmbedding_isoMap f.hom
  iUnion_range W := Set.eq_univ_of_forall fun x => Set.mem_iUnion₂.2
    ⟨Submodule.span ℝ {toV (V := W.carrier) x},
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _),
      ofV (⟨toV x, Submodule.mem_span_singleton_self _⟩ :
        Submodule.span ℝ {toV (V := W.carrier) x}),
      rfl⟩
  str_eq_iSup W := by
    refine (iSup_subtype (p := fun U : Submodule ℝ W => FiniteDimensional ℝ U)
      (f := fun U => TopologicalSpace.coinduced ((↑) : U.1 → W) inferInstance)).trans
      (iSup_congr fun U => iSup_congr fun hU => ?_)
    exact congrArg _ (colimitTopology_eq_of_finiteDimensional (V := U)).symm

open OnePoint RealInnerProductSpace in
/-- Neighbourhoods of `∞` in `S^W` for finite-dimensional `W`, by norms. -/
theorem tendsto_nhds_infty_iff [FiniteDimensional ℝ W] {X : Type*} {l : Filter X}
    {h : X → OnePoint W} :
    Filter.Tendsto h l (nhds (∞ : OnePoint W)) ↔
      ∀ R : ℝ, ∀ᶠ x in l, ∀ w : W, h x = (w : OnePoint W) → R < ‖w‖ := by
  rw [(OnePoint.hasBasis_nhds_infty).tendsto_right_iff]
  constructor
  · intro H R
    have hK : IsClosed (Metric.closedBall (0 : W) R) ∧ IsCompact (Metric.closedBall (0 : W) R) :=
      ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩
    filter_upwards [H _ hK] with x hx w hw
    rw [hw] at hx
    rcases hx with ⟨y, hy, hyw⟩ | hx
    swap
    · exact absurd hx (OnePoint.coe_ne_infty w)
    rw [← OnePoint.coe_injective hyw]
    simpa using hy
  · intro H K hK
    obtain ⟨R, hR⟩ := hK.2.isBounded.subset_closedBall 0
    filter_upwards [H R] with x hx
    induction hx' : h x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe w =>
      refine Or.inl ⟨w, fun hw => ?_, rfl⟩
      have := hx w hx'
      have := hR hw
      simp at this
      linarith

open OnePoint in
/-- `(y, r) ↦ φ y + r` on `S^V × W → S^W`, `∞ ↦ ∞`. -/
theorem continuous_smashCombine [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (φ : V →ₗᵢ[ℝ] W) :
    Continuous fun p : OnePoint V × W => p.1.elim ∞ fun v' => ((φ v' + p.2 : W) : OnePoint W) := by
  refine continuous_iff_continuousAt.2 fun ⟨y, r⟩ => ?_
  induction y using OnePoint.rec with
  | infty =>
    change Filter.Tendsto _ _ (nhds (∞ : OnePoint W))
    rw [tendsto_nhds_infty_iff]
    intro R
    have h1 := (tendsto_nhds_infty_iff.1 (Filter.tendsto_id (x := nhds (∞ : OnePoint V))))
      (R + ‖r‖ + 1)
    have h2 : ∀ᶠ r' in nhds r, dist r' r < 1 := Metric.ball_mem_nhds r one_pos
    rw [nhds_prod_eq]
    filter_upwards [h1.prod_mk h2] with ⟨y', r'⟩ ⟨hy, hr⟩ u hu
    induction y' using OnePoint.rec with
    | infty => exact absurd hu (OnePoint.infty_ne_coe u)
    | coe v =>
      have hu' : φ v + r' = u := OnePoint.coe_injective hu
      subst hu'
      have hv := hy v rfl
      have h3 : ‖φ v‖ - ‖r'‖ ≤ ‖φ v + r'‖ := by
        have := norm_sub_le (φ v + r') r'
        rw [add_sub_cancel_right] at this
        linarith
      have h4 : ‖r'‖ ≤ ‖r‖ + 1 := by
        have := norm_le_norm_add_norm_sub' r' r
        rw [← dist_eq_norm] at this
        linarith
      rw [φ.norm_map] at h3
      linarith
  | coe v =>
    have he : Topology.IsOpenEmbedding (Prod.map ((↑) : V → OnePoint V) (id : W → W)) :=
      OnePoint.isOpenEmbedding_coe.prodMap Topology.IsOpenEmbedding.id
    change ContinuousAt _ (Prod.map ((↑) : V → OnePoint V) (id : W → W) (v, r))
    refine he.continuousAt_iff.1 ?_
    exact (OnePoint.continuous_coe.comp
      ((φ.continuous.comp continuous_fst).add continuous_snd)).continuousAt

open OnePoint in
/-- `φ f φ⁻¹ ∧ id` as a function `S^W → S^W`, for an isometry `φ : V → W` of
finite-dimensional spaces and a based self-map `f` of `S^V`. -/
def smashExt [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (φ : V →ₗᵢ[ℝ] W)
    (f : OnePoint V → OnePoint V) : OnePoint W → OnePoint W := fun x =>
  x.elim ∞ fun w =>
    (f (LinearMap.adjoint φ.toLinearMap w : V)).elim ∞ fun v' =>
      ((φ v' + (w - φ (LinearMap.adjoint φ.toLinearMap w)) : W) : OnePoint W)

open OnePoint RealInnerProductSpace in
/-- `φ f φ⁻¹ ∧ id` is continuous when `f` is a based map. -/
theorem continuous_smashExt [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (φ : V →ₗᵢ[ℝ] W) {f : OnePoint V → OnePoint V} (hf : Continuous f) (hf0 : f ∞ = ∞) :
    Continuous (smashExt φ f) := by
  set P := LinearMap.adjoint φ.toLinearMap
  have hPc : Continuous P := P.continuous_of_finiteDimensional
  have hφc : Continuous φ := φ.continuous
  have hpyth : ∀ w : W, ‖w‖ ≤ ‖P w‖ + ‖w - φ (P w)‖ := fun w => by
    calc ‖w‖ = ‖φ (P w) + (w - φ (P w))‖ := by rw [add_sub_cancel]
      _ ≤ ‖φ (P w)‖ + ‖w - φ (P w)‖ := norm_add_le _ _
      _ = ‖P w‖ + ‖w - φ (P w)‖ := by rw [φ.norm_map]
  have hout : ∀ (w : W) (v' : V), ‖w - φ (P w)‖ ≤ ‖φ v' + (w - φ (P w))‖ ∧
      ‖v'‖ ≤ ‖φ v' + (w - φ (P w))‖ := by
    intro w v'
    have horth : inner ℝ (φ v') (w - φ (P w)) = 0 := by
      rw [inner_sub_right, ← LinearIsometry.coe_toLinearMap, ← LinearMap.adjoint_inner_right,
        LinearIsometry.coe_toLinearMap, φ.inner_map_map]
      simp [P]
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [φ.norm_map] at h2
    constructor <;>
    nlinarith [norm_nonneg (φ v' + (w - φ (P w))), norm_nonneg (w - φ (P w)),
      norm_nonneg v', sq_nonneg ‖v'‖]
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, show smashExt φ f ∞ = ∞ from rfl, tendsto_nhds_infty_iff]
    intro R
    have hft : Filter.Tendsto f (nhds ∞) (nhds ∞) := by
      have := hf.tendsto ∞
      rwa [hf0] at this
    have hV := (tendsto_nhds_infty_iff.1 hft) R
    have hV' : ∀ᶠ v : V in Bornology.cobounded V, ∀ v' : V, f (v : OnePoint V) = (v' : OnePoint V) →
        R < ‖v'‖ := by
      rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
        ← OnePoint.comap_coe_nhds_infty]
      exact Filter.eventually_comap.2 (hV.mono fun y hy v hv => hv ▸ hy)
    rw [← comap_norm_atTop, Filter.eventually_comap, Filter.eventually_atTop] at hV'
    obtain ⟨R', hR'⟩ := hV'
    rw [OnePoint.nhds_infty_eq, Filter.eventually_sup, Filter.eventually_pure]
    refine ⟨?_, fun u hu => absurd hu.symm (OnePoint.coe_ne_infty u)⟩
    rw [Filter.eventually_map, Filter.coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    refine Filter.eventually_comap.2 (Filter.eventually_atTop.2 ⟨R' + R + 1, ?_⟩)
    intro b hb w hwb u hu
    change (f (P w : OnePoint V)).elim ∞ (fun v' => ((φ v' + (w - φ (P w)) : W) : OnePoint W))
      = u at hu
    induction hfw : f (P w : OnePoint V) using OnePoint.rec with
    | infty => rw [hfw] at hu; exact absurd hu (OnePoint.infty_ne_coe u)
    | coe v' =>
      rw [hfw] at hu
      have hu' := OnePoint.coe_injective hu
      subst hu'
      obtain ⟨h1, h2⟩ := hout w v'
      by_cases hPw : R' ≤ ‖P w‖
      · exact (hR' _ hPw (P w) rfl v' hfw).trans_le h2
      · have := hpyth w
        linarith
  | coe w =>
    rw [OnePoint.continuousAt_coe]
    have hin : Continuous fun w : W => (f (P w : OnePoint V), w - φ (P w)) :=
      (hf.comp (OnePoint.continuous_coe.comp hPc)).prodMk (continuous_id.sub (hφc.comp hPc))
    exact ((continuous_smashCombine φ).comp hin).continuousAt

end HT.Witnesses.AlgebraicTopology.Spectrum.DiagramSpace

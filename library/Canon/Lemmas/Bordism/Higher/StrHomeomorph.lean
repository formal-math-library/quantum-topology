import Canon.Bordism.Higher.StrSimplex
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.TangentSpace

/-!
# Fibrewise linear bijections from the vertical tangent bundle onto a vector bundle

Let `M` be a family of embedded bordisms over an extended simplex, `E` a vector bundle over a
space `X`, `base` a map from `M` to `X`, and let a linear isomorphism from the vertical tangent
space of `M` onto the fibre of `E` be given at every point of `M`.  If the map that these data
define from the vertical tangent bundle of `M` to the total space of `E` is continuous, then the
map to the pullback of `E` along `base` is a homeomorphism: the inverse is continuous as well.
The proof uses that the vertical tangent spaces of a family of embedded bordisms form a closed
family, and that the unit ball of `ℝ^r × ℝ^d` is compact.  This is how the structured simplices
of the library are built: `HigherBord.StrSimplex.ofContinuous` makes a structured simplex from
these data.  Conversely the map from the vertical tangent bundle of a structured simplex to the
total space of `E` is continuous, `HigherBord.StrSimplex.continuous_triv`.
-/

open Bundle Filter Topology

namespace HigherBord

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function that vanishes on `M` near a point `y` of `M` at which `M` has a local equation has
a derivative at `y` that kills the tangent space of `M` at `y`. -/
theorem fderiv_apply_eq_zero_of_mem_tangentSpace [CompleteSpace E] {M : Set E} {y v : E}
    {c c' : ℕ} {G : E → Fin c' → ℝ} (hG : IsLocalEquation M y G) (hy : y ∈ M)
    {F : E → Fin c → ℝ} (hF : DifferentiableAt ℝ F y) {U : Set E} (hU : U ∈ 𝓝 y)
    (hFU : ∀ z ∈ M ∩ U, F z = 0) (hv : v ∈ tangentSpace M y) : fderiv ℝ F y v = 0 := by
  rw [tangentSpace_eq_ker hG hy] at hv
  obtain ⟨γ, hγ, h0, hM⟩ := hG.exists_curve hy (by simpa using hv)
  have hcont : Tendsto γ (𝓝 0) (𝓝 y) := h0 ▸ hγ.continuousAt.tendsto
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), F (γ t) = 0 := by
    filter_upwards [hM, hcont hU] with t ht htU
    exact hFU _ ⟨ht, htU⟩
  have hd : HasFDerivAt F (fderiv ℝ F y) (γ 0) := by
    rw [h0]
    exact hF.hasFDerivAt
  have h1 : HasDerivAt (F ∘ γ) (fderiv ℝ F y v) 0 := hd.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (F ∘ γ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : Fin c → ℝ)).congr_of_eventuallyEq hev
  exact h1.unique h2

/-- The tangent spaces of a submanifold form a closed family: a limit of vectors tangent to `M`
at points of `M` that tend to a point `x` of `M` is tangent to `M` at `x`. -/
theorem mem_tangentSpace_of_tendsto [CompleteSpace E] {M : Set E}
    (hM : ∀ y ∈ M, ∃ (c : ℕ) (G : E → Fin c → ℝ), IsLocalEquation M y G) {x : E} (hx : x ∈ M)
    {α : Type*} {f : Filter α} [f.NeBot] {y v : α → E} {w : E}
    (hy : Tendsto y f (𝓝 x)) (hyM : ∀ᶠ a in f, y a ∈ M)
    (hv : ∀ᶠ a in f, v a ∈ tangentSpace M (y a)) (hvw : Tendsto v f (𝓝 w)) :
    w ∈ tangentSpace M x := by
  obtain ⟨c, F, hF⟩ := hM x hx
  rw [tangentSpace_eq_ker hF hx]
  obtain ⟨hsm, -, U, hU, hxU, hMU⟩ := hF
  have hcont : Continuous fun p : E × E => fderiv ℝ F p.1 p.2 := by
    have h1 : Continuous (fderiv ℝ F) := hsm.continuous_fderiv (by simp)
    exact (h1.comp continuous_fst).clm_apply continuous_snd
  have hlim : Tendsto (fun a => fderiv ℝ F (y a) (v a)) f (𝓝 (fderiv ℝ F x w)) :=
    (hcont.tendsto (x, w)).comp (hy.prodMk_nhds hvw)
  have hzero : ∀ᶠ a in f, fderiv ℝ F (y a) (v a) = 0 := by
    filter_upwards [hyM, hv, hy (hU.mem_nhds hxU)] with a haM hav haU
    obtain ⟨c', G, hG⟩ := hM _ haM
    refine fderiv_apply_eq_zero_of_mem_tangentSpace hG haM (hsm.differentiable (by simp) _)
      (hU.mem_nhds haU) ?_ hav
    intro z hz
    have : z ∈ F ⁻¹' {0} ∩ U := hMU ▸ hz
    exact this.1
  have h0 := tendsto_nhds_unique hlim (tendsto_nhds_of_eventually_eq hzero)
  simpa using h0

end Closed

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The vertical tangent spaces of a family of embedded bordisms form a closed family: a limit of
vertical tangent vectors at points of the family that tend to a point `x` of the family is a
vertical tangent vector at `x`. -/
theorem PBordSimplex.mem_verticalSpace_of_tendsto (σ : PBordSimplex r n d k l) {x : Total r d l}
    (hx : x ∈ σ.M) {α : Type*} {f : Filter α} [f.NeBot] {y : α → Total r d l}
    {v : α → (Fin r → ℝ) × (Fin d → ℝ)} {w : (Fin r → ℝ) × (Fin d → ℝ)}
    (hy : Tendsto y f (𝓝 x)) (hyM : ∀ᶠ a in f, y a ∈ σ.M)
    (hv : ∀ᶠ a in f, v a ∈ verticalSpace σ.M (y a)) (hvw : Tendsto v f (𝓝 w)) :
    w ∈ verticalSpace σ.M x := by
  unfold verticalSpace at hv ⊢
  rw [Submodule.mem_comap]
  have hL : Continuous fun a : (Fin r → ℝ) × (Fin d → ℝ) =>
      (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))) a :=
    LinearMap.continuous_of_finiteDimensional _
  refine mem_tangentSpace_of_tendsto (M := Total.toAmbient '' σ.M) ?_ ⟨x, hx, rfl⟩
    (y := fun a => (y a).toAmbient)
    (v := fun a => (LinearMap.prodMap LinearMap.id
      (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))) (v a))
    ((Total.continuous_toAmbient.tendsto x).comp hy) ?_ ?_ ((hL.tendsto w).comp hvw)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion z hz
    exact ⟨c, F, hF⟩
  · filter_upwards [hyM] with a ha
    exact ⟨_, ha, rfl⟩
  · filter_upwards [hv] with a ha
    exact ha

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The map from the total space of the vertical tangent bundle of a structured simplex to the
total space of the bundle `E` is continuous. -/
theorem StrSimplex.continuous_triv (σ : StrSimplex F E r n d k l) :
    Continuous fun p : verticalBundle σ.M =>
      TotalSpace.mk' F (σ.base ⟨p.1.1, p.2.1⟩) (σ.triv ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩) :=
  (Pullback.continuous_lift F E σ.base).comp σ.isHomeomorph_triv.continuous

/-- A continuous map from the vertical tangent bundle of a family of embedded bordisms to the
total space of a vector bundle `E` that is a linear isomorphism on every fibre gives a
topological embedding of the vertical tangent bundle into the product of the total space of the
family and of the total space of `E`. -/
theorem PBordSimplex.isEmbedding_of_continuous (τ : PBordSimplex r n d k l) (base : τ.M → X)
    (triv : ∀ x : τ.M, verticalSpace τ.M x ≃ₗ[ℝ] E (base x))
    (hcont : Continuous fun q : verticalBundle τ.M =>
      TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)) :
    IsEmbedding fun q : verticalBundle τ.M => ((q.1.1 : Total r d l),
      TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)) := by
  set tot : verticalBundle τ.M → TotalSpace F E := fun q =>
    TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) with htot_def
  have hΦc : Continuous fun q : verticalBundle τ.M => ((q.1.1 : Total r d l), tot q) :=
    (continuous_fst.comp continuous_subtype_val).prodMk hcont
  have hinj : Function.Injective fun q : verticalBundle τ.M =>
      ((q.1.1 : Total r d l), tot q) := by
    rintro ⟨⟨x, v⟩, hx, hv⟩ ⟨⟨x', v'⟩, hx', hv'⟩ h
    have h1 : x = x' := congrArg Prod.fst h
    subst h1
    have h2 : tot ⟨(x, v), hx, hv⟩ = tot ⟨(x, v'), hx', hv'⟩ := congrArg Prod.snd h
    have h3 := (triv ⟨x, hx⟩).injective (TotalSpace.mk_inj.mp h2)
    have h4 : v = v' := congrArg Subtype.val h3
    subst h4
    rfl
  refine ⟨isInducing_iff_nhds.2 fun q₀ => le_antisymm (hΦc.tendsto q₀).le_comap ?_, hinj⟩
  rw [le_iff_ultrafilter]
  intro 𝒰 h𝒰
  have hΦ : Tendsto (fun q : verticalBundle τ.M => ((q.1.1 : Total r d l), tot q)) 𝒰
      (𝓝 (q₀.1.1, tot q₀)) := tendsto_iff_comap.2 h𝒰
  have hx : Tendsto (fun q : verticalBundle τ.M => (q.1.1 : Total r d l)) 𝒰 (𝓝 q₀.1.1) :=
    (continuous_fst.tendsto (q₀.1.1, tot q₀)).comp hΦ
  have htot : Tendsto tot 𝒰 (𝓝 (tot q₀)) :=
    (continuous_snd.tendsto (q₀.1.1, tot q₀)).comp hΦ
  -- the rescaled vectors
  let t : verticalBundle τ.M → ℝ := fun q => (max 1 ‖q.1.2‖)⁻¹
  let u : verticalBundle τ.M → (Fin r → ℝ) × (Fin d → ℝ) := fun q => t q • q.1.2
  have ht0 : ∀ q, 0 < t q := fun q => inv_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))
  have ht1 : ∀ q, t q ≤ 1 := fun q => inv_le_one_of_one_le₀ (le_max_left _ _)
  have hnorm : ∀ q, max ‖u q‖ (t q) = 1 := by
    intro q
    have hu : ‖u q‖ = t q * ‖q.1.2‖ := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 q)]
    rcases le_total ‖q.1.2‖ 1 with h | h
    · have ht : t q = 1 := by simp [t, max_eq_left h]
      rw [hu, ht, one_mul, max_eq_right h]
    · have ht : t q = ‖q.1.2‖⁻¹ := by simp [t, max_eq_right h]
      have hpos : 0 < ‖q.1.2‖ := lt_of_lt_of_le one_pos h
      rw [hu, ht, inv_mul_cancel₀ hpos.ne', max_eq_left (inv_le_one_of_one_le₀ h)]
  have hmemK : ∀ q, (u q, t q) ∈ Metric.closedBall (0 : (Fin r → ℝ) × (Fin d → ℝ)) 1 ×ˢ
      Set.Icc (0 : ℝ) 1 := by
    intro q
    refine ⟨?_, (ht0 q).le, ht1 q⟩
    rw [mem_closedBall_zero_iff]
    exact (le_max_left _ _).trans (hnorm q).le
  have hK : IsCompact (Metric.closedBall (0 : (Fin r → ℝ) × (Fin d → ℝ)) 1 ×ˢ
      Set.Icc (0 : ℝ) 1) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨⟨us, ts⟩, -, hlim⟩ := hK.ultrafilter_le_nhds (𝒰.map fun q => (u q, t q))
    (by
      rw [Ultrafilter.coe_map]
      exact le_principal_iff.2 (mem_map.2 (Eventually.of_forall hmemK)))
  have hut : Tendsto (fun q => (u q, t q)) 𝒰 (𝓝 (us, ts)) := hlim
  have hu : Tendsto u 𝒰 (𝓝 us) := (continuous_fst.tendsto (us, ts)).comp hut
  have ht : Tendsto t 𝒰 (𝓝 ts) := (continuous_snd.tendsto (us, ts)).comp hut
  -- the limit of the rescaled vectors is vertical
  have hus : us ∈ verticalSpace τ.M q₀.1.1 :=
    τ.mem_verticalSpace_of_tendsto q₀.2.1 hx
      (Eventually.of_forall fun q => q.2.1)
      (Eventually.of_forall fun q => Submodule.smul_mem _ _ q.2.2) hu
  let q' : verticalBundle τ.M → verticalBundle τ.M :=
    fun q => ⟨(q.1.1, u q), q.2.1, Submodule.smul_mem _ _ q.2.2⟩
  let qs : verticalBundle τ.M := ⟨(q₀.1.1, us), q₀.2.1, hus⟩
  have hq' : Tendsto q' 𝒰 (𝓝 qs) := tendsto_subtype_rng.2 (hx.prodMk_nhds hu)
  have htot' : Tendsto (fun q => tot (q' q)) 𝒰 (𝓝 (tot qs)) :=
    (hcont.tendsto qs).comp hq'
  -- read in a trivialisation of the bundle
  let b₀ : X := base ⟨q₀.1.1, q₀.2.1⟩
  let e := trivializationAt F E b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E b₀
  have hsrc₀ : tot q₀ ∈ e.source := e.mem_source.2 hb₀
  have hsrcs : tot qs ∈ e.source := e.mem_source.2 hb₀
  have hφ : Tendsto (fun q => (e (tot q)).2) 𝒰 (𝓝 (e (tot q₀)).2) :=
    ((e.tendsto_nhds_iff hsrc₀).1 htot).2
  have hφ' : Tendsto (fun q => (e (tot (q' q))).2) 𝒰 (𝓝 (e (tot qs)).2) :=
    ((e.tendsto_nhds_iff hsrcs).1 htot').2
  have hev : ∀ᶠ q in (𝒰 : Filter (verticalBundle τ.M)),
      (e (tot (q' q))).2 = t q • (e (tot q)).2 := by
    filter_upwards [htot (e.open_source.mem_nhds hsrc₀)] with q hq
    have hb : base ⟨q.1.1, q.2.1⟩ ∈ e.baseSet := e.mem_source.1 hq
    have hlin := e.linear ℝ hb
    have h1 : triv ⟨q.1.1, q.2.1⟩ ⟨u q, Submodule.smul_mem _ _ q.2.2⟩ =
        t q • triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩ := by
      rw [← map_smul]
      rfl
    change (e ⟨base ⟨q.1.1, q.2.1⟩, triv ⟨q.1.1, q.2.1⟩
      ⟨u q, Submodule.smul_mem _ _ q.2.2⟩⟩).2 = _
    rw [h1]
    exact hlin.map_smul _ _
  have heq : (e (tot qs)).2 = ts • (e (tot q₀)).2 :=
    tendsto_nhds_unique (hφ'.congr' hev) (ht.smul hφ)
  -- hence the limit is a multiple of the vector at `q₀`
  have hus' : us = ts • q₀.1.2 := by
    have hlin := e.linear ℝ hb₀
    have h1 : (e (tot qs)).2 =
        (e ⟨b₀, triv ⟨q₀.1.1, q₀.2.1⟩ (ts • ⟨q₀.1.2, q₀.2.2⟩)⟩).2 := by
      rw [heq, map_smul]
      exact (hlin.map_smul _ _).symm
    have h2 : triv ⟨q₀.1.1, q₀.2.1⟩ ⟨us, hus⟩ =
        triv ⟨q₀.1.1, q₀.2.1⟩ (ts • ⟨q₀.1.2, q₀.2.2⟩) :=
      (e.continuousLinearEquivAt ℝ b₀ hb₀).injective h1
    exact congrArg Subtype.val ((triv ⟨q₀.1.1, q₀.2.1⟩).injective h2)
  have hts : ts ≠ 0 := by
    intro h0
    have h1 : Tendsto (fun q => max ‖u q‖ (t q)) 𝒰 (𝓝 (max ‖us‖ ts)) := hu.norm.max ht
    have h2 : max ‖us‖ ts = 1 :=
      tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun q => (hnorm q).symm)
    rw [hus', h0, zero_smul, norm_zero, max_self] at h2
    exact zero_ne_one h2
  have hv : Tendsto (fun q : verticalBundle τ.M => q.1.2) 𝒰 (𝓝 q₀.1.2) := by
    have h1 : Tendsto (fun q => (t q)⁻¹ • u q) 𝒰 (𝓝 (ts⁻¹ • us)) := (ht.inv₀ hts).smul hu
    have h2 : ts⁻¹ • us = q₀.1.2 := by rw [hus', smul_smul, inv_mul_cancel₀ hts, one_smul]
    rw [h2] at h1
    refine h1.congr fun q => ?_
    simp only [u, smul_smul, inv_mul_cancel₀ (ht0 q).ne', one_smul]
  exact tendsto_id'.1 (tendsto_subtype_rng.2 (hx.prodMk_nhds hv))

/-- A continuous map from the vertical tangent bundle of a family of embedded bordisms to the
total space of a vector bundle `E` that is a linear isomorphism on every fibre is an isomorphism
of vector bundles onto the pullback of `E`: the map from the vertical tangent bundle to the
total space of the pullback of `E` along the map to the base is a homeomorphism. -/
theorem PBordSimplex.isHomeomorph_of_continuous (τ : PBordSimplex r n d k l) (base : τ.M → X)
    (triv : ∀ x : τ.M, verticalSpace τ.M x ≃ₗ[ℝ] E (base x))
    (hcont : Continuous fun q : verticalBundle τ.M =>
      TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)) :
    IsHomeomorph fun q : verticalBundle τ.M =>
      (TotalSpace.mk' F (⟨q.1.1, q.2.1⟩ : τ.M) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :
        TotalSpace F (Bundle.Pullback base E)) := by
  rw [isHomeomorph_iff_isEmbedding_surjective]
  have hemb := τ.isEmbedding_of_continuous base triv hcont
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- the topology is induced
    have hι : IsInducing (fun p : τ.M × TotalSpace F E => ((p.1 : Total r d l), p.2)) :=
      (IsInducing.subtypeVal.prodMap IsInducing.id)
    have h1 : IsInducing ((fun p : τ.M × TotalSpace F E => ((p.1 : Total r d l), p.2)) ∘
        (pullbackTotalSpaceEmbedding base : TotalSpace F (Bundle.Pullback base E) → _)) :=
      hι.comp (inducing_pullbackTotalSpaceEmbedding F E base)
    exact (h1.of_comp_iff).1 hemb.isInducing
  · intro q q' h
    apply hemb.injective
    have h1 := congrArg (fun z : TotalSpace F (Bundle.Pullback base E) =>
      (((z.proj : τ.M) : Total r d l), Pullback.lift base z)) h
    exact h1
  · rintro ⟨x, e⟩
    refine ⟨⟨((x : Total r d l), (((triv x).symm e : verticalSpace τ.M x) :
      (Fin r → ℝ) × (Fin d → ℝ))), x.2, ((triv x).symm e).2⟩, ?_⟩
    exact congrArg (fun y : E (base x) =>
      (TotalSpace.mk' F x y : TotalSpace F (Bundle.Pullback base E)))
      ((triv x).apply_symm_apply e)

/-- The structured simplex given by a simplex `τ` of embedded bordisms, a continuous map `base`
from its total space to `X` and linear isomorphisms `triv x` from the vertical tangent spaces
onto the fibres of `E` that together form a continuous map from the vertical tangent bundle to
the total space of `E`; this map is then a homeomorphism onto the pullback of `E`. -/
def StrSimplex.ofContinuous (τ : PBordSimplex r n d k l) (base : τ.M → X)
    (hbase : Continuous base) (triv : ∀ x : τ.M, verticalSpace τ.M x ≃ₗ[ℝ] E (base x))
    (hcont : Continuous fun q : verticalBundle τ.M =>
      TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)) :
    StrSimplex F E r n d k l where
  toPBordSimplex := τ
  base := base
  continuous_base := hbase
  triv := triv
  isHomeomorph_triv := τ.isHomeomorph_of_continuous base triv hcont

end HigherBord

import Canon.Lemmas.CobordismLurie.FibrewiseBounded.Operations
import Canon.Lemmas.Bordism.Higher.StrSimplex

/-!
# Pullback, cutting and union of fibrewise bounded structured families

A continuous fibrewise linear bijection from the vertical tangent bundle of a set submersed onto
the extended simplex onto a vector bundle is an isomorphism onto the pullback.  Hence the
pullback, the part over selected boxes and the disjoint union of fibrewise bounded structured
families exist, and their graphs are the preimage, the part and the union of the graphs.
-/

open Bundle Filter Topology HigherBord

namespace CobordismLurie

variable {r n d l m : ℕ} {k k' : Fin d → ℕ}

/-- The vertical tangent spaces of a set submersed onto the extended simplex form a closed
family: a limit of vertical tangent vectors at points of the family that tend to a point `x` of
the family is a vertical tangent vector at `x`. -/
theorem mem_verticalSpace_of_tendsto {M : Set (Total r d l)}
    (hsub : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l)
      (simplexDirection l) x.toAmbient) {x : Total r d l}
    (hx : x ∈ M) {α : Type*} {f : Filter α} [f.NeBot] {y : α → Total r d l}
    {v : α → (Fin r → ℝ) × (Fin d → ℝ)} {w : (Fin r → ℝ) × (Fin d → ℝ)}
    (hy : Tendsto y f (𝓝 x)) (hyM : ∀ᶠ a in f, y a ∈ M)
    (hv : ∀ᶠ a in f, v a ∈ verticalSpace M (y a)) (hvw : Tendsto v f (𝓝 w)) :
    w ∈ verticalSpace M x := by
  unfold verticalSpace at hv ⊢
  rw [Submodule.mem_comap]
  have hL : Continuous fun a : (Fin r → ℝ) × (Fin d → ℝ) =>
      (LinearMap.prodMap LinearMap.id (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))) a :=
    LinearMap.continuous_of_finiteDimensional _
  refine mem_tangentSpace_of_tendsto (M := Total.toAmbient '' M) ?_ ⟨x, hx, rfl⟩
    (y := fun a => (y a).toAmbient)
    (v := fun a => (LinearMap.prodMap LinearMap.id
      (LinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ))) (v a))
    ((Total.continuous_toAmbient.tendsto x).comp hy) ?_ ?_ ((hL.tendsto w).comp hvw)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨-, c, F, -, hF, -⟩ := hsub z hz
    exact ⟨c, F, hF⟩
  · filter_upwards [hyM] with a ha
    exact ⟨_, ha, rfl⟩
  · filter_upwards [hv] with a ha
    exact ha

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- A continuous map from the vertical tangent bundle of a set submersed onto the simplex to the
total space of a vector bundle `E` that is a linear isomorphism on every fibre gives a
topological embedding of the vertical tangent bundle into the product of the total space of the
family and of the total space of `E`. -/
theorem isEmbedding_verticalBundle {M : Set (Total r d l)}
    (hsub : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l)
      (simplexDirection l) x.toAmbient) (base : M → X)
    (triv : ∀ x : M, verticalSpace M x ≃ₗ[ℝ] E (base x))
    (hcont : Continuous fun q : verticalBundle M =>
      TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)) :
    IsEmbedding fun q : verticalBundle M => ((q.1.1 : Total r d l),
      TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)) := by
  set tot : verticalBundle M → TotalSpace F E := fun q =>
    TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) with htot_def
  have hΦc : Continuous fun q : verticalBundle M => ((q.1.1 : Total r d l), tot q) :=
    (continuous_fst.comp continuous_subtype_val).prodMk hcont
  have hinj : Function.Injective fun q : verticalBundle M =>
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
  have hΦ : Tendsto (fun q : verticalBundle M => ((q.1.1 : Total r d l), tot q)) 𝒰
      (𝓝 (q₀.1.1, tot q₀)) := tendsto_iff_comap.2 h𝒰
  have hx : Tendsto (fun q : verticalBundle M => (q.1.1 : Total r d l)) 𝒰 (𝓝 q₀.1.1) :=
    (continuous_fst.tendsto (q₀.1.1, tot q₀)).comp hΦ
  have htot : Tendsto tot 𝒰 (𝓝 (tot q₀)) :=
    (continuous_snd.tendsto (q₀.1.1, tot q₀)).comp hΦ
  -- the rescaled vectors
  let t : verticalBundle M → ℝ := fun q => (max 1 ‖q.1.2‖)⁻¹
  let u : verticalBundle M → (Fin r → ℝ) × (Fin d → ℝ) := fun q => t q • q.1.2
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
  have hus : us ∈ verticalSpace M q₀.1.1 :=
    mem_verticalSpace_of_tendsto hsub q₀.2.1 hx
      (Eventually.of_forall fun q => q.2.1)
      (Eventually.of_forall fun q => Submodule.smul_mem _ _ q.2.2) hu
  let q' : verticalBundle M → verticalBundle M :=
    fun q => ⟨(q.1.1, u q), q.2.1, Submodule.smul_mem _ _ q.2.2⟩
  let qs : verticalBundle M := ⟨(q₀.1.1, us), q₀.2.1, hus⟩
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
  have hev : ∀ᶠ q in (𝒰 : Filter (verticalBundle M)),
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
  have hv : Tendsto (fun q : verticalBundle M => q.1.2) 𝒰 (𝓝 q₀.1.2) := by
    have h1 : Tendsto (fun q => (t q)⁻¹ • u q) 𝒰 (𝓝 (ts⁻¹ • us)) := (ht.inv₀ hts).smul hu
    have h2 : ts⁻¹ • us = q₀.1.2 := by rw [hus', smul_smul, inv_mul_cancel₀ hts, one_smul]
    rw [h2] at h1
    refine h1.congr fun q => ?_
    simp only [u, smul_smul, inv_mul_cancel₀ (ht0 q).ne', one_smul]
  exact tendsto_id'.1 (tendsto_subtype_rng.2 (hx.prodMk_nhds hv))

/-- A continuous map from the vertical tangent bundle of a set submersed onto the simplex to the
total space of a vector bundle `E` that is a linear isomorphism on every fibre is an isomorphism
of vector bundles onto the pullback of `E`: the map from the vertical tangent bundle to the
total space of the pullback of `E` along the map to the base is a homeomorphism. -/
theorem isHomeomorph_verticalBundle {M : Set (Total r d l)}
    (hsub : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l)
      (simplexDirection l) x.toAmbient) (base : M → X)
    (triv : ∀ x : M, verticalSpace M x ≃ₗ[ℝ] E (base x))
    (hcont : Continuous fun q : verticalBundle M =>
      TotalSpace.mk' F (base ⟨q.1.1, q.2.1⟩) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩)) :
    IsHomeomorph fun q : verticalBundle M =>
      (TotalSpace.mk' F (⟨q.1.1, q.2.1⟩ : M) (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :
        TotalSpace F (Bundle.Pullback base E)) := by
  rw [isHomeomorph_iff_isEmbedding_surjective]
  have hemb := isEmbedding_verticalBundle hsub base triv hcont
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- the topology is induced
    have hι : IsInducing (fun p : M × TotalSpace F E => ((p.1 : Total r d l), p.2)) :=
      (IsInducing.subtypeVal.prodMap IsInducing.id)
    have h1 : IsInducing ((fun p : M × TotalSpace F E => ((p.1 : Total r d l), p.2)) ∘
        (pullbackTotalSpaceEmbedding base : TotalSpace F (Bundle.Pullback base E) → _)) :=
      hι.comp (inducing_pullbackTotalSpaceEmbedding F E base)
    exact (h1.of_comp_iff).1 hemb.isInducing
  · intro q q' h
    apply hemb.injective
    have h1 := congrArg (fun z : TotalSpace F (Bundle.Pullback base E) =>
      (((z.proj : M) : Total r d l), Pullback.lift base z)) h
    exact h1
  · rintro ⟨x, e⟩
    refine ⟨⟨((x : Total r d l), (((triv x).symm e : verticalSpace M x) :
      (Fin r → ℝ) × (Fin d → ℝ))), x.2, ((triv x).symm e).2⟩, ?_⟩
    exact congrArg (fun y : E (base x) =>
      (TotalSpace.mk' F x y : TotalSpace F (Bundle.Pullback base E)))
      ((triv x).apply_symm_apply e)


/-- In a finite family of disjoint fibrewise bounded families with the same intervals the
vertical tangent space of the union at a point of one of them is that of this one. -/
theorem FibPBordSimplex.verticalSpace_iUnion {ι : Type*} [Finite ι]
    (I : ∀ i : Fin d, IntSimplex (k i) l) (σ : ι → FibPBordSimplex r n d k l)
    (hI : ∀ β, (σ β).I = I) (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M))
    (β : ι) (x : Total r d l) (hx : x ∈ (σ β).M) :
    verticalSpace (⋃ γ, (σ γ).M) x = verticalSpace (σ β).M x := by
  obtain ⟨W, hW, hxW, hWeq⟩ := FibPBordSimplex.exists_isOpen_iUnion_inter I σ hI hdisj β x hx
  exact (verticalSpace_congr_inter hW hxW hWeq).symm

namespace FibStrSimplex

/-- The map from the vertical tangent bundle of a fibrewise bounded structured family to the
total space of `E` is continuous. -/
theorem continuous_total (σ : FibStrSimplex F E r n d k l) : Continuous σ.total :=
  (Pullback.continuous_lift F E σ.base).comp σ.isHomeomorph_triv.continuous

/-- The total map takes equal values at equal points. -/
theorem total_congr (σ : FibStrSimplex F E r n d k l) {q q' : verticalBundle σ.M}
    (h : q.1 = q'.1) : σ.total q = σ.total q' := by
  obtain rfl : q = q' := Subtype.ext h
  rfl

/-- The points under the graph of a structured family are the points of the family. -/
theorem image_graphInf (σ : FibStrSimplex F E r n d k l) :
    (fun z : GraphInf F E d l => z.1.1) '' σ.graphInf = Total.toInf '' σ.M := by
  ext y
  constructor
  · rintro ⟨z, ⟨q, rfl⟩, rfl⟩
    exact ⟨q.1.1, q.2.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩, rfl⟩

/-- The preimage of the graph under a map of extended simplices is the graph of a fibrewise
bounded structured family with the pulled back intervals. -/
theorem exists_spatial (σ : FibStrSimplex F E r n d k l) (f : Fin (m + 1) → Fin (l + 1)) :
    ∃ τ : FibStrSimplex F E r n d k m, (τ.I = fun i => (σ.I i).spatial f) ∧
      τ.graphInf = GraphInf.map f ⁻¹' σ.graphInf := by
  have hv : ∀ x : Total r d m, Total.map f x ∈ σ.M →
      verticalSpace (Total.map f ⁻¹' σ.M) x = verticalSpace σ.M (Total.map f x) :=
    fun x hx => verticalSpace_preimage_map σ.submersion f x hx
  let φ : verticalBundle (Total.map f ⁻¹' σ.M) → verticalBundle σ.M :=
    fun p => ⟨(Total.map f p.1.1, p.1.2), p.2.1, (hv p.1.1 p.2.1) ▸ p.2.2⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact ((Total.continuous_map f).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hsub : ∀ x ∈ Total.map f ⁻¹' σ.M, IsSubmersiveOnAt (n + m)
      (Total.toAmbient '' (Total.map f ⁻¹' σ.M)) (simplexProj r d m) (simplexDirection m)
      x.toAmbient := fun x hx => submersion_preimage_map σ.submersion f x hx
  let τ : FibStrSimplex F E r n d k m :=
    { I := fun i => (σ.I i).spatial f
      M := Total.map f ⁻¹' σ.M
      subset_box := fun x hx => σ.subset_box (Total.map f x) hx
      isBounded_fibre := σ.spatial_isBounded_fibre f
      isClosed := fun x hx hbox => σ.spatial_isClosed f x hx hbox
      proper := fun K hK hKc => σ.spatial_proper f K hK hKc
      submersion := hsub
      cut_submersive := fun i j x hx h1 h2 =>
        cut_preimage_map f i x (σ.cut_submersive i j _ hx h1 h2)
      base := fun x => σ.base ⟨Total.map f x.1, x.2⟩
      continuous_base := σ.continuous_base.comp
        (Continuous.subtype_mk ((Total.continuous_map f).comp continuous_subtype_val) _)
      triv := fun x => (LinearEquiv.ofEq _ _ (hv x.1 x.2)).trans
        (σ.triv ⟨Total.map f x.1, x.2⟩)
      isHomeomorph_triv :=
        isHomeomorph_verticalBundle hsub (fun x => σ.base ⟨Total.map f x.1, x.2⟩)
          (fun x => (LinearEquiv.ofEq _ _ (hv x.1 x.2)).trans (σ.triv ⟨Total.map f x.1, x.2⟩))
          (σ.continuous_total.comp hφ) }
  refine ⟨τ, rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨φ q, rfl⟩
  · rintro ⟨q', hq'⟩
    have h1 : q'.1.1.toInf = TotalInf.map f z.1.1 := congrArg (fun y => y.1.1) hq'
    have h2 : (extendZero r q'.1.2.1, q'.1.2.2) = z.1.2 := congrArg (fun y => y.1.2) hq'
    have h3 : σ.total q' = z.2 := congrArg Prod.snd hq'
    have hx : Total.map f (q'.1.1.1, z.1.1.2) = q'.1.1 := by
      have h4 : q'.1.1.2 = (TotalInf.map f z.1.1).2 := congrArg Prod.snd h1
      exact Prod.ext rfl h4.symm
    have hxM : Total.map f (q'.1.1.1, z.1.1.2) ∈ σ.M := hx ▸ q'.2.1
    have hu : q'.1.2 ∈ verticalSpace (Total.map f ⁻¹' σ.M) (q'.1.1.1, z.1.1.2) := by
      rw [hv _ hxM, hx]
      exact q'.2.2
    refine ⟨⟨((q'.1.1.1, z.1.1.2), q'.1.2), hxM, hu⟩, ?_⟩
    refine Prod.ext (Prod.ext ?_ h2) ?_
    · have h5 : extendZero r q'.1.1.1 = z.1.1.1 := congrArg Prod.fst h1
      exact Prod.ext h5 rfl
    · rw [← h3]
      exact σ.total_congr
        (show (φ ⟨((q'.1.1.1, z.1.1.2), q'.1.2), hxM, hu⟩).1 = q'.1 from Prod.ext hx rfl)

/-- The part of the graph over the boxes of selected intervals is the graph of a fibrewise
bounded structured family with these intervals. -/
theorem exists_reindex (σ : FibStrSimplex F E r n d k l)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    ∃ τ : FibStrSimplex F E r n d k' l, (τ.I = fun i => (σ.I i).reindex (g i)) ∧
      τ.graphInf =
        σ.graphInf ∩ {z | z.1.1.2 ∈ boxFamily fun i => (σ.I i).reindex (g i)} := by
  let J := boxFamily fun i => (σ.I i).reindex (g i)
  have hv : ∀ x : Total r d l, x.2 ∈ J →
      verticalSpace (σ.M ∩ Prod.snd ⁻¹' J) x = verticalSpace σ.M x :=
    fun x hx => verticalSpace_inter_box σ.M (fun i => (σ.I i).reindex (g i)) hx
  let φ : verticalBundle (σ.M ∩ Prod.snd ⁻¹' J) → verticalBundle σ.M :=
    fun p => ⟨p.1, p.2.1.1, (hv p.1.1 p.2.1.2) ▸ p.2.2⟩
  have hφ : Continuous φ := Continuous.subtype_mk continuous_subtype_val _
  have hsub : ∀ x ∈ σ.M ∩ Prod.snd ⁻¹' J, IsSubmersiveOnAt (n + l)
      (Total.toAmbient '' (σ.M ∩ Prod.snd ⁻¹' J)) (simplexProj r d l) (simplexDirection l)
      x.toAmbient := fun x hx => σ.simplicial_submersion _ x hx.1 hx.2
  let τ : FibStrSimplex F E r n d k' l :=
    { I := fun i => (σ.I i).reindex (g i)
      M := σ.M ∩ Prod.snd ⁻¹' J
      subset_box := fun x hx => hx.2
      isBounded_fibre := σ.inter_isBounded_fibre _
      isClosed := fun x hx hbox => σ.simplicial_isClosed g x hx hbox
      proper := fun K hK hKc => σ.simplicial_proper g K hK hKc
      submersion := hsub
      cut_submersive := fun i j x hx h1 h2 =>
        σ.simplicial_cut_submersive g i j x hx.1 hx.2 h1 h2
      base := fun x => σ.base ⟨x.1, x.2.1⟩
      continuous_base := σ.continuous_base.comp (Continuous.subtype_mk continuous_subtype_val _)
      triv := fun x => (LinearEquiv.ofEq _ _ (hv x.1 x.2.2)).trans (σ.triv ⟨x.1, x.2.1⟩)
      isHomeomorph_triv :=
        isHomeomorph_verticalBundle hsub (fun x => σ.base ⟨x.1, x.2.1⟩)
          (fun x => (LinearEquiv.ofEq _ _ (hv x.1 x.2.2)).trans (σ.triv ⟨x.1, x.2.1⟩))
          (σ.continuous_total.comp hφ) }
  refine ⟨τ, rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨φ q, rfl⟩, q.2.1.2⟩
  · rintro ⟨⟨q', rfl⟩, hbox⟩
    have hbox' : q'.1.1.2 ∈ J := hbox
    exact ⟨⟨q'.1, ⟨q'.2.1, hbox'⟩, (hv _ hbox').symm ▸ q'.2.2⟩, rfl⟩

/-- A structured family that is bounded over the whole extended simplex is fibrewise bounded:
its graph is the graph of a fibrewise bounded structured family with the same intervals. -/
theorem exists_of_strSimplex (σ : StrSimplex F E r n d k l) :
    ∃ τ : FibStrSimplex F E r n d k l, τ.I = σ.I ∧ τ.graphInf = σ.graphInf :=
  ⟨{ I := σ.I
     M := σ.M
     subset_box := σ.subset_box
     isBounded_fibre := fun _ => σ.isBounded.subset (Set.image_mono fun _ h => h.1)
     isClosed := σ.isClosed
     proper := σ.proper
     submersion := σ.submersion
     cut_submersive := σ.cut_submersive
     base := σ.base
     continuous_base := σ.continuous_base
     triv := σ.triv
     isHomeomorph_triv := σ.isHomeomorph_triv }, rfl, rfl⟩

end FibStrSimplex

/-- The union of a finite family of structured simplices with the same intervals and pairwise
disjoint manifolds: a structured simplex with these intervals whose manifold is the union of the
manifolds and whose structure restricts to the given one on each of them. -/
theorem FibStrSimplex.exists_iUnion {ι : Type*} [Finite ι] (I : ∀ i : Fin d, IntSimplex (k i) l)
    (σ : ι → FibStrSimplex F E r n d k l) (hI : ∀ β, (σ β).I = I)
    (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M)) :
    ∃ τ : FibStrSimplex F E r n d k l, τ.I = I ∧ τ.M = ⋃ β, (σ β).M ∧
      ∀ (β : ι) (q : verticalBundle (σ β).M) (h : q.1 ∈ verticalBundle τ.M),
        τ.total ⟨q.1, h⟩ = (σ β).total q := by
  obtain ⟨⟨I', M', h1, h2, h3, h4, h5, h6⟩, hτI, hτM⟩ :=
    FibPBordSimplex.exists_iUnion I (fun β => (σ β).toFibPBordSimplex) hI hdisj
  dsimp only at hτI hτM
  subst hτI
  subst hτM
  -- the index of the manifold containing a point of the union
  choose idx hidx using fun x : ↥(⋃ β, (σ β).M) => Set.mem_iUnion.1 x.2
  have huniq : ∀ (x : ↥(⋃ β, (σ β).M)) (β : ι), x.1 ∈ (σ β).M → idx x = β := by
    intro x β hx
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) (hidx x) hx
  have hvert : ∀ (β : ι) (x : Total r d l), x ∈ (σ β).M →
      verticalSpace (⋃ γ, (σ γ).M) x = verticalSpace (σ β).M x := fun β x hx =>
    FibPBordSimplex.verticalSpace_iUnion I' (fun β => (σ β).toFibPBordSimplex) hI hdisj β x hx
  -- the candidate total map
  let tot : verticalBundle (⋃ γ, (σ γ).M) → TotalSpace F E := fun p =>
    (σ (idx ⟨p.1.1, p.2.1⟩)).total
      ⟨p.1, hidx ⟨p.1.1, p.2.1⟩, hvert _ _ (hidx ⟨p.1.1, p.2.1⟩) ▸ p.2.2⟩
  have hagree : ∀ (β : ι) (p : verticalBundle (⋃ γ, (σ γ).M))
      (hp : p.1 ∈ verticalBundle (σ β).M), tot p = (σ β).total ⟨p.1, hp⟩ := by
    intro β p hp
    have key : ∀ (γ : ι) (_ : γ = β) (hq : p.1 ∈ verticalBundle (σ γ).M),
        (σ γ).total ⟨p.1, hq⟩ = (σ β).total ⟨p.1, hp⟩ := by
      rintro γ rfl hq
      rfl
    exact key _ (huniq ⟨p.1.1, p.2.1⟩ β hp.1) _
  have hcont : Continuous tot := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 p.2.1
    obtain ⟨W, hW, hxW, hWeq⟩ := FibPBordSimplex.exists_isOpen_iUnion_inter I'
      (fun β => (σ β).toFibPBordSimplex) hI hdisj β p.1.1 hβ
    let U : Set (verticalBundle (⋃ γ, (σ γ).M)) := {p' | p'.1.1.toAmbient ∈ W}
    have hU : IsOpen U :=
      hW.preimage (Total.continuous_toAmbient.comp (continuous_fst.comp continuous_subtype_val))
    have hmem : ∀ p' ∈ U, p'.1 ∈ verticalBundle (σ β).M := by
      intro p' hp'
      have hin : p'.1.1.toAmbient ∈ Total.toAmbient '' (σ β).M ∩ W := by
        rw [hWeq]
        exact ⟨⟨_, p'.2.1, rfl⟩, hp'⟩
      obtain ⟨⟨y, hy, hyx⟩, -⟩ := hin
      have hyeq : y = p'.1.1 := Total.toAmbient_injective hyx
      have hM : p'.1.1 ∈ (σ β).M := hyeq ▸ hy
      exact ⟨hM, hvert β _ hM ▸ p'.2.2⟩
    have hon : ContinuousOn tot U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hφ : Continuous fun p' : U => (⟨p'.1.1, hmem p'.1 p'.2⟩ : verticalBundle (σ β).M) :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      have heq : U.domRestrict tot = fun p' : U =>
          (σ β).total (⟨p'.1.1, hmem p'.1 p'.2⟩ : verticalBundle (σ β).M) := by
        funext p'
        exact hagree β p'.1 (hmem p'.1 p'.2)
      rw [heq]
      exact (σ β).continuous_total.comp hφ
    exact hon.continuousAt (hU.mem_nhds hxW)
  -- the map to the base agrees near each point with that of one of the simplices
  have hbagree : ∀ (β : ι) (x : ↥(⋃ γ, (σ γ).M)) (hx : x.1 ∈ (σ β).M),
      (σ (idx x)).base ⟨x.1, hidx x⟩ = (σ β).base ⟨x.1, hx⟩ := by
    intro β x hx
    have key : ∀ (γ : ι) (_ : γ = β) (hq : x.1 ∈ (σ γ).M),
        (σ γ).base ⟨x.1, hq⟩ = (σ β).base ⟨x.1, hx⟩ := by
      rintro γ rfl hq
      rfl
    exact key _ (huniq x β hx) _
  have hbcont : Continuous fun x : ↥(⋃ γ, (σ γ).M) => (σ (idx x)).base ⟨x.1, hidx x⟩ := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 x.2
    obtain ⟨W, hW, hxW, hWeq⟩ := FibPBordSimplex.exists_isOpen_iUnion_inter I'
      (fun β => (σ β).toFibPBordSimplex) hI hdisj β x.1 hβ
    let U : Set ↥(⋃ γ, (σ γ).M) := {x' | x'.1.toAmbient ∈ W}
    have hU : IsOpen U := hW.preimage (Total.continuous_toAmbient.comp continuous_subtype_val)
    have hmem : ∀ x' ∈ U, x'.1 ∈ (σ β).M := by
      intro x' hx'
      have hin : x'.1.toAmbient ∈ Total.toAmbient '' (σ β).M ∩ W := by
        rw [hWeq]
        exact ⟨⟨_, x'.2, rfl⟩, hx'⟩
      obtain ⟨⟨y, hy, hyx⟩, -⟩ := hin
      exact Total.toAmbient_injective hyx ▸ hy
    have hon : ContinuousOn (fun x : ↥(⋃ γ, (σ γ).M) => (σ (idx x)).base ⟨x.1, hidx x⟩) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hφ : Continuous fun x' : U => (⟨x'.1.1, hmem x'.1 x'.2⟩ : (σ β).M) :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      have heq : U.domRestrict (fun x : ↥(⋃ γ, (σ γ).M) => (σ (idx x)).base ⟨x.1, hidx x⟩) =
          fun x' : U => (σ β).base ⟨x'.1.1, hmem x'.1 x'.2⟩ := by
        funext x'
        exact hbagree β x'.1 (hmem x'.1 x'.2)
      rw [heq]
      exact (σ β).continuous_base.comp hφ
    exact hon.continuousAt (hU.mem_nhds hxW)
  refine ⟨⟨⟨I', ⋃ β, (σ β).M, h1, h2, h3, h4, h5, h6⟩,
    fun x => (σ (idx x)).base ⟨x.1, hidx x⟩, hbcont,
    fun x => (LinearEquiv.ofEq _ _ (hvert (idx x) x.1 (hidx x))).trans
      ((σ (idx x)).triv ⟨x.1, hidx x⟩),
    isHomeomorph_verticalBundle h5 (fun x => (σ (idx x)).base ⟨x.1, hidx x⟩)
      (fun x => (LinearEquiv.ofEq _ _ (hvert (idx x) x.1 (hidx x))).trans
        ((σ (idx x)).triv ⟨x.1, hidx x⟩)) hcont⟩, rfl, rfl, ?_⟩
  intro β q h
  exact hagree β ⟨q.1, h⟩ q.2


/-- The union of the graphs of finitely many disjoint fibrewise bounded structured families with
the same intervals is the graph of such a family. -/
theorem FibStrSimplex.exists_iUnion_graphInf {ι : Type*} [Finite ι]
    (I : ∀ i : Fin d, IntSimplex (k i) l) (σ : ι → FibStrSimplex F E r n d k l)
    (hI : ∀ β, (σ β).I = I) (hdisj : Pairwise (Function.onFun Disjoint fun β => (σ β).M)) :
    ∃ τ : FibStrSimplex F E r n d k l, τ.I = I ∧ τ.graphInf = ⋃ β, (σ β).graphInf := by
  obtain ⟨τ, hτI, hτM, htot⟩ := FibStrSimplex.exists_iUnion I σ hI hdisj
  have hvert : ∀ (β : ι) (x : Total r d l), x ∈ (σ β).M →
      verticalSpace τ.M x = verticalSpace (σ β).M x := fun β x hx => by
    rw [hτM]
    exact FibPBordSimplex.verticalSpace_iUnion I (fun β => (σ β).toFibPBordSimplex) hI hdisj
      β x hx
  refine ⟨τ, hτI, ?_⟩
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨q, rfl⟩
    have hqM : q.1.1 ∈ ⋃ β, (σ β).M := hτM ▸ q.2.1
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hqM
    exact ⟨β, ⟨q.1, hβ, (hvert β q.1.1 hβ) ▸ q.2.2⟩,
      Prod.ext rfl (htot β ⟨q.1, hβ, (hvert β q.1.1 hβ) ▸ q.2.2⟩ q.2).symm⟩
  · rintro ⟨β, q, rfl⟩
    have hqM : q.1.1 ∈ τ.M := hτM.symm ▸ Set.mem_iUnion.2 ⟨β, q.2.1⟩
    have hq : q.1 ∈ verticalBundle τ.M := ⟨hqM, (hvert β q.1.1 q.2.1).symm ▸ q.2.2⟩
    exact ⟨⟨q.1, hq⟩, Prod.ext rfl (htot β q hq)⟩

end CobordismLurie

/-
The gauge group of a surface bundle and its lifted action on the Chern–Simons lines.
-/
import Canon.Lemmas.ChernSimons.VariationFamilies
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.Gauge.ClassifyingCylinder
import Canon.Lemmas.Gauge.ConnectionPullback

/-!
# The action of the gauge group on connections and lines

The gauge transformations of a bundle over a surface act on connections by pullback, on
variations linearly, and preserve smooth families. Their lifts to the Chern–Simons lines are
isometries that compose, keep smooth sections and commute with the transports along paths.

## Main results

* `ChernSimons.SurfaceBundle.IsSmoothFamily.pullback`, `HasVariation.pullback`
* `ChernSimons.exists_isGaugeLift`, `ChernSimons.IsGaugeLift.comp`
* `ChernSimons.isSmoothSection_of_isGaugeLift`, `ChernSimons.IsTransport.comp_isGaugeLift`
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

namespace SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The pullback of a smooth family of connections by a gauge transformation is smooth. -/
theorem IsSmoothFamily.pullback {φ : P.Gauge} {γ' γ : V → P.Connection}
    (hγ : P.IsSmoothFamily γ) (h : ∀ v, P.IsPullback φ (γ' v) (γ v)) : P.IsSmoothFamily γ' :=
  (ContMDiff.comp hγ (contMDiff_id.prodMap
    (φ.toDiffeomorph.contMDiff.contMDiff_tangentMap le_rfl))).congr fun z =>
      congrArg (fun l : TangentSpace P.IQ z.2.1 →L[ℝ] GroupLieAlgebra I G => @id E (l z.2.2))
        (congrFun (h z.1) z.2.1)

/-- The pullback by a gauge transformation, as a linear map of one-forms on the total space. -/
def pullForm (φ : P.Gauge) :
    (∀ p : P.bundle.E, TangentSpace P.IQ p →L[ℝ] GroupLieAlgebra I G) →ₗ[ℝ]
      ∀ p : P.bundle.E, TangentSpace P.IQ p →L[ℝ] GroupLieAlgebra I G where
  toFun := φ.pullback I
  map_add' _ _ := funext fun _ => ContinuousLinearMap.ext fun _ => rfl
  map_smul' _ _ := funext fun _ => ContinuousLinearMap.ext fun _ => rfl

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
theorem pullForm_mem_direction (φ : P.Gauge) :
    ∀ a ∈ (P.bundle.connections I P.IQ P.isSmooth).direction,
      pullForm φ a ∈ (P.bundle.connections I P.IQ P.isSmooth).direction := by
  show (P.bundle.connections I P.IQ P.isSmooth).direction ≤
    (P.bundle.connections I P.IQ P.isSmooth).direction.comap (pullForm φ)
  conv_lhs => rw [AffineSubspace.direction_eq_vectorSpan, vectorSpan_def]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨Θ₁, h₁, Θ₂, h₂, rfl⟩
  show pullForm φ (Θ₁ - Θ₂) ∈ (P.bundle.connections I P.IQ P.isSmooth).direction
  rw [map_sub]
  obtain ⟨A₁, hA₁⟩ := exists_isPullback φ ⟨Θ₁, h₁⟩
  obtain ⟨A₂, hA₂⟩ := exists_isPullback φ ⟨Θ₂, h₂⟩
  show φ.pullback I Θ₁ - φ.pullback I Θ₂ ∈ _
  rw [← hA₁, ← hA₂]
  exact AffineSubspace.vsub_mem_direction A₁.2 A₂.2

/-- The pullback of variations by a gauge transformation. -/
def pullVariation (φ : P.Gauge) : P.Variation →ₗ[ℝ] P.Variation :=
  (pullForm φ).restrict (pullForm_mem_direction φ)

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The pullback of a family has the pulled back variations. -/
theorem HasVariation.pullback {φ : P.Gauge} {γ' γ : V → P.Connection} {v u : V}
    {a : P.Variation} (ha : P.HasVariation γ v u a) (h : ∀ v, P.IsPullback φ (γ' v) (γ v)) :
    P.HasVariation γ' v u (pullVariation φ a) := fun q w =>
  (ha (φ.toDiffeomorph q) (mfderiv P.IQ P.IQ φ.toDiffeomorph q w)).congr_of_eventuallyEq
    (.of_forall fun t =>
      congrArg (fun l : TangentSpace P.IQ q →L[ℝ] GroupLieAlgebra I G => @id E (l w))
        (congrFun (h (v + t • u)) q))

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The pullback of a smooth family of variations is smooth. -/
theorem IsSmoothVariationFamily.pullback (φ : P.Gauge) {a : V → P.Variation}
    (ha : P.IsSmoothVariationFamily a) :
    P.IsSmoothVariationFamily fun v => pullVariation φ (a v) :=
  ContMDiff.comp ha (contMDiff_id.prodMap
    (φ.toDiffeomorph.contMDiff.contMDiff_tangentMap le_rfl))

end SurfaceBundle

open SurfaceBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {φ : P.Gauge}

/-- The lift of a gauge transformation takes a section to one with the same value at the composed
classifying map and the same cycle. -/
theorem IsGaugeLift.apply_eq {A' A : P.Connection}
    {Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line (P.field
        A').surface.orientation (P.field A').connection} (hΨ : IsGaugeLift D P φ Ψ)
    (s : D.line (P.field A).surface.orientation (P.field A).connection) (F :
        PrincipalBundle.connectionMaps D.connection A.1)
    (F' : PrincipalBundle.connectionMaps D.connection A'.1)
    (hF : ∀ q, F'.1 q = F.1 (φ.toDiffeomorph q))
    (y : SmoothFundamentalCycle P.surface.orientation 2) :
    (Ψ s).1 F' y = s.1 F y :=
  hΨ.2.2.2.2 s F' F y y
    (funext fun q => (congrArg F.1 (φ.toDiffeomorph.apply_symm_apply q).symm).trans (hF _).symm)
    (pushChain_eq_self _ (fun _ => rfl) 2 _).symm

variable (D) in
/-- A gauge transformation has exactly one lift to the lines, and it is an isometry. -/
theorem exists_isGaugeLift {A' A : P.Connection} (h : P.IsPullback φ A' A) :
    ∃ Ψ, IsGaugeLift D P φ Ψ ∧
      (∀ Ψ' : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line (P.field
          A').surface.orientation (P.field A').connection,
        IsGaugeLift D P φ Ψ' → Ψ' = Ψ) ∧ IsIsometry D Ψ := by
  have hpres : P.surface.orientation.Preserves P.surface.orientation
      (Diffeomorph.refl (𝓡 2) P.surface.carrier ∞) := Orientation.Preserves.id _
  obtain ⟨Ψ, hΨ⟩ := UniversalData.exists_isPushforward (D := D)
    (o := P.surface.orientation) (o' := P.surface.orientation) h.symm.mem_connectionMaps hpres
    fun q => (gaugeSymm φ).proj_apply q
  have hΨ' : IsGaugeLift D P φ Ψ := ⟨h, hΨ⟩
  refine ⟨Ψ, hΨ', fun Ψ' hΨ'' => hΨ''.2.unique hΨ h.symm.mem_connectionMaps hpres,
    IsIsometry.of_norm_eq ⟨fun s t e => ?_, fun w => ?_⟩ fun s F' y' F y => ?_⟩
  · obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A)
    let F' : PrincipalBundle.connectionMaps D.connection A'.1 :=
      ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h.mem_connectionMaps⟩
    refine lineOf_ext_apply (F := F) (y := y) ?_
    rw [← hΨ'.apply_eq s F F' (fun _ => rfl) y, ← hΨ'.apply_eq t F F' (fun _ => rfl) y, e]
  · obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A)
    obtain ⟨u, hu, -⟩ := exists_isUnitVector D (P.field A)
    let F' : PrincipalBundle.connectionMaps D.connection A'.1 :=
      ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h.mem_connectionMaps⟩
    have h0 : u.1 F y ≠ 0 := fun e => by simpa [e] using hu F y
    refine ⟨(w.1 F' y / u.1 F y) • u, lineOf_ext_apply (F := F') (y := y) ?_⟩
    rw [hΨ'.apply_eq _ F F' (fun _ => rfl) y]
    exact div_mul_cancel₀ _ h0
  · let G' : PrincipalBundle.connectionMaps D.connection A'.1 :=
      ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h.mem_connectionMaps⟩
    rw [norm_lineOf_apply (Ψ s) F' y' G' y, hΨ'.apply_eq s F G' (fun _ => rfl) y]

/-- The lift of a composite gauge transformation is the composite of the lifts, in the other
order. -/
theorem IsGaugeLift.comp {ψ χ : P.Gauge} {A'' A' A : P.Connection}
    (hχ : ∀ q, χ.toDiffeomorph q = φ.toDiffeomorph (ψ.toDiffeomorph q))
    (h : P.IsPullback φ A' A) (h' : P.IsPullback ψ A'' A')
    {Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line (P.field
        A').surface.orientation (P.field A').connection}
    {Ψ' : D.line (P.field A').surface.orientation (P.field A').connection →ₗ[ℂ] D.line (P.field
        A'').surface.orientation (P.field A'').connection}
    {Ψ'' : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line (P.field
        A'').surface.orientation (P.field A'').connection}
    (hΨ : IsGaugeLift D P φ Ψ) (hΨ' : IsGaugeLift D P ψ Ψ') (hΨ'' : IsGaugeLift D P χ Ψ'') :
    Ψ'' = Ψ'.comp Ψ := by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field A)
  let F' : PrincipalBundle.connectionMaps D.connection A'.1 :=
    ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h.mem_connectionMaps⟩
  let F'' : PrincipalBundle.connectionMaps D.connection A''.1 :=
    ⟨_, PrincipalBundle.comp_mem_connectionMaps F'.2 h'.mem_connectionMaps⟩
  refine LinearMap.ext fun s => lineOf_ext_apply (F := F'') (y := y) ?_
  rw [LinearMap.comp_apply, hΨ''.apply_eq s F F'' (fun q => congrArg F.1 (hχ q).symm) y,
    hΨ'.apply_eq _ F' F'' (fun _ => rfl) y, hΨ.apply_eq s F F' (fun _ => rfl) y]

/-- A classifying family of a path of connections, composed with a gauge transformation,
classifies the pulled back path. -/
theorem SurfaceBundle.IsClassifyingFamily.comp_gauge {γ' γ : ℝ → P.Connection}
    {K : ℝ × P.bundle.E → D.bundle.E} (hK : P.IsClassifyingFamily D γ K)
    (h : ∀ t, P.IsPullback φ (γ' t) (γ t)) :
    P.IsClassifyingFamily D γ' fun z => K (z.1, φ.toDiffeomorph z.2) := by
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod P.IQ) ∞
      (Prod.map id φ.toDiffeomorph : ℝ × P.bundle.E → ℝ × P.bundle.E) :=
    contMDiff_id.prodMap φ.toDiffeomorph.contMDiff
  refine ⟨hK.1.comp hm, fun g t q => ?_, fun z => ?_⟩
  · exact (congrArg (fun p => K (t, p)) (φ.map_smul g q)).trans (hK.2.1 g t _)
  · have hs : MDifferentiable (𝓘(ℝ, ℝ).prod P.IQ) P.IQ
        (Prod.snd : ℝ × P.bundle.E → P.bundle.E) :=
      contMDiff_snd.mdifferentiable (n := ∞) (by simp)
    refine (comp_mfderiv_comp (hK.1.mdifferentiable (by simp)) (hm.mdifferentiable (by simp))
      D.connection z).trans ?_
    rw [hK.2.2]
    refine (comp_mfderiv_comp hs (hm.mdifferentiable (by simp)) (γ z.1).1 z).symm.trans ?_
    refine (comp_mfderiv_comp (φ.toDiffeomorph.mdifferentiable (by simp)) hs (γ z.1).1 z).trans ?_
    exact congrArg (fun l : TangentSpace P.IQ z.2 →L[ℝ] GroupLieAlgebra I G =>
      l ∘L mfderiv (𝓘(ℝ, ℝ).prod P.IQ) P.IQ Prod.snd z) (congrFun (h z.1) z.2).symm

/-- Gauge transformations map smooth sections to smooth sections. -/
theorem isSmoothSection_of_isGaugeLift {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {γ' γ : V → P.Connection} {σ' : ∀ v, D.line (P.field (γ' v)).surface.orientation (P.field (γ'
        v)).connection}
    {σ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field (γ v)).connection} (h : ∀ v,
        P.IsPullback φ (γ' v) (γ v))
    (hσ : ∀ v (Ψ : D.line (P.field (γ v)).surface.orientation (P.field (γ v)).connection →ₗ[ℂ]
        D.line (P.field (γ' v)).surface.orientation (P.field (γ' v)).connection),
      IsGaugeLift D P φ Ψ → Ψ (σ v) = σ' v)
    (hγ' : P.IsSmoothFamily γ') (hσs : IsSmoothSection D P γ σ) : IsSmoothSection D P γ' σ' := by
  refine ⟨hγ', fun c hc K k hk hK hkK F hF y => ?_⟩
  have hs : ∀ v, P.IsPullback (SurfaceBundle.gaugeSymm φ) (γ v) (γ' v) := fun v => (h v).symm
  let F₀ : ∀ t, PrincipalBundle.connectionMaps D.connection (γ (c t)).1 := fun t =>
    ⟨_, PrincipalBundle.comp_mem_connectionMaps (F t).2 (hs (c t)).mem_connectionMaps⟩
  have e : ∀ t, (σ' (c t)).1 (F t) y = (σ (c t)).1 (F₀ t) y := fun t => by
    obtain ⟨Ψ, hΨ, -⟩ := exists_isGaugeLift D (h (c t))
    rw [← hσ _ Ψ hΨ]
    exact hΨ.apply_eq _ (F₀ t) (F t)
      (fun q => congrArg (F t).1 (φ.toDiffeomorph.symm_apply_apply q).symm) y
  simp only [e]
  refine hσs.2 c hc _ k hk (hK.comp_gauge fun t => hs (c t)) (fun t q => ?_) F₀ (fun t q => ?_) y
  · rw [← (SurfaceBundle.gaugeSymm φ).proj_apply q]
    exact hkK t _
  · exact hF t _

/-- The lifts of a gauge transformation commute with the transports along a path of connections
that has a classifying family. -/
theorem IsTransport.comp_isGaugeLift {γ' γ : ℝ → P.Connection}
    (hγ : ∃ K, P.IsClassifyingFamily D γ K) (h : ∀ t, P.IsPullback φ (γ' t) (γ t)) {a b : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line (P.field
        (γ b)).surface.orientation (P.field (γ b)).connection}
    {T' : D.line (P.field (γ' a)).surface.orientation (P.field (γ' a)).connection →ₗ[ℂ] D.line
        (P.field (γ' b)).surface.orientation (P.field (γ' b)).connection}
    {Ψa : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ' a)).surface.orientation (P.field (γ' a)).connection}
    {Ψb : D.line (P.field (γ b)).surface.orientation (P.field (γ b)).connection →ₗ[ℂ] D.line
        (P.field (γ' b)).surface.orientation (P.field (γ' b)).connection}
    (hT : IsTransport D P γ a b T) (hT' : IsTransport D P γ' a b T')
    (hΨa : IsGaugeLift D P φ Ψa) (hΨb : IsGaugeLift D P φ Ψb) :
    Ψb.comp T = T'.comp Ψa := by
  obtain ⟨K, hK⟩ := hγ
  obtain ⟨k, hk, hkK⟩ := P.isSmooth.exists_baseMap_prod D.isSmooth hK.1 hK.2.1
  have hmem : ∀ t, (fun q => K (t, q)) ∈
      PrincipalBundle.connectionMaps D.connection (γ t).1 := fun t => by
    have hi : MDifferentiable P.IQ (𝓘(ℝ, ℝ).prod P.IQ) fun q : P.bundle.E => (t, q) :=
      (contMDiff_const.prodMk contMDiff_id).mdifferentiable (n := ∞) (by simp)
    refine ⟨hK.1.comp (contMDiff_const.prodMk contMDiff_id), fun g q => hK.2.1 g t q,
      fun q => ?_⟩
    refine (comp_mfderiv_comp (hK.1.mdifferentiable (by simp)) hi D.connection q).trans ?_
    rw [hK.2.2]
    refine (comp_mfderiv_comp (contMDiff_snd.mdifferentiable (n := ∞) (by simp)) hi
      (γ t).1 q).symm.trans ?_
    show (γ t).1 q ∘L mfderiv P.IQ P.IQ id q = (γ t).1 q
    rw [mfderiv_id, ContinuousLinearMap.comp_id]
  obtain ⟨-, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ a))
  let F : ∀ t, PrincipalBundle.connectionMaps D.connection (γ t).1 := fun t => ⟨_, hmem t⟩
  let F' : ∀ t, PrincipalBundle.connectionMaps D.connection (γ' t).1 := fun t =>
    ⟨_, PrincipalBundle.comp_mem_connectionMaps (hmem t) (h t).mem_connectionMaps⟩
  refine LinearMap.ext fun s => lineOf_ext_apply (F := F' b) (y := y) ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hΨb.apply_eq _ (F b) (F' b) (fun _ => rfl) y,
    hT.2 s K k hk hK hkK (F a) (F b) (fun _ => rfl) (fun _ => rfl) y,
    hT'.2 (Ψa s) _ k hk (hK.comp_gauge h) (fun t q => (congrArg (fun x => k (t, x))
      (φ.proj_apply q).symm).trans (hkK t _)) (F' a) (F' b) (fun _ => rfl) (fun _ => rfl) y,
    hΨa.apply_eq s (F a) (F' a) (fun _ => rfl) y]

end ChernSimons

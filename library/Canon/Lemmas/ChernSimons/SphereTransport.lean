/-
Transports and lifts on the lines of the trivial group on the sphere.
-/
import Canon.ChernSimons.Classical.ConnectionSpace
import Canon.ChernSimons.Classical.Prequantum
import Canon.Geometry.Manifold.HermitianLineConnection
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.ChernSimons.TrivialSphereBundle

/-!
# The lines of the trivial group on the sphere

For the universal data with zero cochain every phase is one, so the sections of the lines of the
trivial group on the sphere are constant, the transports and the lifts of gauge transformations
keep that constant, and choices of vectors with smooth constants are smooth.

## Main definitions

* `ChernSimons.SphereBundle.Scales`: a map of lines that multiplies the values by a number.
* `ChernSimons.SphereBundle.pointLine`: the trivial line bundle on a discrete manifold.

## Main results

* `ChernSimons.SphereBundle.exists_quotient_data`: the line of the one class.
* `ChernSimons.SphereBundle.isSmoothSection_iff`,
  `ChernSimons.SphereBundle.isSmoothHermitianLineBundle_sphere`: the smooth line bundle.
* `ChernSimons.SphereBundle.exists_scales`, `ChernSimons.SphereBundle.isTransport_iff_scales`,
  `ChernSimons.SphereBundle.isGaugeLift_iff_scales`,
  `ChernSimons.SphereBundle.isSmoothSection_of_contDiff`.
-/

open Bundle MulOpposite Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.SphereBundle

open ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup Manifold.connectedSpace_sphere

variable [MulAction Unit Unit]

omit [MulAction Unit Unit] in
/-- There is one connection on the sphere. -/
theorem connection_eq (A : sphereBundle.Connection) : A = sphereConnection :=
  Subtype.ext (funext fun _ => ContinuousLinearMap.ext fun _ =>
    Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

/-- The zero cochain has phase one. -/
theorem cochainPhase_data_zero (C : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 3 →₀ ℤ) :
    (data 0).cochainPhase C = 1 := by
  show ((AddCircle.toCircle ((edgeCochain 0 C : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = 1
  simp [edgeCochain, Finsupp.linearCombination_apply]

/-- The sections of a line are constant. -/
theorem apply_eq_apply {A : sphereBundle.Connection} (σ : (data 0).line (sphereBundle.field
    A).surface.orientation (sphereBundle.field A).connection)
    (F F' : PrincipalBundle.connectionMaps (data 0).connection A.1)
    (y y' : SmoothFundamentalCycle sphereBundle.surface.orientation 2) :
    σ.1 F y = σ.1 F' y' := by
  obtain ⟨K, k, hK, hk, h0, h1, hkK⟩ :=
    (data 0).exists_path (sphereBundle.field A).isConnection F' F
  obtain ⟨w, hw⟩ := y'.exists_chainBoundary_eq_sub y
  rw [(data 0).line_apply_eq σ.2 hK h0 h1 hk hkK hw]
  simp [UniversalData.cylinderPhase, UniversalData.productPhase, cochainPhase_data_zero]

variable {A'' A' A : sphereBundle.Connection}

/-- The map of lines multiplies the values by `c`. -/
def Scales (c : ℂ) (T : (data 0).line (sphereBundle.field A').surface.orientation
    (sphereBundle.field A').connection →ₗ[ℂ]
    (data 0).line (sphereBundle.field A).surface.orientation (sphereBundle.field A).connection) :
        Prop :=
  ∀ σ F y F' y', (T σ).1 F y = c * σ.1 F' y'

/-- Scaling by a number exists. -/
theorem exists_scales (c : ℂ) (A' A : sphereBundle.Connection) :
    ∃ T : (data 0).line (sphereBundle.field A').surface.orientation (sphereBundle.field
        A').connection →ₗ[ℂ] (data 0).line (sphereBundle.field A).surface.orientation
        (sphereBundle.field A).connection,
      Scales c T := by
  obtain rfl := connection_eq A'
  obtain rfl := connection_eq A
  exact ⟨c • LinearMap.id, fun σ F y F' y' => congrArg (c * ·) (apply_eq_apply σ F F' y y')⟩

variable {c d : ℂ}
  {T T' : (data 0).line (sphereBundle.field A').surface.orientation (sphereBundle.field
      A').connection →ₗ[ℂ] (data 0).line (sphereBundle.field A).surface.orientation
      (sphereBundle.field A).connection}

/-- Scalings by one number are equal. -/
theorem Scales.unique (h : Scales c T) (h' : Scales c T') : T' = T := by
  refine LinearMap.ext fun σ => Subtype.ext (funext fun F => funext fun y => ?_)
  obtain ⟨⟨F'⟩, ⟨y'⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field A')
  exact (h' σ F y F' y').trans (h σ F y F' y').symm

/-- Scalings compose. -/
theorem Scales.comp
    {U : (data 0).line (sphereBundle.field A'').surface.orientation (sphereBundle.field
        A'').connection →ₗ[ℂ] (data 0).line (sphereBundle.field A').surface.orientation
        (sphereBundle.field A').connection}
    (h : Scales c T) (h' : Scales d U) : Scales (c * d) (T.comp U) := fun σ F y F' y' => by
  obtain ⟨⟨F₁⟩, ⟨y₁⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field A')
  rw [LinearMap.comp_apply, h (U σ) F y F₁ y₁, h' σ F₁ y₁ F' y', mul_assoc]

/-- A scaling by a number of modulus one is an isometry. -/
theorem Scales.isIsometry (hc : ‖c‖ = 1) (h : Scales c T) : IsIsometry (data 0) T := by
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field A)
  obtain ⟨⟨F'⟩, ⟨y'⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field A')
  refine IsIsometry.of_norm_eq
    ⟨fun s t e => lineOf_ext_apply (F := F') (y := y') (mul_left_cancel₀ hc0 ?_), fun τ => ?_⟩
    fun σ F y F' y' => by rw [h σ F y F' y', norm_mul, hc, one_mul]
  · rw [← h s F y F' y', ← h t F y F' y', e]
  · obtain ⟨U, hU⟩ := exists_scales c⁻¹ A A'
    refine ⟨U τ, lineOf_ext_apply (F := F) (y := y) ?_⟩
    rw [h (U τ) F y F' y', hU τ F' y' F y, mul_inv_cancel_left₀ hc0]

omit [MulAction Unit Unit] in
/-- All families of connections on the sphere are constant, so smooth. -/
theorem isSmoothFamily_sphere {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : V → sphereBundle.Connection) : sphereBundle.IsSmoothFamily γ := by
  rw [show γ = fun _ => sphereConnection from funext fun v => connection_eq (γ v)]
  exact sphereConnection.2.contMDiff.comp contMDiff_snd

/-- The transports are the maps that keep the values. -/
theorem isTransport_iff_scales {γ : ℝ → sphereBundle.Connection} {a b : ℝ}
    {T : (data 0).line (sphereBundle.field (γ a)).surface.orientation (sphereBundle.field (γ
        a)).connection →ₗ[ℂ]
      (data 0).line (sphereBundle.field (γ b)).surface.orientation (sphereBundle.field (γ
          b)).connection} :
    IsTransport (data 0) sphereBundle γ a b T ↔ Scales 1 T := by
  refine ⟨fun h σ F y F' y' => ?_,
    fun h => ⟨isSmoothFamily_sphere γ, fun σ K k hk _ _ Fa Fb _ _ y => ?_⟩⟩
  · have hm : ∀ t, F.1 ∈ PrincipalBundle.connectionMaps (data 0).connection (γ t).1 := fun t => by
      rw [connection_eq (γ t), ← connection_eq (γ b)]
      exact F.2
    have hK : sphereBundle.IsClassifyingFamily (data 0) γ fun z => F.1 z.2 :=
      ⟨F.2.1.comp contMDiff_snd, fun g _ q => F.2.2.1 g q,
        fun _ => ContinuousLinearMap.ext fun _ =>
          Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
    have e := h.2 σ (fun z => F.1 z.2) (fun z => F.1 z.2) (F.2.1.comp contMDiff_snd) hK
      (fun _ _ => rfl) ⟨F.1, hm a⟩ ⟨F.1, hm b⟩ (fun _ => rfl) (fun _ => rfl) y
    rw [one_mul, apply_eq_apply σ F' ⟨F.1, hm a⟩ y' y]
    refine e.trans ?_
    simp [UniversalData.productPhase, cochainPhase_data_zero]
  · rw [h σ Fb y Fa y]
    simp [UniversalData.productPhase, cochainPhase_data_zero]

/-- The lifts are the maps that keep the values. -/
theorem isGaugeLift_iff_scales {φ : sphereBundle.Gauge} :
    IsGaugeLift (data 0) sphereBundle φ T ↔ Scales 1 T := by
  refine ⟨fun h σ F y F' y' => ?_, fun h => ⟨funext fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
      ⟨φ.toDiffeomorph.symm.contMDiff, (SurfaceBundle.gaugeSymm φ).map_smul,
      fun _ => ContinuousLinearMap.ext fun _ =>
        Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
    fun q => (SurfaceBundle.gaugeSymm φ).proj_apply q, Manifold.Orientation.Preserves.id _,
    fun s F F' y y' _ _ => by rw [h s F y F' y', one_mul]⟩⟩
  have hm : F.1 ∈ PrincipalBundle.connectionMaps (data 0).connection A'.1 := by
    rw [connection_eq A', ← connection_eq A]
    exact F.2
  rw [one_mul, apply_eq_apply σ F' ⟨F.1, hm⟩ y' y]
  exact h.2.2.2.2 σ F ⟨F.1, hm⟩ y y
    (funext fun q => (congrArg F.1 ((SurfaceBundle.gaugeSymm φ).proj_apply q)).symm)
    Finsupp.mapDomain_id.symm

/-- A choice of vectors whose values are a smooth function of the parameter is smooth. -/
theorem isSmoothSection_of_contDiff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {γ : V → sphereBundle.Connection} {σ : ∀ v, (data 0).line (sphereBundle.field (γ
        v)).surface.orientation (sphereBundle.field (γ v)).connection}
    {f : V → ℂ} (hf : ContDiff ℝ ∞ f) (h : ∀ v F y, (σ v).1 F y = f v) :
    IsSmoothSection (data 0) sphereBundle γ σ := by
  refine ⟨isSmoothFamily_sphere γ, fun c hc K k hk _ _ F _ y => ?_⟩
  convert (hf.comp hc : ContDiff ℝ ∞ fun t => f (c t)) using 2 with t
  simp [UniversalData.productPhase, cochainPhase_data_zero, h]


/-- A multiple of a smooth choice of vectors is smooth. -/
theorem isSmoothSection_of_scales {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {γ' γ : V → sphereBundle.Connection}
    {σ' : ∀ v, (data 0).line (sphereBundle.field (γ' v)).surface.orientation (sphereBundle.field (γ'
        v)).connection}
    {σ : ∀ v, (data 0).line (sphereBundle.field (γ v)).surface.orientation (sphereBundle.field (γ
        v)).connection}
    (h : ∀ v T, Scales c (A' := γ' v) (A := γ v) T → T (σ' v) = σ v)
    (hσ : IsSmoothSection (data 0) sphereBundle γ' σ') :
    IsSmoothSection (data 0) sphereBundle γ σ := by
  obtain rfl : γ' = γ := funext fun v => (connection_eq _).trans (connection_eq _).symm
  refine ⟨hσ.1, fun d hd K k hk hK hkK F hF y => ?_⟩
  have hval : ∀ t, (σ (d t)).1 (F t) y = c * (σ' (d t)).1 (F t) y := fun t => by
    obtain ⟨T, hT⟩ := exists_scales c (γ' (d t)) (γ' (d t))
    rw [← h (d t) T hT, hT _ (F t) y (F t) y]
  simpa only [hval, mul_div_assoc] using contDiff_const.mul (hσ.2 d hd K k hk hK hkK F hF y)

/-- Every connection on the sphere is in `𝒜♭_*`. -/
theorem mem_flatStar (A : sphereBundle.Connection) : A ∈ flatStar (data 0) sphereBundle :=
  ⟨⟨A.2, fun _ _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
    fun φ => ⟨fun _ => ⟨LocallyConstant.const _ 1, fun _ => Subgroup.one_mem _, fun q =>
        φ.proj_apply q⟩,
      fun _ => funext fun _ => ContinuousLinearMap.ext fun _ =>
        Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
    fun _ _ => isGaugeLift_iff_scales.2 fun σ F y F' y' =>
      (apply_eq_apply σ F F' y y').trans (one_mul _).symm⟩

/-- There is one class. -/
theorem subsingleton_starModuli : Subsingleton (StarModuli (data 0) sphereBundle) :=
  ⟨fun x y => by
    induction x using Quot.ind
    induction y using Quot.ind
    exact congrArg _ (Subtype.ext ((connection_eq _).trans (connection_eq _).symm))⟩

/-- The value of a section is a linear coordinate on the line. -/
theorem exists_value (A : sphereBundle.Connection) :
    ∃ e : (data 0).line (sphereBundle.field A).surface.orientation (sphereBundle.field A).connection
        ≃ₗ[ℂ] ℂ, ∀ σ F y, e σ = σ.1 F y := by
  obtain ⟨⟨F₀⟩, ⟨y₀⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field A)
  obtain ⟨u, hu, -⟩ := exists_isUnitVector (data 0) (sphereBundle.field A)
  have h0 : u.1 F₀ y₀ ≠ 0 := fun e => by simpa [e] using hu F₀ y₀
  refine ⟨LinearEquiv.ofBijective
    { toFun := fun σ => σ.1 F₀ y₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    ⟨fun _ _ e => lineOf_ext_apply (F := F₀) (y := y₀) e,
      fun z => ⟨(z / u.1 F₀ y₀) • u, div_mul_cancel₀ z h0⟩⟩,
    fun σ F y => apply_eq_apply σ F₀ F y₀ y⟩

/-- A choice of vectors is smooth exactly when its values are smooth along the curves of
parameters. -/
theorem isSmoothSection_iff {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {γ : V → sphereBundle.Connection}
    {σ : ∀ v, (data 0).line (sphereBundle.field (γ v)).surface.orientation (sphereBundle.field (γ
        v)).connection} {f : V → ℂ}
    (h : ∀ v F y, (σ v).1 F y = f v) :
    IsSmoothSection (data 0) sphereBundle γ σ ↔
      ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => f (c t) := by
  refine ⟨fun hσ c hc => ?_, fun hf => ⟨isSmoothFamily_sphere γ, fun c hc K k hk _ _ F _ y => ?_⟩⟩
  · obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field (γ (c 0)))
    have hm : ∀ t, F.1 ∈ PrincipalBundle.connectionMaps (data 0).connection (γ (c t)).1 :=
      fun t => by
        rw [connection_eq (γ (c t)), ← connection_eq (γ (c 0))]
        exact F.2
    have hK : sphereBundle.IsClassifyingFamily (data 0) (fun t => γ (c t)) fun z => F.1 z.2 :=
      ⟨F.2.1.comp contMDiff_snd, fun g _ q => F.2.2.1 g q,
        fun _ => ContinuousLinearMap.ext fun _ =>
          Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
    convert hσ.2 c hc (fun z => F.1 z.2) (fun z => F.1 z.2) (F.2.1.comp contMDiff_snd) hK
      (fun _ _ => rfl) (fun t => ⟨F.1, hm t⟩) (fun _ _ => rfl) y using 2 with t
    simp [UniversalData.productPhase, cochainPhase_data_zero, h]
  · convert hf c hc using 2 with t
    simp [UniversalData.productPhase, cochainPhase_data_zero, h]

/-- The lines of the sphere are a smooth Hermitian line bundle. -/
theorem isSmoothHermitianLineBundle_sphere :
    sphereBundle.IsSmoothHermitianLineBundle (fun A => (data 0).line (sphereBundle.field
        A).surface.orientation (sphereBundle.field A).connection)
      (fun A => {u : (data 0).line (sphereBundle.field A).surface.orientation (sphereBundle.field
          A).connection | IsUnitVector (data 0) u})
      (fun _ _ _ _ γ σ => IsSmoothSection (data 0) sphereBundle γ σ) := by
  choose e he using exists_value
  have hu : ∀ A F y, ((e A).symm 1).1 F y = (1 : ℂ) := fun A F y => by
    rw [← he A _ F y, LinearEquiv.apply_symm_apply]
  refine ⟨fun A => ⟨by rw [(e A).finrank_eq, Module.finrank_self], (e A).symm 1,
      fun h => by simpa using congrArg (e A) h,
      Set.ext fun v => ⟨fun hv => ?_, ?_⟩⟩,
    fun V _ _ _ γ _ => ⟨⟨fun v => (e (γ v)).symm 1,
        fun v F y => by rw [hu, norm_one], fun f => ?_⟩,
      fun W _ _ _ r hr σ hσ =>
        ⟨isSmoothFamily_sphere _, fun c hc => hσ.2 (fun t => r (c t)) (hr.comp hc)⟩⟩⟩
  · obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field A)
    refine ⟨⟨e A v, mem_sphere_zero_iff_norm.2 ((he A v F y).symm ▸ hv F y)⟩, ?_⟩
    exact (e A).injective (by simp)
  · rintro ⟨c, rfl⟩ F y
    show ‖(c : ℂ) * ((e A).symm 1).1 F y‖ = 1
    rw [hu, mul_one, Circle.norm_coe]
  · exact isSmoothSection_iff fun v F y => (congrArg (f v * ·) (hu (γ v) F y)).trans (mul_one _)

/-- The trivial line bundle with zero connection form on a discrete manifold. -/
abbrev pointLine (M : Type) [TopologicalSpace M] [DiscreteTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [IsManifold (𝓡 0) ∞ M] :
    Manifold.HermitianLineConnection (𝓡 0) M where
  Line _ := ℂ
  finrank_line _ := Module.finrank_self ℂ
  Index := Unit
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  exists_mem_domain x := ⟨(), mem_univ x⟩
  frame _ _ := 1
  norm_frame _ _ _ := norm_one
  contMDiffOn_transition _ _ := contMDiffOn_const
  form _ := 0
  contDiffOn_form _ _ := (contDiffOn_const (c := 0)).congr fun z _ => by
    ext v
    rfl
  mfderiv_transition _ _ x _ v := by
    rw [mfderiv_const]
    simp
    rfl

omit [MulAction Unit Unit] in
/-- A constant is parallel on the trivial line. -/
theorem isParallel_pointLine (M : Type) [TopologicalSpace M] [DiscreteTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M] [IsManifold (𝓡 0) ∞ M] (γ : ℝ → M) (z : ℂ) :
    (pointLine M).IsParallel γ fun _ => z := fun t _ _ => by
  show HasDerivAt (fun _ : ℝ => inner ℂ (1 : ℂ) z)
    (-Complex.I * ((0 : ℝ) : ℂ) * inner ℂ (1 : ℂ) z) t
  rw [Complex.ofReal_zero, mul_zero, zero_mul]
  exact hasDerivAt_const _ _

/-- A multiple of the value keeps the value of a lift. -/
theorem value_lift {φ : sphereBundle.Gauge}
    {e : (data 0).line (sphereBundle.field A).surface.orientation (sphereBundle.field A).connection
        → ℂ}
    {e' : (data 0).line (sphereBundle.field A').surface.orientation (sphereBundle.field
        A').connection → ℂ}
    (he : ∀ σ F y, e σ = c * σ.1 F y) (he' : ∀ σ F y, e' σ = c * σ.1 F y)
    (h : IsGaugeLift (data 0) sphereBundle φ T) (σ : (data 0).line (sphereBundle.field
        A').surface.orientation (sphereBundle.field A').connection) :
    e (T σ) = e' σ := by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field A)
  obtain ⟨⟨F'⟩, ⟨y'⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field A')
  rw [he _ F y, he' _ F' y', (isGaugeLift_iff_scales.1 h) σ F y F' y', one_mul]

/-- A multiple of the value keeps the value of a transport. -/
theorem value_transport {γ : ℝ → sphereBundle.Connection} {a b : ℝ}
    {T : (data 0).line (sphereBundle.field (γ a)).surface.orientation (sphereBundle.field (γ
        a)).connection →ₗ[ℂ]
      (data 0).line (sphereBundle.field (γ b)).surface.orientation (sphereBundle.field (γ
          b)).connection}
    {e : (data 0).line (sphereBundle.field (γ b)).surface.orientation (sphereBundle.field (γ
        b)).connection → ℂ}
    {e' : (data 0).line (sphereBundle.field (γ a)).surface.orientation (sphereBundle.field (γ
        a)).connection → ℂ}
    (he : ∀ σ F y, e σ = c * σ.1 F y) (he' : ∀ σ F y, e' σ = c * σ.1 F y)
    (h : IsTransport (data 0) sphereBundle γ a b T)
    (σ : (data 0).line (sphereBundle.field (γ a)).surface.orientation (sphereBundle.field (γ
        a)).connection) :
    e (T σ) = e' σ := by
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field (γ b))
  obtain ⟨⟨F'⟩, ⟨y'⟩⟩ := exists_classifying_cycle (data 0) (sphereBundle.field (γ a))
  rw [he _ F y, he' _ F' y', (isTransport_iff_scales.1 h) σ F y F' y', one_mul]

/-- On the discrete space of classes the values, times a number, identify the lines with the
trivial line, compatibly with classes, lifts and transports. -/
theorem exists_quotient_data {c : ℂ} (hc : c ≠ 0)
    [TopologicalSpace (StarModuli (data 0) sphereBundle)]
    [DiscreteTopology (StarModuli (data 0) sphereBundle)]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) (StarModuli (data 0) sphereBundle)]
    [IsManifold (𝓡 0) ∞ (StarModuli (data 0) sphereBundle)] :
    ∃ Φ : ∀ A : flatStar (data 0) sphereBundle, (data 0).line (sphereBundle.field
        A.1).surface.orientation (sphereBundle.field A.1).connection ≃ₗ[ℂ]
        (pointLine (StarModuli (data 0) sphereBundle)).Line (StarModuli.mk _ _ A),
      ((∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
          (γ : V → flatStar (data 0) sphereBundle),
          sphereBundle.IsSmoothFamily (fun v => (γ v).1) →
          ContMDiff 𝓘(ℝ, V) (𝓡 0) ∞ fun v => StarModuli.mk _ _ (γ v)) ∧
        (∀ m, ∃ (U : Set (StarModuli (data 0) sphereBundle))
            (s : StarModuli (data 0) sphereBundle → flatStar (data 0) sphereBundle), IsOpen U ∧
          m ∈ U ∧ (∀ x ∈ U, StarModuli.mk _ _ (s x) = x) ∧
          ContMDiffOn ((𝓡 0).prod sphereBundle.IQ.tangent) 𝓘(ℝ, EuclideanSpace ℝ (Fin 0)) ∞
            (fun z : StarModuli (data 0) sphereBundle ×
                TangentBundle sphereBundle.IQ sphereBundle.bundle.E =>
              @id (EuclideanSpace ℝ (Fin 0)) ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ)) ∧
        (∀ γ : ℝ → flatStar (data 0) sphereBundle,
          sphereBundle.IsSmoothFamily (fun t => (γ t).1) →
          ∀ a, sphereBundle.HasVariation (fun t => (γ t).1) 0 1 a →
          mfderiv 𝓘(ℝ, ℝ) (𝓡 0) (fun t => StarModuli.mk _ _ (γ t)) 0 (1 : ℝ) =
            (0 : sphereBundle.Variation →ₗ[ℝ]
              TangentSpace (𝓡 0) (StarModuli.mk _ _ (γ 0))) a) ∧
        ∀ A : flatStar (data 0) sphereBundle,
          (∀ v : TangentSpace (𝓡 0) (StarModuli.mk _ _ A), ∃ a : sphereBundle.Variation,
            a.1 ∈ sphereBundle.bundle.flatTangentSpace (𝓡 0) sphereBundle.IQ
              sphereBundle.isSmooth A.1.1 ∧
            (0 : sphereBundle.Variation →ₗ[ℝ] _) a = v) ∧
          ∀ a : sphereBundle.Variation,
            a.1 ∈ sphereBundle.bundle.flatTangentSpace (𝓡 0) sphereBundle.IQ
              sphereBundle.isSmooth A.1.1 →
            ((0 : sphereBundle.Variation →ₗ[ℝ] TangentSpace (𝓡 0) (StarModuli.mk _ _ A)) a = 0 ↔
              sphereBundle.IsExactVariation A.1 a)) ∧
      (∀ A σ F y, ‖Φ A σ‖ = ‖c‖ * ‖σ.1 F y‖) ∧
      (∀ (A' A : flatStar (data 0) sphereBundle) (φ : sphereBundle.Gauge)
        (Ψ : (data 0).line (sphereBundle.field A.1).surface.orientation (sphereBundle.field
            A.1).connection →ₗ[ℂ]
          (data 0).line (sphereBundle.field A'.1).surface.orientation (sphereBundle.field
              A'.1).connection),
        sphereBundle.IsPullback φ A'.1 A.1 → IsGaugeLift (data 0) sphereBundle φ Ψ → ∀ σ,
          (⟨StarModuli.mk _ _ A', Φ A' (Ψ σ)⟩ :
            Σ m, (pointLine (StarModuli (data 0) sphereBundle)).Line m) =
              ⟨StarModuli.mk _ _ A, Φ A σ⟩) ∧
      ∀ γ : ℝ → flatStar (data 0) sphereBundle, sphereBundle.IsSmoothFamily (fun t => (γ t).1) →
        ∀ a b T, IsTransport (data 0) sphereBundle (fun t => (γ t).1) a b T → ∀ σ,
          ∃ u, (pointLine (StarModuli (data 0) sphereBundle)).IsParallel
              (fun t => StarModuli.mk _ _ (γ t)) u ∧
            u a = Φ (γ a) σ ∧ u b = Φ (γ b) (T σ) := by
  have := subsingleton_starModuli
  choose e he using fun A : flatStar (data 0) sphereBundle => exists_value A.1
  have hΦ : ∀ A σ F y, (e A).trans (LinearEquiv.smulOfNeZero ℂ ℂ c hc) σ = c * σ.1 F y :=
    fun A σ F y => congrArg (c * ·) (he A σ F y)
  let m₀ : StarModuli (data 0) sphereBundle :=
    StarModuli.mk _ _ ⟨sphereConnection, mem_flatStar _⟩
  refine ⟨fun A => (e A).trans (LinearEquiv.smulOfNeZero ℂ ℂ c hc),
    ⟨fun V _ _ _ γ _ => (contMDiff_const (c := m₀)).congr fun _ => Subsingleton.elim _ _,
      fun m => ⟨univ, fun _ => ⟨sphereConnection, mem_flatStar _⟩, isOpen_univ, mem_univ m,
        fun _ _ => Subsingleton.elim _ _,
        (sphereConnection.2.contMDiff.comp contMDiff_snd).contMDiffOn⟩,
      fun _ _ _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _,
      fun A => ⟨fun v => ⟨0, ⟨(0 : sphereBundle.Variation).2, fun _ _ _ =>
            Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
          Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩, fun a _ => ⟨fun _ =>
        ⟨fun _ => 0, contMDiff_const, fun _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0))
          _ _, fun _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩, fun _ =>
            Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩⟩⟩,
    fun A σ F y => (congrArg norm (hΦ A σ F y)).trans (norm_mul _ _), fun A' A φ Ψ _ h σ => ?_,
    fun γ _ a b T h σ => ?_⟩
  · exact Sigma.ext (Subsingleton.elim _ _) (heq_of_eq (value_lift (hΦ A') (hΦ A) h σ))
  · exact ⟨fun _ => (e (γ a)).trans (LinearEquiv.smulOfNeZero ℂ ℂ c hc) σ,
      isParallel_pointLine _ _ _,
      rfl, (value_transport (γ := fun t => (γ t).1) (hΦ (γ b)) (hΦ (γ a)) h σ).symm⟩

end ChernSimons.SphereBundle

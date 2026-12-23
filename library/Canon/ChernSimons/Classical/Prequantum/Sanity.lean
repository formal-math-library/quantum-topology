/-
Tests of the Chern–Simons line bundle over the connections of a surface bundle.
-/
import Canon.ChernSimons.Classical.Line.Sanity
import Canon.ChernSimons.Classical.Prequantum
import Canon.Lemmas.ChernSimons.CircleAction.TorusTransport
import Canon.Lemmas.ChernSimons.CircleAction.TorusValue
import Canon.Lemmas.ChernSimons.CircleLevel.Witness
import Canon.Lemmas.ChernSimons.CircleTorus
import Canon.Lemmas.ChernSimons.CircleTorusClasses
import Canon.Lemmas.ChernSimons.CircleTorusCurved
import Canon.Lemmas.ChernSimons.ClassicalLine
import Canon.Lemmas.ChernSimons.JumpData
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.ChernSimons.Prequantum.TrivialBundle
import Canon.Lemmas.ChernSimons.Prequantum.UnitSections
import Canon.Lemmas.ChernSimons.SlabDeck
import Canon.Lemmas.ChernSimons.SurfaceCycles
import Canon.Lemmas.ChernSimons.SurfaceGauge
import Canon.Lemmas.ChernSimons.TrivialSphereBundle
import Canon.Lemmas.ChernSimons.UnitsTorusGauge
import Canon.Lemmas.ChernSimons.Universal.Existence
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.SimplyConnected
import Canon.Lemmas.Geometry.Manifold.CylinderCochain
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# Tests of the line bundle over connections

* A change of parameter keeps classifying families, and a family that classifies at each time
  but has a component along the parameter is none.
* The segment runs from its first end to its second; along a constant path, and over a segment of
  length zero, the transport is the identity and nothing else.
* Along every smooth path there is one transport, an isometry, and the transports compose; for
  the circle at the level of the square of the first Chern class a loop on the torus has
  transport `i`.
* On the sphere with the trivial group a cylinder has phase `i`, so the direction of the segment
  matters.
* The action of a field on a cylinder with the path of connections is the transport from one end
  to the other, read in `L_{γ(b)} ⊗ conj L_{γ(a)}`.
* Smooth sections form a vector space, constants of a constant family are among them and a section
  with a jump is not. One classifying family decides smoothness along a path; for a compact group
  there are smooth frames, their smooth multiples are all smooth sections, and transports keep
  smooth sections smooth.
* The phase is divided out: for suitable data a smooth section has jumping values.
* The identity acts trivially; a stabiliser that acts nontrivially excludes from `𝒜♭_*`, and on the
  sphere with the trivial group `𝒜♭_*` is everything and has one class.
* For a simply connected group `𝒜♭_*` is every flat connection with the smallest stabiliser.
* Two connections of `𝒜♭_*` have one class exactly when their classes among all connections are
  one. On the torus with the circle the flat connections `c dx` are in `𝒜♭_*` and those of `0` and
  `π` are two classes; a curved connection with the same stabiliser is excluded. With real units a
  varying gauge transformation identifies two connections;
  with quaternion units the product connection has a bigger stabiliser.
* The two-form is unique and alternating, and is zero for the zero invariant form; for the circle
  bundle on the torus it exists and gives `dx` and `dy` the value `-2`, and not `2`.
-/

namespace ChernSimons.PrequantumSanity

noncomputable section

open Bundle MulOpposite Set
open scoped Manifold ContDiff

open ChernSimons.UniversalData

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G}

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [IsTopologicalGroup G] in
/-- The segment runs from `a` to `b`. -/
theorem segmentPath_vertices (a b : ℝ) :
    (segmentPath a b).1 (stdSimplex.vertex 0) = a ∧
      (segmentPath a b).1 (stdSimplex.vertex 1) = b := by
  constructor <;>
    simp [segmentPath, Manifold.SmoothSimplex.map_apply,
      Manifold.SmoothSimplex.unitPath_vertex_zero, Manifold.SmoothSimplex.unitPath_vertex_one]

/-- The segment from zero to one is the unit path. -/
theorem segmentPath_zero_one : segmentPath 0 1 = Manifold.SmoothSimplex.unitPath :=
  Subtype.ext (funext fun x => by simp [segmentPath, Manifold.SmoothSimplex.map_apply])

/-- Over a constant path the classifying families are the paths of classifying maps. -/
theorem isClassifyingFamily_const_iff (A : P.Connection) (K : ℝ × P.bundle.E → D.bundle.E) :
    P.IsClassifyingFamily D (fun _ => A) K ↔
      PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A.1 K :=
  Iff.rfl

/-- A change of parameter takes a classifying family of a path to one of the changed path. -/
theorem isClassifyingFamily_reparam {γ : ℝ → P.Connection} {K : ℝ × P.bundle.E → D.bundle.E}
    (hK : P.IsClassifyingFamily D γ K) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    P.IsClassifyingFamily D (γ ∘ f) fun z => K (f z.1, z.2) := by
  refine ⟨hK.1.comp ((hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun g t q => hK.2.1 g (f t) q, fun z => ?_⟩
  have hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod P.IQ)
      (fun w : ℝ × P.bundle.E => (f w.1, w.2)) z :=
    ((hf.contMDiff.mdifferentiableAt (by simp)).comp z mdifferentiableAt_fst).prodMk
      mdifferentiableAt_snd
  have e1 : mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP (fun w : ℝ × P.bundle.E => K (f w.1, w.2)) z =
      (mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP K (f z.1, z.2)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod P.IQ)
          (fun w : ℝ × P.bundle.E => (f w.1, w.2)) z) :=
    mfderiv_comp z (hK.1.mdifferentiableAt (by simp)) hg
  have e2 : mfderiv (𝓘(ℝ, ℝ).prod P.IQ) P.IQ Prod.snd z =
      (mfderiv (𝓘(ℝ, ℝ).prod P.IQ) P.IQ Prod.snd (f z.1, z.2)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod P.IQ) (𝓘(ℝ, ℝ).prod P.IQ)
          (fun w : ℝ × P.bundle.E => (f w.1, w.2)) z) :=
    mfderiv_comp z (g := (Prod.snd : ℝ × P.bundle.E → P.bundle.E)) mdifferentiableAt_snd hg
  rw [e1, e2, ← ContinuousLinearMap.comp_assoc, hK.2.2 (f z.1, z.2)]
  rfl

/-- A stretch of a classifying family over which the connection is constant is a path of
classifying maps. -/
theorem isConnectionFamily_reparam {γ : ℝ → P.Connection} {K : ℝ × P.bundle.E → D.bundle.E}
    (hK : P.IsClassifyingFamily D γ K) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {A : P.Connection}
    (hA : ∀ s, γ (f s) = A) :
    PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A.1
      fun z : ℝ × P.bundle.E => K (f z.1, z.2) := by
  have h := isClassifyingFamily_reparam hK hf
  rw [show γ ∘ f = fun _ => A from funext hA] at h
  exact h

/-- Every member of a classifying family is a classifying map of the connection at its time. -/
theorem slice_mem_connectionMaps {γ : ℝ → P.Connection} {K : ℝ × P.bundle.E → D.bundle.E}
    (hK : P.IsClassifyingFamily D γ K) (t : ℝ) :
    (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1 :=
  PrincipalBundle.PullsBackToProd.slice (Θ := D.connection) (A := (γ t).1)
    (isConnectionFamily_reparam hK (f := fun _ => t) contDiff_const fun _ => rfl) (0 : ℝ)

/-- Over a segment on which the connection is constant a section changes by the phase of the
segment. -/
theorem apply_eq_productPhase {γ : ℝ → P.Connection} {a b : ℝ} {A : P.Connection}
    (hA : ∀ s, γ (a + s * (b - a)) = A) (σ : D.line (P.field A).surface.orientation
        (P.field A).connection)
    {K : ℝ × P.bundle.E → D.bundle.E} (hK : P.IsClassifyingFamily D γ K)
    {k : ℝ × P.surface.carrier → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hkK : ∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q)))
    (Fa Fb : PrincipalBundle.connectionMaps D.connection A.1) (ha : ∀ q, Fa.1 q = K (a, q))
    (hb : ∀ q, Fb.1 q = K (b, q))
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) :
    σ.1 Fb y = D.productPhase hk (Finsupp.single (segmentPath a b) 1) y.chain * σ.1 Fa y := by
  have hf : ContDiff ℝ ∞ fun s : ℝ => a + s * (b - a) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have h := σ.2.1 y Fa Fb _ (isConnectionFamily_reparam hK hf hA)
    (fun q => by simp [ha]) (fun q => by simp [hb])
    (fun z : ℝ × P.surface.carrier => k (a + z.1 * (b - a), z.2))
    (hk.comp ((hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) (fun t q => hkK _ q)
  have hid : Manifold.pushChain (f := id) (I := 𝓡 2) (J := 𝓡 2) contMDiff_id 2 y.chain = y.chain :=
    Finsupp.mapDomain_id
  have e : D.productPhase hk (Finsupp.single (segmentPath a b) 1) y.chain =
      D.cylinderPhase (k := fun z : ℝ × P.surface.carrier => k (a + z.1 * (b - a), z.2))
        (hk.comp ((hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) y.chain := by
    have hs : Finsupp.single (segmentPath a b) (1 : ℤ) = Manifold.pushChain hf.contMDiff 1
        (Finsupp.single Manifold.SmoothSimplex.unitPath 1) := by
      rw [Manifold.pushChain_single]; rfl
    conv_lhs => rw [hs, UniversalData.productPhase, ← hid, Manifold.crossOne_pushChain,
      Manifold.pushChain_pushChain]
    rfl
  rw [e]
  exact h

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A constant family is smooth. -/
theorem isSmoothFamily_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : P.Connection) : P.IsSmoothFamily fun _ : V => A :=
  A.2.contMDiff.comp contMDiff_snd

/-- Along a constant path the identity is the transport. -/
theorem isTransport_const (A : P.Connection) (a b : ℝ) :
    IsTransport D P (fun _ => A) a b LinearMap.id :=
  ⟨isSmoothFamily_const A, fun σ _ _ hk hK hkK Fa Fb ha hb y =>
    apply_eq_productPhase (fun _ => rfl) σ hK hk hkK Fa Fb ha hb y⟩

/-- Over a segment of length zero of a smooth path the identity is the transport. -/
theorem isTransport_self {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ) (a : ℝ) :
    IsTransport D P γ a a LinearMap.id :=
  ⟨hγ, fun σ _ _ hk hK hkK Fa Fb ha hb y =>
    apply_eq_productPhase (fun s => by simp) σ hK hk hkK Fa Fb ha hb y⟩

/-- A path that is not smooth has no transport, not even over a segment of length zero. -/
theorem not_isTransport_of_not_isSmoothFamily {γ : ℝ → P.Connection}
    (hγ : ¬ P.IsSmoothFamily γ) (a : ℝ) : ¬ IsTransport D P γ a a LinearMap.id :=
  fun h => hγ h.1

/-- Every classifying map is a constant classifying family with a map of bases. -/
theorem exists_constFamily (A : P.Connection)
    (F : PrincipalBundle.connectionMaps D.connection A.1) :
    ∃ (K : ℝ × P.bundle.E → D.bundle.E) (k : ℝ × P.surface.carrier → D.B),
      P.IsClassifyingFamily D (fun _ => A) K ∧ ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k ∧
      (∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q))) ∧ ∀ t q, K (t, q) = F.1 q := by
  obtain ⟨K, k, hK, hk, h0, -, hkK⟩ := D.exists_path A.2 F F
  refine ⟨fun z => K (0, z.2), fun z => k (0, z.2),
    isConnectionFamily_reparam (γ := fun _ => A) hK (f := fun _ => (0 : ℝ)) contDiff_const
      fun _ => rfl,
    hk.comp (contMDiff_const.prodMk contMDiff_snd), fun _ q => hkK 0 q, fun _ q => h0 q⟩

/-- Along a constant path the transport is only the identity. -/
theorem isTransport_const_unique (A : P.Connection) {a b : ℝ}
    {T : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line
        (P.field A).surface.orientation (P.field A).connection}
    (hT : IsTransport D P (fun _ => A) a b T) : T = LinearMap.id := by
  refine LinearMap.ext fun σ => Subtype.ext (funext fun F => funext fun y => ?_)
  obtain ⟨K, k, hK, hk, hkK, hF⟩ := exists_constFamily A F
  show (T σ).1 F y = σ.1 F y
  rw [hT.2 σ K k hk hK hkK F F (fun q => (hF a q).symm) (fun q => (hF b q).symm) y]
  exact (apply_eq_productPhase (γ := fun _ => A) (fun _ => rfl) σ hK hk hkK F F
    (fun q => (hF a q).symm) (fun q => (hF b q).symm) y).symm

/-- Along a path that is constant on no more than a line the zero map is no transport. -/
theorem not_isTransport_zero (A : P.Connection) (a b : ℝ)
    (u : D.line (P.field A).surface.orientation (P.field A).connection) (hu : u ≠ 0) :
        ¬ IsTransport D P (fun _ => A) a b 0 := fun h =>
  hu (LinearMap.congr_fun (isTransport_const_unique A h) u).symm

/-- The zero section is smooth. -/
theorem isSmoothSection_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) :
    IsSmoothSection D P γ fun _ => 0 := by
  refine ⟨hγ, fun c _ K k hk _ _ F _ y => ?_⟩
  simp [contDiff_const]

/-- The sum of smooth sections is smooth. -/
theorem isSmoothSection_add {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {γ : V → P.Connection} {σ τ : ∀ v, D.line (P.field
        (γ v)).surface.orientation (P.field (γ v)).connection}
    (hσ : IsSmoothSection D P γ σ) (hτ : IsSmoothSection D P γ τ) :
    IsSmoothSection D P γ fun v => σ v + τ v := by
  refine ⟨hσ.1, fun c hc K k hk hK hkK F hF y => ?_⟩
  have := (hσ.2 c hc K k hk hK hkK F hF y).add (hτ.2 c hc K k hk hK hkK F hF y)
  simpa [add_div] using this

/-- A smooth multiple of a smooth section is smooth. -/
theorem isSmoothSection_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {γ : V → P.Connection} {σ : ∀ v, D.line (P.field
        (γ v)).surface.orientation (P.field (γ v)).connection}
    (hσ : IsSmoothSection D P γ σ) {f : V → ℂ} (hf : ContDiff ℝ ∞ f) :
    IsSmoothSection D P γ fun v => f v • σ v := by
  refine ⟨hσ.1, fun c hc K k hk hK hkK F hF y => ?_⟩
  have := (hf.comp hc).mul (hσ.2 c hc K k hk hK hkK F hF y)
  simpa [mul_div_assoc] using this

/-- A fixed vector over a fixed connection is a smooth section. -/
theorem isSmoothSection_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (A : P.Connection) (u : D.line (P.field A).surface.orientation (P.field A).connection) :
    IsSmoothSection D P (fun _ : V => A) fun _ => u := by
  refine ⟨isSmoothFamily_const A, fun c _ K k hk hK hkK F hF y => ?_⟩
  convert (contDiff_const (c := u.1 (F 0) y) : ContDiff ℝ ∞ fun _ : ℝ => u.1 (F 0) y) using 2 with t
  show u.1 (F t) y / _ = _
  rw [apply_eq_productPhase (γ := fun _ => A) (a := 0) (b := t) (fun _ => rfl) u hK hk hkK
    (F 0) (F t) (hF 0) (hF t) y]
  refine mul_div_cancel_left₀ _ (norm_ne_zero_iff.1 ?_)
  rw [UniversalData.productPhase, LineSanity.norm_cochainPhase]
  exact one_ne_zero

/-- A section that jumps is not smooth. -/
theorem not_isSmoothSection_jump (A : P.Connection) (u : D.line (P.field A).surface.orientation
    (P.field A).connection)
    (F : PrincipalBundle.connectionMaps D.connection A.1)
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) (hu : u.1 F y ≠ 0) :
    ¬ IsSmoothSection D P (fun _ : ℝ => A) fun t => (if t = 0 then (1 : ℂ) else 0) • u := by
  intro h
  obtain ⟨K, k, hK, hk, hkK, hF⟩ := exists_constFamily A F
  have hc := (h.2 id contDiff_id K k hk hK hkK (fun _ => F) (fun t q => (hF t q).symm) y).continuous
  have hph : ∀ t, D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain = 1 := fun t =>
    mul_right_cancel₀ hu (((one_mul _).trans (apply_eq_productPhase (γ := fun _ => A)
      (fun _ => rfl) u hK hk hkK F F (fun q => (hF 0 q).symm) (fun q => (hF t q).symm) y)).symm)
  have hc0 : Continuous fun t : ℝ => (if t = 0 then (1 : ℂ) else 0) * u.1 F y := by
    refine hc.congr fun t => ?_
    rcases eq_or_ne t 0 with rfl | ht
    · simp [hph]
    · simp [hph, ht]
  have h0 := hc0.ext_on (dense_compl_singleton (0 : ℝ)) (g := fun _ => 0) continuous_const
    (fun t ht => by simp [show t ≠ 0 from ht])
  exact hu (by simpa using congrFun h0 0)

/-- A continuous section with a corner is not smooth. -/
theorem not_isSmoothSection_abs (A : P.Connection) (u : D.line (P.field A).surface.orientation
    (P.field A).connection)
    (F : PrincipalBundle.connectionMaps D.connection A.1)
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) (hu : u.1 F y ≠ 0) :
    ¬ IsSmoothSection D P (fun _ : ℝ => A) fun t => ((|t| : ℝ) : ℂ) • u := by
  intro h
  obtain ⟨K, k, hK, hk, hkK, hF⟩ := exists_constFamily A F
  have hph : ∀ t, D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain = 1 := fun t =>
    mul_right_cancel₀ hu (((one_mul _).trans (apply_eq_productPhase (γ := fun _ => A)
      (fun _ => rfl) u hK hk hkK F F (fun q => (hF 0 q).symm) (fun q => (hF t q).symm) y)).symm)
  have hs := h.2 id contDiff_id K k hk hK hkK (fun _ => F) (fun t q => (hF t q).symm) y
  have hd : Differentiable ℝ fun t : ℝ => ((|t| : ℝ) : ℂ) := by
    have h2 := (hs.mul (contDiff_const (c := (u.1 F y)⁻¹))).differentiable (by simp)
    refine (funext fun t => ?_ : (fun t : ℝ => ((|t| : ℝ) : ℂ)) = _) ▸ h2
    show _ = ((|t| : ℝ) : ℂ) * u.1 F y / _ * _
    rw [hph, div_one, mul_inv_cancel_right₀ hu]
  exact not_differentiableAt_abs_zero (Complex.reCLM.differentiableAt.comp 0 (hd 0))

/-- The identity gauge transformation lifts to the identity. -/
theorem isGaugeLift_id {φ : P.Gauge} (hφ : ∀ q, φ.toDiffeomorph q = q) (A : P.Connection) :
    IsGaugeLift D P φ (A' := A) (A := A) LinearMap.id := by
  have h : (φ.toDiffeomorph : P.bundle.E → P.bundle.E) = id := funext hφ
  unfold IsGaugeLift
  have h' : (φ.toDiffeomorph.symm : P.bundle.E → P.bundle.E) = id := funext fun q =>
    (hφ _).symm.trans (φ.toDiffeomorph.apply_symm_apply q)
  refine ⟨funext fun q => ?_, ?_⟩
  · rw [PrincipalBundle.GaugeTransformation.pullback, h, mfderiv_id]
    exact (ContinuousLinearMap.comp_id _).symm
  · rw [h']
    exact LineSanity.isPushforward_refl D P.surface.orientation A.1

/-- The identity gauge transformation acts trivially. -/
theorem actsTrivially_id {φ : P.Gauge} (hφ : ∀ q, φ.toDiffeomorph q = q) (A : P.Connection) :
    ActsTrivially D P φ A :=
  isGaugeLift_id hφ A

/-- Minus the identity is no lift of the identity. -/
theorem not_isGaugeLift_neg {φ : P.Gauge} (hφ : ∀ q, φ.toDiffeomorph q = q) (A : P.Connection)
    (u : D.line (P.field A).surface.orientation (P.field A).connection) (F :
        PrincipalBundle.connectionMaps D.connection A.1)
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) (hu : u.1 F y ≠ 0) :
    ¬ IsGaugeLift D P φ (A' := A) (A := A) (-LinearMap.id) := fun h => by
  have := h.2.2.2.2 u F F y y
    (funext fun q => congrArg F.1
      ((hφ (φ.toDiffeomorph.symm q)).symm.trans (φ.toDiffeomorph.apply_symm_apply q)).symm)
    (Finsupp.mapDomain_id).symm
  refine hu ?_
  have h2 : -(u.1 F y) = u.1 F y := this
  linear_combination (-(1 / 2 : ℂ)) * h2

/-- A gauge transformation that acts trivially fixes the connection. -/
theorem isPullback_of_actsTrivially {φ : P.Gauge} {A : P.Connection}
    (h : ActsTrivially D P φ A) : P.IsPullback φ A A :=
  h.1

/-- A gauge transformation that moves the connection does not act trivially on its line. -/
theorem not_actsTrivially_of_moves {φ : P.Gauge} {A : P.Connection}
    (hA : ¬ P.IsPullback φ A A) : ¬ ActsTrivially D P φ A :=
  fun h => hA (isPullback_of_actsTrivially h)

/-- If a gauge transformation acts trivially then a lift of it is the identity. -/
theorem eq_id_of_actsTrivially {φ : P.Gauge} {A : P.Connection}
    (hA : P.IsPullback φ A A) (ht : ActsTrivially D P φ A)
    {Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line
        (P.field A).surface.orientation (P.field A).connection} (h : IsGaugeLift D P φ Ψ) :
    Ψ = LinearMap.id := by
  refine LinearMap.ext fun σ => Subtype.ext (funext fun F => funext fun y => ?_)
  have hmem : F.1 ∘ φ.toDiffeomorph.symm ∈ PrincipalBundle.connectionMaps D.connection A.1 :=
    PrincipalBundle.comp_mem_connectionMaps F.2 hA.symm.mem_connectionMaps
  exact (h.2.2.2.2 σ F ⟨_, hmem⟩ y y rfl Finsupp.mapDomain_id.symm).trans
    (ht.2.2.2.2 σ F ⟨_, hmem⟩ y y rfl Finsupp.mapDomain_id.symm).symm

/-- Every gauge transformation that fixes a connection has a lift to its line. -/
theorem exists_isGaugeLift_stabiliser {φ : P.Gauge} {A : P.Connection}
    (hA : P.IsPullback φ A A) : ∃ Ψ, IsGaugeLift D P φ (A' := A) (A := A) Ψ := by
  have : IsManifold (𝓡 2) 1 P.surface.carrier := IsManifold.of_le (n := ∞) (by decide)
  obtain ⟨Ψ, hΨ⟩ := D.exists_isPushforward
    (φ := Diffeomorph.refl (𝓡 2) P.surface.carrier ∞) hA.symm.mem_connectionMaps
    (Manifold.Orientation.Preserves.id P.surface.orientation)
    fun q => (SurfaceBundle.gaugeSymm φ).proj_apply q
  exact ⟨Ψ, hA, hΨ⟩

/-- Where a transformation of the stabiliser acts nontrivially, the only vector of the line that it
fixes is zero: there no line descends. -/
theorem eq_zero_of_lift_fixed {φ : P.Gauge} {A : P.Connection} (hφ : ¬ ActsTrivially D P φ A)
    {Ψ : D.line (P.field A).surface.orientation (P.field A).connection →ₗ[ℂ] D.line
        (P.field A).surface.orientation (P.field A).connection} (h : IsGaugeLift D P φ Ψ)
    {σ : D.line (P.field A).surface.orientation (P.field A).connection} (hσ : Ψ σ = σ) :
    σ = 0 := by
  by_contra hne
  obtain ⟨u, hu, -, hspan⟩ := D.exists_line_generator (hQ := P.isSmooth) A.2 P.surface.orientation
  have hsp : ∀ τ, ∃ c : ℂ,
      τ = c • (⟨u, hu⟩ : D.line (P.field A).surface.orientation (P.field A).connection) := fun τ =>
    (hspan τ.1 τ.2).imp fun c hc => Subtype.ext hc
  obtain ⟨d, hd⟩ := hsp σ
  have hd0 : d ≠ 0 := fun h0 => hne (by rw [hd, h0, zero_smul])
  have hid : Ψ = LinearMap.id := LinearMap.ext fun τ => by
    obtain ⟨c, hc⟩ := hsp τ
    rw [hd, map_smul] at hσ
    rw [hc, map_smul, smul_right_injective _ hd0 hσ, LinearMap.id_apply]
  subst hid
  exact hφ h

/-- A connection with a gauge transformation in its stabiliser that acts by `-1` is not in
`𝒜♭_*`. -/
theorem notMem_flatStar_of_neg {φ : P.Gauge} {A : P.Connection} (hA : P.IsPullback φ A A)
    (h : IsGaugeLift D P φ (A' := A) (A := A) (-LinearMap.id))
    (u : D.line (P.field A).surface.orientation (P.field A).connection) (hu : u ≠ 0) :
        A ∉ flatStar D P := fun hm => by
  have := LinearMap.congr_fun (eq_id_of_actsTrivially hA (hm.2.2 φ hA) h) u
  have h2 : -u = u := this
  have h3 : (2 : ℂ) • u = 0 := by
    rw [two_smul]
    nth_rw 1 [← h2]
    exact neg_add_cancel u
  exact hu ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- A connection with a noncentral gauge transformation in its stabiliser is not in `𝒜♭_*`. -/
theorem notMem_flatStar_of_not_central {φ : P.Gauge} {A : P.Connection}
    (hA : P.IsPullback φ A A) (hφ : ¬ P.IsLocallyConstantCentral φ) : A ∉ flatStar D P :=
  fun hm => hφ ((hm.2.1 φ).1 hA)

/-- Gauge equivalent connections have one class. -/
theorem mk_eq_of_isPullback {A A' : flatStar D P} {φ : P.Gauge}
    (h : P.IsPullback φ A'.1 A.1) : StarModuli.mk D P A = StarModuli.mk D P A' :=
  Quot.sound ⟨φ, h⟩

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- Connections are gauge equivalent exactly when their classes are equal. -/
theorem gaugeClasses_mk_eq_iff {S : Set P.Connection} (A A' : S) :
    SurfaceBundle.GaugeClasses.mk P A = SurfaceBundle.GaugeClasses.mk P A' ↔ ∃ φ, P.IsPullback φ A'.1 A.1 := by
  have he : Equivalence fun A A' : S => ∃ φ, P.IsPullback φ A'.1 A.1 :=
    { refl := fun A => ⟨_, SurfaceBundle.IsPullback.refl A.1⟩
      symm := fun ⟨_, h⟩ => ⟨_, h.symm⟩
      trans := fun ⟨φ, h⟩ ⟨ψ, h'⟩ =>
        ⟨SurfaceBundle.gaugeTrans ψ φ, h.trans (φ := φ) (ψ := ψ) (fun _ => rfl) h'⟩ }
  exact he.quot_mk_eq_iff A A'

/-- The classes of `𝒜♭_*` are the classes of the gauge action on all connections that meet it. -/
theorem starModuli_mk_eq_iff_gaugeClasses (A A' : flatStar D P) :
    StarModuli.mk D P A = StarModuli.mk D P A' ↔
      PrincipalBundle.gaugeClasses.mk A.1 = PrincipalBundle.gaugeClasses.mk A'.1 := by
  refine (gaugeClasses_mk_eq_iff A A').trans (Iff.trans ?_
    ((gaugeClasses_mk_eq_iff (S := univ) ⟨A.1, trivial⟩ ⟨A'.1, trivial⟩).symm.trans ?_))
  · exact Iff.rfl
  · exact ⟨fun h => congrArg (Quot.lift (fun B : (univ : Set P.Connection) =>
        PrincipalBundle.gaugeClasses.mk B.1) fun B B' ⟨φ, hφ⟩ => Quot.sound ⟨φ, hφ⟩) h,
      fun h => congrArg (Quot.lift (fun B : P.Connection =>
        (Quot.mk _ ⟨B, trivial⟩ : P.GaugeClasses univ)) fun B B' ⟨φ, hφ⟩ => Quot.sound ⟨φ, hφ⟩) h⟩

/-- Along every smooth path there is exactly one transport, and it is an isometry. -/
theorem exists_unique_isometry_transport {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ)
    (a b : ℝ) :
    ∃ T, IsTransport D P γ a b T ∧ (∀ T', IsTransport D P γ a b T' → T' = T) ∧
      IsIsometry D T :=
  exists_isTransport hγ a b

/-- The transports of adjacent intervals compose, and back again they cancel. -/
theorem transport_add {γ : ℝ → P.Connection} {a b c : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection}
    {T' : D.line (P.field (γ b)).surface.orientation (P.field (γ b)).connection →ₗ[ℂ] D.line
        (P.field (γ c)).surface.orientation (P.field (γ c)).connection}
    {S : D.line (P.field (γ b)).surface.orientation (P.field (γ b)).connection →ₗ[ℂ] D.line
        (P.field (γ a)).surface.orientation (P.field (γ a)).connection}
    (hT : IsTransport D P γ a b T) (hT' : IsTransport D P γ b c T')
    (hS : IsTransport D P γ b a S) :
    IsTransport D P γ a c (T'.comp T) ∧ S.comp T = LinearMap.id :=
  ⟨hT.trans hT', IsTransport.unique hT.1 (isTransport_self hT.1 a) (hT.trans hS)⟩

/-- The choice of the classifying family does not matter: a section along a path is smooth exactly
when in the trivialisation by any one classifying family it is a smooth function. -/
theorem isSmoothSection_iff_family {γ : ℝ → P.Connection} (hγ : P.IsSmoothFamily γ)
    {K : ℝ × P.bundle.E → D.bundle.E} (hK : P.IsClassifyingFamily D γ K)
    {k : ℝ × P.surface.carrier → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hkK : ∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q)))
    {F : ∀ t, PrincipalBundle.connectionMaps D.connection (γ t).1}
    (hF : ∀ t q, (F t).1 q = K (t, q))
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2)
    (σ : ∀ t, D.line (P.field (γ t)).surface.orientation (P.field (γ t)).connection) :
    IsSmoothSection D P γ σ ↔ ContDiff ℝ ∞ fun t =>
      (σ t).1 (F t) y / D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain := by
  refine ⟨fun h => h.2 id contDiff_id K k hk hK hkK F hF y, fun h => ?_⟩
  choose T hT _ hTi using fun t => exists_isTransport (D := D) hγ 0 t
  obtain ⟨u, hu, -⟩ := exists_isUnitVector D (P.field (γ 0))
  have hρs : IsSmoothSection D P γ fun t => T t u :=
    isSmoothSection_of_parallel hγ fun t S hS => by
      rw [IsTransport.unique hγ (isTransport_self hγ 0) (hT 0), LinearMap.id_apply]
      exact LinearMap.congr_fun (IsTransport.unique hγ (hT t) hS) u
  obtain ⟨f, rfl⟩ := exists_coefficient (γ := γ) (fun t => (hTi t).2.2 u hu) σ
  refine (isSmoothSection_smul_iff (fun t => (hTi t).2.2 u hu) hρs f).2 fun c hc => ?_
  have hu0 : u.1 (F 0) y ≠ 0 := norm_ne_zero_iff.1 (by rw [hu (F 0) y]; exact one_ne_zero)
  have hne : ∀ t, D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain ≠ 0 := fun t =>
    norm_ne_zero_iff.1 (by
      rw [UniversalData.productPhase, LineSanity.norm_cochainPhase]; exact one_ne_zero)
  have e : ∀ t, f t = (f t * (T t u).1 (F t) y /
      D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain) * (u.1 (F 0) y)⁻¹ := fun t => by
    rw [(hT t).2 u K k hk hK hkK (F 0) (F t) (hF 0) (hF t) y]
    have := hne t
    field_simp
  rw [show f = _ from funext e]
  exact (h.mul contDiff_const).comp hc

/-- The origin of the segments does not matter: the phases measured from `0` and from `a` differ by
the constant phase of the segment from `0` to `a`. -/
theorem segment_phase_add {k : ℝ × P.surface.carrier → D.B}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2) (a t : ℝ) :
    D.productPhase hk (Finsupp.single (segmentPath 0 t) 1) y.chain =
      D.productPhase hk (Finsupp.single (segmentPath 0 a) 1) y.chain *
        D.productPhase hk (Finsupp.single (segmentPath a t) 1) y.chain :=
  D.segmentPhase_comp hk y.chainBoundary_eq_zero 0 a t

/-- For a simply connected group `𝒜♭_*` is every flat connection with the smallest stabiliser:
that the stabiliser acts trivially adds nothing. -/
theorem flatStar_eq_of_simplyConnectedSpace [SimplyConnectedSpace G] :
    flatStar D P = {A | A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth ∧
      P.HasSmallestStabiliser A} := by
  obtain ⟨s, hs, hsec⟩ := P.exists_smooth_section
  exact Set.ext fun A => ⟨fun h => ⟨h.1, h.2.1⟩, fun h =>
    ⟨h.1, h.2, fun φ hφ => actsTrivially_of_section D hs hsec ((h.2 φ).1 hφ) A⟩⟩

/-- The action of a cylinder is the transport: let `W` be a field whose manifold lies over
`ℝ × Σ` by `c`, with a bundle map `C` over `c` that pulls back the connection of the path `γ`, with
its boundary at `a` reversed and at `b`, and let the fundamental chain go to `[a, b] × y`. Then
the entry of the action at the two ends is the product of the transport of a unit vector at `b`
and the conjugate of the vector at `a`. -/
theorem isActionOf_cylinder {γ : ℝ → P.Connection} {a b : ℝ}
    {T : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection →ₗ[ℂ] D.line
        (P.field (γ b)).surface.orientation (P.field (γ b)).connection} (hT :
            IsTransport D P γ a b T)
    {σ : D.line (P.field (γ a)).surface.orientation (P.field (γ a)).connection} (hσ :
        IsUnitVector D σ)
    (W : ThreeManifoldField I G) {s : D.line W.boundary.surface.orientation W.boundary.connection}
        (hs : IsActionOf D W s)
    {c : W.carrier → ℝ × P.surface.carrier}
    (hc : ContMDiff (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ c) {C : W.bundle.E → ℝ × P.bundle.E}
    (hC : ContMDiff W.IP (𝓘(ℝ, ℝ).prod P.IQ) ∞ C)
    (hCG : ∀ (g : G) p, C (op g • p) = ((C p).1, op g • (C p).2))
    (hCc : ∀ p, ((C p).1, P.bundle.proj (C p).2) = c (W.bundle.proj p))
    (hCA : ∀ p, W.connection p = (γ (C p).1).1 (C p).2 ∘L
      mfderiv (𝓘(ℝ, ℝ).prod P.IQ) P.IQ Prod.snd (C p) ∘L
        mfderiv W.IP (𝓘(ℝ, ℝ).prod P.IQ) C p)
    (endA : SurfaceField.Hom (P.field (γ a)).reverse W.boundary)
    (endB : SurfaceField.Hom (P.field (γ b)) W.boundary)
    (hA : ∀ q : P.bundle.E, C (W.restriction (endA.map q)) = (a, q))
    (hB : ∀ q : P.bundle.E, C (W.restriction (endB.map q)) = (b, q))
    (y : Manifold.SmoothFundamentalCycle P.surface.orientation 2)
    (x : Manifold.SmoothFundamentalCycle W.orientation 3)
    (y' : Manifold.SmoothFundamentalCycle W.boundary.surface.orientation 2)
    (hy' : y'.chain = Manifold.pushChain endB.contMDiff_base 2 y.chain -
      Manifold.pushChain endA.contMDiff_base 2 y.chain)
    (hx : Manifold.chainBoundary 2 x.chain = Manifold.pushChain W.contMDiff_incl 2
      (Manifold.pushChain endB.contMDiff_base 2 y.chain -
        Manifold.pushChain endA.contMDiff_base 2 y.chain))
    (hxc : Manifold.pushChain hc 3 x.chain =
      Manifold.crossOne 2 (Finsupp.single (segmentPath a b) 1) y.chain)
    {K : ℝ × P.bundle.E → D.bundle.E} (hK : P.IsClassifyingFamily D γ K)
    {k : ℝ × P.surface.carrier → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hkK : ∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q)))
    (Fa : PrincipalBundle.connectionMaps D.connection (γ a).1)
    (Fb : PrincipalBundle.connectionMaps D.connection (γ b).1)
    (F : PrincipalBundle.connectionMaps D.connection W.boundary.connection)
    (hFa : ∀ q, Fa.1 q = K (a, q)) (hFb : ∀ q, Fb.1 q = K (b, q))
    (hF : F.1 = K ∘ C ∘ W.restriction) :
    s.1 F y' = (T σ).1 Fb y * (starRingEnd ℂ) (σ.1 Fa y) ∧
      F.1 ∘ endA.map = Fa.1 ∧ F.1 ∘ endB.map = Fb.1 := by
  have hKC : K ∘ C ∈ PrincipalBundle.connectionMaps D.connection W.connection := by
    refine ⟨hK.1.comp hC, fun g p => ?_, fun p => ?_⟩
    · show K (C (op g • p)) = op g • K (C p)
      rw [hCG, hK.2.1]
    · rw [mfderiv_comp p (hK.1.mdifferentiableAt (by simp)) (hC.mdifferentiableAt (by simp)),
        hCA p]
      show (D.connection (K (C p)) ∘L mfderiv (𝓘(ℝ, ℝ).prod P.IQ) D.IP K (C p)) ∘L _ = _
      rw [hK.2.2 (C p)]
      rfl
  have hbase : ∀ p, (k ∘ c) (W.bundle.proj p) = D.bundle.proj ((K ∘ C) p) := fun p => by
    rw [Function.comp_apply, ← hCc p, hkK]
    rfl
  have h := hs ⟨_, hKC⟩ F x y' (k ∘ c) (hk.comp hc) (by rw [hF]; rfl) (hy'.symm ▸ hx) hbase
  refine ⟨?_, funext fun q => by simp [hF, hA, hFa], funext fun q => by simp [hF, hB, hFb]⟩
  rw [h, ← Manifold.pushChain_pushChain hc hk, hxc, hT.2 σ K k hk hK hkK Fa Fb hFa hFb y,
    mul_assoc, Complex.mul_conj', hσ Fa y]
  simp [UniversalData.productPhase]

end General

section Form

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] {P : SurfaceBundle I G}
  {pol : LieGroup.invariantForms I G 2} {w w' : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] [IsTopologicalGroup G] in
/-- A two-form of the surface is determined by the bracket that it pulls back to. -/
theorem form_ext {β β' : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
      β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
        mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
      β' (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
        mfderiv P.IQ (𝓡 2) P.bundle.proj q v]) : β = β' := by
  funext x
  obtain ⟨q, rfl⟩ := P.bundle.surjective_proj x
  ext z
  obtain ⟨u, hu⟩ := P.isSmooth.surjective_mfderiv_proj q (z 0)
  obtain ⟨v, hv⟩ := P.isSmooth.surjective_mfderiv_proj q (z 1)
  have e : z = ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u, mfderiv P.IQ (𝓡 2) P.bundle.proj q v] := by
    funext i
    fin_cases i
    · exact hu.symm
    · exact hv.symm
  rw [e]
  exact h q u v

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A two-form is unique. -/
theorem isAtiyahBottForm_unique (hw : IsAtiyahBottForm P pol w)
    (hw' : IsAtiyahBottForm P pol w') : w = w' := by
  refine LinearMap.ext₂ fun a b => ?_
  obtain ⟨β, -, hβ, hy⟩ := hw a b
  obtain ⟨β', -, hβ', hy'⟩ := hw' a b
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  rw [hy y, hy' y, form_ext fun q u v => (hβ q u v).trans (hβ' q u v).symm]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The two-form is alternating. -/
theorem isAtiyahBottForm_apply_self (hw : IsAtiyahBottForm P pol w) (a : P.Variation) :
    w a a = 0 := by
  obtain ⟨β, -, hβ, hy⟩ := hw a a
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface P.surface.orientation
  have hs : ∀ x y : GroupLieAlgebra I G, pol.1 ![x, y] = pol.1 ![y, x] := fun x y => by
    rw [← pol.2.1 (Equiv.swap 0 1) ![x, y]]
    congr 1
    funext i
    fin_cases i <;> rfl
  have h0 : β = 0 := form_ext fun q u v => by rw [hβ q u v, hs, sub_self]; rfl
  rw [hy y, h0, Manifold.chainIntegral_zero, mul_zero, neg_zero]

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- The form of the zero invariant form is zero. -/
theorem isAtiyahBottForm_zero_iff : IsAtiyahBottForm P 0 w ↔ w = 0 := by
  have h0 : IsAtiyahBottForm P 0 0 := fun a b => ⟨0, Manifold.isSmoothForm_zero,
    fun q u v => (sub_zero (0 : ℝ)).symm, fun y => by
      rw [Manifold.chainIntegral_zero, mul_zero, neg_zero]; rfl⟩
  exact ⟨fun h => isAtiyahBottForm_unique h h0, fun h => h ▸ h0⟩

end Form

section Torus

open CircleTorus

attribute [local instance] torusAction

/-- On the torus the two-form exists and gives `dx` and `dy` the value `-2`. -/
theorem isAtiyahBottForm_torusForm :
    IsAtiyahBottForm torusBundle circleForm (-torusForm) ∧
      (-torusForm) (coordVariation 0) (coordVariation 1) = -2 :=
  ⟨fun a b => ⟨CircleTorus.bracketForm a b, CircleTorus.isSmoothForm_bracketForm a b,
    CircleTorus.bracketForm_proj a b,
    fun y => congrArg (-·) (torusForm_eq_integral a b y)⟩,
    congrArg (-·) torusForm_coordVariation⟩

/-- The opposite sign is wrong: `2 ∫ ⟨a ∧ b⟩` is not the form of (3.18). -/
theorem not_isAtiyahBottForm_neg : ¬ IsAtiyahBottForm torusBundle circleForm torusForm := fun h => by
  have e := isAtiyahBottForm_unique h isAtiyahBottForm_torusForm.1
  have := isAtiyahBottForm_torusForm.2
  rw [← e, torusForm_coordVariation] at this
  norm_num at this

/-- The zero form is not the two-form of the torus. -/
theorem not_isAtiyahBottForm_zero : ¬ IsAtiyahBottForm torusBundle circleForm 0 := fun h => by
  have e := isAtiyahBottForm_unique h isAtiyahBottForm_torusForm.1
  have := isAtiyahBottForm_torusForm.2
  rw [← e] at this
  norm_num at this

end Torus

section Compact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Every smooth family has a smooth frame of unit norm, and the smooth sections are its smooth
multiples. -/
theorem exists_frame {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) :
    ∃ e : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field (γ v)).connection,
      (∀ v, IsUnitVector D (e v)) ∧
      ∀ σ : ∀ v, D.line (P.field (γ v)).surface.orientation (P.field (γ v)).connection,
        ∃ f : V → ℂ, σ = (fun v => f v • e v) ∧
          (IsSmoothSection D P γ σ ↔
            ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => f (c t)) := by
  obtain ⟨e, he, hes⟩ := exists_smooth_unitSection D P hγ
  refine ⟨e, he, fun σ => ?_⟩
  obtain ⟨f, rfl⟩ := exists_coefficient he σ
  exact ⟨f, rfl, isSmoothSection_smul_iff he hes f⟩

/-- Transports along a smooth family of paths take smooth sections to smooth sections: the
trivialisation by transports is one of the smooth structure. -/
theorem isSmoothSection_transported {Γ : V × ℝ → P.Connection} (hΓ : P.IsSmoothFamily Γ)
    {σ : ∀ v, D.line (P.field (Γ (v, 0))).surface.orientation (P.field (Γ (v, 0))).connection}
    {τ : ∀ v, D.line (P.field (Γ (v, 1))).surface.orientation (P.field (Γ (v, 1))).connection}
    (hτ : ∀ v T, IsTransport D P (fun t => Γ (v, t)) 0 1 T → T (σ v) = τ v)
    (hσ : IsSmoothSection D P (fun v => Γ (v, 0)) σ) :
    IsSmoothSection D P (fun v => Γ (v, 1)) τ :=
  isSmoothSection_of_isTransport hΓ hτ hσ

end Compact

section Circle

open CircleTorus CircleAction Manifold

attribute [local instance] torusAction

set_option maxSynthPendingDepth 3

/-- At the level of the square of the first Chern class the circle has universal data, and their
form is the form of the level. -/
theorem exists_circleData :
    ∃ D : UniversalData (𝓡 1) Circle (MilnorJoin.proj Circle)
      (Submodule.Quotient.mk (CircleLevel.windingSquare MilnorJoin.isPrincipalBundle_proj)),
      D.form = CircleLevel.levelForm :=
  let ⟨D⟩ := Universal.nonempty_universalData (𝓡 1) CircleLevel.isUniversalPrincipalBundle_circle _
  ⟨D, form_eq_levelForm D⟩

variable {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction Circle EG]
  {ξ : EG → BG} {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  (D : UniversalData (𝓡 1) Circle ξ lam)

/-- For such data the transport along a loop on the torus that is not constant exists and is
multiplication by `i`: neither the identity nor `-i`. -/
theorem exists_transport_eq_I (hD : D.form = CircleLevel.levelForm) :
    quarterLoop (1 / 2) ≠ quarterLoop 0 ∧ ∃ T, IsTransport D torusBundle quarterLoop 0 1 T ∧
      ∀ σ (F : PrincipalBundle.connectionMaps D.connection (quarterLoop 0).1)
        (y : Manifold.SmoothFundamentalCycle torusBundle.surface.orientation 2),
        (T σ).1 ⟨F.1, mem_connectionMaps_one F⟩ y = Complex.I * σ.1 F y := by
  obtain ⟨T, hT, -⟩ := exists_isTransport (D := D) isSmoothFamily_quarterLoop 0 1
  exact ⟨quarterLoop_ne, T, hT, fun σ F y => transport_quarterLoop hD hT σ F _ rfl y⟩

/-- Classifying maps at each time are not enough: a classifying family of the product connection
on the torus, turned along the fibres by `exp (i t)`, still classifies that connection at each
time, but pulls the universal connection back to a form with a component along the parameter, so
it is no classifying family of the constant path. -/
theorem exists_slicewise_not_isClassifyingFamily :
    ∃ K : ℝ × torusBundle.bundle.E → D.bundle.E,
      ContMDiff (𝓘(ℝ, ℝ).prod torusBundle.IQ) D.IP ∞ K ∧
      (∀ t, (fun q => K (t, q)) ∈
        PrincipalBundle.connectionMaps D.connection flatConnection.1) ∧
      ¬ torusBundle.IsClassifyingFamily D (fun _ => flatConnection) K := by
  set A := flatConnection
  obtain ⟨⟨F⟩, -⟩ := exists_classifying_cycle D (torusBundle.field A)
  obtain ⟨K, k, hK, -, -, -⟩ := exists_constFamily A F
  let J := torusBundle.IQ
  let Ψ : ℝ × torusBundle.bundle.E → ℝ × torusBundle.bundle.E :=
    fun z => (z.1, op (Circle.exp z.1) • z.2)
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ Ψ :=
    contMDiff_fst.prodMk (torusBundle.isSmooth.contMDiff_smul.comp
      (contMDiff_snd.prodMk (contMDiff_circleExp.comp contMDiff_fst)))
  refine ⟨K ∘ Ψ, hK.1.comp hΨ, fun t => ?_, fun h => ?_⟩
  · have hs := slice_mem_connectionMaps hK t
    have hm : ContMDiff J J ∞ fun q : torusBundle.bundle.E => op (Circle.exp t) • q :=
      torusBundle.isSmooth.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)
    refine ⟨hs.1.comp hm, fun g q => ?_, fun q => ?_⟩
    · show K (t, op (Circle.exp t) • op g • q) = op g • K (t, op (Circle.exp t) • q)
      rw [← hK.2.1 g, smul_smul, smul_smul, ← op_mul, ← op_mul, mul_comm]
    · refine ContinuousLinearMap.ext fun v => ?_
      show D.connection (K (t, op (Circle.exp t) • q))
        (mfderiv J D.IP ((fun p => K (t, p)) ∘ fun p => op (Circle.exp t) • p) q v) = A.1 q v
      rw [mfderiv_comp q (hs.1.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp))]
      refine (congrArg (fun L => L (mfderiv J J (fun p => op (Circle.exp t) • p) q v))
        (hs.2.2 (op (Circle.exp t) • q))).trans ((A.2.equivariant (Circle.exp t) q v).trans ?_)
      rw [adjoint_circle]
      rfl
  · let q₀ : torusBundle.bundle.E := (FlatTorus.proj 0, 1)
    let ι : ℝ → ℝ × torusBundle.bundle.E := fun s => (s, q₀)
    have hι1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ι (0 : ℝ) :=
      (contMDiff_id.prodMk contMDiff_const :
        ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ∞ ι).mdifferentiableAt (by simp)
    have hK' : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) D.IP K (Ψ (ι 0)) :=
      hK.1.mdifferentiableAt (by simp)
    have hΨ' : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) Ψ (ι 0) :=
      hΨ.mdifferentiableAt (by simp)
    have h1 := congrArg (fun L => L (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ι 0 1)) (h.2.2 (ι 0))
    have h2 := congrArg
      (fun L => L (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) Ψ (ι 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ι 0 1))) (hK.2.2 (Ψ (ι 0)))
    rw [mfderiv_comp (ι 0) hK' hΨ'] at h1
    have h3 : A.1 (Ψ (ι 0)).2 (mfderiv (𝓘(ℝ, ℝ).prod J) J Prod.snd (Ψ (ι 0))
          (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) Ψ (ι 0)
            (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ι 0 1))) =
        A.1 (ι 0).2 (mfderiv (𝓘(ℝ, ℝ).prod J) J Prod.snd (ι 0)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ι 0 1)) := h2.symm.trans h1
    rw [← mfderiv_comp_apply (ι 0) mdifferentiableAt_snd hΨ',
      ← mfderiv_comp_apply (f := ι) (0 : ℝ)
        (mdifferentiableAt_snd.comp (ι 0) hΨ') hι1,
      ← mfderiv_comp_apply (f := ι) (0 : ℝ) mdifferentiableAt_snd hι1] at h3
    have hc : mfderiv 𝓘(ℝ, ℝ) J (Prod.snd ∘ ι) 0 = 0 :=
      (hasMFDerivAt_const q₀ (0 : ℝ)).mfderiv
    rw [hc] at h3
    have h4 := congrArg CircleLevel.levelCoord h3
    have h5 := CircleLevel.levelCoord_connection_orbit A.2 q₀ 0 1
    exact one_ne_zero (h5.symm.trans (h4.trans
      ((congrArg CircleLevel.levelCoord (map_zero (A.1 q₀))).trans (map_zero _))))

/-- The flat connections `c dx` of the circle bundle on the torus are in `𝒜♭_*`: their stabiliser
is the group of the constants, and these act trivially. -/
theorem mem_flatStar_torus (c : ℝ) : shiftedConnection c ∈ flatStar D torusBundle := by
  refine ⟨shiftedConnection_mem_flatConnections c,
    fun φ => ⟨isLocallyConstantCentral_of_isPullback, fun h => h.isPullback _⟩,
    fun φ hφ => ?_⟩
  exact actsTrivially_of_section D (s := fun x : FlatTorus 2 => ((x, 1) : torusBundle.bundle.E))
    (contMDiff_id.prodMk contMDiff_const) (fun _ => rfl)
    (isLocallyConstantCentral_of_isPullback hφ) _

/-- Sections are smooth along smooth families only: along a family of connections on the torus that
jumps not even the zero section is smooth. -/
theorem not_isSmoothSection_of_jumping_connections :
    ¬ IsSmoothSection D torusBundle
      (fun t : ℝ => shiftedConnection (if t = 0 then 1 else 0)) fun _ => 0 := fun h => by
  let w : EuclideanSpace ℝ (Fin 2) × ℝ := (EuclideanSpace.single 0 1, 0)
  let v : TangentBundle torusBundle.IQ torusBundle.bundle.E := ⟨torusCover 0,
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) torusBundle.IQ torusCover 0 w⟩
  have hc : Continuous fun t : ℝ => if t = 0 then (1 : ℝ) else 0 := by
    refine (CircleLevel.levelCoord.continuous.comp
      (h.1.continuous.comp (continuous_id.prodMk (continuous_const (y := v))))).congr fun t => ?_
    refine (levelCoord_shiftedConnection _ 0 w).trans ?_
    simp [w]
  have h0 := hc.ext_on (dense_compl_singleton (0 : ℝ)) (g := fun _ => 0) continuous_const
    fun t ht => if_neg ht
  exact one_ne_zero ((if_pos rfl).symm.trans (congrFun h0 0))

/-- Flatness is part of the condition: a connection on the torus that is not flat, with the
constants as stabiliser and these acting trivially, is not in `𝒜♭_*`. -/
theorem exists_notMem_flatStar_of_not_flat :
    ∃ A : torusBundle.Connection,
      A.1 ∉ torusBundle.bundle.flatConnections (𝓡 1) torusBundle.IQ torusBundle.isSmooth ∧
        torusBundle.HasSmallestStabiliser A ∧
        (∀ φ, torusBundle.IsPullback φ A A → ActsTrivially D torusBundle φ A) ∧
        A ∉ flatStar D torusBundle := by
  obtain ⟨A, hA, hφ⟩ := exists_curvedConnection
  exact ⟨A, hA, fun φ => ⟨hφ φ, fun h => h.isPullback _⟩,
    fun φ h => actsTrivially_of_section D
      (s := fun x : FlatTorus 2 => ((x, 1) : torusBundle.bundle.E))
      (contMDiff_id.prodMk contMDiff_const) (fun _ => rfl) (hφ φ h) _,
    fun h => hA h.1⟩

/-- The product connection and the translate by `π dx` are two points of `M_*`. -/
theorem starModuli_torus_ne :
    StarModuli.mk D torusBundle ⟨_, mem_flatStar_torus D 0⟩ ≠
      StarModuli.mk D torusBundle ⟨_, mem_flatStar_torus D Real.pi⟩ := fun h => by
  obtain ⟨φ, hφ⟩ := (gaugeClasses_mk_eq_iff (P := torusBundle) _ _).1 h
  exact not_isPullback_shiftedConnection φ hφ

end Circle

section Units

open UnitsGauge UnitsTorus
open scoped Quaternion

attribute [local instance] PrincipalBundle.rightMulAction

/-- With real units over the torus the stabiliser of the product connection is the smallest. -/
theorem hasSmallestStabiliser_zero :
    (torusUnits ℝ).HasSmallestStabiliser (UnitsGauge.zero ℝ) :=
  isPullback_zero_iff

/-- With quaternion units a noncentral constant fixes the product connection, so that connection
has a bigger stabiliser. -/
theorem not_hasSmallestStabiliser_quaternion :
    ¬ (torusUnits ℍ[ℝ]).HasSmallestStabiliser (UnitsGauge.zero ℍ[ℝ]) := fun h => by
  obtain ⟨φ, hφ, hn⟩ := exists_noncentral_fixing
  exact hn ((h φ).1 hφ)

/-- A varying gauge transformation makes two different connections one class. -/
theorem gaugeClasses_varying :
    ∃ A : (torusUnits ℝ).Connection, A ≠ UnitsGauge.zero ℝ ∧
      SurfaceBundle.GaugeClasses.mk (torusUnits ℝ) (S := univ) ⟨A, trivial⟩ =
        SurfaceBundle.GaugeClasses.mk (torusUnits ℝ) (S := univ) ⟨UnitsGauge.zero ℝ, trivial⟩ := by
  obtain ⟨φ, A, h, hne⟩ := exists_varying_pullback
  exact ⟨A, hne, (gaugeClasses_mk_eq_iff (P := torusUnits ℝ) _ _).2 ⟨_, h.symm⟩⟩

/-- The connection `dx` is not in the class of the product connection. -/
theorem gaugeClasses_dx_ne :
    SurfaceBundle.GaugeClasses.mk (torusUnits ℝ) (S := univ) ⟨UnitsGauge.zero ℝ, trivial⟩ ≠
      SurfaceBundle.GaugeClasses.mk (torusUnits ℝ) (S := univ) ⟨dx, trivial⟩ := fun h => by
  obtain ⟨φ, hφ⟩ := (gaugeClasses_mk_eq_iff (P := torusUnits ℝ) _ _).1 h
  exact not_isPullback_dx φ hφ

end Units

section Slab

open ChernSimons.FiniteLevel

attribute [local instance] FiniteLevel.charts FiniteLevel.lieGroup FiniteLevel.cyclicCharts
  FiniteLevel.isManifold_cyclic

/-- The bundle of four tori over the torus has a flat connection with the smallest stabiliser, and
the step to the next torus is in that stabiliser. -/
theorem slab_hasSmallestStabiliser :
    slabConnection.1 ∈ slabBundle.bundle.flatConnections (𝓡 0) slabBundle.IQ slabBundle.isSmooth ∧
      slabBundle.HasSmallestStabiliser slabConnection ∧
      slabBundle.IsPullback deckGauge slabConnection slabConnection :=
  ⟨slabConnection_mem_flatConnections,
    fun φ => ⟨fun _ => isLocallyConstantCentral_slab φ, fun _ => isPullback_slab φ⟩,
    isPullback_slab _⟩

/-- For the universal data with the quarter class the lift of the step, which pulls back by it, is
`-i` times the identity, where the map of lines of the step itself is `i` times it. -/
theorem gaugeLift_deck
    {Ψ : FiniteLevel.data.line slabBundle.surface.orientation slabConnection.1 →ₗ[ℂ]
      FiniteLevel.data.line slabBundle.surface.orientation slabConnection.1}
    (h : IsGaugeLift FiniteLevel.data slabBundle deckGauge
      (A' := slabConnection) (A := slabConnection) Ψ) :
    Ψ = (-Complex.I) • LinearMap.id :=
  eq_smul_id_of_isPushforward_deck_symm h.2

/-- It fixes the connection but does not act trivially on its line. -/
theorem not_actsTrivially_deck :
    slabBundle.IsPullback deckGauge slabConnection slabConnection ∧
      ¬ ActsTrivially FiniteLevel.data slabBundle deckGauge slabConnection := by
  refine ⟨isPullback_slab _, fun h => ?_⟩
  obtain ⟨F⟩ := (FiniteLevel.data.connectionMaps_nonempty (hQ := FiniteLevel.isSmooth_slab)
    FiniteLevel.isConnection_slab).to_subtype
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface slabBundle.surface.orientation
  obtain ⟨u, hu, hu1, -⟩ := FiniteLevel.data.exists_line_generator
    (hQ := FiniteLevel.isSmooth_slab) FiniteLevel.isConnection_slab slabBundle.surface.orientation
  have e : u F y = -Complex.I * u F y := congrArg (fun v => v.1 F y)
    (LinearMap.congr_fun (gaugeLift_deck h) ⟨u, hu⟩)
  have h0 : u F y ≠ 0 := fun h0 => by simpa [h0] using hu1 F y
  have h1 : (-Complex.I) = 1 := mul_right_cancel₀ h0 (by rw [← e, one_mul])
  simpa using congrArg Complex.re h1

/-- So a flat connection with the smallest stabiliser may be outside `𝒜♭_*`. -/
theorem notMem_flatStar_slab :
    slabBundle.HasSmallestStabiliser slabConnection ∧
      slabConnection ∉ flatStar FiniteLevel.data slabBundle :=
  ⟨slab_hasSmallestStabiliser.2.1,
    fun h => not_actsTrivially_deck.2 (h.2.2 _ not_actsTrivially_deck.1)⟩

end Slab

open ChernSimons.TrivialGroup

attribute [local instance] charts lieGroup Manifold.connectedSpace_sphere

variable [MulAction Unit Unit]

open SphereBundle

/-- For suitable universal data a cylinder over the sphere has phase `i` from zero to one. -/
theorem exists_family_phase_I :
    ∃ (a : ℝ) (K : ℝ × sphereBundle.bundle.E → ℝ)
      (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ K)
      (y : Manifold.SmoothFundamentalCycle sphereBundle.surface.orientation 2),
      sphereBundle.IsClassifyingFamily (data a) (fun _ => sphereConnection) K ∧
        (data a).productPhase (k := K) hk (Finsupp.single (segmentPath 0 1) 1) y.chain
          = Complex.I := by
  rw [segmentPath_zero_one]
  exact exists_path_phase_I

/-- The transport of the constant path takes a section to one with `i` times its first value at
the far end of such a cylinder, not `-i` times. -/
theorem exists_transport_value :
    ∃ (a : ℝ) (Fa Fb : PrincipalBundle.connectionMaps (data a).connection sphereConnection.1)
      (y : Manifold.SmoothFundamentalCycle sphereBundle.surface.orientation 2),
      ∀ T, IsTransport (data a) sphereBundle (fun _ => sphereConnection) 0 1 T →
        ∀ σ, (T σ).1 Fb y = Complex.I * σ.1 Fa y := by
  obtain ⟨a, K, hk, y, hK, hI⟩ := exists_family_phase_I
  refine ⟨a, ⟨_, slice_mem_connectionMaps hK 0⟩, ⟨_, slice_mem_connectionMaps hK 1⟩, y,
    fun T hT σ => ?_⟩
  rw [← hI]
  exact hT.2 σ K K hk hK (fun _ _ => rfl) _ _ (fun _ => rfl) (fun _ => rfl) y

/-- The phase must be divided out: for suitable data a constant section over the constant family
is smooth, and its values at a smooth family of classifying maps are not even continuous. -/
theorem exists_smooth_section_jumping_values :
    ∃ (f : ℝ → ℝ) (u : (jumpData f).line (sphereBundle.field sphereConnection).surface.orientation
        (sphereBundle.field sphereConnection).connection) (K : ℝ × sphereBundle.bundle.E → ℝ)
      (y : Manifold.SmoothFundamentalCycle sphereBundle.surface.orientation 2)
      (F : ℝ → PrincipalBundle.connectionMaps (jumpData f).connection sphereConnection.1),
      sphereBundle.IsClassifyingFamily (jumpData f) (fun _ => sphereConnection) K ∧
        (∀ t q, (F t).1 q = K (t, q)) ∧
        IsSmoothSection (jumpData f) sphereBundle (fun _ : ℝ => sphereConnection) (fun _ => u) ∧
        ¬ Continuous fun t => u.1 (F t) y := by
  obtain ⟨f, K, hk, y, hK, hph⟩ := exists_phase_jump
  obtain ⟨u, hu, -⟩ := exists_isUnitVector (jumpData f) (sphereBundle.field sphereConnection)
  let F : ℝ → PrincipalBundle.connectionMaps (jumpData f).connection sphereConnection.1 :=
    fun t => ⟨_, slice_mem_connectionMaps (P := sphereBundle) (γ := fun _ => sphereConnection)
      hK t⟩
  refine ⟨f, u, K, y, F, hK, fun _ _ => rfl, isSmoothSection_const _ u, fun hc => ?_⟩
  have hu0 : u.1 (F 0) y ≠ 0 := norm_ne_zero_iff.1 (by rw [hu (F 0) y]; exact one_ne_zero)
  have e : ∀ t, 0 < t → u.1 (F t) y = Complex.I * u.1 (F 0) y := fun t ht => by
    rw [← (hph _ (segmentPath_vertices 0 t).1).2
      ((segmentPath_vertices 0 t).2.symm ▸ ht)]
    exact apply_eq_productPhase (γ := fun _ => sphereConnection) (fun _ => rfl) u hK hk
      (fun _ _ => rfl) (F 0) (F t) (fun _ => rfl) (fun _ => rfl) y
  have h := tendsto_nhds_unique (hc.tendsto' 0 _ rfl |>.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall (s := Ioi (0 : ℝ))
      fun t ht => (e t ht).symm))
  have h1 : (1 : ℂ) = Complex.I := mul_right_cancel₀ hu0 ((one_mul _).trans h)
  simpa using congrArg Complex.re h1

/-- On the sphere with the trivial group every connection is in `𝒜♭_*`, and there is one class:
an example of the moduli space. -/
theorem flatStar_sphere (a : ℝ) :
    flatStar (data a) sphereBundle = univ ∧ Nonempty (StarModuli (data a) sphereBundle) ∧
      Subsingleton (StarModuli (data a) sphereBundle) := by
  have hid : ∀ (φ : sphereBundle.Gauge) q, φ.toDiffeomorph q = q := fun φ q => φ.proj_apply q
  have hsub : ∀ A A' : sphereBundle.Connection, A = A' := fun A A' =>
    Subtype.ext (funext fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
  have h : flatStar (data a) sphereBundle = univ := eq_univ_of_forall fun A =>
    ⟨⟨A.2, fun _ _ _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
      fun φ => ⟨fun _ => ⟨LocallyConstant.const _ 1, fun _ => Subgroup.one_mem _, fun q =>
          hid φ q⟩,
        fun _ => funext fun _ => ContinuousLinearMap.ext fun _ =>
          Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
      fun φ _ => actsTrivially_id (hid φ) A⟩
  refine ⟨h, ⟨StarModuli.mk _ _ ⟨sphereConnection, h ▸ mem_univ _⟩⟩, ⟨fun x y => ?_⟩⟩
  induction x using Quot.ind
  induction y using Quot.ind
  exact congrArg _ (Subtype.ext (hsub _ _))

end

end ChernSimons.PrequantumSanity

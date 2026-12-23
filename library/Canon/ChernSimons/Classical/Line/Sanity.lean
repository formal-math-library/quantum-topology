/-
Tests of the Chern–Simons line.
-/
import Canon.Bordism.TwoDim
import Canon.ChernSimons.Classical.Field
import Canon.ChernSimons.Classical.Line
import Canon.FurtherTheory.PreInnerProductSubspace.Sanity
import Canon.Lemmas.ChernSimons.BorderedCycleBoundary
import Canon.Lemmas.ChernSimons.CycleInvariance
import Canon.Lemmas.ChernSimons.EdgeCochain
import Canon.Lemmas.ChernSimons.FieldDecomposition
import Canon.Lemmas.ChernSimons.LineTensor
import Canon.Lemmas.ChernSimons.FiniteLevel.Slab
import Canon.Lemmas.ChernSimons.Prequantum.UnitSections
import Canon.Lemmas.Gauge.CylinderValue
import Canon.Lemmas.Bordism.FundamentalCycleBoundary
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.FurtherNotions.ChernSimonsLine.Action
import Canon.Lemmas.FurtherNotions.ChernSimonsLine.Family
import Canon.Manifold.FundamentalCycle.Sanity
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Tests of the Chern–Simons line

With the cochain `σ ↦ a (σ(v₁) - σ(v₀))` of the trivial group a cylinder over a constant simplex
has the phase `exp (2πi a (f₁ - f₀))` of the difference of its ends, so the line at that simplex
is spanned by `F ↦ exp (2πi a F(p))`.

For the group `(ℤ / 4)³` and a bundle of four tori over the two-torus the path that turns the
tori a step around the circle has the phase `i`: the sections take that multiple at the stepped
classifying map, and the step of the bundle induces that multiple of the identity of the line.
-/

namespace ChernSimons.LineSanity

noncomputable section

open Bundle MulOpposite
open scoped Manifold ContDiff ComplexConjugate

open ChernSimons.TrivialGroup ChernSimons.UniversalData

attribute [local instance] functionForm

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The phase turns sums into products. -/
theorem cochainPhase_add (C C' : Manifold.SmoothSimplex D.IB D.B 3 →₀ ℤ) :
    D.cochainPhase (C + C') = D.cochainPhase C * D.cochainPhase C' := by
  simp [UniversalData.cochainPhase, map_add, AddCircle.toCircle_add]

/-- The phase of the zero chain is one. -/
theorem cochainPhase_zero : D.cochainPhase 0 = 1 := by
  simp [UniversalData.cochainPhase]

/-- The phase has norm one. -/
theorem norm_cochainPhase (C : Manifold.SmoothSimplex D.IB D.B 3 →₀ ℤ) :
    ‖D.cochainPhase C‖ = 1 :=
  Circle.norm_coe _

variable {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  [IsManifold IY ∞ Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]

/-- The identity map of bundles induces the identity of the line. -/
theorem isPushforward_refl (o : Manifold.Orientation IY Y)
    (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G) :
    D.IsPushforward (o := o) (o' := o) (A := A) (A' := A) id (Diffeomorph.refl IY Y ∞)
      LinearMap.id := by
  have : IsManifold IY 1 Y := IsManifold.of_le (n := ∞) (by decide)
  refine ⟨⟨contMDiff_id, fun _ _ => rfl, fun q => ?_⟩, fun _ => rfl,
    Manifold.Orientation.Preserves.id o, ?_⟩
  · rw [mfderiv_id]
    exact ContinuousLinearMap.comp_id _
  intro s F F' y y' hF hy
  have hid : ∀ c : Manifold.SmoothSimplex IY Y 2 →₀ ℤ,
      Manifold.pushChain (Diffeomorph.refl IY Y ∞).contMDiff 2 c = c := fun c =>
    Finsupp.mapDomain_id
  obtain rfl : F' = F := Subtype.ext hF
  obtain ⟨c, hc⟩ := y
  obtain ⟨c', hc'⟩ := y'
  obtain rfl : c = c' := hy.trans (hid c')
  rfl

/-- The identity of the manifold does not preserve orientation from an orientation to the
opposite one, so it has no map of lines. -/
theorem not_isPushforward_neg [Nonempty Y] (o : Manifold.Orientation IY Y)
    (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G)
    (Ψ : D.line (-o) A →ₗ[ℂ] D.line o A) :
    ¬ D.IsPushforward id (Diffeomorph.refl IY Y ∞) Ψ := by
  have : IsManifold IY 1 Y := IsManifold.of_le (n := ∞) (by decide)
  intro h
  obtain ⟨x⟩ := ‹Nonempty Y›
  obtain ⟨L, hL, hLo⟩ := (Manifold.Orientation.preserves_iff (-o) o _).1 h.2.2.1 x
  have hL' : ∀ v, L v = v := fun v => by
    rw [hL v]
    show mfderiv IY IY (id : Y → Y) x v = v
    rw [mfderiv_id]
    rfl
  have hLr : L = LinearEquiv.refl ℝ (TangentSpace IY x) := LinearEquiv.ext hL'
  have e : _root_.Orientation.map (Fin (Module.finrank ℝ EY)) L ((-o).toFun x) = -o.toFun x := by
    rw [hLr]
    exact congrArg (fun φ => φ ((-o).toFun x)) (_root_.Orientation.map_refl (R := ℝ)
      (M := TangentSpace IY x) (ι := Fin (Module.finrank ℝ EY)))
  exact Module.Ray.ne_neg_self (o.toFun x) (hLo.symm.trans e)

/-- The identity of a bundle covers no diffeomorphism but the identity: it has no map of lines
along a rotation of a torus. -/
theorem eq_of_isPushforward_id {o : Manifold.Orientation IY Y}
    {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} {φ : Y ≃ₘ⟮IY, IY⟯ Y}
    {Ψ : D.line o A →ₗ[ℂ] D.line o A} (h : D.IsPushforward id φ Ψ) (y : Y) : φ y = y := by
  obtain ⟨e, hy, -⟩ := Q.exists_trivialization y
  rw [← e.proj_symm_apply' (b := y) (x := (1 : G)) hy]
  exact (h.2.1 _).symm

/-- The value of a function at the chosen point. -/
theorem someValue_eq {X V : Type} [AddCommGroup V] [Module ℂ V] (h : Nonempty X) (f : X → V) :
    someValue X V f = f h.some := by
  simp [someValue, h]

/-- The value of a function without points is zero. -/
theorem someValue_eq_zero {X V : Type} [AddCommGroup V] [Module ℂ V] [IsEmpty X] (f : X → V) :
    someValue X V f = 0 := by
  rw [someValue, dif_neg (not_nonempty_iff.2 ‹_›), LinearMap.zero_apply]

/-- The Hermitian form of the line is the product of the values at a classifying map and a cycle,
if there are any, and zero if there are none. -/
theorem exists_inner_line (o : Manifold.Orientation IY Y)
    (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G) :
    (Nonempty (PrincipalBundle.connectionMaps D.connection A ×
        Manifold.SmoothFundamentalCycle o 2) →
      ∃ F y, ∀ ρ σ : D.line o A, inner ℂ ρ σ = conj (ρ.1 F y) * σ.1 F y) ∧
      (IsEmpty (PrincipalBundle.connectionMaps D.connection A ×
        Manifold.SmoothFundamentalCycle o 2) →
        ∀ ρ σ : D.line o A, inner ℂ ρ σ = 0) := by
  refine ⟨fun ⟨F, y⟩ => ⟨(⟨F⟩ : Nonempty _).some, (⟨y⟩ : Nonempty _).some, fun ρ σ => ?_⟩,
    fun h ρ σ => ?_⟩ <;>
    show conj (someValue _ ℂ (someValue _ _ ρ.1)) * someValue _ ℂ (someValue _ _ σ.1) = _
  · rw [someValue_eq ⟨F⟩, someValue_eq ⟨F⟩, someValue_eq ⟨y⟩, someValue_eq ⟨y⟩]
  · rcases isEmpty_prod.1 h with h | h
    · rw [someValue_eq_zero σ.1, map_zero, mul_zero]
    · rw [someValue_eq_zero (someValue _ _ σ.1), mul_zero]

omit [IsManifold IY ∞ Y] in
/-- The Hermitian form of the line at a chain is the product of the values at a classifying map,
if there are any, and zero if there are none. -/
theorem exists_inner_lineAt (A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G)
    (y : Manifold.SmoothSimplex IY Y 2 →₀ ℤ) :
    (Nonempty (PrincipalBundle.connectionMaps D.connection A) →
      ∃ F, ∀ ρ σ : D.lineAt A y, inner ℂ ρ σ = conj (ρ.1 F) * σ.1 F) ∧
      (IsEmpty (PrincipalBundle.connectionMaps D.connection A) →
        ∀ ρ σ : D.lineAt A y, inner ℂ ρ σ = 0) := by
  refine ⟨fun h => ⟨h.some, fun ρ σ => ?_⟩, fun h ρ σ => ?_⟩ <;>
    show conj (someValue _ ℂ ρ.1) * someValue _ ℂ σ.1 = _
  · rw [someValue_eq h, someValue_eq h]
  · rw [someValue_eq_zero σ.1, mul_zero]

/-- The boundary of the product of the unit path with a two-cycle is the upper end less the
lower end. -/
theorem chainBoundary_cylinder {z : Manifold.SmoothSimplex IY Y 2 →₀ ℤ}
    (hz : Manifold.chainBoundary 1 z = 0) :
    Manifold.chainBoundary 2
        (Manifold.crossOne 2 (Finsupp.single Manifold.SmoothSimplex.unitPath 1) z) =
      Manifold.pushChain (J := 𝓘(ℝ, ℝ).prod IY) (f := fun y : Y => ((1 : ℝ), y))
          (contMDiff_const.prodMk contMDiff_id) 2 z -
        Manifold.pushChain (J := 𝓘(ℝ, ℝ).prod IY) (f := fun y : Y => ((0 : ℝ), y))
          (contMDiff_const.prodMk contMDiff_id) 2 z := by
  have h := Manifold.chainBoundary_crossOne_two (I := 𝓘(ℝ, ℝ)) (J := IY)
    Manifold.SmoothSimplex.unitPath z
  rw [hz, map_zero, add_zero] at h
  simpa [Manifold.SmoothSimplex.unitPath_vertex_zero, Manifold.SmoothSimplex.unitPath_vertex_one]
    using h

/-- The phase of a boundary is the exponential of the integral of the Chern–Weil form. -/
theorem cochainPhase_boundary (C : Manifold.SmoothSimplex D.IB D.B 4 →₀ ℤ) :
    D.cochainPhase (Manifold.chainBoundary 3 C) = (AddCircle.toCircle
      (Manifold.chainIntegral D.IB D.chernWeilForm C : AddCircle (1 : ℝ)) : ℂ) := by
  rw [D.cochainPhase_eq, D.cochain_mod_boundary]

omit [IsManifold IY ∞ Y] in
/-- The phase of a product is multiplicative in the two-chain. -/
theorem productPhase_add {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X]
    [ChartedSpace HX X] {k : X × Y → D.B} (hk : ContMDiff (IX.prod IY) D.IB ∞ k)
    (s : Manifold.SmoothSimplex IX X 1 →₀ ℤ) (z z' : Manifold.SmoothSimplex IY Y 2 →₀ ℤ) :
    D.productPhase hk s (z + z') = D.productPhase hk s z * D.productPhase hk s z' := by
  simp only [UniversalData.productPhase, map_add, cochainPhase_add]

end General

section Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  (S : SurfaceField I G)

/-- A smooth equivariant homotopy between two classifying maps of a field, with its map of
bases. -/
structure Homotopy where
  /-- The first classifying map. -/
  start : PrincipalBundle.connectionMaps D.connection S.connection
  /-- The last classifying map. -/
  finish : PrincipalBundle.connectionMaps D.connection S.connection
  /-- The homotopy. -/
  map : ℝ × S.bundle.E → D.bundle.E
  contMDiff_map : ContMDiff (𝓘(ℝ, ℝ).prod S.IQ) D.IP ∞ map
  map_smul : ∀ (g : G) t q, map (t, op g • q) = op g • map (t, q)
  map_zero : ∀ q, map (0, q) = start.1 q
  map_one : ∀ q, map (1, q) = finish.1 q
  /-- The map of bases. -/
  base : ℝ × S.surface.carrier → D.B
  contMDiff_base : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ base
  base_proj : ∀ t q, base (t, S.bundle.proj q) = D.bundle.proj (map (t, q))

variable {D S} in
/-- The homotopy is a path of classifying maps: every map in it pulls the connection back. -/
def Homotopy.IsPath (K : Homotopy D S) : Prop :=
  PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection S.connection K.map

variable {D S} in
/-- The phase of a chain of the surface along a homotopy. -/
def Homotopy.phase (K : Homotopy D S)
    (y : Manifold.SmoothSimplex (𝓡 2) S.surface.carrier 2 →₀ ℤ) : ℂ :=
  D.cylinderPhase K.contMDiff_base y

variable {D S} in
/-- The phase of a three-chain of the cylinder along a homotopy. -/
def Homotopy.chainPhase (K : Homotopy D S)
    (x : Manifold.SmoothSimplex (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × S.surface.carrier) 3 →₀ ℤ) : ℂ :=
  D.cochainPhase (Manifold.pushChain K.contMDiff_base 3 x)

/-- The boundary of the three-chain `x` of the cylinder is `y'` at its end less `y` at its
start. -/
def Joins (M : BordismB.ClosedOrientedManifold 2)
    (x : Manifold.SmoothSimplex (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × M.carrier) 3 →₀ ℤ)
    (y y' : Manifold.SmoothFundamentalCycle M.orientation 2) : Prop :=
  Manifold.chainBoundary 2 x =
    Manifold.pushChain (J := 𝓘(ℝ, ℝ).prod (𝓡 2)) (f := fun q => ((1 : ℝ), q))
        (contMDiff_const.prodMk contMDiff_id) 2 y'.chain -
      Manifold.pushChain (J := 𝓘(ℝ, ℝ).prod (𝓡 2)) (f := fun q => ((0 : ℝ), q))
        (contMDiff_const.prodMk contMDiff_id) 2 y.chain

/-- The line of a field on a surface. -/
abbrev lineOf := D.line S.surface.orientation S.connection

/-- The fundamental cycles of the surface of a field. -/
abbrev cyclesOf (S : SurfaceField I G) : Type :=
  Manifold.SmoothFundamentalCycle S.surface.orientation 2

variable {S}

/-- A closed oriented surface has smooth fundamental cycles, and two of them differ by the
boundary of a smooth chain. -/
theorem smoothFundamentalCycle_surface (M : BordismB.ClosedOrientedManifold 2) :
    Nonempty (Manifold.SmoothFundamentalCycle M.orientation 2) ∧
      ∀ y y' : Manifold.SmoothFundamentalCycle M.orientation 2,
        ∃ w, Manifold.chainBoundary 2 w = y'.chain - y.chain :=
  ⟨Manifold.SmoothFundamentalCycle.nonempty_surface _,
    fun y y' => y.exists_chainBoundary_eq_sub y'⟩

/-- For any group and any connection on a closed surface a loop of classifying maps has phase
one. -/
theorem loop_phase (K : Homotopy D S) (hK : K.IsPath) (hclosed : K.finish = K.start)
    (y : cyclesOf S) : K.phase y.chain = 1 :=
  D.cylinderPhase_closed S.isConnection hK
    (fun q => by rw [K.map_zero, K.map_one, hclosed]) K.contMDiff_base K.base_proj
    y.chainBoundary_eq_zero

/-- The phases of two paths in succession multiply to the phase of a path with their ends. -/
theorem cylinderPhase_comp (K J M : Homotopy D S) (hK : K.IsPath) (hJ : J.IsPath) (hM : M.IsPath)
    (h₀ : K.start = M.start) (h₁ : K.finish = J.start) (h₂ : J.finish = M.finish)
    (y : cyclesOf S) : M.phase y.chain = K.phase y.chain * J.phase y.chain := by
  have h := D.transitionPhase_mul S.isConnection hK hJ hM
    (fun q => by rw [K.map_zero, M.map_zero, h₀]) (fun q => by rw [K.map_one, J.map_zero, h₁])
    (fun q => by rw [J.map_one, M.map_one, h₂]) K.contMDiff_base J.contMDiff_base M.contMDiff_base
    K.base_proj J.base_proj M.base_proj
    (u := 0) (v := 0) (w := 0) (y' := y.chain) (y'' := y.chain)
    y.chainBoundary_eq_zero (by simp) (by simp) (by simp)
  simpa [cochainPhase_zero, Homotopy.phase] using h

/-- For any group the lines of a connection on a closed surface are one-dimensional and the
modulus of a section depends neither on the classifying map nor on the cycle. -/
theorem line_properties (y : cyclesOf S) :
    Module.finrank ℂ (D.lineAt S.connection y.chain) = 1 ∧ Module.finrank ℂ (lineOf D S) = 1 ∧
      ∀ (σ : lineOf D S) F F' y y', ‖σ.1 F y‖ = ‖σ.1 F' y'‖ := by
  obtain ⟨u, hu, hu1, hspan⟩ := D.exists_lineAt_generator S.isConnection y.chainBoundary_eq_zero
  obtain ⟨v, hv, hv1, hvspan⟩ := D.exists_line_generator S.isConnection S.surface.orientation
  obtain ⟨F₀⟩ := (D.connectionMaps_nonempty S.isConnection).to_subtype
  refine ⟨finrank_eq_one (⟨u, hu⟩ : D.lineAt S.connection y.chain) (fun h => ?_) fun σ => ?_,
    finrank_eq_one (⟨v, hv⟩ : lineOf D S) (fun h => ?_) fun σ => ?_, fun σ F F' y y' => ?_⟩
  · have h0 : u F₀ = 0 := congrFun (congrArg Subtype.val h) F₀
    simpa [h0] using hu1 F₀
  · obtain ⟨c, hc⟩ := hspan σ.1 σ.2
    exact ⟨c, Subtype.ext hc.symm⟩
  · have h0 : v F₀ y = 0 := congrFun (congrFun (congrArg Subtype.val h) F₀) y
    simpa [h0] using hv1 F₀ y
  · obtain ⟨c, hc⟩ := hvspan σ.1 σ.2
    exact ⟨c, Subtype.ext hc.symm⟩
  · obtain ⟨c, hc⟩ := hvspan σ.1 σ.2
    simp [hc, hv1]

/-- The Hermitian form of the line is the product of the values at any classifying map and any
cycle, and it is definite. -/
theorem inner_line (ρ σ : lineOf D S) :
    (∀ F y, inner ℂ ρ σ = conj (ρ.1 F y) * σ.1 F y) ∧ (inner ℂ σ σ = 0 → σ = 0) := by
  obtain ⟨u, -, hu1, hspan⟩ := D.exists_line_generator S.isConnection S.surface.orientation
  obtain ⟨F₀⟩ := (D.connectionMaps_nonempty S.isConnection).to_subtype
  obtain ⟨y₀⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface S.surface.orientation
  have hn : ∀ F y, conj (u F y) * u F y = 1 := fun F y => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu1]
    simp
  have hform : ∀ (ρ σ : lineOf D S) F y, inner ℂ ρ σ = conj (ρ.1 F y) * σ.1 F y :=
      fun ρ σ F y => by
    obtain ⟨a, ha⟩ := hspan ρ.1 ρ.2
    obtain ⟨b, hb⟩ := hspan σ.1 σ.2
    have hval : ∀ F y, conj (ρ.1 F y) * σ.1 F y = conj a * b := fun F y => by
      simp only [ha, hb, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [mul_mul_mul_comm, hn, mul_one]
    obtain ⟨F', y', h⟩ := (exists_inner_line D _ S.connection).1 ⟨(F, y)⟩
    exact (h ρ σ).trans ((hval F' y').trans (hval F y).symm)
  refine ⟨hform ρ σ, fun h => ?_⟩
  obtain ⟨b, hb⟩ := hspan σ.1 σ.2
  rw [hform σ σ F₀ y₀, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_zero,
    Complex.normSq_eq_zero, hb] at h
  have hb0 : b = 0 := (mul_eq_zero.1 h).resolve_right fun h0 => by simpa [h0] using hu1 F₀ y₀
  exact Subtype.ext (by rw [hb, hb0, zero_smul]; rfl)

/-- The Hermitian form of the line at a fundamental cycle is the product of the values at any
classifying map, and it is definite. -/
theorem inner_lineAt (y : cyclesOf S) (ρ σ : D.lineAt S.connection y.chain) :
    (∀ F, inner ℂ ρ σ = conj (ρ.1 F) * σ.1 F) ∧ (inner ℂ σ σ = 0 → σ = 0) := by
  obtain ⟨u, -, hu1, hspan⟩ := D.exists_lineAt_generator S.isConnection y.chainBoundary_eq_zero
  obtain ⟨F₀⟩ := (D.connectionMaps_nonempty S.isConnection).to_subtype
  have hn : ∀ F, conj (u F) * u F = 1 := fun F => by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hu1]
    simp
  have hform : ∀ (ρ σ : D.lineAt S.connection y.chain) F,
      inner ℂ ρ σ = conj (ρ.1 F) * σ.1 F := fun ρ σ F => by
    obtain ⟨a, ha⟩ := hspan ρ.1 ρ.2
    obtain ⟨b, hb⟩ := hspan σ.1 σ.2
    have hval : ∀ F, conj (ρ.1 F) * σ.1 F = conj a * b := fun F => by
      simp only [ha, hb, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [mul_mul_mul_comm, hn, mul_one]
    obtain ⟨F', h⟩ := (exists_inner_lineAt D S.connection y.chain).1 ⟨F⟩
    exact (h ρ σ).trans ((hval F').trans (hval F).symm)
  refine ⟨hform ρ σ, fun h => ?_⟩
  obtain ⟨b, hb⟩ := hspan σ.1 σ.2
  rw [hform σ σ F₀, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_eq_zero,
    Complex.normSq_eq_zero, hb] at h
  have hb0 : b = 0 := (mul_eq_zero.1 h).resolve_right fun h0 => by simpa [h0] using hu1 F₀
  exact Subtype.ext (by rw [hb, hb0, zero_smul]; rfl)

variable (S) in
/-- The line of a connection on a closed surface is a Hermitian line. -/
theorem exists_hermitianSpace_line :
    ∃ (V : FiniteGauge.HermitianSpace.{0}) (e : lineOf D S ≃ₗ[ℂ] V), Module.finrank ℂ V = 1 ∧
      ∀ (ρ σ : lineOf D S) F y, inner ℂ (e ρ) (e σ) = conj (ρ.1 F y) * σ.1 F y := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface S.surface.orientation
  obtain ⟨V, e, he⟩ := FurtherTheory.PreInnerProductSubspaceSanity.exists_hermitianSpace
    (lineOf D S) fun σ => (inner_line D σ σ).2
  exact ⟨V, e, e.finrank_eq ▸ (line_properties D y).2.1, fun ρ σ F y =>
    (he ρ σ).trans ((inner_line D ρ σ).1 F y)⟩

/-- Evaluation at a fundamental cycle is an isometry of the line onto the line at that cycle. -/
theorem exists_isometry_lineAt (y : cyclesOf S) :
    ∃ e : lineOf D S ≃ₗ[ℂ] D.lineAt S.connection y.chain, (∀ σ F, (e σ).1 F = σ.1 F y) ∧
      ∀ ρ σ, inner ℂ (e ρ) (e σ) = inner ℂ ρ σ := by
  obtain ⟨F₀⟩ := (D.connectionMaps_nonempty S.isConnection).to_subtype
  let L : lineOf D S →ₗ[ℂ] D.lineAt S.connection y.chain :=
    { toFun := fun σ => ⟨fun F => σ.1 F y, fun F₀ F₁ K hK h0 h1 k hk hkK =>
        σ.2.1 y F₀ F₁ K hK h0 h1 k hk hkK⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hform : ∀ ρ σ, inner ℂ (L ρ) (L σ) = inner ℂ ρ σ :=
    fun ρ σ => ((inner_lineAt D y (L ρ) (L σ)).1 F₀).trans ((inner_line D ρ σ).1 F₀ y).symm
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun σ h =>
    (inner_line D σ σ).2 (by rw [(inner_line D σ σ).1 F₀ y, show σ.1 F₀ y = 0 from
      congrFun (congrArg Subtype.val h) F₀, mul_zero])
  obtain ⟨h1, h2, -⟩ := line_properties D y
  have := Module.finite_of_finrank_eq_succ h1
  have := Module.finite_of_finrank_eq_succ h2
  exact ⟨LinearEquiv.ofBijective L ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h2.trans h1.symm)).1 hinj⟩,
    fun _ _ => rfl, hform⟩

/-- An isomorphism of fields has exactly one map of lines. -/
theorem existsUnique_isPushforward {S' : SurfaceField I G} (h : S'.Iso S) :
    ∃! Ψ : lineOf D S' →ₗ[ℂ] lineOf D S, D.IsPushforward h.map h.base Ψ := by
  obtain ⟨Ψ, hΨ⟩ := D.exists_isPushforward h.mem_connectionMaps h.preserves h.proj_map
  exact ⟨Ψ, hΨ, fun Φ hΦ => hΦ.unique hΨ h.mem_connectionMaps h.preserves⟩

/-- The map of lines of a bundle map is an isometry. -/
theorem inner_isPushforward {S' : SurfaceField I G} {ψ : S'.bundle.E → S.bundle.E}
    {φ : S'.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {Ψ : lineOf D S' →ₗ[ℂ] lineOf D S} (hΨ : D.IsPushforward ψ φ Ψ) (ρ σ : lineOf D S') :
    inner ℂ (Ψ ρ) (Ψ σ) = inner ℂ ρ σ := by
  obtain ⟨F⟩ := (D.connectionMaps_nonempty S.isConnection).to_subtype
  obtain ⟨y'⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface S'.surface.orientation
  obtain ⟨y, hy⟩ := y'.exists_push φ hΨ.2.2.1
  rw [(inner_line D (Ψ ρ) (Ψ σ)).1 F y, hΨ.apply_eq hΨ.1 ρ F hy, hΨ.apply_eq hΨ.1 σ F hy]
  exact ((inner_line D ρ σ).1 _ y').symm

/-- The map `ψ_*` of lines of a bundle map, an isometry by `inner_isPushforward`, is bijective, and
its inverse is the map `ψ^*` from the line of the target to that of the source: it takes `σ` to the
section with the value `σ(F, φ_* y')` at `F ∘ ψ` and `y'`. -/
theorem exists_inverse_isPushforward {S' : SurfaceField I G} {ψ : S'.bundle.E → S.bundle.E}
    {φ : S'.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {Ψ : lineOf D S' →ₗ[ℂ] lineOf D S} (hΨ : D.IsPushforward ψ φ Ψ) :
    ∃ e : lineOf D S' ≃ₗ[ℂ] lineOf D S, e.toLinearMap = Ψ ∧
      ∀ σ F F' (y : cyclesOf S) (y' : cyclesOf S'), F'.1 = F.1 ∘ ψ →
        y.chain = Manifold.pushChain φ.contMDiff 2 y'.chain → (e.symm σ).1 F' y' = σ.1 F y := by
  obtain ⟨y⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface S.surface.orientation
  obtain ⟨y'⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface S'.surface.orientation
  have h := (line_properties D y).2.1
  have h' := (line_properties D y').2.1
  have := Module.finite_of_finrank_eq_succ h
  have := Module.finite_of_finrank_eq_succ h'
  obtain ⟨F⟩ := (D.connectionMaps_nonempty S.isConnection).to_subtype
  have hinj : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun σ hσ =>
    (inner_line D σ σ).2 (by
      rw [← inner_isPushforward D hΨ, hσ]
      exact ((inner_line D 0 0).1 F y).trans (mul_zero _))
  let e := LinearEquiv.ofBijective Ψ ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h'.trans h.symm)).1 hinj⟩
  have he : ∀ σ, Ψ (e.symm σ) = σ := e.apply_symm_apply
  refine ⟨e, rfl, fun σ F F' y y' hF hy => ?_⟩
  rw [← hΨ.2.2.2 _ F F' y y' hF hy, he]

/-- Over a cylinder on a closed surface two chains with the same boundary have the same phase. -/
theorem cochainPhase_eq_of_chainBoundary_eq (M : BordismB.ClosedOrientedManifold 2)
    {k : ℝ × M.carrier → D.B} (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    {x x' : Manifold.SmoothSimplex (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × M.carrier) 3 →₀ ℤ}
    (h : Manifold.chainBoundary 2 x = Manifold.chainBoundary 2 x') :
    D.cochainPhase (Manifold.pushChain hk 3 x) = D.cochainPhase (Manifold.pushChain hk 3 x') := by
  have hz : Manifold.chainBoundary 2 (x - x') = 0 := by rw [map_sub, h, sub_self]
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      fun p : ℝ × (ℝ × M.carrier) => (p.1 * p.2.1, p.2.2) :=
    ((contDiff_fst.mul contDiff_snd).contMDiff.comp (contMDiff_fst.prodMk_space
      (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
  obtain ⟨v, hv⟩ := Manifold.exists_chainBoundary_eq_surface
    (Manifold.pushChain (J := 𝓡 2) contMDiff_snd 3 (x - x'))
    (by rw [Manifold.chainBoundary_pushChain, hz, map_zero])
  have hj : ContMDiff (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ fun q : M.carrier => ((0 : ℝ), q) :=
    contMDiff_const.prodMk contMDiff_id
  obtain ⟨V, hV⟩ : ∃ V, Manifold.chainBoundary 3 V = x - x' := by
    have h0 := Manifold.chainBoundary_pushChain_crossOne_three hG (x - x')
    rw [hz, map_zero, map_zero, add_zero, Manifold.pushChain_eq_self _ (fun p => by simp),
      Manifold.pushChain_congr _ (hj.comp contMDiff_snd) (fun p => by simp),
      ← Manifold.pushChain_pushChain contMDiff_snd hj, ← hv, ← Manifold.chainBoundary_pushChain]
      at h0
    exact ⟨_ + _, (map_add _ _ _).trans (eq_sub_iff_add_eq.1 h0)⟩
  have h1 : D.cochainPhase (Manifold.pushChain hk 3 (x - x')) = 1 := by
    rw [← hV, ← Manifold.chainBoundary_pushChain, D.cochainPhase_eq, D.cochain_mod_boundary,
      Manifold.chainIntegral_pushChain_eq_zero hk (by simp)]
    simp
  rw [← sub_add_cancel x x', map_add, cochainPhase_add, h1, one_mul]

/-- The rule for a path and a change of cycle, read on any chain of the cylinder whose boundary is
the new cycle at its end less the old one at its start. -/
theorem apply_eq_of_joins (σ : lineOf D S) (K : Homotopy D S)
    (hK : K.IsPath) {y y' : cyclesOf S}
    {x : Manifold.SmoothSimplex (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × S.surface.carrier) 3 →₀ ℤ}
    (hx : Joins S.surface x y y') : σ.1 K.finish y' = K.chainPhase x * σ.1 K.start y := by
  obtain ⟨w, hw⟩ := y.exists_chainBoundary_eq_sub y'
  rw [D.line_apply_eq σ.2 hK K.map_zero K.map_one K.contMDiff_base K.base_proj hw,
    UniversalData.cylinderPhase, UniversalData.productPhase, ← cochainPhase_add,
    ← Manifold.pushChain_pushChain (contMDiff_const.prodMk contMDiff_id) K.contMDiff_base,
    ← map_add]
  congr 1
  refine cochainPhase_eq_of_chainBoundary_eq D S.surface K.contMDiff_base ?_
  rw [map_add, chainBoundary_cylinder y.chainBoundary_eq_zero, hx,
    Manifold.chainBoundary_pushChain, hw, map_sub]
  abel

/-- For a finite gauge group, where the Lie algebra is zero, the classifying maps are the smooth
equivariant maps and the line at a cycle is the space of Freed–Quinn's invariant sections, for all
equivariant homotopies. -/
theorem mem_lineAt_iff_of_subsingleton [Subsingleton E]
    (y : Manifold.SmoothSimplex (𝓡 2) S.surface.carrier 2 →₀ ℤ)
    (σ : PrincipalBundle.connectionMaps D.connection S.connection → ℂ) :
    (PrincipalBundle.connectionMaps D.connection S.connection =
      {F | ContMDiff S.IQ D.IP ∞ F ∧ ∀ (g : G) q, F (op g • q) = op g • F q}) ∧
    (σ ∈ D.lineAt S.connection y ↔
      ∀ K : Homotopy D S, σ K.finish = K.phase y * σ K.start) := by
  have : Subsingleton (GroupLieAlgebra I G) := ‹Subsingleton E›
  refine ⟨Set.ext fun F => ⟨fun hF => ⟨hF.1, hF.2.1⟩, fun hF => ⟨hF.1, hF.2, fun q => ?_⟩⟩,
    ⟨fun hσ K => hσ _ _ K.map ⟨K.contMDiff_map, K.map_smul, fun z => ?_⟩ K.map_zero K.map_one _
      K.contMDiff_base K.base_proj,
      fun hσ F₀ F₁ K hK h0 h1 k hk hkK => hσ ⟨F₀, F₁, K, hK.1, hK.2.1, h0, h1, k, hk, hkK⟩⟩⟩
  all_goals exact ContinuousLinearMap.ext fun v => Subsingleton.elim _ _

/-- For a finite gauge group the line consists of the functions that the integral over the
cylinder of an equivariant homotopy, read on any chain with the two cycles at its ends, carries
from one classifying map and cycle to the other: Freed–Quinn's invariant sections. -/
theorem mem_line_iff_of_subsingleton [Subsingleton E]
    (σ : PrincipalBundle.connectionMaps D.connection S.connection → cyclesOf S → ℂ) :
    σ ∈ lineOf D S ↔ ∀ (K : Homotopy D S) x y y', Joins S.surface x y y' →
      σ K.finish y' = K.chainPhase x * σ K.start y := by
  have : Subsingleton (GroupLieAlgebra I G) := ‹Subsingleton E›
  have hpath : ∀ K : Homotopy D S, K.IsPath := fun K => ⟨K.contMDiff_map, K.map_smul, fun z =>
    ContinuousLinearMap.ext fun v => Subsingleton.elim _ _⟩
  refine ⟨fun hσ K x y y' hx => apply_eq_of_joins D ⟨σ, hσ⟩ K (hpath K) hx, fun hσ =>
    ⟨fun y F₀ F₁ K hK h0 h1 k hk hkK =>
      hσ ⟨F₀, F₁, K, hK.1, hK.2.1, h0, h1, k, hk, hkK⟩ _ y y
        (chainBoundary_cylinder y.chainBoundary_eq_zero), fun F y y' w hw f hf hfF => ?_⟩⟩
  let K : Homotopy D S := ⟨F, F, fun z => F.1 z.2, F.2.1.comp contMDiff_snd,
    fun g _ q => F.2.2.1 g q, fun _ => rfl, fun _ => rfl, fun z => f z.2, hf.comp contMDiff_snd,
    fun _ q => hfF q⟩
  have hi : ContMDiff (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ fun q : S.surface.carrier => ((1 : ℝ), q) :=
    contMDiff_const.prodMk contMDiff_id
  rw [hσ K (Manifold.crossOne 2 (Finsupp.single Manifold.SmoothSimplex.unitPath 1) y.chain +
    Manifold.pushChain hi 3 w) y y' (by
      rw [Joins, map_add, chainBoundary_cylinder y.chainBoundary_eq_zero,
        Manifold.chainBoundary_pushChain, hw, map_sub]
      abel), Homotopy.chainPhase, map_add, cochainPhase_add,
    show D.cochainPhase (Manifold.pushChain K.contMDiff_base 3 (Manifold.crossOne 2
      (Finsupp.single Manifold.SmoothSimplex.unitPath 1) y.chain)) = 1 from
      loop_phase D K (hpath K) rfl y, one_mul, Manifold.pushChain_pushChain]

/-- Bundle maps in succession have the composite of their maps of lines. -/
theorem isPushforward_comp {S' S'' : SurfaceField I G} {ψ : S'.bundle.E → S.bundle.E}
    {ψ' : S''.bundle.E → S'.bundle.E} {φ : S'.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {φ' : S''.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {Ψ : lineOf D S' →ₗ[ℂ] lineOf D S} {Ψ' : lineOf D S'' →ₗ[ℂ] lineOf D S'}
    (hΨ : D.IsPushforward ψ φ Ψ) (hΨ' : D.IsPushforward ψ' φ' Ψ') :
    D.IsPushforward (ψ ∘ ψ') (φ'.trans φ) (Ψ ∘ₗ Ψ') :=
  hΨ.comp hΨ' hΨ.1 hΨ'.2.2.1

/-- The conjugates of the sections are the sections for the opposite orientation. -/
theorem exists_line_conj (σ : lineOf D S) :
    ∃ ρ : lineOf D S.reverse, ∀ F (y : cyclesOf S) (y' : cyclesOf S.reverse),
      y'.chain = -y.chain → ρ.1 F y' = conj (σ.1 F y) :=
  D.exists_line_conj σ

/-- Sections over the parts of a disjoint union have a product, a section over the union. -/
theorem exists_line_mul {S₁ S₂ : SurfaceField I G} {h₁ : S₁.Hom S} {h₂ : S₂.Hom S}
    (h : SurfaceField.IsUnion h₁ h₂) (σ₁ : lineOf D S₁) (σ₂ : lineOf D S₂) :
    ∃ σ : lineOf D S, ∀ F F₁ F₂ (y : cyclesOf S) (y₁ : cyclesOf S₁) (y₂ : cyclesOf S₂),
      F₁.1 = F.1 ∘ h₁.map → F₂.1 = F.1 ∘ h₂.map →
      y.chain = Manifold.pushChain h₁.contMDiff_base 2 y₁.chain +
        Manifold.pushChain h₂.contMDiff_base 2 y₂.chain →
      σ.1 F y = σ₁.1 F₁ y₁ * σ₂.1 F₂ y₂ := by
  obtain ⟨Φ, hΦ, hΦo⟩ := h.exists_diffeomorph
  exact D.exists_line_mul hΦ hΦo h₁.contMDiff_base h₂.contMDiff_base h₁.mem_connectionMaps
    h₂.mem_connectionMaps h₁.proj_map h₂.proj_map σ₁ σ₂

/-- The phase of the image of a three-chain under the map at the start or end of a path. -/
def endPhase {M : BordismB.ClosedOrientedManifold 2} {EX HX : Type}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    {X : Type} [TopologicalSpace X] [ChartedSpace HX X] {k : X × M.carrier → D.B}
    (hk : ContMDiff (IX.prod (𝓡 2)) D.IB ∞ k) (σ : Manifold.SmoothSimplex IX X 1) (i : Fin 2)
    (w : Manifold.SmoothSimplex (𝓡 2) M.carrier 3 →₀ ℤ) : ℂ :=
  D.cochainPhase (Manifold.pushChain (f := fun y => k (σ.1 (stdSimplex.vertex i), y))
    (hk.comp (contMDiff_const.prodMk contMDiff_id)) 3 w)

/-- The phase of the product of a path with the boundary of a three-chain is the phase of the
image at its end, divided by those at its start and of the boundary of the whole product. -/
theorem productPhase_boundary {M : BordismB.ClosedOrientedManifold 2} {EX HX : Type}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
    {X : Type} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    {k : X × M.carrier → D.B} (hk : ContMDiff (IX.prod (𝓡 2)) D.IB ∞ k)
    (σ : Manifold.SmoothSimplex IX X 1) (w : Manifold.SmoothSimplex (𝓡 2) M.carrier 3 →₀ ℤ) :
    D.cochainPhase (Manifold.chainBoundary 3 (Manifold.pushChain hk 4
        (Manifold.crossOne 3 (Finsupp.single σ 1) w))) *
      D.productPhase hk (Finsupp.single σ 1) (Manifold.chainBoundary 2 w) *
      endPhase D hk σ 0 w = endPhase D hk σ 1 w := by
  rw [UniversalData.productPhase, Manifold.chainBoundary_pushChain, endPhase, endPhase,
    ← cochainPhase_add, ← cochainPhase_add,
    ← Manifold.pushChain_pushChain (contMDiff_const.prodMk contMDiff_id) hk,
    ← Manifold.pushChain_pushChain (contMDiff_const.prodMk contMDiff_id) hk,
    ← map_add, ← map_add, Manifold.chainBoundary_crossOne_three, sub_add_cancel]

section Closed

variable {M : BordismB.ClosedOrientedManifold 3} {EP : Type} [NormedAddCommGroup EP]
  [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : PrincipalBundle.{0} G M.carrier} [ChartedSpace HP P.E]
  (A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G)

/-- The number `z` is the phase of the image of a fundamental cycle of a closed three-manifold
under the map of bases of a classifying map. -/
def IsClosedPhase (z : ℂ) : Prop :=
  ∃ F ∈ PrincipalBundle.connectionMaps D.connection A, ∃ f,
    (∀ p, f (P.proj p) = D.bundle.proj (F p)) ∧ ∃ (hf : ContMDiff (𝓡 3) D.IB ∞ f)
      (x : Manifold.SmoothFundamentalCycle M.orientation 3),
      D.cochainPhase (Manifold.pushChain hf 3 x.chain) = z

/-- On a closed three-manifold the phase, Freed–Quinn's action, depends neither on the classifying
map nor on the cycle. -/
theorem isClosedPhase_unique [IsManifold IP ∞ P.E] {hP : P.IsSmooth (𝓡 3) I IP}
    (hA : P.IsConnection I IP hP A) {z z' : ℂ} (h : IsClosedPhase D A z)
    (h' : IsClosedPhase D A z') : z = z' := by
  obtain ⟨F, hF, f, hfF, hf, x, rfl⟩ := h
  obtain ⟨F', hF', f', hfF', hf', x', rfl⟩ := h'
  exact congrArg (fun t => (AddCircle.toCircle t : ℂ))
    (D.coe_cochain_pushChain_eq hA hF hF' hf hf' hfF hfF' x x')

end Closed

/-- The boundary of a fundamental cycle of a bordered surface is a fundamental cycle of its
boundary curve, so it is not zero: fundamental classes are relative. -/
theorem smoothFundamentalCycle_bordered {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S]
    [IsManifold (𝓡 1) ∞ S] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
    {o : Manifold.Orientation (𝓡∂ 2) X} {oS : Manifold.Orientation (𝓡 1) S} {j : S → X}
    (hj : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ j) (hbd : oS.IsBoundary j o)
    (x : Manifold.SmoothFundamentalCycle o 2) :
    (∃ z, Manifold.IsFundamentalCycle oS z ∧
      Manifold.toSingularChain 1 (Manifold.chainBoundary 1 x.chain) =
        AlgebraicTopology.singularChainPush 1 ⟨j, hj.continuous⟩ z) ∧
      Manifold.chainBoundary 1 x.chain ≠ 0 :=
  ⟨x.exists_isFundamentalCycle_chainBoundary_curve hj hbd, x.chainBoundary_ne_zero_curve hj hbd⟩

end Surface

section Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The lines of a smooth family of connections form a smooth Hermitian line bundle: isometries
onto `ℂ` trivialise it, in which the smooth sections are the smooth functions. -/
theorem exists_smooth_trivialisation {P : SurfaceBundle I G} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {γ : V → P.Connection} (hγ : P.IsSmoothFamily γ) :
    ∃ τ : ∀ v, lineOf D (P.field (γ v)) ≃ₗ[ℂ] ℂ,
      (∀ v ρ σ, inner ℂ ρ σ = conj (τ v ρ) * τ v σ) ∧ ∀ σ, IsSmoothSection D P γ σ ↔
        ∀ c : ℝ → V, ContDiff ℝ ∞ c → ContDiff ℝ ∞ fun t => τ (c t) (σ (c t)) := by
  classical
  obtain ⟨e, he, hes⟩ := exists_smooth_unitSection D P hγ
  have hbij : ∀ v, Function.Bijective (LinearMap.toSpanSingleton ℂ _ (e v)) := fun v => by
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ v))
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => norm_eq_zero.1 ?_, fun x => ?_⟩
    · have h : c * (e v).1 F y = 0 := congrFun (congrFun (congrArg Subtype.val hc) F) y
      rw [← mul_one ‖c‖, ← he v F y, ← norm_mul, h, norm_zero]
    · obtain ⟨f, hf⟩ := exists_coefficient he (Function.update 0 v x)
      exact ⟨f v, ((congrFun hf v).symm.trans (Function.update_self ..))⟩
  let τ := fun v => (LinearEquiv.ofBijective _ (hbij v)).symm
  have hτ : ∀ v x, τ v x • e v = x := fun v => (LinearEquiv.ofBijective _ (hbij v)).apply_symm_apply
  refine ⟨τ, fun v ρ σ => ?_, fun σ => ?_⟩
  · obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D (P.field (γ v))
    have h : ∀ x : lineOf D (P.field (γ v)), x.1 F y = τ v x * (e v).1 F y := fun x =>
      congrArg (fun z : lineOf D (P.field (γ v)) => z.1 F y) (hτ v x).symm
    rw [(inner_line D ρ σ).1 F y, h ρ, h σ, map_mul, mul_mul_mul_comm,
      ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, he]
    simp
  · conv_lhs => rw [show σ = fun v => τ v (σ v) • e v from funext fun v => (hτ v (σ v)).symm]
    exact isSmoothSection_smul_iff he hes fun v => τ v (σ v)

end Family

section Sections

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {Q : SurfaceBundle I G} (η : Q.Connection)

open Manifold LieGroup FurtherTheory.WessZuminoWitten FurtherNotions.ChernSimonsLine

variable (Q) in
/-- The smooth sections of a bundle over a surface. -/
abbrev Sections : Type :=
  {q : C^∞⟮𝓡 2, Q.surface.carrier; Q.IQ, Q.bundle.E⟯ // ∀ x, Q.bundle.proj (q x) = x}

/-- The number `z` is `exp (2πi (∫_Y ⟨Ad_{g⁻¹} q^*η ∧ g⁻¹dg⟩ + ∫_c -⅙ ⟨θ ∧ [θ ∧ θ]⟩))`, where the
three-chain `c` of the group has the boundary `g_* Y`: the cocycle `c_Y(q^*η, g)`. -/
def IsCocycleValue (q : Sections Q) (g : C^∞⟮𝓡 2, Q.surface.carrier; I, G⟯) (z : ℂ) : Prop :=
  ∃ (y : SmoothFundamentalCycle Q.surface.orientation 2) (c : SmoothSimplex I G 3 →₀ ℤ),
    chainBoundary 2 c = pushChain g.contMDiff 2 y.chain ∧
      z = phase (integral (𝓡 2) Q.surface.orientation (wedgeOne (𝓡 2) D.form.trCLM
        (oneForm fun x => adjoint I G (g x)⁻¹ ∘L η.1 (q.1 x) ∘L mfderiv (𝓡 2) Q.IQ q.1 x)
        (pullback (𝓡 2) I g (leftMaurerCartan I))) + chainIntegral I (form D.form) c)

/-- The functions `f` of the sections of `Q` with `f(q · g) = c_Y(q^*η, g) f(q)` for all maps `g`
of the surface to the group. -/
def invariantFunctions : Set (Sections Q → ℂ) :=
  {f | ∀ q q' g, (∀ x, q'.1 x = op (g x) • q.1 x) → ∃ z, IsCocycleValue D η q g z ∧ f q' = z * f q}

variable [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]

/-- The map from an element of the line to the function of its values at the sections of `Q`. -/
def sectionMap : lineOf D (Q.field η) →ₗ[ℂ] Sections Q → ℂ :=
  LinearMap.pi fun q => ((lineEquiv D η).trans
    (sectionLine.trivialization ⟨q.1, q.1.contMDiff, q.2⟩).toLinearEquiv).toLinearMap

/-- **The line of the sections of the bundle.** For a compact simply connected group the line of a
connection `η` on a bundle `Q` over a closed surface is isometric to that of the functions `f` of
the sections of `Q` with `f(q · g) = c_Y(q^*η, g) f(q)`, and every section trivialises it. -/
theorem range_sectionMap : Set.range (sectionMap D η) = invariantFunctions D η ∧
    ∀ q, (Function.Bijective fun σ => sectionMap D η σ q) ∧
      ∀ ρ σ, inner ℂ ρ σ = conj (sectionMap D η ρ q) * sectionMap D η σ q := by
  let s (q : Sections Q) : SmoothSection Q := ⟨q.1, q.1.contMDiff, q.2⟩
  have hc : ∀ {q : Sections Q} {g z}, IsCocycleValue D η q g z →
      z = FurtherNotions.ChernSimonsLine.cocycle D.form ((s q).form η) g := by
    rintro q g _ ⟨y, c, h, rfl⟩
    rw [FurtherNotions.ChernSimonsLine.cocycle, wessZumino_eq h, phase, AddCircle.coe_add]
    rfl
  refine ⟨Set.ext fun f => ⟨?_, fun h => ?_⟩, fun q =>
    ⟨((lineEquiv D η).trans (sectionLine.trivialization (s q)).toLinearEquiv).bijective,
      fun ρ σ => (inner_lineEquiv ρ σ).symm.trans
        ((sectionLine.inner_eq _ _ (s q)).trans (mul_comm _ _))⟩⟩
  · rintro ⟨σ, rfl⟩ q q' g hg
    obtain ⟨y⟩ := SmoothFundamentalCycle.nonempty_surface Q.surface.orientation
    obtain ⟨c, hc'⟩ := exists_chainBoundary_eq_pushChain g y
    have hW : IsCocycleValue D η q g _ := ⟨y, c, hc', rfl⟩
    have hq : quotientMap (default : s q ⟶ s q') = g := ContMDiffMap.ext fun x =>
      Q.bundle.eq_of_smul_eq_smul (p := q.1 x) ((quotientMap_smul _ x).trans (hg x))
    refine ⟨_, hW, ?_⟩
    rw [hc hW, ← hq]
    exact sectionLine.trivialization_eq default (lineEquiv D η σ)
  · let t (q : SmoothSection Q) : Sections Q := ⟨⟨q, q.contMDiff_toFun⟩, q.proj_toFun⟩
    have hf : FiniteGauge.IsInvariantSection (sectionFunctor D.form η) (f ∘ t) := by
      refine isInvariantSection_iff.2 fun q q' ψ => ?_
      obtain ⟨z, hz, h⟩ := h (t q) (t q') _ fun x => (quotientMap_smul ψ x).symm
      exact (h.trans (congrArg (· * _) (hc hz))).symm
    exact ⟨(lineEquiv D η).symm (sectionLine.mk _ hf), funext fun q =>
      congrArg (sectionLine.trivialization (s q))
        ((lineEquiv D η).apply_symm_apply (sectionLine.mk _ hf))⟩

/-- Every section of the bundle trivialises the lines of a smooth family of connections: a section
of the lines is smooth exactly when its values there are a smooth function of the parameter. -/
theorem isSmoothSection_iff_sectionMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {γ : V → Q.Connection} (hγ : Q.IsSmoothFamily γ) (q : Sections Q)
    (σ : ∀ v, lineOf D (Q.field (γ v))) :
    IsSmoothSection D Q γ σ ↔ ContDiff ℝ ∞ fun v => sectionMap D (γ v) (σ v) q :=
  isSmoothSection_iff hγ ⟨q.1, q.1.contMDiff, q.2⟩

/-- The map `ψ_*` of lines of a bundle map `ψ` keeps the values at sections that `ψ` takes to each
other. -/
theorem sectionMap_isPushforward {Q' : SurfaceBundle I G} {η' : Q'.Connection}
    {ψ : Q'.bundle.E → Q.bundle.E} {φ : Q'.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ Q.surface.carrier}
    {Ψ : lineOf D (Q'.field η') →ₗ[ℂ] lineOf D (Q.field η)} (hΨ : D.IsPushforward ψ φ Ψ)
    {q : Sections Q} {q' : Sections Q'} (hq : q.1 ∘ φ = ψ ∘ q'.1)
    (σ : lineOf D (Q'.field η')) : sectionMap D η (Ψ σ) q = sectionMap D η' σ q' := by
  obtain ⟨F⟩ := (D.connectionMaps_nonempty (Q.field η).isConnection).to_subtype
  obtain ⟨y'⟩ := Manifold.SmoothFundamentalCycle.nonempty_surface Q'.surface.orientation
  obtain ⟨y, hy⟩ := y'.exists_push φ hΨ.2.2.1
  have h := hΨ.apply_eq hΨ.1 σ F hy
  exact lineEquiv_apply_eq_of_map (q := ⟨q.1, q.1.contMDiff, q.2⟩)
    (q' := ⟨q'.1, q'.1.contMDiff, q'.2⟩) φ.contMDiff hΨ.1 (congrFun hq) hy h

end Sections

/-- The disc has smooth fundamental cycles, and the boundary of each is a fundamental cycle of
its boundary circle. -/
theorem smoothFundamentalCycle_disc :
    Nonempty (Manifold.SmoothFundamentalCycle BordismB.disc.orientation 2) ∧
      ∀ y : Manifold.SmoothFundamentalCycle BordismB.disc.orientation 2,
        Manifold.chainBoundary 1 y.chain ≠ 0 :=
  have : Nonempty BordismB.circle.carrier := ⟨(1 : Circle)⟩
  ⟨(BordismB.exists_smoothFundamentalCycle_chainBoundary_ne_zero BordismB.disc).1,
    fun y => ((BordismB.exists_smoothFundamentalCycle_chainBoundary_ne_zero BordismB.disc).2 y).1⟩

section Torus

open ChernSimons.FiniteLevel
open Manifold (FlatTorus)
open ChernSimons.CircleTorus (squareChain)

attribute [local instance] FiniteLevel.charts FiniteLevel.lieGroup FiniteLevel.cyclicCharts
  FiniteLevel.isManifold_cyclic

/-- The square, a fundamental cycle of the two-torus. -/
abbrev squareSurface : Manifold.SmoothFundamentalCycle (FlatTorus.orientation 2) 2 :=
  ⟨squareChain, CircleTorus.isFundamentalCycle_squareChain⟩

/-- The connection of the bundle of four tori over the two-torus. -/
abbrev slabForm : ∀ q : slab.E,
    TangentSpace ((𝓡 0).prod (𝓡 2)) q →L[ℝ] GroupLieAlgebra (𝓡 0) Gauge := 0

/-- Some path of classifying maps of the four tori, from a map to that map after the step, has
the phase `i`. -/
theorem exists_cylinderPhase_torus :
    ∃ (F₀ F₁ : PrincipalBundle.connectionMaps FiniteLevel.data.connection slabForm)
      (K : ℝ × slab.E → FiniteLevel.data.bundle.E),
      F₁.1 = F₀.1 ∘ deck ∧
      PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) FiniteLevel.data.connection slabForm K ∧
      (∀ q, K (0, q) = F₀.1 q) ∧ (∀ q, K (1, q) = F₁.1 q) ∧
      ∃ (k : ℝ × FlatTorus 2 → FiniteLevel.data.B)
        (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) FiniteLevel.data.IB ∞ k),
        (∀ t q, k (t, slab.proj q) = FiniteLevel.data.bundle.proj (K (t, q))) ∧
          FiniteLevel.data.cylinderPhase hk squareChain = Complex.I := by
  obtain ⟨F₀, F₁, K, hd, hK, h0, h1, k, hk, hkK, hv⟩ := exists_sweep_cochain
  refine ⟨F₀, F₁, K, hd, hK, h0, h1, k, hk, hkK, ?_⟩
  show ((AddCircle.toCircle ((FiniteLevel.data.cochain _ : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) =
    _
  rw [hv, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    show (((2 * Real.pi * (1 / 4) : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

/-- The line of the torus is a line, and at some classifying map a section takes, after the step,
`i` times its value. -/
theorem line_torus :
    Module.finrank ℂ (FiniteLevel.data.line (FlatTorus.orientation 2) slabForm) = 1 ∧
      ∃ F₀ F₁ : PrincipalBundle.connectionMaps FiniteLevel.data.connection slabForm,
        F₁.1 = F₀.1 ∘ deck ∧
        ∀ σ : FiniteLevel.data.line (FlatTorus.orientation 2) slabForm,
          σ.1 F₁ squareSurface = Complex.I * σ.1 F₀ squareSurface := by
  obtain ⟨F₀, F₁, K, hd, hK, h0, h1, k, hk, hkK, hp⟩ := exists_cylinderPhase_torus
  let S : SurfaceField (𝓡 0) Gauge :=
    { surface := { carrier := FlatTorus 2, orientation := FlatTorus.orientation 2 }
      bundle := slab
      isSmooth := isSmooth_slab
      connection := slabForm
      isConnection := isConnection_slab
      .. }
  refine ⟨(line_properties FiniteLevel.data (S := S) squareSurface).2.1, F₀, F₁, hd,
    fun σ => ?_⟩
  have h := σ.2.1 squareSurface F₀ F₁ K hK h0 h1 k hk hkK
  rwa [hp] at h

/-- The step of the bundle over the identity of the torus induces `i` times the identity of the
line, and so neither the identity nor `-i` times it. -/
theorem isPushforward_deck
    (Ψ : FiniteLevel.data.line (FlatTorus.orientation 2) slabForm →ₗ[ℂ]
      FiniteLevel.data.line (FlatTorus.orientation 2) slabForm)
    (hΨ : FiniteLevel.data.IsPushforward deck (Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞) Ψ) :
    ∃ F : PrincipalBundle.connectionMaps FiniteLevel.data.connection slabForm,
      ∀ σ : FiniteLevel.data.line (FlatTorus.orientation 2) slabForm,
        (Ψ σ).1 F squareSurface = Complex.I * σ.1 F squareSurface := by
  obtain ⟨-, F₀, F₁, hd, hi⟩ := line_torus
  refine ⟨F₀, fun σ => ?_⟩
  rw [hΨ.2.2.2 σ F₀ F₁ squareSurface squareSurface hd
    (Manifold.pushChain_eq_self _ (fun _ => rfl) 2 _).symm]
  exact hi σ

/-- The step has a map of lines. -/
theorem exists_isPushforward_deck :
    ∃ Ψ : FiniteLevel.data.line (FlatTorus.orientation 2) slabForm →ₗ[ℂ]
        FiniteLevel.data.line (FlatTorus.orientation 2) slabForm,
      FiniteLevel.data.IsPushforward deck (Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞) Ψ :=
  have : IsManifold (𝓡 2) 1 (FlatTorus 2) := IsManifold.of_le (n := ∞) (by decide)
  FiniteLevel.data.exists_isPushforward
    (φ := Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞)
    ⟨contMDiff_deck, fun g q => deck_smul (op g) q,
      fun _ => ContinuousLinearMap.ext fun _ =>
        Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
    (Manifold.Orientation.Preserves.id _) fun _ => rfl

/-- Collapsing the four tori to one, which does not commute with the group, has no map of
lines. -/
theorem not_isPushforward_collapse
    (Ψ : FiniteLevel.data.line (FlatTorus.orientation 2) slabForm →ₗ[ℂ]
      FiniteLevel.data.line (FlatTorus.orientation 2) slabForm) :
    ¬ FiniteLevel.data.IsPushforward (fun q : slab.E => SlabTotal.of (0, (SlabTotal.pair q).2))
      (Diffeomorph.refl (𝓡 2) (FlatTorus 2) ∞) Ψ := by
  intro h
  have hc := congrArg (fun q => (SlabTotal.pair q).1)
    (h.1.2.1 (Multiplicative.ofAdd ![(1 : ZMod 4), 0, 0]) (SlabTotal.of (0, 0)))
  exact absurd (show (0 : ZMod 4) = 1 + 0 from hc) (by decide)

end Torus

section Interval

open CategoryTheory Simplicial Opposite AlgebraicTopology

/-- The function `x₁² / (x₀² + x₁²)`, which climbs from `0` to `1` along the one-simplex. -/
def climb (x : Fin 2 → ℝ) : ℝ := x 1 ^ 2 / (x 0 ^ 2 + x 1 ^ 2)

/-- The climb stays in the unit interval. -/
theorem climb_mem (x : Fin 2 → ℝ) : climb x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by unfold climb; positivity,
    div_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)⟩

/-- The denominator of the climb is positive on the simplex. -/
theorem sq_add_sq_pos (t : stdSimplex ℝ (Fin 2)) : 0 < t.1 0 ^ 2 + t.1 1 ^ 2 := by
  have h : t.1 0 + t.1 1 = 1 := (Fin.sum_univ_two _).symm.trans t.2.2
  nlinarith [sq_nonneg (t.1 0 - t.1 1)]

/-- A path from `0` to `1` in the unit interval that is smooth up to its ends. -/
def intervalPath : Manifold.SmoothSimplex (𝓡∂ 1) unitInterval 1 :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (climb t.1),
    {x | 0 < x 0 ^ 2 + x 1 ^ 2}, fun x => Set.projIcc 0 1 zero_le_one (climb x),
    isOpen_lt continuous_const (by fun_prop), fun x hx => sq_add_sq_pos ⟨x, hx⟩,
    contMDiffOn_projIcc.comp
      (ContDiffOn.contMDiffOn (((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2).contDiffOn.div
        (((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2).add
          ((contDiff_apply ℝ ℝ (1 : Fin 2)).pow 2)).contDiffOn fun x hx => ne_of_gt hx))
      fun x _ => climb_mem x,
    fun _ => rfl⟩

/-- The unit interval has a smooth fundamental cycle, whose boundary is the end `1` less the end
`0`. -/
theorem exists_smoothFundamentalCycle_interval :
    ∃ z : Manifold.SmoothFundamentalCycle (I := 𝓡∂ 1) (Manifold.Orientation.icc 0 1) 1,
      Manifold.chainBoundary 0 z.chain =
        Finsupp.single (Manifold.SmoothSimplex.const (𝓡∂ 1) unitInterval 0 1) 1 -
          Finsupp.single (Manifold.SmoothSimplex.const (𝓡∂ 1) unitInterval 0 0) 1 := by
  have hsum : ∀ t : stdSimplex ℝ (Fin 2), t.1 0 + t.1 1 = 1 := fun t =>
    (Fin.sum_univ_two _).symm.trans t.2.2
  refine ⟨⟨Finsupp.single intervalPath 1, ?_⟩, ?_⟩
  · let F : C(stdSimplex ℝ (Fin 3), unitInterval) :=
      ⟨fun t => Set.projIcc 0 1 zero_le_one
        (climb ![1 - t.1 2, t.1 2] + t.1 0 * t.1 2 * (1 - 2 * t.1 2) /
          ((1 - t.1 2) ^ 2 + t.1 2 ^ 2)),
        continuous_projIcc.comp (by
          have hD : ∀ t : stdSimplex ℝ (Fin 3), (1 - t.1 2) ^ 2 + t.1 2 ^ 2 ≠ 0 := fun t => by
            nlinarith
          have hc : ∀ i : Fin 3, Continuous fun t : stdSimplex ℝ (Fin 3) => t.1 i := fun i =>
            (continuous_apply i).comp continuous_subtype_val
          have hd := (((continuous_const (y := (1 : ℝ))).sub (hc 2)).pow 2).add ((hc 2).pow 2)
          simp only [climb, Matrix.cons_val_zero, Matrix.cons_val_one]
          exact (((hc 2).pow 2).div hd hD).add
            ((((hc 0).mul (hc 2)).mul (continuous_const.sub (continuous_const.mul (hc 2)))).div
              hd hD))⟩
    let a : singularChain unitInterval 2 :=
      Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of unitInterval) (op ⦋2⦌)).symm F) 1
    let s : (TopCat.toSSet.obj (TopCat.of unitInterval)) _⦋1⦌ :=
      (TopCat.toSSetObjEquiv (TopCat.of unitInterval) (op ⦋1⦌)).symm
        ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩
    let c : (TopCat.toSSet.obj (TopCat.of unitInterval)) _⦋1⦌ :=
      (TopCat.toSSetObjEquiv (TopCat.of unitInterval) (op ⦋1⦌)).symm (ContinuousMap.const _ 0)
    have hface : ∀ i : Fin 3, (TopCat.toSSet.obj (TopCat.of unitInterval)).δ i
        ((TopCat.toSSetObjEquiv (TopCat.of unitInterval) (op ⦋2⦌)).symm F) =
          ![intervalPath.toSingular, s, c] i := by
      intro i
      apply (TopCat.toSSetObjEquiv (TopCat.of unitInterval) (op ⦋1⦌)).injective
      refine ContinuousMap.ext fun t => ?_
      change F (stdSimplex.map i.succAbove t) = _
      have hv : ∀ j, (stdSimplex.map i.succAbove t).1 (i.succAbove j) = t.1 j := fun j => by
        show FunOnFinite.linearMap ℝ ℝ i.succAbove t.1 _ = _
        simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_right_injective.eq_iff,
          Finset.filter_eq']
      have hz : (stdSimplex.map i.succAbove t).1 i = 0 := by
        show FunOnFinite.linearMap ℝ ℝ i.succAbove t.1 _ = _
        simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]
      have hD : (t.1 0) ^ 2 + t.1 1 ^ 2 ≠ 0 := (sq_add_sq_pos t).ne'
      have h1 : 1 - t.1 1 = t.1 0 := by linarith [hsum t]
      fin_cases i
      · erw [Manifold.SmoothSimplex.toSingular_apply]
        have e2 : (stdSimplex.map (Fin.succ : Fin 2 → Fin 3) t).1 2 = t.1 1 := hv 1
        have e0 : (stdSimplex.map (Fin.succ : Fin 2 → Fin 3) t).1 0 = 0 := hz
        simp [F, intervalPath, climb, e2, e0, h1]
      · simp only [s]
        refine Subtype.ext ?_
        have e2 : (stdSimplex.map (1 : Fin 3).succAbove t).1 2 = t.1 1 := hv 1
        have e0 : (stdSimplex.map (1 : Fin 3).succAbove t).1 0 = t.1 0 := hv 0
        have hm : t.1 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2.1 1, by linarith [t.2.1 0, hsum t]⟩
        have hval : climb ![t.1 0, t.1 1] + t.1 0 * t.1 1 * (1 - 2 * t.1 1) /
            (t.1 0 ^ 2 + t.1 1 ^ 2) = t.1 1 := by
          simp only [climb, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [← add_div, div_eq_iff hD, ← h1]
          ring
        simp [F, e0, e2, h1, hval, Set.projIcc_of_mem _ hm]
      · simp only [c]
        have e2 : (stdSimplex.map (2 : Fin 3).succAbove t).1 2 = 0 := hz
        simp [F, climb, e2]
    have ha : singularChainBoundary unitInterval 2 a =
        Finsupp.single intervalPath.toSingular 1 - Finsupp.single s 1 + Finsupp.single c 1 := by
      simp only [a, singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [Fin.sum_univ_three, hface 0, hface 1, hface 2]
      simp [sub_eq_add_neg]
    have hc : -Finsupp.single c 1 ∈
        singularChainsIn unitInterval ((𝓡∂ 1).boundary unitInterval) 1 := by
      refine Submodule.neg_mem _ ?_
      obtain ⟨τ, hτ⟩ := exists_map_restrict_eq c (S := (𝓡∂ 1).boundary unitInterval) fun t => by
        rw [boundary_Icc]
        exact Or.inl (by simp [c, SingularSimplex.toMap]; rfl)
      exact ⟨Finsupp.single τ 1, by rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hτ]⟩
    have h := (Manifold.isFundamentalCycle_unitInterval.add_singularChainBoundary a
      rfl).add_of_mem_boundary hc
    rw [ha] at h
    rw [Manifold.toSingularChain_single]
    convert h using 1
    simp only [s]
    abel
  · rw [Manifold.chainBoundary_single, Fin.sum_univ_two]
    have hend : ∀ (i : Fin 2) (w : unitInterval), climb (stdSimplex.vertex (i.succAbove 0)).1 =
        (w : ℝ) → intervalPath.comap i.succAbove = Manifold.SmoothSimplex.const (𝓡∂ 1) _ 0 w := by
      intro i w hw
      refine Subtype.ext (funext fun t => ?_)
      have ht : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
      subst ht
      show Set.projIcc 0 1 zero_le_one (climb (stdSimplex.map _ _).1) = w
      rw [stdSimplex.map_vertex, hw, Set.projIcc_val]
    rw [hend 0 1 (by simp [climb]), hend 1 0 (by simp [climb])]
    simp [sub_eq_add_neg]

end Interval

/-- The boundary of a product is the two ends times the chain, less the path times the boundary. -/
theorem chainBoundary_product {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X]
    [ChartedSpace HX X] [IsManifold IX ∞ X] {EY HY : Type} [NormedAddCommGroup EY]
    [NormedSpace ℝ EY] [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
    (σ : Manifold.SmoothSimplex IX X 1) (z : Manifold.SmoothSimplex IY Y 2 →₀ ℤ) :
    Manifold.chainBoundary 2 (Manifold.crossOne 2 (Finsupp.single σ 1) z) =
      Manifold.pushChain (J := IX.prod IY) (f := fun y => (σ.1 (stdSimplex.vertex 1), y))
          (contMDiff_const.prodMk contMDiff_id) 2 z -
        Manifold.pushChain (J := IX.prod IY) (f := fun y => (σ.1 (stdSimplex.vertex 0), y))
          (contMDiff_const.prodMk contMDiff_id) 2 z -
        Manifold.crossOne 1 (Finsupp.single σ 1) (Manifold.chainBoundary 1 z) :=
  eq_sub_of_add_eq (Manifold.chainBoundary_crossOne_two σ z)

attribute [local instance] charts lieGroup

/-- The point once, and not minus the point, is the chain of a fundamental cycle of the point. -/
theorem exists_chain_eq_single_point :
    ∃ z : Manifold.SmoothFundamentalCycle (Manifold.Orientation.ofModel (𝓡 0)
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation) 0,
      z.chain = Finsupp.single (Manifold.SmoothSimplex.const (𝓡 0) _ 0 0) 1 := by
  refine ⟨⟨Finsupp.single (Manifold.SmoothSimplex.const (𝓡 0) _ 0 0) 1, ?_⟩, rfl⟩
  rw [Manifold.toSingularChain_single]
  exact (Manifold.isFundamentalCycle_euclidean_zero_iff _ _).2 rfl

variable [MulAction Unit Unit]

/-- The constant two-simplex at the origin of the line. -/
abbrev pointCycle : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 2 →₀ ℤ :=
  Finsupp.single (Manifold.SmoothSimplex.const 𝓘(ℝ, ℝ) ℝ 2 0) 1

/-- The phase of a cylinder over a constant simplex. -/
theorem cylinderPhase_point (a : ℝ) {k : ℝ × ℝ → ℝ}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ k) :
    (data a).cylinderPhase hk pointCycle =
      (Circle.exp (2 * Real.pi * (a * (k (1, 0) - k (0, 0)))) : ℂ) := by
  have hv : ∀ (j : Fin 3) (v : Fin 4),
      (((Manifold.SmoothSimplex.unitPath.comap (Manifold.edgeMap j)).prod
        ((Manifold.SmoothSimplex.const 𝓘(ℝ, ℝ) ℝ 2 0).comap j.predAbove)).map hk).1
          (stdSimplex.vertex v) = k (if v ≤ j.castSucc then 0 else 1, 0) := by
    intro j v
    show k (Manifold.SmoothSimplex.unitPath.1 (stdSimplex.map (Manifold.edgeMap j)
      (stdSimplex.vertex v)), 0) = _
    rw [stdSimplex.map_vertex, Manifold.edgeMap]
    split_ifs <;>
      simp [Manifold.SmoothSimplex.unitPath_vertex_zero, Manifold.SmoothSimplex.unitPath_vertex_one]
  have h : edgeCochain a (Manifold.pushChain hk 3 (Manifold.crossOne 2
      (Finsupp.single Manifold.SmoothSimplex.unitPath 1) pointCycle)) =
      a * (k (1, 0) - k (0, 0)) := by
    simp only [edgeCochain, LinearMap.toAddMonoidHom_coe, Manifold.crossOne_single, map_sum,
      map_smul, Manifold.pushChain_single, Finsupp.linearCombination_single, one_smul, mul_one,
      hv]
    simp [Fin.sum_univ_three]
  show ((AddCircle.toCircle ((edgeCochain a _ : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = _
  erw [h]
  rw [AddCircle.toCircle_apply_mk, div_one]

/-- A cylinder that crosses a quarter of a period has phase `i`, not its conjugate. -/
theorem cylinderPhase_quarter
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => p.1) :
    (data (1 / 4)).cylinderPhase hk
      (Finsupp.single (Manifold.SmoothSimplex.const 𝓘(ℝ, ℝ) ℝ 2 0) 1) = Complex.I := by
  erw [cylinderPhase_point]
  rw [Circle.coe_exp, show (((2 * Real.pi * (1 / 4 * (1 - 0)) : ℝ) : ℂ) * Complex.I) =
    (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

/-- A three-simplex of the line that climbs by one has phase `i`. -/
theorem cochainPhase_edge_quarter (σ : Manifold.SmoothSimplex 𝓘(ℝ, ℝ) ℝ 3)
    (h : σ.1 (stdSimplex.vertex 1) - σ.1 (stdSimplex.vertex 0) = 1) :
    (data (1 / 4)).cochainPhase (Finsupp.single σ 1) = Complex.I := by
  show ((AddCircle.toCircle ((edgeCochain (1 / 4) _ : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = _
  simp only [edgeCochain, LinearMap.toAddMonoidHom_coe]
  erw [Finsupp.linearCombination_single]
  rw [h, one_smul, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    show (((2 * Real.pi * (1 / 4 * 1) : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

/-- Every real function is smooth data of a classifying map of the trivial group. -/
theorem mem_connectionMaps (a : ℝ) {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f) :
    (f : (bundle ℝ).E → (data a).bundle.E) ∈ PrincipalBundle.connectionMaps (data a).connection
      (0 : ∀ q : (bundle ℝ).E, TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) :=
  ⟨hf, fun _ _ => rfl,
    fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩

/-- The line of the trivial bundle at the constant simplex. -/
abbrev pointLine (a : ℝ) :=
  (data a).lineAt (0 : ∀ q : (bundle ℝ).E,
    TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) pointCycle

/-- The exponential of the value at the origin lies in the line. -/
theorem exp_mem_lineAt (a : ℝ) :
    (fun F => (Circle.exp (2 * Real.pi * (a * (F.1 (0 : ℝ) : ℝ))) : ℂ)) ∈ pointLine a := by
  intro F₀ F₁ K _ h0 h1 k hk hkK
  erw [cylinderPhase_point a hk]
  have e0 : k (0, (0 : ℝ)) = F₀.1 (0 : ℝ) := (hkK 0 (0 : ℝ)).trans (h0 _)
  have e1 : k (1, (0 : ℝ)) = F₁.1 (0 : ℝ) := (hkK 1 (0 : ℝ)).trans (h1 _)
  erw [e0, e1, ← Circle.coe_mul, ← Circle.exp_add]
  show (Circle.exp (2 * Real.pi * (a * (F₁.1 (0 : ℝ) : ℝ))) : ℂ) = _
  congr 2
  ring

/-- At a quarter the exponential of the value at the origin lies in the line. -/
theorem exp_mem_lineAt_quarter :
    (fun F => (Circle.exp (2 * Real.pi * (1 / 4 * (F.1 (0 : ℝ) : ℝ))) : ℂ)) ∈
      (data (1 / 4)).lineAt (0 : ∀ q : (bundle ℝ).E,
        TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)
        (Finsupp.single (Manifold.SmoothSimplex.const 𝓘(ℝ, ℝ) ℝ 2 0) 1) :=
  exp_mem_lineAt (1 / 4)

/-- A section takes the value `i` times the old one after a quarter of a period. -/
theorem apply_one_of_mem_lineAt {σ : _ → ℂ} (hσ : σ ∈ pointLine (1 / 4)) :
    σ ⟨_, mem_connectionMaps (1 / 4) (f := fun _ => (1 : ℝ)) contMDiff_const⟩ =
      Complex.I * σ ⟨_, mem_connectionMaps (1 / 4) (f := fun _ => (0 : ℝ)) contMDiff_const⟩ := by
  have h := hσ ⟨_, mem_connectionMaps (1 / 4) (f := fun _ => (0 : ℝ)) contMDiff_const⟩
    ⟨_, mem_connectionMaps (1 / 4) (f := fun _ => (1 : ℝ)) contMDiff_const⟩
    (fun z => z.1) ⟨contMDiff_fst, fun _ _ _ => rfl,
      fun _ => ContinuousLinearMap.ext fun _ =>
        Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
    (fun _ => rfl) (fun _ => rfl) (fun p => p.1) contMDiff_fst (fun _ _ => rfl)
  erw [cylinderPhase_quarter] at h
  exact h

/-- The constant function one is no section. -/
theorem one_notMem_lineAt : (fun _ => 1) ∉ pointLine (1 / 4) := fun h => by
  have := apply_one_of_mem_lineAt h
  simp [Complex.ext_iff] at this

/-- The line at the constant simplex is a line. -/
theorem finrank_lineAt (a : ℝ) : Module.finrank ℂ (pointLine a) = 1 := by
  refine finrank_eq_one_iff'.2 ⟨⟨_, exp_mem_lineAt a⟩, fun h => ?_, fun σ => ?_⟩
  · have := congrFun (congrArg Subtype.val h)
      ⟨_, mem_connectionMaps a (f := fun _ => (0 : ℝ)) contMDiff_const⟩
    simp at this
  · refine ⟨σ.1 ⟨_, mem_connectionMaps a (f := fun _ => (0 : ℝ)) contMDiff_const⟩,
      Subtype.ext (funext fun F => ?_)⟩
    have hF : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (F.1 : ℝ → ℝ) := F.2.1
    have hK : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        fun z : ℝ × ℝ => (1 - z.1) * 0 + z.1 * (F.1 z.2 : ℝ) :=
      contMDiff_segment contMDiff_const hF
    have h := σ.2 ⟨_, mem_connectionMaps a (f := fun _ => (0 : ℝ)) contMDiff_const⟩ F
      (fun z : ℝ × ℝ => (1 - z.1) * 0 + z.1 * (F.1 z.2 : ℝ)) ⟨hK, fun _ _ _ => rfl,
        fun _ => ContinuousLinearMap.ext fun _ =>
          Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
      (fun q => by simp) (fun q => by simp) _ hK (fun _ _ => rfl)
    refine ((mul_comm _ _).trans (congrArg (· * _) ?_)).trans h.symm
    refine Eq.trans ?_ (cylinderPhase_point a hK).symm
    simp

/-- The exponential of the value at the origin has norm one. -/
theorem inner_pointLine (a : ℝ)
    (ha : (fun F => (Circle.exp (2 * Real.pi * (a * (F.1 (0 : ℝ) : ℝ))) : ℂ)) ∈ pointLine a) :
    inner ℂ (⟨_, ha⟩ : pointLine a) (⟨_, ha⟩ : pointLine a) = 1 := by
  obtain ⟨F, h⟩ := (exists_inner_lineAt (data a) (0 : ∀ q : (bundle ℝ).E,
    TangentSpace 𝓘(ℝ, ℝ) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit) pointCycle).1
      ⟨_, mem_connectionMaps a (f := fun _ => (0 : ℝ)) contMDiff_const⟩
  refine (h _ _).trans ?_
  show conj (Circle.exp _ : ℂ) * (Circle.exp _ : ℂ) = 1
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

/-- The product with the unit path that crosses a quarter of a period has phase `i`. -/
theorem productPhase_quarter
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => p.1) :
    (data (1 / 4)).productPhase hk (Finsupp.single Manifold.SmoothSimplex.unitPath 1)
      (Finsupp.single (Manifold.SmoothSimplex.const 𝓘(ℝ, ℝ) ℝ 2 0) 1) = Complex.I :=
  cylinderPhase_quarter hk

/-- Along `(t, x) ↦ t + x` the prism over a simplex that climbs has phase `i`: its three
simplices climb by one each on their first edges and count with alternating signs. The simplex
has the vertices `0`, `1`, `1`. -/
theorem productPhase_slope
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => p.1 + p.2) :
    (data (1 / 4)).productPhase hk (Finsupp.single Manifold.SmoothSimplex.unitPath 1)
      (Finsupp.single (Manifold.SmoothSimplex.unitPath.comap (Manifold.edgeMap (0 : Fin 2))) 1) =
        Complex.I := by
  have hv : ∀ (j : Fin 3) (v : Fin 4),
      (((Manifold.SmoothSimplex.unitPath.comap (Manifold.edgeMap j)).prod
        ((Manifold.SmoothSimplex.unitPath.comap (Manifold.edgeMap (0 : Fin 2))).comap
          j.predAbove)).map (f := fun p : ℝ × ℝ => p.1 + p.2) (J := 𝓘(ℝ, ℝ))
          (contMDiff_fst.add contMDiff_snd)).1
          (stdSimplex.vertex v) = (if v ≤ j.castSucc then 0 else 1) +
            (if j.predAbove v ≤ (0 : Fin 2).castSucc then 0 else 1 : ℝ) := by
    intro j v
    show Manifold.SmoothSimplex.unitPath.1 (stdSimplex.map (Manifold.edgeMap j)
      (stdSimplex.vertex v)) + Manifold.SmoothSimplex.unitPath.1
        (stdSimplex.map (Manifold.edgeMap (0 : Fin 2))
          (stdSimplex.map j.predAbove (stdSimplex.vertex v))) = _
    simp only [stdSimplex.map_vertex, Manifold.edgeMap]
    split_ifs <;>
      simp [Manifold.SmoothSimplex.unitPath_vertex_zero, Manifold.SmoothSimplex.unitPath_vertex_one]
  have h : edgeCochain (1 / 4) (Manifold.pushChain
      (f := fun p : ℝ × ℝ => p.1 + p.2) (J := 𝓘(ℝ, ℝ)) (contMDiff_fst.add contMDiff_snd) 3
      (Manifold.crossOne 2 (Finsupp.single Manifold.SmoothSimplex.unitPath 1)
        (Finsupp.single (Manifold.SmoothSimplex.unitPath.comap
          (Manifold.edgeMap (0 : Fin 2))) 1))) = 1 / 4 := by
    simp only [edgeCochain, LinearMap.toAddMonoidHom_coe, Manifold.crossOne_single, map_sum,
      map_smul, Manifold.pushChain_single, Finsupp.linearCombination_single, one_smul, mul_one,
      hv]
    simp [Fin.sum_univ_three, Fin.predAbove]
  show ((AddCircle.toCircle ((edgeCochain (1 / 4) _ : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = _
  erw [h]
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    show (((2 * Real.pi * (1 / 4) : ℝ) : ℂ) * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

/-- The point with the positive orientation. -/
abbrev pointOrientation : Manifold.Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0)) :=
  Manifold.Orientation.ofModel (𝓡 0) (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation

omit [MulAction Unit Unit] in
/-- The point once is a fundamental cycle of the point. -/
theorem nonempty_smoothFundamentalCycle_point :
    Nonempty (Manifold.SmoothFundamentalCycle pointOrientation 0) := by
  refine ⟨⟨Finsupp.single (Manifold.SmoothSimplex.const (𝓡 0) _ 0 0) 1, ?_⟩⟩
  rw [Manifold.toSingularChain_single]
  exact (Manifold.isFundamentalCycle_euclidean_zero_iff _ _).2 rfl

omit [MulAction Unit Unit] in
/-- A fundamental cycle of the point is not zero. -/
theorem chain_smoothFundamentalCycle_point_ne_zero
    (z : Manifold.SmoothFundamentalCycle pointOrientation 0) : z.chain ≠ 0 := by
  intro h
  have h' := z.isFundamentalCycle
  rw [h, map_zero] at h'
  have := (Manifold.isFundamentalCycle_euclidean_zero_iff _ _).1 h'
  exact Finsupp.single_ne_zero.2 one_ne_zero this.symm

/-- The empty surface. -/
abbrev EmptySurface : Type := ↥(⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))

/-- The orientation of the empty surface. -/
def emptyOrientation : Manifold.Orientation (𝓡 2) EmptySurface where
  toFun x := absurd x.2 (Set.notMem_empty _)
  locally_const x := absurd x.2 (Set.notMem_empty _)

omit [MulAction Unit Unit] in
/-- Every chain on the empty surface is zero. -/
theorem emptyChain_eq_zero {k : ℕ} (c : Manifold.SmoothSimplex (𝓡 2) EmptySurface k →₀ ℤ) :
    c = 0 :=
  Finsupp.ext fun σ => absurd (σ.1 (stdSimplex.vertex 0)).2 (Set.notMem_empty _)

/-- The empty chain is a fundamental cycle of the empty surface. -/
def emptyCycle : Manifold.SmoothFundamentalCycle emptyOrientation 2 where
  chain := 0
  isFundamentalCycle := ⟨by simp, by simp,
    fun x => absurd x.2 (Set.notMem_empty _)⟩

/-- The line of the empty surface. -/
abbrev emptyLine :=
  (data (1 / 4)).line emptyOrientation (0 : ∀ q : (bundle EmptySurface).E,
    TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)

/-- The constant one is a section over the empty surface. -/
theorem one_mem_emptyLine : (fun _ _ => 1) ∈ emptyLine := by
  refine ⟨fun y F₀ F₁ K _ _ _ k hk _ => ?_, fun F y y' w _ f hf _ => ?_⟩
  · show (1 : ℂ) = _
    rw [emptyChain_eq_zero y.chain]
    simp [UniversalData.cylinderPhase, UniversalData.productPhase, cochainPhase_zero]
  · show (1 : ℂ) = _
    rw [emptyChain_eq_zero w, map_zero, cochainPhase_zero, one_mul]

/-- The empty surface has one classifying map. -/
theorem emptyMaps_subsingleton (F F' : PrincipalBundle.connectionMaps (data (1 / 4)).connection
    (0 : ∀ q : (bundle EmptySurface).E, TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)) :
    F = F' :=
  Subtype.ext (funext fun x => absurd (x : EmptySurface).2 (Set.notMem_empty _))

omit [MulAction Unit Unit] in
/-- The empty surface has one fundamental cycle. -/
theorem emptyCycle_unique (y : Manifold.SmoothFundamentalCycle emptyOrientation 2) :
    y = emptyCycle := by
  obtain ⟨c, hc⟩ := y
  obtain rfl := emptyChain_eq_zero c
  rfl

/-- The classifying map of the empty surface. -/
theorem nonempty_emptyMaps :
    (PrincipalBundle.connectionMaps (data (1 / 4)).connection
      (0 : ∀ q : (bundle EmptySurface).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)).Nonempty :=
  ⟨fun _ => (0 : ℝ), contMDiff_const, fun _ _ => rfl,
    fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩

/-- The line of the empty surface is one-dimensional. -/
theorem finrank_line_empty : Module.finrank ℂ emptyLine = 1 := by
  obtain ⟨F₀, hF₀⟩ := nonempty_emptyMaps
  refine finrank_eq_one_iff'.2 ⟨⟨_, one_mem_emptyLine⟩, fun h => ?_, fun σ => ?_⟩
  · exact one_ne_zero (congrFun (congrFun (congrArg Subtype.val h) ⟨F₀, hF₀⟩) emptyCycle)
  · refine ⟨σ.1 ⟨F₀, hF₀⟩ emptyCycle, Subtype.ext (funext fun F => funext fun y => ?_)⟩
    rw [emptyMaps_subsingleton F ⟨F₀, hF₀⟩, emptyCycle_unique y]
    exact mul_one _

/-- On the empty surface the constant one has norm one. -/
theorem inner_line_empty (h1 : (fun _ _ => 1) ∈ emptyLine) :
    inner ℂ (⟨_, h1⟩ : emptyLine) (⟨_, h1⟩ : emptyLine) = 1 := by
  obtain ⟨F₀, hF₀⟩ := nonempty_emptyMaps
  obtain ⟨F, y, h⟩ := (exists_inner_line (data (1 / 4)) emptyOrientation
    (0 : ∀ q : (bundle EmptySurface).E, TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)).1
      ⟨⟨F₀, hF₀⟩, emptyCycle⟩
  refine (h _ _).trans ?_
  show conj (1 : ℂ) * 1 = 1
  simp

/-- The identity is the map of lines of the identity, and minus the identity is not. -/
theorem isPushforward_id :
    (data (1 / 4)).IsPushforward (o := emptyOrientation) (o' := emptyOrientation)
      (A := (0 : ∀ q : (bundle EmptySurface).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit))
      (A' := (0 : ∀ q : (bundle EmptySurface).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit))
      id (Diffeomorph.refl (𝓡 2) EmptySurface ∞) LinearMap.id ∧
    ¬ (data (1 / 4)).IsPushforward (o := emptyOrientation) (o' := emptyOrientation)
      (A := (0 : ∀ q : (bundle EmptySurface).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit))
      (A' := (0 : ∀ q : (bundle EmptySurface).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit))
      id (Diffeomorph.refl (𝓡 2) EmptySurface ∞) (-LinearMap.id) := by
  refine ⟨⟨⟨contMDiff_id, fun _ _ => rfl, fun q => absurd (q : EmptySurface).2
      (Set.notMem_empty _)⟩, fun _ => rfl, fun x => absurd x.2 (Set.notMem_empty _),
    fun s F F' y y' _ _ => ?_⟩, fun h => ?_⟩
  · rw [emptyMaps_subsingleton F' F, emptyCycle_unique y', emptyCycle_unique y]
    rfl
  · obtain ⟨F₀, hF₀⟩ := nonempty_emptyMaps
    have := h.2.2.2 ⟨_, one_mem_emptyLine⟩ ⟨F₀, hF₀⟩ ⟨F₀, hF₀⟩ emptyCycle emptyCycle rfl
      (emptyChain_eq_zero _)
    norm_num at this

section Sphere

/-- Cycles that differ by the boundary of a simplex over which a classifying map climbs by two
give a section opposite values, with the cochain a quarter. -/
theorem apply_neg_of_half_period
    (σ : ↥((data (1 / 4)).line (Manifold.sphereOrientation 2)
      (0 : ∀ q : (bundle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)))
    (F : PrincipalBundle.connectionMaps (data (1 / 4)).connection
      (0 : ∀ q : (bundle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit))
    (y y' : Manifold.SmoothFundamentalCycle (Manifold.sphereOrientation 2) 2)
    (τ : Manifold.SmoothSimplex (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3)
    (hτ : y'.chain = y.chain + Manifold.chainBoundary 2 (Finsupp.single τ 1))
    (hF : (F.1 (τ.1 (stdSimplex.vertex 1)) : ℝ) - (F.1 (τ.1 (stdSimplex.vertex 0)) : ℝ) = 2) :
    σ.1 F y' = - σ.1 F y := by
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (F.1 q : ℝ)) := F.2.1
  have h := σ.2.2 F y y' (Finsupp.single τ 1) (by rw [hτ, add_sub_cancel_left]) _ hf
    (fun _ => rfl)
  rw [h]
  have hp : (data (1 / 4)).cochainPhase (Manifold.pushChain hf 3 (Finsupp.single τ 1)) = -1 := by
    show ((AddCircle.toCircle ((edgeCochain (1 / 4) _ : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ) = _
    simp only [edgeCochain, LinearMap.toAddMonoidHom_coe, Manifold.pushChain_single]
    erw [Finsupp.linearCombination_single]
    rw [one_smul, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
    show Complex.exp ((2 * Real.pi * (1 / 4 * ((F.1 (τ.1 (stdSimplex.vertex 1)) : ℝ) -
      (F.1 (τ.1 (stdSimplex.vertex 0)) : ℝ))) : ℝ) * Complex.I) = _
    rw [hF, show (((2 * Real.pi * (1 / 4 * 2) : ℝ) : ℂ) * Complex.I) = (Real.pi : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_mul_I
  rw [hp, neg_one_mul]

/-- A section over the sphere is determined by its values at a constant classifying map. -/
theorem eq_zero_of_apply_const_eq_zero
    (σ : ↥((data (1 / 4)).line (Manifold.sphereOrientation 2)
      (0 : ∀ q : (bundle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)))
    (F₀ : PrincipalBundle.connectionMaps (data (1 / 4)).connection
      (0 : ∀ q : (bundle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit))
    (hF₀ : ∀ q, (F₀.1 q : ℝ) = 0) (h₀ : ∀ y, σ.1 F₀ y = 0) : σ = 0 := by
  refine Subtype.ext (funext fun F => funext fun y => ?_)
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (F.1 q : ℝ)) := F.2.1
  have hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      fun z : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (1 - z.1) * 0 + z.1 * (F.1 z.2 : ℝ) :=
    contMDiff_segment contMDiff_const hF
  have h : σ.1 F y = _ * σ.1 F₀ y := σ.2.1 y F₀ F
    (fun z : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (1 - z.1) * 0 + z.1 * (F.1 z.2 : ℝ))
    ⟨hK, fun _ _ _ => rfl, fun _ => ContinuousLinearMap.ext fun _ =>
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
    (fun q => by simp [hF₀]) (fun q => by simp) _ hK (fun _ _ => rfl)
  rw [h, h₀ y, mul_zero]
  rfl

/-- The sphere has a section with the value one at any given classifying map and cycle, and such
cycles exist. -/
theorem exists_section_sphere :
    Nonempty (Manifold.SmoothFundamentalCycle (Manifold.sphereOrientation 2) 2) ∧
    ∀ (F : PrincipalBundle.connectionMaps (data (1 / 4)).connection
      (0 : ∀ q : (bundle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).E,
        TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit))
      (y : Manifold.SmoothFundamentalCycle (Manifold.sphereOrientation 2) 2),
      ∃ σ : ↥((data (1 / 4)).line (Manifold.sphereOrientation 2)
        (0 : ∀ q : (bundle (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).E,
          TangentSpace (𝓡 2) q →L[ℝ] GroupLieAlgebra (𝓡 0) Unit)),
        σ.1 F y ≠ 0 := by
  obtain ⟨c, hc⟩ := Manifold.exists_smooth_fundamentalCycle_sphere_two
  refine ⟨⟨⟨c, hc⟩⟩, fun F y => ⟨⟨fun G z => (Circle.exp (2 * Real.pi * (1 / 4 * vertexSum
    (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (G.1 q : ℝ)) z.chain)) : ℂ),
    fun z F₀ F₁ K _ h0 h1 k hk hkK => ?_, fun G z z' w hw f hf hfG => ?_⟩, ?_⟩⟩
  · show (Circle.exp _ : ℂ) = ((AddCircle.toCircle ((edgeCochain (1 / 4) _ : ℝ) :
      AddCircle (1 : ℝ)) : Circle) : ℂ) * (Circle.exp _ : ℂ)
    erw [edgeCochain_cylinder (1 / 4) hk z.chain]
    rw [AddCircle.toCircle_apply_mk, div_one, ← Circle.coe_mul, ← Circle.exp_add,
      show (fun q => k (0, q)) = fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (F₀.1 q : ℝ) from funext fun q => (hkK 0 q).trans (h0 q),
      show (fun q => k (1, q)) = fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (F₁.1 q : ℝ) from funext fun q => (hkK 1 q).trans (h1 q)]
    congr 2
    ring
  · show (Circle.exp _ : ℂ) = ((AddCircle.toCircle ((edgeCochain (1 / 4) _ : ℝ) :
      AddCircle (1 : ℝ)) : Circle) : ℂ) * (Circle.exp _ : ℂ)
    erw [edgeCochain_eq]
    rw [Manifold.chainBoundary_pushChain hf 2, hw, AddCircle.toCircle_apply_mk, div_one,
      vertexSum_pushChain, ← Circle.coe_mul, ← Circle.exp_add, map_sub]
    obtain rfl : f = fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (G.1 q : ℝ) :=
      funext hfG
    congr 2
    simp only [Function.comp_def, id]
    ring
  · exact Circle.coe_ne_zero _

end Sphere

end

end ChernSimons.LineSanity

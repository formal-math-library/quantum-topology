/-
Tests for bundles by transition functions, their connections, flatness and cohomology.
-/
import Canon.Gauge.MatrixBundle
import Canon.Gauge.GaugeEquivalence
import Canon.Gauge.Connection.Sanity
import Canon.Gauge.GaugeEquivalence.Sanity
import Canon.Gauge.TwistedCohomology.Sanity
import Canon.Lemmas.Gauge.MatrixBundle.FlatCircleOne
import Canon.Topology.FiberBundle.Principal
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Gauge.MatrixBundle`

The product bundle gives back the connections on the trivial bundle (`Gauge.Connection`) with their
curvature, flatness and twisted cohomology; on the three-torus `h¹ = 9` for the trivial
`SU(2)`-connection and on the line `H¹` vanishes.  The bundle with two equal charts compared by a
map `g` has as connections exactly the pairs `A`, `g · A` of connections on the trivial bundle, and
as adjoint forms the pairs `η`, `g⁻¹ η g`.  The transition functions are smooth and glue to a
principal bundle with continuous right action.  The Möbius double cover of the circle is a bundle
that is not trivial, and carries a flat connection.  A connection is given by its forms on the
members of the cover, which have to be smooth there only.  On overlaps the local curvatures are
conjugate by the transition functions.  For a flat connection the forms with values in the adjoint
bundle are a complex, whose cohomology is the twisted one; the flat `SU(2)`-bundles over the circle
have the cohomology that their holonomies give.
-/

noncomputable section

universe uM

namespace Gauge.MatrixBundleSanity

open Set Bundle MulOpposite
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type uM) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (G : Submonoid 𝔸)

/-! ### The product bundle -/

/-- The product bundle: one member of the cover and the transition function `1`. -/
def product : MatrixBundle.{0} I M G where
  ι := PUnit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  exists_mem _ := ⟨PUnit.unit, trivial⟩
  transition _ _ _ := 1
  contMDiffOn_transition _ _ := contMDiffOn_const
  transition_mem _ _ _ _ := G.one_mem
  transition_self _ _ _ := rfl
  transition_mul _ _ _ _ _ := one_mul 1

variable {I M G}

/-- A connection on the trivial bundle is a connection on the product bundle. -/
def ofForm (A : Gauge.Connection I M G) : (product I M G).Connection where
  form _ := A.toFun
  smoothOn _ x₀ := (A.smooth' x₀).mono inter_subset_left
  mem_lieAlgebra _ x _ v := A.mem_lieAlgebra' x v
  form_eq_zero _ _ h := (h trivial).elim
  compatible _ _ x _ v := by
    simp only [product, mfderiv_const, one_mul, mul_one]
    exact (add_zero _).symm

/-- A connection on the product bundle is a connection on the trivial bundle. -/
def toForm (A : (product I M G).Connection) : Gauge.Connection I M G where
  toFun := A.form PUnit.unit
  smooth' x₀ := (A.smoothOn PUnit.unit x₀).mono fun _ hz => ⟨hz, trivial⟩
  mem_lieAlgebra' x v := A.mem_lieAlgebra PUnit.unit x trivial v

/-- The connections on the product bundle are the connections on the trivial bundle. -/
theorem exists_equiv_connection :
    ∃ e : (product I M G).Connection ≃ Gauge.Connection I M G,
      ∀ A, (e A).toFun = A.form PUnit.unit :=
  ⟨⟨toForm, ofForm, fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩

/-- On the product bundle the curvature is that of the connection on the trivial bundle. -/
theorem curvature_ofForm (A : Gauge.Connection I M G) :
    (ofForm A).curvature PUnit.unit = A.curvature :=
  rfl

/-- On the product bundle flatness is flatness of the connection on the trivial bundle. -/
theorem isFlat_ofForm_iff (A : Gauge.Connection I M G) : (ofForm A).IsFlat ↔ A.IsFlat :=
  ⟨fun h x => h PUnit.unit x trivial, fun h _ x _ => h x⟩

/-- The trivial connection of the product bundle is flat. -/
theorem isFlat_trivial : (ofForm (Gauge.Connection.trivial I M G)).IsFlat :=
  (isFlat_ofForm_iff _).2 ConnectionSanity.isFlat_trivial

/-- On the three-torus the `SU(2)`-connection `J dx₀ + K dx₁` of the product bundle is not flat. -/
theorem exists_not_isFlat :
    ∃ A : (product (𝓡 3) (Manifold.FlatTorus 3)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ)).Connection, ¬ A.IsFlat := by
  obtain ⟨A, -, hA⟩ := ConnectionSanity.exists_connection_flatTorus_not_isFlat
  exact ⟨ofForm A, fun h => hA ((isFlat_ofForm_iff A).1 h)⟩

/-- On the product bundle of the line no connection takes the value `1` on the unit vector. -/
theorem not_exists_apply_eq_one :
    ¬ ∃ A : (product 𝓘(ℝ, ℝ) ℝ (Matrix.specialUnitaryGroup (Fin 2) ℂ)).Connection,
      A.form PUnit.unit 0 ![1] = 1 :=
  fun ⟨A, hA⟩ => ConnectionSanity.not_exists_connection_apply_eq_one ⟨toForm A, hA⟩

/-- The forms with values in the adjoint bundle of the product bundle are the forms with values
in the Lie algebra. -/
def formsEquiv (k : ℕ) : (product I M G).adjointForms k ≃ₗ[ℝ] lieAlgebraForms I M G k where
  toFun η := ⟨η.1 PUnit.unit, fun x₀ => (η.2.1 PUnit.unit x₀).mono fun _ hz => ⟨hz, trivial⟩,
    η.2.2.1 PUnit.unit⟩
  invFun η := ⟨fun _ => η.1, fun _ x₀ => (η.2.1 x₀).mono inter_subset_left, fun _ => η.2.2,
    fun _ _ h => (h trivial).elim, fun _ _ _ _ _ => ((one_mul _).trans (one_mul _)).symm.trans
      (by simp [product])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- On the product bundle `d_A` is that of the connection on the trivial bundle. -/
theorem covariantExtDeriv_ofForm (A : Gauge.Connection I M G) {k : ℕ}
    (η : PUnit → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] 𝔸) :
    (ofForm A).covariantExtDeriv η PUnit.unit = A.covariantExtDeriv (η PUnit.unit) := by
  funext x
  exact if_pos trivial

/-- The cohomology of degree one of the product bundle vanishes exactly when that of the
connection on the trivial bundle does. -/
theorem subsingleton_one_ofForm_iff (A : Gauge.Connection I M G) :
    Subsingleton ((ofForm A).twistedCohomology 1) ↔ Subsingleton (A.twistedCohomology 1) := by
  rw [A.subsingleton_twistedCohomology_succ_iff]
  constructor
  · intro h η hη hd
    have hk : (formsEquiv 1).symm ⟨η, hη⟩ ∈
        LinearMap.ker ((ofForm A).covariantExtDerivLinear 1) := by
      refine LinearMap.mem_ker.2 (funext fun i => ?_)
      exact (covariantExtDeriv_ofForm A _).trans hd
    obtain ⟨ζ, hζ⟩ := (Submodule.Quotient.eq _).1
      (h.elim (Submodule.Quotient.mk ⟨_, hk⟩) (Submodule.Quotient.mk 0))
    refine ⟨(formsEquiv 0 ζ).1, (formsEquiv 0 ζ).2, ?_⟩
    have h1 := congrFun hζ PUnit.unit
    exact ((covariantExtDeriv_ofForm A ζ.1).symm.trans h1).trans (sub_zero η)
  · intro h
    refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on with
    | _ a =>
    induction b using Submodule.Quotient.induction_on with
    | _ b =>
    refine (Submodule.Quotient.eq _).2 ?_
    obtain ⟨ζ, hζ, hd⟩ := h (formsEquiv 1 (a - b).1).1 (formsEquiv 1 (a - b).1).2
      ((covariantExtDeriv_ofForm A _).symm.trans (congrFun (LinearMap.mem_ker.1 (a - b).2) _))
    exact ⟨(formsEquiv 0).symm ⟨ζ, hζ⟩,
      funext fun _ => (covariantExtDeriv_ofForm A _).trans hd⟩

/-- For the trivial `SU(2)`-connection of the product bundle over the line `H¹ = 0`. -/
theorem subsingleton_one_line :
    Subsingleton ((ofForm (Gauge.Connection.trivial 𝓘(ℝ, ℝ) ℝ
      (Matrix.specialUnitaryGroup (Fin 2) ℂ))).twistedCohomology 1) :=
  (subsingleton_one_ofForm_iff _).2 TwistedCohomologySanity.subsingleton_one_trivial_su2_line

/-- For the trivial `SU(2)`-connection of the product bundle over the three-torus `H¹ ≠ 0`: this
flat connection is degenerate. -/
theorem not_subsingleton_one_flatTorus :
    ¬ Subsingleton ((ofForm (Gauge.Connection.trivial (𝓡 3) (Manifold.FlatTorus 3)
      (Matrix.specialUnitaryGroup (Fin 2) ℂ))).twistedCohomology 1) := fun h => by
  have h1 := (subsingleton_one_ofForm_iff _).1 h
  have h2 := TwistedCohomologySanity.finrank_one_trivial_su2_flatTorus_three
  rw [Module.finrank_zero_of_subsingleton] at h2
  omega

/-! ### Two charts compared by a map -/

variable [CompleteSpace 𝔸]

/-- The bundle with two members of the cover, both equal to `M`, the second local section being
the first times `g`. -/
def regauge (g : GaugeTransformation I M G) : MatrixBundle.{0} I M G where
  ι := Bool
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  exists_mem _ := ⟨false, trivial⟩
  transition i j x := match i, j with
    | false, true => g x
    | true, false => Ring.inverse (g x)
    | _, _ => 1
  contMDiffOn_transition i j := by
    cases i <;> cases j
    · exact contMDiffOn_const
    · exact g.smooth'.contMDiffOn
    · intro x _
      obtain ⟨u, hu⟩ := g.isUnit' x
      have hinv : ContDiffAt ℝ ∞ Ring.inverse (g.toFun x) := hu ▸ contDiffAt_ringInverse ℝ u
      exact (hinv.contMDiffAt.comp x (g.smooth' x)).contMDiffWithinAt
    · exact contMDiffOn_const
  transition_mem i j x _ := by
    cases i <;> cases j
    · exact G.one_mem
    · exact g.mem' x
    · exact g.inverse_mem' x
    · exact G.one_mem
  transition_self i x _ := by cases i <;> rfl
  transition_mul i j k x _ := by
    have h1 := Ring.mul_inverse_cancel _ (g.isUnit' x)
    have h2 := Ring.inverse_mul_cancel _ (g.isUnit' x)
    cases i <;> cases j <;> cases k <;> simp [h1, h2]

/-- The two local forms of a connection of `regauge g`, as connections on the trivial bundle. -/
def component {g : GaugeTransformation I M G} (B : (regauge g).Connection) (i : Bool) :
    Gauge.Connection I M G where
  toFun := B.form i
  smooth' x₀ := (B.smoothOn i x₀).mono fun _ hz => ⟨hz, trivial⟩
  mem_lieAlgebra' x v := B.mem_lieAlgebra i x trivial v

/-- The transition function `g` from the first chart to the second acts on connection forms as
the gauge transformation `g`: `A₂ = g⁻¹ A₁ g + g⁻¹ dg`. -/
theorem carries_component {g : GaugeTransformation I M G} (B : (regauge g).Connection) :
    g.Carries (component B false) (component B true) :=
  fun x v => B.compatible false true x ⟨trivial, trivial⟩ v

/-- In particular the two forms are gauge equivalent. -/
theorem gaugeEquivalent_component {g : GaugeTransformation I M G} (B : (regauge g).Connection) :
    GaugeEquivalent (component B false) (component B true) :=
  ⟨g, carries_component B⟩

/-- A connection of `regauge g` with first form zero has second form `g⁻¹ dg`. -/
theorem form_true_of_false_eq_zero {g : GaugeTransformation I M G} (B : (regauge g).Connection)
    (h : B.form false = 0) (x : M) (v : TangentSpace I x) :
    B.form true x ![v] =
      Ring.inverse (g x) * NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) := by
  refine (carries_component B x v).trans ?_
  rw [show (component B false) x ![v] = 0 from congrArg (fun η => η x ![v]) h]
  simp

/-- Conversely, if `g` carries `A` to `A'`, then `A`, `A'` are the local forms of a connection on
`regauge g`, which is flat exactly when both are. -/
theorem exists_connection_regauge {g : GaugeTransformation I M G} {A A' : Gauge.Connection I M G}
    (h : g.Carries A A') :
    ∃ B : (regauge g).Connection, B.form false = A.toFun ∧ B.form true = A'.toFun ∧
      (B.IsFlat ↔ A.IsFlat ∧ A'.IsFlat) := by
  have hb : ∀ (x : M) (v : TangentSpace I x), A x ![v] =
      g x * A' x ![v] * Ring.inverse (g x) +
        g x * NormedSpace.fromTangentSpace (Ring.inverse (g x))
          (mfderiv I 𝓘(ℝ, 𝔸) (fun y => Ring.inverse (g y)) x v) := by
    intro x v
    obtain ⟨u, hu⟩ := g.isUnit' x
    have hinv : HasFDerivAt Ring.inverse
        (-ContinuousLinearMap.mulLeftRight ℝ 𝔸 ↑u⁻¹ ↑u⁻¹) (g x) :=
      hu ▸ hasFDerivAt_ringInverse u
    have hg := ((g.smooth' x).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)).hasMFDerivAt
    have hd : NormedSpace.fromTangentSpace (Ring.inverse (g x))
        (mfderiv I 𝓘(ℝ, 𝔸) (fun y => Ring.inverse (g y)) x v) =
        -(↑u⁻¹ * NormedSpace.fromTangentSpace (g x) (mfderiv I 𝓘(ℝ, 𝔸) g x v) * ↑u⁻¹) :=
      congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L v)
        (hinv.hasMFDerivAt.comp x hg).mfderiv
    rw [hd, h x v, show g x = (u : 𝔸) from hu.symm, Ring.inverse_unit]
    simp only [mul_add, add_mul, mul_neg, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv,
      mul_one]
    abel
  have hself : ∀ (A₀ : Gauge.Connection I M G) (x : M) (v : TangentSpace I x),
      A₀ x ![v] = 1 * A₀ x ![v] * 1 +
        1 * NormedSpace.fromTangentSpace (1 : 𝔸)
          (mfderiv I 𝓘(ℝ, 𝔸) (fun _ => (1 : 𝔸)) x v) := fun A₀ x v => by
    simp only [mfderiv_const, one_mul, mul_one]
    exact (add_zero _).symm
  refine ⟨{ form := fun i => match i with
                    | false => A.toFun
                    | true => A'.toFun
            smoothOn := fun i x₀ => by
              cases i
              · exact (A.smooth' x₀).mono inter_subset_left
              · exact (A'.smooth' x₀).mono inter_subset_left
            mem_lieAlgebra := fun i x _ v => by
              cases i
              · exact A.mem_lieAlgebra' x v
              · exact A'.mem_lieAlgebra' x v
            form_eq_zero := fun _ _ hx => (hx trivial).elim
            compatible := fun i j x _ v => by
              cases i <;> cases j
              · exact hself A x v
              · exact h x v
              · exact hb x v
              · exact hself A' x v }, rfl, rfl, ?_⟩
  exact ⟨fun hf => ⟨fun x => hf false x trivial, fun x => hf true x trivial⟩,
    fun hf i x _ => by cases i; exacts [hf.1 x, hf.2 x]⟩

/-- The adjoint forms of `regauge g` are the pairs `η`, `g⁻¹ η g`. -/
theorem adjointForms_true {g : GaugeTransformation I M G} {k : ℕ}
    (η : (regauge g).adjointForms k) (x : M) (v : Fin k → TangentSpace I x) :
    η.1 true x v = Ring.inverse (g x) * η.1 false x v * g x :=
  η.2.2.2.2 false true x ⟨trivial, trivial⟩ v

/-! ### The glued principal bundle -/

omit [CompleteSpace 𝔸] in
open scoped Classical in
/-- The coordinate changes of the fibre bundle glued by the transition functions. -/
def core (P : MatrixBundle I M G) : FiberBundleCore P.ι M G where
  baseSet := P.baseSet
  isOpen_baseSet := P.isOpen_baseSet
  indexAt x := (P.exists_mem x).choose
  mem_baseSet_at x := (P.exists_mem x).choose_spec
  coordChange i j x h :=
    (if hx : x ∈ P.baseSet j ∩ P.baseSet i then ⟨_, P.transition_mem j i x hx⟩ else 1) * h
  coordChange_self i x hx v := by
    rw [dif_pos ⟨hx, hx⟩]
    exact Subtype.ext ((congrArg (· * v.1) (P.transition_self i x hx)).trans (one_mul _))
  continuousOn_coordChange i j := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine (ContinuousOn.mul ((P.contMDiffOn_transition j i).continuousOn.comp
      continuous_fst.continuousOn fun p hp => ⟨hp.1.2, hp.1.1⟩)
      (continuous_subtype_val.comp continuous_snd).continuousOn).congr fun p hp => ?_
    rw [Function.comp_apply, dif_pos ⟨hp.1.2, hp.1.1⟩]
    rfl
  coordChange_comp i j k x hx v := by
    rw [dif_pos ⟨hx.2, hx.1.2⟩, dif_pos ⟨hx.1.2, hx.1.1⟩, dif_pos ⟨hx.2, hx.1.1⟩, ← mul_assoc]
    exact congrArg (· * v) (Subtype.ext (P.transition_mul k j i x ⟨⟨hx.2, hx.1.2⟩, hx.1.1⟩))

omit [CompleteSpace 𝔸] in
/-- The coordinate changes commute with multiplication on the right: the glued bundle is a bundle
with structure group acting by left translations, that is, a principal bundle. -/
theorem coordChange_mul_right (P : MatrixBundle I M G) (i j : P.ι) (x : M) (h a : G) :
    (core P).coordChange i j x (h * a) = (core P).coordChange i j x h * a :=
  (mul_assoc _ _ _).symm

omit [CompleteSpace 𝔸] in
open scoped Classical in
/-- The transition functions glue to a principal bundle in the sense of `PrincipalBundle`: for a
subgroup `G` there is one with, over each member of the cover, an equivariant trivialisation,
any two of which differ by left multiplication with the transition function. -/
theorem exists_principalBundle {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (e : K ≃* G) (he : Continuous e) (he' : Continuous e.symm) (P : MatrixBundle I M G) :
    ∃ (B : PrincipalBundle.{uM} K M) (t : P.ι → Trivialization K B.proj),
      (∀ i, (t i).baseSet = P.baseSet i ∧
        ∀ p ∈ (t i).source, ∀ a : K, ((t i) (op a • p)).2 = ((t i) p).2 * a) ∧
      ∀ i j, ∀ p ∈ (t i).source, p ∈ (t j).source →
        (e ((t i) p).2 : 𝔸) = P.transition i j (B.proj p) * (e ((t j) p).2 : 𝔸) := by
  let Z := core P
  let C : FiberBundleCore P.ι M K :=
    { baseSet := Z.baseSet
      isOpen_baseSet := Z.isOpen_baseSet
      indexAt := Z.indexAt
      mem_baseSet_at := Z.mem_baseSet_at
      coordChange := fun i j x h => e.symm (Z.coordChange i j x (e h))
      coordChange_self := fun i x hx v => by rw [Z.coordChange_self i x hx, e.symm_apply_apply]
      continuousOn_coordChange := fun i j => he'.comp_continuousOn
        ((Z.continuousOn_coordChange i j).comp
          (continuous_fst.prodMk (he.comp continuous_snd)).continuousOn fun p hp => ⟨hp.1, trivial⟩)
      coordChange_comp := fun i j k x hx v => by
        rw [e.apply_symm_apply, Z.coordChange_comp i j k x hx] }
  have hmul : ∀ (i j : P.ι) (x : M) (h a : K),
      C.coordChange i j x (h * a) = C.coordChange i j x h * a := fun i j x h a => by
    show e.symm (Z.coordChange i j x (e (h * a))) = e.symm (Z.coordChange i j x (e h)) * a
    rw [map_mul, coordChange_mul_right, map_mul, e.symm_apply_apply]
  let act : MulAction Kᵐᵒᵖ C.TotalSpace :=
    { smul := fun a p => ⟨p.1, (show K from p.2) * a.unop⟩
      one_smul := fun p => congrArg (Bundle.TotalSpace.mk p.1) (mul_one (show K from p.2))
      mul_smul := fun a b p =>
        congrArg (Bundle.TotalSpace.mk p.1) (mul_assoc (show K from p.2) b.unop a.unop).symm }
  have hsnd : ∀ (i : P.ι) (a : Kᵐᵒᵖ) (p : C.TotalSpace),
      (C.localTriv i (a • p)).2 = (C.localTriv i p).2 * a.unop := fun i a p =>
    hmul (C.indexAt p.1) i p.1 (show K from p.2) a.unop
  have : ContinuousSMul Kᵐᵒᵖ C.TotalSpace := ⟨by
    refine continuous_iff_continuousAt.2 fun q => ?_
    set t := C.localTrivAt q.2.1
    refine t.continuousAt_of_comp_left ?_ (C.mem_baseSet_at q.2.1) ?_
    · exact (C.continuous_proj.comp continuous_snd).continuousAt
    · have hq : q.2 ∈ t.source := C.mem_baseSet_at q.2.1
      have h2 : ContinuousAt (fun r : Kᵐᵒᵖ × C.TotalSpace => t r.2) q :=
        (t.continuousAt hq).comp continuousAt_snd
      exact (h2.fst.prodMk (h2.snd.mul
        (MulOpposite.continuous_unop.continuousAt.comp continuousAt_fst))).congr
        (Filter.Eventually.of_forall fun r => Prod.ext rfl (hsnd _ r.1 r.2).symm)⟩
  refine ⟨{ E := C.TotalSpace, proj := C.proj, proj_smul := fun _ _ => rfl
            exists_trivialization := fun b =>
              ⟨C.localTrivAt b, C.mem_baseSet_at b, fun p _ a => hsnd _ (op a) p⟩ },
    C.localTriv, fun i => ⟨rfl, fun p _ a => hsnd i (op a) p⟩, fun i j p hi hj => ?_⟩
  have hxi : p.1 ∈ P.baseSet i := hi
  have hxj : p.1 ∈ P.baseSet j := hj
  have hc := C.coordChange_comp (C.indexAt p.1) j i p.1
    ⟨⟨C.mem_baseSet_at p.1, hxj⟩, hxi⟩ p.2
  show (e (C.coordChange (C.indexAt p.1) i p.1 p.2) : 𝔸) =
    P.transition i j p.1 * (e (C.coordChange (C.indexAt p.1) j p.1 p.2) : 𝔸)
  rw [← hc]
  show ((e (e.symm (Z.coordChange j i p.1 _)) : G) : 𝔸) = _
  rw [e.apply_symm_apply]
  show (((if hx : p.1 ∈ P.baseSet i ∩ P.baseSet j then
    (⟨_, P.transition_mem i j p.1 hx⟩ : G) else 1) * _ : G) : 𝔸) = _
  rw [dif_pos ⟨hxi, hxj⟩]
  rfl

omit [CompleteSpace 𝔸] in
/-- An `SU(2)`-bundle given by transition functions glues to a principal `SU(2)`-bundle. -/
theorem exists_principalBundle_su2
    (P : MatrixBundle I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    [IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin 2) ℂ)] :
    ∃ (B : PrincipalBundle.{uM} (Matrix.specialUnitaryGroup (Fin 2) ℂ) M)
      (t : P.ι → Trivialization (Matrix.specialUnitaryGroup (Fin 2) ℂ) B.proj),
      ∀ i, (t i).baseSet = P.baseSet i := by
  obtain ⟨B, t, h, -⟩ := exists_principalBundle
    (MulEquiv.refl (Matrix.specialUnitaryGroup (Fin 2) ℂ)) continuous_id continuous_id P
  exact ⟨B, t, fun i => (h i).1⟩

omit [CompleteSpace 𝔸] in
/-- No bundle over the line has a connection with the local form `|t| dt`, which is not smooth. -/
theorem not_exists_form_abs (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (i : P.ι)
    (hi : P.baseSet i = univ) :
    ¬ ∃ A : P.Connection, ∀ t : ℝ, A.form i t ![(1 : ℝ)] = |t| := by
  rintro ⟨A, hA⟩
  exact ConnectionSanity.not_exists_connection_abs ⟨⟨A.form i,
    fun x₀ => (A.smoothOn i x₀).mono fun z hz => ⟨hz, by simp [hi]⟩,
    fun x v => A.mem_lieAlgebra i x (hi ▸ trivial) v⟩, hA⟩

omit [CompleteSpace 𝔸] in
/-- The transition functions are smooth: on the line two global sections do not differ by `exp |t|`,
nor by `exp (t |t|)`, which is differentiable only once. -/
theorem transition_ne_exp_abs (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (i j : P.ι)
    (hi : P.baseSet i = univ) (hj : P.baseSet j = univ) :
    (P.transition i j ≠ fun t => Real.exp |t|) ∧
      P.transition i j ≠ fun t => Real.exp (t * |t|) := by
  have key (f : ℝ → ℝ) (h : P.transition i j = fun t => Real.exp (f t)) : ContDiff ℝ 2 f := by
    have h1 := P.contMDiffOn_transition i j
    rw [hi, hj, univ_inter, contMDiffOn_univ, contMDiff_iff_contDiff, h] at h1
    have h2 : ContDiff ℝ 2 fun t => Real.exp (f t) := contDiff_infty.1 h1 2
    have h3 : ContDiff ℝ 2 fun t => Real.log (Real.exp (f t)) :=
      h2.log fun t => (Real.exp_pos _).ne'
    simpa only [Real.log_exp] using h3
  refine ⟨fun h => not_differentiableAt_abs_zero ((key _ h).differentiable (by simp) 0),
    fun h => ?_⟩
  have h2 : deriv (fun t : ℝ => t * |t|) = fun t => 2 * |t| := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) ((key _ h).continuous_deriv (by simp))
      (continuous_const.mul continuous_abs) fun t ht => ?_
    refine ((hasDerivAt_id t).mul (hasDerivAt_abs ht)).deriv.trans ?_
    rw [id, one_mul, self_mul_sign, two_mul]
  have h3 : Differentiable ℝ (deriv fun t : ℝ => t * |t|) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 (key _ h)).2.2.differentiable (by simp)
  rw [h2] at h3
  refine not_differentiableAt_abs_zero (((h3 0).const_mul (1 / 2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_))
  simp

omit [CompleteSpace 𝔸] in
/-- **No other data.**  Two connections of a bundle over the line with the same forms on the members
of the cover are equal. -/
theorem connection_eq_of_eqOn (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ))
    (A B : P.Connection) (h : ∀ i, ∀ x ∈ P.baseSet i, A.form i x = B.form i x) : A = B := by
  obtain ⟨a, _, _, ha, _⟩ := A
  obtain ⟨b, _, _, hb, _⟩ := B
  obtain rfl : a = b := funext₂ fun i x => by
    by_cases hx : x ∈ P.baseSet i
    · exact h i x hx
    · rw [ha i x hx, hb i x hx]
  rfl

omit [CompleteSpace 𝔸] in
/-- With all transition functions `1` the form `dt` on every member of the cover is a connection,
whatever the cover: a local form has to be smooth on its member only. -/
theorem exists_connection_dt (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ))
    (hP : ∀ i j, ∀ t ∈ P.baseSet i ∩ P.baseSet j, P.transition i j t = 1) :
    ∃ A : P.Connection, ∀ i, ∀ t ∈ P.baseSet i, A.form i t ![(1 : ℝ)] = 1 := by
  classical
  let dt : ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
    ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)
  let a : P.ι → ℝ → ℝ [⋀^Fin 1]→L[ℝ] ℝ := fun i t => if t ∈ P.baseSet i then dt t else 0
  have ha : ∀ i, ∀ t ∈ P.baseSet i, a i t = dt t := fun i t ht => if_pos ht
  refine ⟨{ form := a
            smoothOn := fun i x₀ => ?_
            mem_lieAlgebra := fun _ _ _ _ _ => Submonoid.mem_top _
            form_eq_zero := fun i x hx => if_neg hx
            compatible := fun i j x hx v => ?_ }, fun i t ht =>
              congrArg (fun η : ℝ [⋀^Fin 1]→L[ℝ] ℝ => η ![(1 : ℝ)]) (ha i t ht)⟩
  · refine (((Manifold.isSmoothForm_self_iff dt).2 contDiff_const x₀).mono
      inter_subset_left).congr fun z hz => ?_
    exact congrArg (fun η : ℝ [⋀^Fin 1]→L[ℝ] ℝ => η.compContinuousLinearMap _) (ha i _ hz.2)
  · have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (P.transition i j) x = 0 := by
      have h2 : P.transition i j =ᶠ[nhds x] fun _ => 1 := by
        filter_upwards [((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds hx] with y hy
        exact hP i j y hy
      exact h2.mfderiv_eq.trans mfderiv_const
    rw [h1, ha i x hx.1, ha j x hx.2, hP i j x hx, hP j i x hx.symm]
    show dt x ![v] = 1 * dt x ![v] * 1 + 1 * 0
    simp

/-- The sign in the change of trivialisation: if the first form of a connection over the line is
zero and the second local section is `exp t` times the first, the second form is `+dt`. -/
theorem form_exp (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (i j : P.ι)
    (hi : P.baseSet i = univ) (hj : P.baseSet j = univ)
    (hij : P.transition i j = Real.exp) (hji : P.transition j i = fun t => Real.exp (-t))
    (A : P.Connection) (hA : A.form i = 0) : A.form j 0 ![(1 : ℝ)] = 1 := by
  rw [A.compatible i j 0 ⟨hi ▸ trivial, hj ▸ trivial⟩ (1 : ℝ), hA, hij, hji, mfderiv_eq_fderiv]
  show Real.exp (-0) * 0 * Real.exp 0 + Real.exp (-0) * fderiv ℝ Real.exp 0 (1 : ℝ) = 1
  rw [fderiv_apply_one_eq_deriv, Real.deriv_exp]
  simp

/-- The values of the transition functions are in a group: in the multiplicative monoid of `ℝ`
they are never zero. -/
theorem transition_ne_zero (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (i j : P.ι) {x : ℝ}
    (hx : x ∈ P.baseSet i ∩ P.baseSet j) : P.transition i j x ≠ 0 := fun h => by
  have := P.transition_mul i j i x ⟨hx, hx.1⟩
  rw [P.transition_self i x hx.1, h, zero_mul] at this
  exact zero_ne_one this

omit [CompleteSpace 𝔸] in
/-- For an abelian group the constant functions are covariantly closed. -/
theorem covariantExtDeriv_one (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (i : P.ι)
    (hi : P.baseSet i = univ) (A : P.Connection) :
    A.covariantExtDeriv
      (fun _ y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) y) (Fin 0) (1 : ℝ))
      i (0 : ℝ) ![(1 : ℝ)] = 0 := by
  unfold MatrixBundle.Connection.covariantExtDeriv
  rw [if_pos (show (0 : ℝ) ∈ P.baseSet i from hi ▸ trivial)]
  refine (congrArg₂ (· + ·)
    (Manifold.extDeriv_constOfIsEmpty_apply (fun _ : ℝ => (1 : ℝ)) (0 : ℝ) mdifferentiableAt_const
      (show TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) from (1 : ℝ)))
    (Manifold.wedgeOne_apply_zero (I := 𝓘(ℝ, ℝ)) (commutator ℝ) (A.form i) _ (0 : ℝ)
      (show TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) from (1 : ℝ)))).trans ?_
  rw [mfderiv_const]
  show (0 : ℝ) + (A.form i (0 : ℝ) ![(1 : ℝ)] * 1 - 1 * A.form i (0 : ℝ) ![(1 : ℝ)]) = 0
  ring

omit [CompleteSpace 𝔸] in
/-- The curvature of a constant connection form `L` is the commutator of its values. -/
theorem curvature_const (P : MatrixBundle.{0} 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ))) (i : P.ι) (A : P.Connection)
    (L : (ℝ × ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (hA : A.form i = fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 1) L) :
    A.curvature i 0 ![((1 : ℝ), (0 : ℝ)), (0, 1)] =
      L (1, 0) * L (0, 1) - L (0, 1) * L (1, 0) := by
  have h0 : Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) (A.form i) = 0 := by
    rw [hA, Manifold.extDeriv_self]
    funext x
    rw [_root_.extDeriv, fderiv_fun_const]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rfl
  show Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) (A.form i) (0 : ℝ × ℝ) ![((1 : ℝ), (0 : ℝ)), (0, 1)] +
    Manifold.wedgeOne 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (A.form i) (A.form i) (0 : ℝ × ℝ) ![((1 : ℝ), (0 : ℝ)), (0, 1)] = _
  refine (congrArg₂ (· + ·) (congrArg
    (fun η => η (0 : ℝ × ℝ) ![((1 : ℝ), (0 : ℝ)), (0, 1)]) h0)
    (Manifold.wedgeOne_apply_one (I := 𝓘(ℝ, ℝ × ℝ)) (ContinuousLinearMap.mul ℝ _) (A.form i)
      (A.form i) (0 : ℝ × ℝ) ((1 : ℝ), (0 : ℝ)) (0, 1))).trans ?_
  refine (zero_add _).trans ?_
  rw [hA]
  rfl

omit [CompleteSpace 𝔸] in
/-- A constant connection form with commuting values is flat: flatness asks the curvature to
vanish, not the form. -/
theorem isFlat_of_const_commute (P : MatrixBundle.{0} 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)
      (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ))) (A : P.Connection)
    (L : (ℝ × ℝ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ i, A.form i = fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ)
      (Matrix (Fin 2) (Fin 2) ℝ) (0 : Fin 1) L)
    (hL : L (1, 0) * L (0, 1) = L (0, 1) * L (1, 0)) : A.IsFlat := by
  intro i x _
  have h0 : Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) (A.form i) = 0 := by
    rw [hA, Manifold.extDeriv_self]
    funext y
    rw [_root_.extDeriv, fderiv_fun_const]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rfl
  have hcomm : ∀ u w : ℝ × ℝ, L u * L w = L w * L u := fun u w => by
    have e : ∀ z : ℝ × ℝ, L z = z.1 • L (1, 0) + z.2 • L (0, 1) := fun z => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [e u, e w]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hL]
    module
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0, v 1] := funext fun k => by fin_cases k <;> rfl
  rw [hv]
  show Manifold.extDeriv 𝓘(ℝ, ℝ × ℝ) (A.form i) x ![v 0, v 1] +
    Manifold.wedgeOne 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (A.form i) (A.form i) x ![v 0, v 1] = 0
  refine (congrArg₂ (· + ·) (congrArg (fun η => η x ![v 0, v 1]) h0)
    (Manifold.wedgeOne_apply_one (I := 𝓘(ℝ, ℝ × ℝ)) (ContinuousLinearMap.mul ℝ _) (A.form i)
      (A.form i) x (v 0) (v 1))).trans ?_
  refine (zero_add _).trans ?_
  rw [hA]
  exact sub_eq_zero.2 (hcomm _ _)

omit [CompleteSpace 𝔸] in
/-- On the line the class of `dt` is zero: exact forms are divided out. -/
theorem mk_dt_eq_zero (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)) (A : P.Connection)
    (hcover : ∀ i, P.baseSet i = univ) (hA : ∀ i, A.form i = 0) (η : P.adjointForms 1)
    (hη : η ∈ LinearMap.ker (A.covariantExtDerivLinear 1))
    (hdt : ∀ (i : P.ι) (t : ℝ), η.1 i t ![(1 : ℝ)] = 1) :
    (Submodule.Quotient.mk ⟨η, hη⟩ : A.twistedCohomology 1) = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  let coord : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ := fun t =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) t
  have hsmooth : Manifold.IsSmoothForm 𝓘(ℝ, ℝ) coord :=
    (Manifold.isSmoothForm_self_iff coord).2
      ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℝ ℝ (Fin 0)).toContinuousLinearEquiv.contDiff)
  have hg : ∀ i j (t : ℝ), P.transition j i t * P.transition i j t = 1 := fun i j t => by
    have hm : ∀ k, t ∈ P.baseSet k := fun k => hcover k ▸ trivial
    rw [P.transition_mul j i j t ⟨⟨hm j, hm i⟩, hm j⟩, P.transition_self j t (hm j)]
  have hall : ∀ y : ℝ, y ∈ Submodule.span ℝ (lieAlgebra (⊤ : Submonoid ℝ)) := fun y =>
    Submodule.subset_span fun _ => Submonoid.mem_top _
  refine ⟨⟨fun _ => coord, fun i x₀ => (hsmooth x₀).mono inter_subset_left, fun i x v => hall _,
    fun i x hx => absurd (hcover i ▸ trivial) hx, fun i j x _ v => ?_⟩, ?_⟩
  · show x = P.transition j i x * x * P.transition i j x
    linear_combination (-x) * hg i j x
  funext i t
  show A.covariantExtDeriv (fun _ => coord) i t = η.1 i t
  unfold MatrixBundle.Connection.covariantExtDeriv
  rw [if_pos (show t ∈ P.baseSet i from hcover i ▸ trivial), hA i]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have key : ∀ (β : ℝ [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin 1 → ℝ), β w = w 0 * β ![(1 : ℝ)] := fun β w => by
    have h := β.map_update_smul ![(1 : ℝ)] 0 (w 0) 1
    have e : Function.update ![(1 : ℝ)] 0 ((w 0) • (1 : ℝ)) = w :=
      funext fun k => by fin_cases k; simp
    have e1 : Function.update ![(1 : ℝ)] 0 (1 : ℝ) = ![(1 : ℝ)] :=
      funext fun k => by fin_cases k; simp
    rw [e, e1] at h
    simpa using h
  refine (key _ v).trans ((congrArg _ ?_).trans (key _ v).symm)
  refine Eq.trans ?_ (hdt i t).symm
  refine (congrArg₂ (· + ·)
    (Manifold.extDeriv_constOfIsEmpty_apply (fun s : ℝ => s) (t : ℝ) mdifferentiableAt_id
      (show TangentSpace 𝓘(ℝ, ℝ) (t : ℝ) from (1 : ℝ)))
    (Manifold.wedgeOne_apply_zero (I := 𝓘(ℝ, ℝ)) (commutator ℝ) (0 : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x [⋀^Fin 1]→L[ℝ] ℝ)
      (fun y : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) y) (Fin 0) y) (t : ℝ)
      (show TangentSpace 𝓘(ℝ, ℝ) (t : ℝ) from (1 : ℝ)))).trans ?_
  rw [mfderiv_eq_fderiv]
  show fderiv ℝ (fun s : ℝ => s) t 1 + ((0 : ℝ) * t - t * (0 : ℝ)) = 1
  simp

/-! ### A bundle that is not trivial -/

section Mobius

open Filter
open scoped Topology

/-- The group with the elements `1` and `-1`. -/
def signs : Submonoid ℝ where
  carrier := {1, -1}
  mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl

/-- The circle without `1` and the circle without `-1`. -/
def arc (b : Bool) : Set Circle := {z | (z : ℂ) ≠ if b then -1 else 1}

/-- The sign of the imaginary part. -/
def imSign (z : Circle) : ℝ := if 0 < (z : ℂ).im then 1 else -1

/-- Between two arcs the sign is locally constant. -/
theorem im_ne_zero_of_mem {z : Circle} (h : z ∈ arc false ∩ arc true) : (z : ℂ).im ≠ 0 := fun h0 => by
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, h0, mul_zero, add_zero] at hn
  rcases mul_self_eq_one_iff.1 hn with h1 | h1
  · exact h.1 (Complex.ext (by simpa using h1) (by simpa using h0))
  · exact h.2 (Complex.ext (by simpa using h1) (by simpa using h0))

/-- The Möbius double cover of the circle: two arcs, compared by `±1` on the two half circles. -/
def mobius : MatrixBundle.{0} (𝓡 1) Circle signs where
  ι := Bool
  baseSet := arc
  isOpen_baseSet _ := isOpen_compl_singleton.preimage continuous_subtype_val
  exists_mem z := by
    by_cases h : (z : ℂ) = 1
    · refine ⟨true, ?_⟩
      show (z : ℂ) ≠ -1
      rw [h]
      norm_num
    · exact ⟨false, h⟩
  transition i j z := if i = j then 1 else imSign z
  contMDiffOn_transition i j := by
    rcases eq_or_ne i j with h | h
    · simp only [h, if_true]
      exact contMDiffOn_const
    · simp only [h, if_false]
      intro z hz
      have hz' : z ∈ arc false ∩ arc true := by
        cases i <;> cases j <;> first | exact absurd rfl h | exact hz | exact ⟨hz.2, hz.1⟩
      refine (ContMDiffAt.congr_of_eventuallyEq
        (contMDiffAt_const (c := imSign z)) ?_).contMDiffWithinAt
      have hc : ContinuousAt (fun w : Circle => (w : ℂ).im) z :=
        (Complex.continuous_im.comp continuous_subtype_val).continuousAt
      rcases lt_or_gt_of_ne (im_ne_zero_of_mem hz') with h0 | h0
      · filter_upwards [hc.eventually (eventually_lt_nhds h0)] with w hw
        simp [imSign, hw.not_gt, h0.not_gt]
      · filter_upwards [hc.eventually (eventually_gt_nhds h0)] with w hw
        simp [imSign, hw, h0]
  transition_mem i j z _ := by
    show (if i = j then 1 else imSign z) = 1 ∨ (if i = j then 1 else imSign z) = -1
    unfold imSign
    split_ifs <;> simp
  transition_self i _ _ := if_pos rfl
  transition_mul i j k z _ := by
    cases i <;> cases j <;> cases k <;> simp [imSign] <;> split_ifs <;> simp

/-- Each arc is preconnected. -/
theorem isPreconnected_arc (b : Bool) : IsPreconnected (arc b) := by
  have key : arc b = Circle.exp '' (if b then Ioo (-Real.pi) Real.pi else Ioo 0 (2 * Real.pi)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioc (-Real.pi) Real.pi, Circle.exp θ = z :=
        ⟨Complex.arg z, Complex.arg_mem_Ioc _, Circle.exp_arg z⟩
      cases b
      · rcases lt_trichotomy θ 0 with h | h | h
        · exact ⟨θ + 2 * Real.pi, ⟨by linarith [hθ.1], by linarith⟩, Circle.exp_add_two_pi θ⟩
        · exact absurd (by simp [h]) hz
        · exact ⟨θ, ⟨h, by linarith [hθ.2, Real.pi_pos]⟩, rfl⟩
      · refine ⟨θ, ⟨hθ.1, lt_of_le_of_ne hθ.2 fun h => hz ?_⟩, rfl⟩
        simp [h]
    · rintro ⟨θ, hθ, rfl⟩ h
      cases b
      · have h1 : Circle.exp θ = 1 := Circle.coe_eq_one.1 (by simpa using h)
        obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
        simp only [Bool.false_eq_true, if_false, mem_Ioo] at hθ
        have h2 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
        have h3 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
        have h4 : (0 : ℤ) < n := by exact_mod_cast h2
        have h5 : n < 1 := by exact_mod_cast h3
        omega
      · have h1 : Circle.exp θ = Circle.exp Real.pi := Subtype.ext (by simpa using h)
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
        simp only [if_true, mem_Ioo] at hθ
        have h2 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos]
        have h3 : (n : ℝ) < 0 := by nlinarith [Real.pi_pos]
        have h4 : (-1 : ℤ) < n := by exact_mod_cast h2
        have h5 : n < 0 := by exact_mod_cast h3
        omega
  rw [key]
  cases b <;> exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

/-- The Möbius cover is not trivial: it has no global section, that is, no family of continuous
maps `h` to the group with `h j = h i * g i j`. -/
theorem not_trivial_mobius :
    ¬ ∃ h : Bool → Circle → ℝ, (∀ b, ContinuousOn (h b) (arc b)) ∧
      (∀ b, ∀ z ∈ arc b, h b z ∈ signs) ∧
      ∀ z ∈ arc false ∩ arc true, h true z = h false z * mobius.transition false true z := by
  rintro ⟨h, hc, hm, hg⟩
  have hconst : ∀ b, ∀ z ∈ arc b, ∀ w ∈ arc b, h b z = h b w := by
    intro b z hz w hw
    have hI := ((isPreconnected_arc b).image _ (hc b)).ordConnected
    by_contra hne
    have h0 : (0 : ℝ) ∈ h b '' arc b := by
      rcases id (α := h b z = 1 ∨ h b z = -1) (hm b z hz) with a | a <;>
        rcases id (α := h b w = 1 ∨ h b w = -1) (hm b w hw) with c | c
      · exact absurd (a.trans c.symm) hne
      · exact hI.out (mem_image_of_mem _ hw) (mem_image_of_mem _ hz) ⟨by linarith, by linarith⟩
      · exact hI.out (mem_image_of_mem _ hz) (mem_image_of_mem _ hw) ⟨by linarith, by linarith⟩
      · exact absurd (a.trans c.symm) hne
    obtain ⟨u, hu, hu0⟩ := h0
    rcases hm b u hu with a | a <;> simp [hu0] at a
  let p : Circle := Circle.exp (Real.pi / 2)
  let q : Circle := Circle.exp (-(Real.pi / 2))
  have hp : p ∈ arc false ∩ arc true := by
    constructor <;> simp [arc, p, Complex.ext_iff]
  have hq : q ∈ arc false ∩ arc true := by
    constructor <;> simp [arc, q, Complex.ext_iff]
  have e1 := hg p hp
  have e2 := hg q hq
  rw [hconst false p hp.1 q hq.1, hconst true p hp.2 q hq.2] at e1
  simp [mobius, imSign, p, q] at e1 e2
  rcases id (α := h false q = 1 ∨ h false q = -1) (hm false q hq.1) with a | a <;> simp [q] at a <;>
    norm_num at e2 <;> linarith

/-- The Möbius cover carries a flat connection, with all local forms zero. -/
theorem exists_isFlat_mobius : ∃ A : mobius.Connection, A.IsFlat ∧ ∀ b, A.form b = 0 := by
  have h0 : (0 : ℝ) ∈ lieAlgebra signs := ConnectionSanity.zero_mem_lieAlgebra _
  refine ⟨⟨fun _ => 0, fun _ x₀ => ?_, fun _ _ _ _ => h0, fun _ _ _ => rfl,
    fun i j z hz v => ?_⟩, fun b z _ => ?_, fun _ => rfl⟩
  · exact ((Manifold.isSmoothForm_zero (k := 1)) x₀).mono inter_subset_left
  · have he : mobius.transition i j =ᶠ[𝓝 z] fun _ => mobius.transition i j z := by
      rcases eq_or_ne i j with h | h
      · exact Filter.Eventually.of_forall fun w => by subst h; exact (if_pos rfl).trans (if_pos rfl).symm
      · have hz' : z ∈ arc false ∩ arc true := by
          cases i <;> cases j <;> first | exact absurd rfl h | exact hz | exact ⟨hz.2, hz.1⟩
        have hc : ContinuousAt (fun w : Circle => (w : ℂ).im) z :=
          (Complex.continuous_im.comp continuous_subtype_val).continuousAt
        rcases lt_or_gt_of_ne (im_ne_zero_of_mem hz') with h0 | h0
        · filter_upwards [hc.eventually (eventually_lt_nhds h0)] with w hw
          simp [mobius, imSign, hw.not_gt, h0.not_gt]
        · filter_upwards [hc.eventually (eventually_gt_nhds h0)] with w hw
          simp [mobius, imSign, hw, h0]
    simp [he.mfderiv_eq, mfderiv_const]
  · have h1 : Manifold.extDeriv (𝓡 1)
        (0 : (x : Circle) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ) = 0 := by
      have h := Manifold.extDeriv_smul (I := 𝓡 1) (0 : ℝ)
        (0 : (x : Circle) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ)
      rw [zero_smul, zero_smul] at h
      exact h
    show Manifold.extDeriv (𝓡 1) (0 : (x : Circle) → TangentSpace (𝓡 1) x [⋀^Fin 1]→L[ℝ] ℝ) z +
      Manifold.wedgeOne (𝓡 1) (ContinuousLinearMap.mul ℝ ℝ) 0 0 z = 0
    rw [h1]
    refine ContinuousAlternatingMap.ext fun w => ?_
    rw [show w = ![w 0, w 1] from funext fun k => by fin_cases k <;> rfl]
    refine (congrArg (0 + ·) (Manifold.wedgeOne_apply_one (I := 𝓡 1)
      (ContinuousLinearMap.mul ℝ ℝ) 0 0 z (w 0) (w 1))).trans ?_
    simp

end Mobius

omit [CompleteSpace 𝔸]

/-! ### The curvature in two trivialisations -/

section Overlap

open Filter
open scoped Topology

variable {P : MatrixBundle I M G} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of a function read in a chart. -/
theorem fderivWithin_comp_extChartAt_symm {f : M → V} {x₀ : M} {z : E}
    (hz : z ∈ (extChartAt I x₀).target) {p : M} (hp : (extChartAt I x₀).symm z = p)
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f p) (w : E) :
    fderivWithin ℝ (fun z' => f ((extChartAt I x₀).symm z')) (range I) z w =
      NormedSpace.fromTangentSpace (f p)
        (mfderiv I 𝓘(ℝ, V) f p (tangentCoordChange I x₀ p p w)) := by
  subst hp
  have h1 := mdifferentiableWithinAt_extChartAt_symm hz
  have h2 := mfderiv_comp_mfderivWithin z hf h1
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (I.uniqueDiffOn _ (extChartAt_target_subset_range x₀ hz)))
  rw [mfderivWithin_eq_fderivWithin] at h2
  have h3 : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) z =
      tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) := by
    rw [h1.mfderivWithin, tangentCoordChange_def, (extChartAt I x₀).right_inv hz]
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    rfl
  show fderivWithin ℝ (f ∘ (extChartAt I x₀).symm) (range I) z w = _
  rw [h2, h3]
  rfl

/-- **The local curvatures are conjugate**: `g i j F j = F i g i j` on the overlap. -/
theorem transition_mul_curvature (A : P.Connection) {i j : P.ι} {x : M}
    (hx : x ∈ P.baseSet i ∩ P.baseSet j) (u v : TangentSpace I x) :
    P.transition i j x * A.curvature j x ![u, v] = A.curvature i x ![u, v] * P.transition i j x := by
  have hzs : extChartAt I x x ∈ range I := mem_range_self _
  have hself : ∀ η : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] 𝔸,
      Manifold.formInChartB I x η (extChartAt I x x) = η x := by
    intro η
    ext w
    rw [Manifold.formInChart_apply, extChartAt_to_inv]
    congr 1
    funext k
    exact tangentCoordChange_self (mem_extChartAt_source x)
  have hmem : ∀ {k : P.ι}, x ∈ P.baseSet k → P.chartDomain k x ∈ 𝓝[range I] (extChartAt I x x) :=
    fun {k} hk => Filter.inter_mem (extChartAt_target_mem_nhdsWithin x)
      (nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
        ((P.isOpen_baseSet k).mem_nhds (by simpa using hk))))
  have hda : ∀ {k : P.ι}, x ∈ P.baseSet k → DifferentiableWithinAt ℝ
      (Manifold.formInChartB I x (A.form k)) (range I) (extChartAt I x x) := fun {k} hk =>
    ((A.smoothOn k x _ (mem_of_mem_nhdsWithin hzs (hmem hk))).mono_of_mem_nhdsWithin
      (hmem hk)).differentiableWithinAt (by simp)
  have ho : IsOpen (P.baseSet i ∩ P.baseSet j) :=
    (P.isOpen_baseSet i).inter (P.isOpen_baseSet j)
  have hγ : ContDiffWithinAt ℝ 2 (fun z => P.transition i j ((extChartAt I x).symm z)) (range I)
      (extChartAt I x x) := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, 𝔸) ∞ (P.transition i j ∘ (extChartAt I x).symm)
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (P.baseSet i ∩ P.baseSet j)) :=
      (P.contMDiffOn_transition i j).comp
        ((contMDiffOn_extChartAt_symm x).mono inter_subset_left) inter_subset_right
    have h2 := Filter.inter_mem (extChartAt_target_mem_nhdsWithin (I := I) x)
      (nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
        (ho.mem_nhds (by simpa using hx))))
    exact (((contMDiffOn_iff_contDiffOn.mp h1) _
      (mem_of_mem_nhdsWithin hzs h2)).mono_of_mem_nhdsWithin h2).of_le (by decide)
  have key := GaugeEquivalenceSanity.mul_curvature_eq_of_eventually (a := Manifold.formInChartB I x (A.form i))
    (a' := Manifold.formInChartB I x (A.form j))
    (γ := fun z => P.transition i j ((extChartAt I x).symm z))
    I.uniqueDiffOn hzs (I.range_subset_closure_interior hzs) (hda hx.1) (hda hx.2) hγ (by
      filter_upwards [hmem hx.1, hmem hx.2] with z hzi hzj w
      generalize hp : (extChartAt I x).symm z = p
      have hpi : p ∈ P.baseSet i := hp ▸ hzi.2
      have hpj : p ∈ P.baseSet j := hp ▸ hzj.2
      have hd := fderivWithin_comp_extChartAt_symm hzi.1 hp
        (((P.contMDiffOn_transition i j).contMDiffAt (ho.mem_nhds ⟨hpi, hpj⟩)).mdifferentiableAt
          (by simp)) w
      have h2 : (fun k : Fin 1 => tangentCoordChange I x p p (![w] k)) =
          ![tangentCoordChange I x p p w] := by
        funext k
        fin_cases k
        rfl
      rw [Manifold.formInChart_apply, Manifold.formInChart_apply, hp, h2, hd]
      refine (congrArg (P.transition i j p * ·)
        (A.compatible i j p ⟨hpi, hpj⟩ (tangentCoordChange I x p p w))).trans ?_
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        P.transition_mul i j i p ⟨⟨hpi, hpj⟩, hpi⟩, P.transition_self i p hpi, one_mul, one_mul]
      rfl) u v
  rw [hself, hself, extChartAt_to_inv] at key
  simp only [MatrixBundle.Connection.curvature, Pi.add_apply, ContinuousAlternatingMap.add_apply,
    Manifold.wedgeOne_apply_one, ContinuousLinearMap.mul_apply']
  exact key

/-- On an overlap `F j = g j i F i g i j`. -/
theorem curvature_eq_conj (A : P.Connection) {i j : P.ι} {x : M}
    (hx : x ∈ P.baseSet i ∩ P.baseSet j) (u v : TangentSpace I x) :
    A.curvature j x ![u, v] =
      P.transition j i x * A.curvature i x ![u, v] * P.transition i j x := by
  rw [mul_assoc, ← transition_mul_curvature A hx u v, ← mul_assoc,
    P.transition_mul j i j x ⟨⟨hx.2, hx.1⟩, hx.2⟩, P.transition_self j x hx.2, one_mul]

end Overlap

/-- A form with values in the adjoint bundle changes by `g⁻¹ η g`, not by `g η g⁻¹`: a shear
carries `diag (1, 0)` to a matrix with upper right entry `1`. -/
theorem adjointForms_shear
    (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ))) (i j : P.ι)
    (hi : P.baseSet i = univ) (hj : P.baseSet j = univ)
    (hij : P.transition i j = fun _ => !![1, 1; 0, 1])
    (hji : P.transition j i = fun _ => !![1, -1; 0, 1])
    (η : P.adjointForms 0) (hη : η.1 i 0 ![] = !![1, 0; 0, 0]) : η.1 j 0 ![] 0 1 = 1 := by
  rw [η.2.2.2.2 i j 0 ⟨hi ▸ trivial, hj ▸ trivial⟩ ![], hη, hij, hji]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The unit matrix is a section of the adjoint bundle, and not the zero section, since the members
cover the line. -/
theorem exists_adjointForms_eq_one
    (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ))) :
    ∃ η : P.adjointForms 0, η ≠ 0 ∧ ∀ i, ∀ t ∈ P.baseSet i, η.1 i t ![] = 1 := by
  classical
  let η : P.ι → (t : ℝ) → TangentSpace 𝓘(ℝ, ℝ) t [⋀^Fin 0]→L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    fun i t => ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (if t ∈ P.baseSet i then 1 else 0)
  have h1 : ∀ i, ∀ t ∈ P.baseSet i, ∀ v, η i t v = 1 := fun i t ht v => if_pos ht
  have hη : η ∈ P.adjointForms 0 := by
    refine ⟨fun i x₀ => ?_, fun i x v => Submodule.subset_span fun _ => trivial, fun i x hx => ?_,
      fun i j x hx v => ?_⟩
    · rw [Manifold.formInChart_constOfIsEmpty]
      exact contDiffOn_const.congr fun z hz => congrArg _ (if_pos (Set.mem_preimage.1 hz.2))
    · ext v
      exact congrFun (congrFun (if_neg hx) _) _
    · rw [h1 i x hx.1, h1 j x hx.2, mul_one, P.transition_mul j i j x ⟨⟨hx.2, hx.1⟩, hx.2⟩,
        P.transition_self j x hx.2]
  obtain ⟨i, hi⟩ := P.exists_mem 0
  exact ⟨⟨η, hη⟩, fun h => one_ne_zero ((h1 i 0 hi ![]).symm.trans
    (congrArg (fun ζ : P.adjointForms 0 => ζ.1 i 0 ![]) h)), fun i t ht => h1 i t ht ![]⟩

/-! ### The cohomology of a flat connection -/

/-- **Parallel sections.**  For a connection `N dt` on the line, where `N * N = 0`, the section
`(1 - t N) Y (1 + t N)` of the adjoint bundle is closed, and for `Y ≠ 0` its class of degree zero is
not zero. -/
theorem exists_mk_parallel_ne_zero
    (P : MatrixBundle.{0} 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid (Matrix (Fin 2) (Fin 2) ℝ))) (A : P.Connection)
    (N Y : Matrix (Fin 2) (Fin 2) ℝ) (hN : N * N = 0) (hY : Y ≠ 0)
    (hA : ∀ i, ∀ t ∈ P.baseSet i, A.form i t ![(1 : ℝ)] = N) (η : P.adjointForms 0)
    (hη : ∀ i, ∀ t ∈ P.baseSet i, η.1 i t ![] = (1 - t • N) * Y * (1 + t • N)) :
    ∃ h, (Submodule.Quotient.mk ⟨η, h⟩ : A.twistedCohomology 0) ≠ 0 := by
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (1 - t • N) * Y * (1 + t • N)
  have hf : ∀ t, HasDerivAt f (f t * N - N * f t) t := fun t => by
    have h1 := ((hasDerivAt_id t).smul_const N)
    have h2 := ((h1.const_sub 1).mul_const Y).mul (h1.const_add 1)
    refine h2.congr_deriv ?_
    simp only [f, id, one_smul, mul_add, add_mul, sub_mul, mul_one, one_mul, smul_mul_assoc,
      mul_smul_comm, mul_assoc, hN, neg_mul, mul_sub]
    simp only [← mul_assoc, hN]
    simp
    abel
  refine ⟨LinearMap.mem_ker.2 (funext fun i => funext fun t => ?_), fun h => hY ?_⟩
  · by_cases ht : t ∈ P.baseSet i
    · have he : ∀ᶠ s in nhds t, η.1 i s =
          ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, ℝ) s) (Fin 0) (f s) := by
        filter_upwards [(P.isOpen_baseSet i).mem_nhds ht] with s hs
        exact ContinuousAlternatingMap.ext fun v =>
          (congrArg (η.1 i s) (Subsingleton.elim v ![])).trans (hη i s hs)
      change A.covariantExtDeriv η.1 i t = 0
      rw [A.covariantExtDeriv_apply η.1 ht, Manifold.extDeriv_congr_of_eventuallyEq he]
      refine ContinuousAlternatingMap.ext fun v => ?_
      have key : ∀ (β : ℝ [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 1 → ℝ),
          β ![(1 : ℝ)] = 0 → β w = 0 := fun β w hβ => by
        rw [show w = fun k => w 0 • ![(1 : ℝ)] k from funext fun k => by fin_cases k; simp,
          β.map_smul_univ (fun _ => w 0), hβ, smul_zero]
      refine key _ v ((congrArg₂ (· + ·)
        (Manifold.extDeriv_constOfIsEmpty_apply f (t : ℝ) (hf t).differentiableAt.mdifferentiableAt
          (show TangentSpace 𝓘(ℝ, ℝ) (t : ℝ) from (1 : ℝ)))
        (Manifold.wedgeOne_apply_zero (I := 𝓘(ℝ, ℝ)) (commutator _) (A.form i) (η.1 i) (t : ℝ)
          (show TangentSpace 𝓘(ℝ, ℝ) (t : ℝ) from (1 : ℝ)))).trans ?_)
      rw [mfderiv_eq_fderiv, (hf t).hasFDerivAt.fderiv, hη i t ht]
      refine (congrArg₂ (· + ·) (one_smul ℝ _) (commutator_apply_apply _ _)).trans ?_
      rw [hA i t ht]
      show f t * N - N * f t + (N * f t - f t * N) = 0
      abel
    · exact if_neg ht
  · obtain ⟨i, hi⟩ := P.exists_mem 0
    have h1 : η.1 = 0 := (Submodule.Quotient.mk_eq_zero _).1 h
    have h2 := hη i 0 hi
    rw [h1] at h2
    simpa using h2.symm

/-- **The complex of a flat connection.**  The covariant exterior derivative maps forms with values
in the adjoint bundle to such forms, its square is zero, and `H^k(M; ad A)` is the cohomology of
this complex. -/
theorem exists_complex_of_isFlat [FiniteDimensional ℝ 𝔸] {P : MatrixBundle I M G}
    {A : P.Connection} (hA : A.IsFlat) :
    ∃ d : ∀ k, P.adjointForms k →ₗ[ℝ] P.adjointForms (k + 1),
      (∀ k η, (d k η).1 = A.covariantExtDeriv η.1) ∧ (∀ k η, d (k + 1) (d k η) = 0) ∧
      Nonempty (A.twistedCohomology 0 ≃ₗ[ℝ] LinearMap.ker (d 0)) ∧
      ∀ k, Nonempty (A.twistedCohomology (k + 1) ≃ₗ[ℝ]
        LinearMap.ker (d (k + 1)) ⧸ (LinearMap.range (d k)).submoduleOf (LinearMap.ker (d (k + 1)))) := by
  let d : ∀ k, P.adjointForms k →ₗ[ℝ] P.adjointForms (k + 1) := fun k =>
    (A.covariantExtDerivLinear k).codRestrict _ fun η =>
      A.covariantExtDeriv_mem_adjointForms η.2
  have hker : ∀ k, LinearMap.ker (A.covariantExtDerivLinear k) = LinearMap.ker (d k) := fun k =>
    (LinearMap.ker_codRestrict _ _ _).symm
  refine ⟨d, fun _ _ => rfl, fun k η => Subtype.ext ?_, ⟨?_⟩, fun k => ⟨?_⟩⟩
  · exact hA.covariantExtDeriv_covariantExtDeriv η.2
  · refine (Submodule.quotEquivOfEqBot _ ?_).trans (LinearEquiv.ofEq _ _ (hker 0))
    exact (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  · refine Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (hker (k + 1))) ?_
    rw [Submodule.map_equiv_eq_comap_symm]
    ext η
    exact exists_congr fun ζ => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩

/-- **The circle.**  The flat `SU(2)`-bundle over the circle with holonomy `U`: two arcs, with the
transition function `1` on the upper half circle and `U` on the lower one.  Its cohomology has in
the degrees zero and one the dimension of the centraliser of `U` in the Lie algebra, which is `3`
for `U = ± 1` and `1` otherwise. -/
theorem exists_flatBundle_circle (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ (P : MatrixBundle.{0} (𝓡 1) Circle (Matrix.specialUnitaryGroup (Fin 2) ℂ)) (i j : P.ι)
      (A : P.Connection), P.baseSet i = {z : Circle | (z : ℂ) ≠ 1} ∧
        P.baseSet j = {z : Circle | (z : ℂ) ≠ -1} ∧
        (∀ z, P.transition i j z = if 0 < (z : ℂ).im then 1 else U.1) ∧ A.IsFlat ∧
        ∀ k < 2, Module.finrank ℝ (A.twistedCohomology k) =
          if U.1 = 1 ∨ U.1 = -1 then 3 else 1 := by
  have hU := Matrix.mem_specialUnitaryGroup_iff.1 U.2
  let V : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨U.1, star U.1, Unitary.mul_star_self_of_mem hU.1,
    Unitary.star_mul_self_of_mem hU.1⟩
  have hV : ((V⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (star U).2
  refine ⟨MatrixBundle.flatCircle V U.2 hV, false, true, MatrixBundle.flatCircleConnection V U.2 hV,
    rfl, rfl, fun z => ?_, MatrixBundle.Connection.isFlat_ofLocallyConstant, fun k hk => ?_⟩
  · simp [MatrixBundle.flatCircle, MatrixBundle.circleTransition, V]
  · split_ifs with h
    · interval_cases k
      · exact MatrixBundle.finrank_twistedCohomology_zero_flatCircle_of_eq V U.2 hV h
      · exact MatrixBundle.finrank_twistedCohomology_one_flatCircle_of_eq V U.2 hV h
    · rw [not_or] at h
      interval_cases k
      · exact MatrixBundle.finrank_twistedCohomology_zero_flatCircle_of_ne V U.2 hV h.1 h.2
      · exact MatrixBundle.finrank_twistedCohomology_one_flatCircle_of_ne V U.2 hV h.1 h.2

end Gauge.MatrixBundleSanity

end

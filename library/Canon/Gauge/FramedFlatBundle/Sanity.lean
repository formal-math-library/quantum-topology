/-
Tests for framed three-manifolds with a flat connection.
-/
import Canon.Gauge.FramedFlatBundle
import Canon.Gauge.FlatConnection.Sanity
import Canon.Lemmas.Gauge.TorusUnitsBundle
import Canon.Lemmas.Manifold.QuaternionFrameSmooth
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Manifold.ModelChange
import Mathlib.Topology.Instances.ZMod
import Canon.Lemmas.Gauge.TorusLatticeBundle

/-!
# Tests for framed three-manifolds with a flat connection

The three-sphere with its quaternion framing and its trivial bundle of the group of two elements
is an example, with the exchange of the sheets as a gauge transformation.  A framing that jumps at
a point is not smooth.  The three-torus with its coordinate framing, the trivial bundle of the
non-zero quaternions and a constant potential with commuting values is an example with a
non-abelian group; for the potential `i dt₀ + j dt₁` the connection is not flat, so it gives no
example.  Connection forms take every value of the Lie algebra and their pull-backs have curvature
zero.

Being carried along is an equivalence relation.  A gauge transformation by a constant `g` carries
the torus with potential `g⁻¹ L g` to the torus with potential `L`, as the pull-back of the
connection requires.  With the orientation reversed the sphere is not carried to itself, as the
framing would have to be positive and negative at once, and the product connection on the torus is
not carried to the one of potential `π i dt₀`, whose holonomy around a circle is `-1`.  Three-space
over the torus, with the lattice acting by translations, is not carried to the one with the opposite
action: the map of the bundles commutes with the action.  Nor is it carried to the one over the
torus with twice the coordinate framing.
-/

noncomputable section

namespace Gauge.FramedFlatBundleSanity

open MulOpposite Set Metric TorusQuaternion Manifold
open scoped Manifold ContDiff

/-- The three-sphere. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The group of two elements. -/
def Two : Type := Multiplicative (ZMod 2)

instance : CommGroup Two := inferInstanceAs (CommGroup (Multiplicative (ZMod 2)))

instance : TopologicalSpace Two := inferInstanceAs (TopologicalSpace (Multiplicative (ZMod 2)))

instance : DiscreteTopology Two := inferInstanceAs (DiscreteTopology (Multiplicative (ZMod 2)))

/-- The vector space of dimension zero. -/
abbrev Zero3 : Type := Fin 0 → ℝ

instance : ChartedSpace Zero3 Two := ChartedSpace.ofDiscreteTopology

instance : LieGroup 𝓘(ℝ, Zero3) ∞ Two :=
  { IsManifold.of_discreteTopology (𝕜 := ℝ) (E := Zero3) (M := Two) ∞ with
    contMDiff_mul := contMDiff_of_discreteTopology
    contMDiff_inv := contMDiff_of_discreteTopology }

/-- The product of three-space with the point, as three-space. -/
def dropPoint : OpenPartialHomeomorph (ModelProd (EuclideanSpace ℝ (Fin 3)) Zero3)
    (EuclideanSpace ℝ (Fin 3)) :=
  Homeomorph.toOpenPartialHomeomorph
    { toFun := fun p => p.1
      invFun := fun v => (v, 0)
      left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst
      continuous_invFun := continuous_id.prodMk continuous_const }

theorem contMDiffOn_dropPoint :
    ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, Zero3)) (𝓡 3) ∞ dropPoint dropPoint.source :=
  Manifold.contMDiffOn_of_model_eq (Φ := Prod.fst) (U := univ) continuous_fst.continuousOn
    contDiff_fst.contDiffOn (subset_univ _) fun _ _ => rfl

theorem contMDiffOn_dropPoint_symm :
    ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, Zero3)) ∞ dropPoint.symm dropPoint.target :=
  Manifold.contMDiffOn_of_model_eq (Φ := fun v => (v, (0 : Zero3))) (U := univ)
    (continuous_id.prodMk continuous_const).continuousOn
    (contDiff_id.prodMk contDiff_const).contDiffOn (subset_univ _) fun _ _ => rfl

/-- The two sheets over the sphere. -/
abbrev sheets : PrincipalBundle.{0} Two S3 := PrincipalBundle.trivial S3 Two

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) sheets.E :=
  Manifold.ModelChange.instChartedSpace dropPoint (S3 × Two) fun _ => trivial

instance : IsManifold (𝓡 3) ∞ sheets.E :=
  Manifold.ModelChange.isManifold ((𝓡 3).prod 𝓘(ℝ, Zero3)) (𝓡 3) contMDiffOn_dropPoint
    contMDiffOn_dropPoint_symm (S3 × Two) fun _ => trivial

/-- The identity of the two sheets, between their two models. -/
def sheetModel : (S3 × Two) ≃ₘ⟮(𝓡 3).prod 𝓘(ℝ, Zero3), 𝓡 3⟯ sheets.E :=
  Manifold.ModelChange.diffeomorph ((𝓡 3).prod 𝓘(ℝ, Zero3)) (𝓡 3) contMDiffOn_dropPoint
    contMDiffOn_dropPoint_symm (S3 × Two) fun _ => trivial

theorem contMDiff_smul_sheets (a : Two) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun p : sheets.E => op a • p :=
  sheetModel.contMDiff.comp
    (((contMDiff_fst.prodMk ((contMDiff_snd (I := 𝓡 3) (J := 𝓘(ℝ, Zero3))).mul
      contMDiff_const))).comp sheetModel.symm.contMDiff)

theorem isSmooth_sheets : sheets.IsSmooth (𝓡 3) 𝓘(ℝ, Zero3) (𝓡 3) := by
  refine ⟨contMDiff_fst.comp sheetModel.symm.contMDiff, fun b => ?_, ?_⟩
  · refine ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (S3 × Two)).toOpenPartialHomeomorph
              baseSet := univ
              open_baseSet := isOpen_univ
              source_eq := rfl
              target_eq := by simp
              proj_toFun := fun _ _ => rfl }, mem_univ b, fun _ _ _ => rfl, ?_, ?_⟩
    · exact sheetModel.symm.contMDiff.contMDiffOn
    · exact sheetModel.contMDiff.contMDiffOn
  · have h : ContMDiff ((𝓡 3).prod 𝓘(ℝ, Zero3)) ((𝓡 3).prod 𝓘(ℝ, Zero3)) ∞
        fun z : sheets.E × Two => ((sheetModel.symm z.1).1, (sheetModel.symm z.1).2 * z.2) :=
      (contMDiff_fst.comp (sheetModel.symm.contMDiff.comp contMDiff_fst)).prodMk
        ((contMDiff_snd.comp (sheetModel.symm.contMDiff.comp contMDiff_fst)).mul contMDiff_snd)
    exact sheetModel.contMDiff.comp h

/-- The only connection form, zero. -/
def zeroForm (p : sheets.E) :
    TangentSpace (𝓡 3) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, Zero3) Two :=
  (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] Zero3)

theorem zeroForm_mem : zeroForm ∈ sheets.connections 𝓘(ℝ, Zero3) (𝓡 3) isSmooth_sheets :=
  ⟨(contMDiff_const (c := (0 : Zero3))).congr fun _ => Subsingleton.elim (α := Zero3) _ _,
    fun _ _ _ => Subsingleton.elim (α := Zero3) _ _, fun _ _ => Subsingleton.elim (α := Zero3) _ _⟩

/-- The sphere with its orientation. -/
def sphereManifold (o : Manifold.Orientation (𝓡 3) S3) : BordismB.ClosedOrientedManifold 3 :=
  { carrier := S3, orientation := o }

/-- The sphere with the quaternion framing and the two sheets, oriented by `o`. -/
def sphereSheets (o : Manifold.Orientation (𝓡 3) S3) : FramedFlatBundle 𝓘(ℝ, Zero3) Two :=
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  { manifold := sphereManifold o
    framing := Manifold.quatFrame
    isLocalFrameOn_framing := Manifold.isLocalFrameOn_quatFrame
    dim := 3
    bundle := sheets
    isSmooth := isSmooth_sheets
    form := zeroForm
    mem_connections := zeroForm_mem
    isFlat := fun _ _ _ => Subsingleton.elim (α := Zero3) _ _ }

/-- Example: the framed sphere with its two sheets. -/
def framedSphere : FramedFlatBundle 𝓘(ℝ, Zero3) Two :=
  sphereSheets (Manifold.sphereOrientation 3)

theorem reindex_self {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (h : n = n)
    (z : _root_.Orientation ℝ V (Fin n)) :
    _root_.Orientation.reindex ℝ V (finCongr h) z = z := by
  rw [finCongr_refl, _root_.Orientation.reindex_refl]
  rfl

theorem preservesAt_refl {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (x : M) :
    o.PreservesAt o (Diffeomorph.refl (𝓡 3) M ∞) x := by
  refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, ?_⟩
  · exact (congrArg (fun T => T v) (mfderiv_id (I := 𝓡 3) (x := x))).symm
  · exact (reindex_self _ _).trans (DFunLike.congr_fun (_root_.Orientation.map_refl
      (R := ℝ) (M := EuclideanSpace ℝ (Fin 3)) _) (o.toFun x))

/-- Property: being carried along is reflexive. -/
theorem isCarriedTo_refl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (X : FramedFlatBundle I G) :
    X.IsCarriedTo X := by
  refine ⟨Diffeomorph.refl _ _ _, Diffeomorph.refl _ _ _, fun x => ?_, fun x v => ?_,
    fun _ => rfl, fun _ _ => rfl, fun p v => ?_⟩
  · exact preservesAt_refl X.manifold.orientation x
  · exact (congrArg (fun T => T (X.framing x v)) (mfderiv_id (I := 𝓡 3) (x := x))).symm
  · exact congrArg (X.form p) (congrArg (fun T => T v) (mfderiv_id (I := 𝓡 X.dim) (x := p)))

/-- Non-example: with the orientation reversed the framed sphere is not carried to itself. -/
theorem not_isCarriedTo_neg :
    ¬ (sphereSheets (Manifold.sphereOrientation 3)).IsCarriedTo
      (sphereSheets (-Manifold.sphereOrientation 3)) := by
  rintro ⟨φ, _, hφ, hf, -⟩
  let x : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨A, hA, ho⟩ := hφ x
  have ho' := (reindex_self (V := EuclideanSpace ℝ (Fin 3)) _ _).symm.trans ho
  have hc : (Manifold.quatFrame x).trans A = Manifold.quatFrame (φ x) :=
    LinearEquiv.ext fun v => (hA _).trans (hf x v).symm
  have h1 := Manifold.quatFrame_orientation (φ x)
  rw [← hc] at h1
  refine Module.Ray.ne_neg_self ((Manifold.sphereOrientation 3).toFun (φ x)) ?_
  refine h1.symm.trans (Eq.trans ?_ ho')
  let A' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  refine Eq.trans ?_ (congrArg
    (fun z : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) => _root_.Orientation.map _ A' z)
    (Manifold.quatFrame_orientation x))
  induction ((Manifold.Orientation.euclidean 3).toFun 0) using Module.Ray.ind with
  | h v hv => rfl

/-- Property: being carried along is transitive. -/
theorem isCarriedTo_trans {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {X Y Z : FramedFlatBundle I G}
    (h : X.IsCarriedTo Y) (h' : Y.IsCarriedTo Z) : X.IsCarriedTo Z := by
  obtain ⟨φ, Φ, ho, hf, hp, hs, hΘ⟩ := h
  obtain ⟨φ', Φ', ho', hf', hp', hs', hΘ'⟩ := h'
  refine ⟨φ.trans φ', Φ.trans Φ', fun x => ?_, fun x v => ?_,
    fun p => (hp' _).trans (congrArg φ' (hp p)),
    fun a p => (congrArg Φ' (hs a p)).trans (hs' a _), fun p v => ?_⟩
  · obtain ⟨A, hA, hx⟩ := ho x
    obtain ⟨B, hB, hy⟩ := ho' (φ x)
    let A' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
    let B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := B
    refine ⟨A'.trans B', fun v => ?_, ?_⟩
    · refine (congrArg B' (hA v)).trans ((hB _).trans ?_)
      exact (mfderiv_comp_apply x (φ'.mdifferentiable (by simp) _)
        (φ.mdifferentiable (by simp) _) v).symm
    · have hx' := (reindex_self (V := EuclideanSpace ℝ (Fin 3)) _ _).symm.trans hx
      have hy' := (reindex_self (V := EuclideanSpace ℝ (Fin 3)) _ _).symm.trans hy
      refine (reindex_self _ _).trans (Eq.trans ?_ hy')
      refine Eq.trans ?_ (congrArg (fun z : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) => _root_.Orientation.map _ B' z) hx')
      induction (X.manifold.orientation.toFun x) using Module.Ray.ind with
      | h v hv => rfl
  · refine (hf' (φ x) v).trans ((congrArg _ (hf x v)).trans ?_)
    exact (mfderiv_comp_apply x (φ'.mdifferentiable (by simp) _)
      (φ.mdifferentiable (by simp) _) _).symm
  · refine Eq.trans ?_ ((hΘ' (Φ p) _).trans (hΘ p v))
    exact congrArg (Z.form (Φ' (Φ p))) (mfderiv_comp_apply p (Φ'.mdifferentiable (by simp) _)
      (Φ.mdifferentiable (by simp) _) v)

/-- The element of order two. -/
def flip₂ : Two := Multiplicative.ofAdd (1 : ZMod 2)

theorem flip₂_mul_self : flip₂ * flip₂ = 1 := rfl

/-- The exchange of the two sheets. -/
def exchange : sheets.E ≃ₘ⟮𝓡 3, 𝓡 3⟯ sheets.E where
  toFun p := op flip₂ • p
  invFun p := op flip₂ • p
  left_inv p := by
    show op flip₂ • op flip₂ • p = p
    rw [smul_smul, ← op_mul, flip₂_mul_self, op_one, one_smul]
  right_inv p := by
    show op flip₂ • op flip₂ • p = p
    rw [smul_smul, ← op_mul, flip₂_mul_self, op_one, one_smul]
  contMDiff_toFun := contMDiff_smul_sheets _
  contMDiff_invFun := contMDiff_smul_sheets _

/-- Example: the bundle of the example has a gauge transformation that moves points, the exchange of
the sheets. -/
theorem exists_exchange :
    ∃ Φ : sheets.E ≃ₘ⟮𝓡 3, 𝓡 3⟯ sheets.E, (∀ p, sheets.proj (Φ p) = sheets.proj p) ∧
      (∀ (a : Two) p, Φ (op a • p) = op a • Φ p) ∧ ∃ p, Φ p ≠ p := by
  refine ⟨exchange, fun p => sheets.proj_smul (op flip₂) p, fun a p => ?_,
    ((⟨EuclideanSpace.single 0 1, by simp⟩, 1) : S3 × Two), fun h => ?_⟩
  · show op flip₂ • op a • p =
      op a • op flip₂ • p
    rw [smul_smul, smul_smul, ← op_mul, ← op_mul, mul_comm]
  · have h2 : ((1 : Two) * flip₂) = 1 := congrArg Prod.snd h
    rw [one_mul] at h2
    exact absurd (congrArg Multiplicative.toAdd h2) (by decide)

/-- Property: the framing turns every constant vector into a smooth vector field. -/
theorem contMDiff_framing (X : FramedFlatBundle 𝓘(ℝ, Zero3) Two) (c : EuclideanSpace ℝ (Fin 3)) :
    ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ fun x : X.manifold.carrier =>
      (⟨x, X.framing x c⟩ : TangentBundle (𝓡 3) X.manifold.carrier) := by
  have h := fun i => contMDiffOn_univ.1 (X.isLocalFrameOn_framing.contMDiffOn i)
  have h' := ContMDiff.sum_section (s := Finset.univ) fun i _ =>
    (contMDiff_const (c := c i)).smul_section (h i)
  refine h'.congr fun x => ?_
  congr 1
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr c, map_sum]
  simp

/-- The quaternion framing, doubled at the one point `p₀`. -/
def jumpFraming (p₀ p : S3) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  open scoped Classical in
  if p = p₀ then (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) 2 two_ne_zero).trans
    (Manifold.quatFrame p) else Manifold.quatFrame p

/-- Non-example: a framing that jumps at a point is not smooth, so it frames nothing. -/
theorem not_contMDiff_jumpFraming (p₀ : S3) :
    ¬ ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ fun x : S3 =>
      (⟨x, jumpFraming p₀ x (EuclideanSpace.single 0 1)⟩ : TangentBundle (𝓡 3) S3) := by
  classical
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  intro h
  have hT := (((contMDiff_coe_sphere (n := 3)).of_le le_top).contMDiff_tangentMap
    (m := ∞) le_rfl).comp h
  have hc : Continuous fun p : S3 =>
      ‖mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) p
        (jumpFraming p₀ p (EuclideanSpace.single 0 1))‖ :=
    continuous_norm.comp (continuous_snd.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).continuous.comp
        hT.continuous))
  have hv : ∀ p, ‖mvfderiv (𝓡 3) (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) p
      (jumpFraming p₀ p (EuclideanSpace.single 0 1))‖ = if p = p₀ then 2 else 1 := by
    intro p
    have h1 : ‖Manifold.quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single 0 1)‖ =
        1 := by
      rw [norm_eq_sqrt_real_inner, Manifold.inner_quatMul_quatMul, norm_eq_of_mem_sphere p]
      simp
    by_cases hp : p = p₀
    · rw [jumpFraming, if_pos hp, if_pos hp]
      have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => ‖(2 : ℝ) • z‖)
        (Manifold.mvfderiv_coe_quatFrame p (EuclideanSpace.single 0 1))
      simp only [norm_smul, h1, mul_one, Real.norm_eq_abs, abs_two] at h2
      refine Eq.trans ?_ h2
      rw [show ((LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 3)) 2 two_ne_zero).trans
          (Manifold.quatFrame p)) (EuclideanSpace.single 0 1) =
        (2 : ℝ) • Manifold.quatFrame p (EuclideanSpace.single 0 1) from
          (Manifold.quatFrame p).map_smul 2 _,
        map_smul, norm_smul, Real.norm_eq_abs, abs_two]
    · rw [jumpFraming, if_neg hp, if_neg hp]
      exact (congrArg norm (Manifold.mvfderiv_coe_quatFrame p _)).trans h1
  have ho : IsOpen ({p₀} : Set S3) := by
    convert (isOpen_Ioi (a := (3 / 2 : ℝ))).preimage hc using 1
    ext p
    simp only [mem_singleton_iff, mem_preimage, mem_Ioi, hv]
    by_cases hp : p = p₀ <;> simp [hp] <;> norm_num
  have : PreconnectedSpace S3 := Subtype.preconnectedSpace
    (isPreconnected_sphere (by
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]; simp) 0 1)
  have h1 : ({p₀} : Set S3) = univ :=
    (isClopen_iff.1 ⟨isClosed_singleton, ho⟩).resolve_left (singleton_ne_empty p₀)
  have h2 : -p₀ ∈ ({p₀} : Set S3) := by rw [h1]; exact mem_univ _
  exact ne_neg_of_mem_unit_sphere ℝ p₀ h2.symm

/-- Property: the curvature of the pull-back of the form to any manifold is zero. -/
theorem curvatureForm_pullback_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (X : FramedFlatBundle I G) {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type} [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N] [ChartedSpace K N]
    [IsManifold J 1 N] [IsManifold J ∞ N] {s : N → X.bundle.E}
    (hs : ContMDiff J (𝓡 X.dim) 2 s) (x : N) (v w : TangentSpace J x) :
    LieGroup.curvatureForm I J (fun y => X.form (s y) ∘L mfderiv J (𝓡 X.dim) s y) x v w = 0 :=
  FlatConnectionSanity.curvatureForm_pullback_eq_zero_of_isFlatConnection X.isFlat hs x v w

/-- Property: at every point the form takes every value of the Lie algebra. -/
theorem surjective_form {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] (X : FramedFlatBundle I G) (p : X.bundle.E) :
    Function.Surjective (X.form p) :=
  fun ξ => ⟨_, X.mem_connections.vertical p ξ⟩

/-- Example: the torus with its coordinate framing, the bundle of the non-zero quaternions and a
potential with commuting values. -/
def framedTorus (L : R3 →L[ℝ] Quat) (hL : ∀ u u', L u * L u' = L u' * L u) :
    FramedFlatBundle 𝓘(ℝ, Quat) Quatˣ where
  manifold := torus
  framing := TorusQuaternion.framing
  isLocalFrameOn_framing := TorusQuaternion.isLocalFrameOn_framing
  dim := 7
  bundle := TorusQuaternion.bundle
  isSmooth := isSmooth_bundle
  form := TorusQuaternion.form L
  mem_connections := form_mem L
  isFlat := (isFlatConnection_iff L).2 hL

/-- Non-example: nothing of the kind has a connection diffeomorphic to the one of potential
`i dt₀ + j dt₁` on the torus. -/
theorem not_exists_twoAxes :
    ¬ ∃ (X : FramedFlatBundle 𝓘(ℝ, Quat) Quatˣ)
      (Φ : X.bundle.E ≃ₘ⟮𝓡 X.dim, 𝓡 7⟯ TorusQuaternion.bundle.E), ∀ p v,
      TorusQuaternion.form twoAxes (Φ p) (mfderiv (𝓡 X.dim) (𝓡 7) Φ p v) = X.form p v := by
  rintro ⟨X, Φ, hΘ⟩
  refine not_isFlatConnection_twoAxes fun q v w => ?_
  have h := curvatureForm_pullback_eq_zero X (J := 𝓡 7) (N := TorusQuaternion.bundle.E)
    (s := Φ.symm) (Φ.symm.contMDiff.of_le ENat.LEInfty.out) q v w
  rwa [show (fun y => X.form (Φ.symm y) ∘L mfderiv (𝓡 7) (𝓡 X.dim) Φ.symm y) =
    TorusQuaternion.form twoAxes from funext fun y => ContinuousLinearMap.ext fun u => by
      refine (hΘ (Φ.symm y) _).symm.trans ?_
      have h1 := mfderiv_comp_apply y (Φ.mdifferentiable (by simp) _)
        (Φ.symm.mdifferentiable (by simp) y) u
      rw [show (Φ ∘ Φ.symm : TorusQuaternion.bundle.E → TorusQuaternion.bundle.E) = id from
        funext Φ.apply_symm_apply, mfderiv_id] at h1
      erw [← h1, Φ.apply_symm_apply]
      rfl] at h

/-- Property: being carried along is symmetric. -/
theorem isCarriedTo_symm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {X Y : FramedFlatBundle I G}
    (h : X.IsCarriedTo Y) : Y.IsCarriedTo X := by
  obtain ⟨φ, Φ, ho, hf, hp, hs, hΘ⟩ := h
  refine ⟨φ.symm, Φ.symm, Manifold.Orientation.Preserves.diffeomorph_symm ho, fun y v => ?_,
    fun q => ?_, fun a q => ?_, fun q w => ?_⟩
  · obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨_, φ.apply_symm_apply y⟩
    rw [hf x v]
    refine Eq.trans ?_ (mfderiv_comp_apply x (φ.symm.mdifferentiable (by simp) _)
      (φ.mdifferentiable (by simp) _) _)
    rw [show (φ.symm ∘ φ : X.manifold.carrier → X.manifold.carrier) = id from
      funext φ.symm_apply_apply, mfderiv_id, φ.symm_apply_apply]
    rfl
  · obtain ⟨p, rfl⟩ : ∃ p, Φ p = q := ⟨_, Φ.apply_symm_apply q⟩
    rw [Φ.symm_apply_apply, hp, φ.symm_apply_apply]
  · obtain ⟨p, rfl⟩ : ∃ p, Φ p = q := ⟨_, Φ.apply_symm_apply q⟩
    rw [← hs, Φ.symm_apply_apply, Φ.symm_apply_apply]
  · refine (hΘ (Φ.symm q) _).symm.trans ?_
    have h1 := mfderiv_comp_apply q (Φ.mdifferentiable (by simp) _)
      (Φ.symm.mdifferentiable (by simp) q) w
    rw [show (Φ ∘ Φ.symm : Y.bundle.E → Y.bundle.E) = id from funext Φ.apply_symm_apply,
      mfderiv_id] at h1
    rw [← h1, Φ.apply_symm_apply]
    rfl

/-- Property: the gauge transformation by a constant `g` carries the potential `g⁻¹ L g` to
`L`. -/
theorem isCarriedTo_conj (g : Quatˣ) (L : R3 →L[ℝ] Quat)
    (hL : ∀ u u', L u * L u' = L u' * L u) :
    (framedTorus (conj g L) (commute_conj g hL)).IsCarriedTo (framedTorus L hL) := by
  refine ⟨Diffeomorph.refl _ _ _, leftMul g, fun x => ?_, fun x v => ?_, fun p => ?_,
    fun a p => leftMul_smul g a p, fun p v => form_leftMul g L p v⟩
  · exact preservesAt_refl torus.orientation x
  · exact (congrArg (fun T => T (TorusQuaternion.framing x v))
      (mfderiv_id (I := 𝓡 3) (x := x))).symm
  · exact proj_leftMul g p

/-- The unit `1 + j`. -/
def onePlusJ : Quatˣ :=
  Units.mk0 (1 + qj) fun h => by
    have h' := congrArg (fun q : Quat => q.re) h
    rw [Quaternion.re_add] at h'
    exact one_ne_zero (α := ℝ) ((add_zero (1 : ℝ)).symm.trans h')

/-- Conjugation by `1 + j` takes `i` to `k`. -/
theorem conj_onePlusJ : conj onePlusJ (axis qi 0) = axis qk 0 := by
  refine ContinuousLinearMap.ext fun u => ?_
  have h : qi * (onePlusJ : Quat) = (onePlusJ : Quat) * qk := by
    show qi * (1 + qj) = (1 + qj) * qk
    rw [mul_add, add_mul, mul_one, one_mul]
    ext
    · rw [Quaternion.re_add, Quaternion.re_add, Quaternion.re_mul, Quaternion.re_mul]
      simp [qi, qj, qk]
    · rw [Quaternion.imI_add, Quaternion.imI_add, Quaternion.imI_mul, Quaternion.imI_mul]
      simp [qi, qj, qk]
    · rw [Quaternion.imJ_add, Quaternion.imJ_add, Quaternion.imJ_mul, Quaternion.imJ_mul]
      simp [qi, qj, qk]
    · rw [Quaternion.imK_add, Quaternion.imK_add, Quaternion.imK_mul, Quaternion.imK_mul]
      simp [qi, qj, qk]
  rw [conj_apply, axis_apply, axis_apply, smul_mul_assoc, mul_smul_comm, h,
    Units.inv_mul_cancel_left]

/-- Example: the potential `k dt₀` is carried to `i dt₀`. -/
theorem isCarriedTo_k_i :
    (framedTorus (axis qk 0) (commute_axis qk 0)).IsCarriedTo
      (framedTorus (axis qi 0) (commute_axis qi 0)) := by
  have h := isCarriedTo_conj onePlusJ (axis qi 0) (commute_axis qi 0)
  simpa only [conj_onePlusJ] using h

/-- Non-example: the product connection is not carried to the connection of potential
`π i dt₀`. -/
theorem not_isCarriedTo_holonomy :
    ¬ (framedTorus (axis 0 0) (commute_axis 0 0)).IsCarriedTo
      (framedTorus (axis (Real.pi • qi) 0) (commute_axis _ 0)) := by
  rintro ⟨φ, Φ, -, -, hp, -, hΘ⟩
  refine not_exists_pullback ⟨φ, Φ, hp, fun p v => (hΘ p v).trans ?_⟩
  show TorusQuaternion.form (axis 0 0) p v = TorusQuaternion.form 0 p v
  rw [show axis (0 : Quat) 0 = 0 from
    ContinuousLinearMap.ext fun u => (axis_apply 0 0 u).trans (smul_zero _)]

/-- Example: three-space over the torus, where the lattice acts by translations with the sign
`c`. -/
def latticeTorus (c : ℤˣ) : FramedFlatBundle 𝓘(ℝ, Zero3) TorusLattice.Lattice where
  manifold := torus
  framing := TorusQuaternion.framing
  isLocalFrameOn_framing := TorusQuaternion.isLocalFrameOn_framing
  dim := 3
  bundle := TorusLattice.bundle c
  isSmooth := TorusLattice.isSmooth_bundle c
  form := TorusLattice.form c
  mem_connections := TorusLattice.form_mem c
  isFlat := fun _ _ _ => Subsingleton.elim (α := Zero3) _ _

/-- Non-example: three-space, where the lattice acts by translations, is not carried to three-space
with the opposite action, although the two have the same total space, projection and connection. -/
theorem not_isCarriedTo_opposite :
    ¬ (latticeTorus 1).IsCarriedTo (latticeTorus (-1)) := by
  rintro ⟨φ, Φ, -, hf, hp, hs, -⟩
  let Ψ : R3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ R3 := Φ
  refine TorusLattice.not_exists_equivariant (φ := φ) (Φ := Ψ) hf hp fun g p => ?_
  have h : Ψ (p + ((1 : ℤˣ) : ℤ) • TorusLattice.vec g) =
      Ψ p + ((-1 : ℤˣ) : ℤ) • TorusLattice.vec g := hs g p
  simpa [sub_eq_add_neg] using h

/-- Example: three-space over the torus with twice the coordinate framing. -/
def doubledTorus : FramedFlatBundle 𝓘(ℝ, Zero3) TorusLattice.Lattice :=
  let A : R3 ≃ₗ[ℝ] R3 := LinearEquiv.smulOfNeZero ℝ R3 2 two_ne_zero
  let B := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map A
  have hB (i : Fin 3) : A (EuclideanSpace.single i 1) = B i := by simp [B]
  { latticeTorus 1 with
    framing := fun x => A.trans (TorusQuaternion.framing x)
    isLocalFrameOn_framing :=
      { linearIndependent := fun _ => (funext hB : (fun i => A (EuclideanSpace.single i 1)) = B) ▸
          B.linearIndependent
        generating := fun _ => ((funext hB : (fun i => A (EuclideanSpace.single i 1)) = B) ▸
          B.span_eq).ge
        contMDiffOn := fun i =>
          (contMDiff_constSection (A (EuclideanSpace.single i 1))).contMDiffOn } }

/-- A diffeomorphism of three-space over a diffeomorphism of the torus that doubles the coordinate
framing doubles vectors, so it does not commute with the addition of vectors of the lattice. -/
private theorem not_equivariant_of_doubled {φ : T3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ T3} {Φ : R3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ R3}
    (hf : ∀ x v, TorusQuaternion.framing (φ x) ((2 : ℝ) • v) =
      mfderiv (𝓡 3) (𝓡 3) φ x (TorusQuaternion.framing x v))
    (hp : ∀ p, FlatTorus.proj (Φ p) = φ (FlatTorus.proj p)) :
    ¬ ∀ (g : TorusLattice.Lattice) p,
      Φ (p + TorusLattice.vec g) = Φ p + TorusLattice.vec g := by
  intro h
  have hF (p : R3) : HasFDerivAt (fun q => Φ q - (2 : ℝ) • q) (0 : R3 →L[ℝ] R3) p := by
    have h1 : fderiv ℝ Φ p = (2 : ℝ) • ContinuousLinearMap.id ℝ R3 := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h2 := mfderiv_comp_apply p
        ((FlatTorus.contMDiff_proj 1 (Φ p)).mdifferentiableAt one_ne_zero)
        (Φ.mdifferentiable (by simp) p) v
      have h3 := mfderiv_comp_apply p (φ.mdifferentiable (by simp) (FlatTorus.proj p))
        ((FlatTorus.contMDiff_proj 1 p).mdifferentiableAt one_ne_zero) v
      rw [FlatTorus.mfderiv_proj, show (FlatTorus.proj ∘ Φ : R3 → T3) = φ ∘ FlatTorus.proj from
        funext hp, h3, FlatTorus.mfderiv_proj, mfderiv_eq_fderiv] at h2
      exact h2.symm.trans (hf (FlatTorus.proj p) v).symm
    have h4 := ((Φ.contMDiff.contDiff.differentiable (by simp)) p).hasFDerivAt.fun_sub
      ((hasFDerivAt_id (𝕜 := ℝ) p).fun_const_smul (2 : ℝ))
    rwa [h1, sub_self] at h4
  obtain ⟨g, hg⟩ := @exists_ne _ (FlatTorus.nontrivial_ker_projHom 2) 1
  refine hg (TorusLattice.vec_injective (?_ : TorusLattice.vec g = 0))
  have h5 := is_const_of_fderiv_eq_zero (fun p => (hF p).differentiableAt)
    (fun p => (hF p).fderiv) (0 + TorusLattice.vec g) 0
  rw [h g 0, zero_add, smul_zero, two_smul] at h5
  simpa using h5

/-- Non-example: the torus with its coordinate framing is not carried to the torus with twice this
framing, although the manifold, the bundle and the connection are the same. -/
theorem not_isCarriedTo_doubled : ¬ (latticeTorus 1).IsCarriedTo doubledTorus := by
  rintro ⟨φ, Φ, -, hf, hp, hs, -⟩
  let Ψ : R3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ R3 := Φ
  refine not_equivariant_of_doubled (φ := φ) (Φ := Ψ) hf hp fun g p => ?_
  have h : Ψ (p + ((1 : ℤˣ) : ℤ) • TorusLattice.vec g) =
      Ψ p + ((1 : ℤˣ) : ℤ) • TorusLattice.vec g := hs g p
  simpa using h

end Gauge.FramedFlatBundleSanity

end

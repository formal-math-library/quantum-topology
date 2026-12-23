import Canon.Gauge.ChernSimonsTheory
import Canon.Gauge.ChernSimons.Sanity
import Canon.Manifold.Framing.Sanity
import Canon.Geometry.Manifold.ChernSimons.ReducedPhaseSpace.Sanity
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.FlatTorusHolonomy
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.Gauge.SimpleGroup
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz
import Canon.Lemmas.Manifold.Integral.ProductStokes.Core
import Canon.Lemmas.Manifold.TorusRealHomology

/-!
# Tests for classical Chern–Simons theory

* Gauge group `SU(2)`, and the same group written as the matrices `diag (g, g)`.
* Fields exist only for the orientation that the framing induces.
* The group `U(1)` is compact and not simply connected.
-/

noncomputable section

namespace Gauge.ChernSimonsTheorySanity

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Manifold CategoryTheory

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- The gauge group `SU(2)`. -/
abbrev su2 : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- `SU(2)` consists of invertible matrices. -/
theorem isUnit_su2 : ∀ g ∈ su2, IsUnit g := fun _ hg => isUnit_of_mem_specialUnitaryGroup hg

/-- `SU(2)` is simply connected. -/
instance : SimplyConnectedSpace su2 := simplyConnectedSpace_specialUnitaryGroup_two

/-- `SU(2)` is compact. -/
theorem isCompact_su2 : IsCompact (su2 : Set (Matrix (Fin 2) (Fin 2) ℂ)) :=
  isCompact_specialUnitaryGroup

/-- **A non-example.** The standard framing of the torus gives no field for the opposite
orientation. -/
theorem not_isFraming_neg
    (A : ChernSimonsField (-FlatTorus.orientation 3) su2) :
    A.framing.1 ≠ fun _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) :=
  fun h => (isFraming_flatTorus 3).not_neg (h ▸ A.framing.2)

/-- A field is more than its connection: the coordinate frame of the torus and its double carry
one connection and are different fields. -/
theorem exists_field_ne_of_connection_eq :
    ∃ A B : ChernSimonsField (FlatTorus.orientation 3) su2,
      A.connection = B.connection ∧ A ≠ B := by
  let D : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.smulOfNeZero ℝ _ (2 : ℝ) two_ne_zero
  let F : (q : FlatTorus 3) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q :=
    fun _ => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
  have hF : IsFraming (FlatTorus.orientation 3) F := isFraming_flatTorus 3
  have hD : IsFraming (FlatTorus.orientation 3) fun q => D.trans (F q) := by
    refine ⟨hF.1.comp (continuous_fst.prodMk (continuous_snd.const_smul (2 : ℝ))), fun p => ?_⟩
    have hdet :
        0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      rw [show (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        (2 : ℝ) • LinearMap.id from rfl, LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity
    refine Eq.trans ?_ (hF.2 p)
    show _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))) D
        ((Orientation.euclidean 3).toFun 0) =
      _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
        (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) ((Orientation.euclidean 3).toFun 0)
    rw [_root_.Orientation.map_refl]
    have : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)) :=
      FiniteDimensional.of_finrank_pos (by simp)
    exact (_root_.Orientation.map_eq_iff_det_pos _ D (Fintype.card_fin _)).2 hdet
  refine ⟨⟨⟨F, hF⟩, Connection.trivial _ _ _⟩, ⟨⟨_, hD⟩, Connection.trivial _ _ _⟩, rfl,
    fun h => ?_⟩
  have h1 := congrArg (fun A : ChernSimonsField (FlatTorus.orientation 3) su2 =>
    A.framing.1 (0 : FlatTorus 3) (EuclideanSpace.single 0 1)) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1
  change (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 =
    ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 at h2
  norm_num at h2

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The two-sphere is path connected. -/
theorem pathConnectedSpace_sphere :
    PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  exact isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one

/-- The element `-1` of `SU(2)`, as an element of the group of units of `SU(2)`. -/
def negOne : su2.units :=
  ⟨-1, by
    constructor <;>
    · simp [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.det_neg]⟩

/-- The gauge group is compact, as a group of units too. -/
instance compactSpace_units_su2 : CompactSpace su2.units := by
  have : CompactSpace su2 := isCompact_iff_compactSpace.1 isCompact_su2
  let f : su2 → su2.units := fun g =>
    ⟨⟨(g : Matrix (Fin 2) (Fin 2) ℂ), star (g : Matrix (Fin 2) (Fin 2) ℂ),
      Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1,
      Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1⟩,
      g.2, (star g).2⟩
  have hc : Continuous f :=
    Continuous.subtype_mk (Units.continuous_iff.2
      ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩) _
  have hs : Function.Surjective f := fun u =>
    ⟨⟨(u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ), u.2.1⟩, Subtype.ext (Units.ext rfl)⟩
  exact hs.compactSpace hc

/-! ### The representation and the level -/

section Representation

variable {n : ℕ}

/-- The matrix `diag (g, g)`. -/
def double : Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  (Matrix.reindexAlgEquiv ℝ ℂ finSumFinEquiv).toAlgHom.comp
  { toFun g := Matrix.fromBlocks g 0 0 g
    map_one' := Matrix.fromBlocks_one
    map_mul' g h := by simp [Matrix.fromBlocks_multiply]
    map_zero' := Matrix.fromBlocks_zero
    map_add' g h := by simp [Matrix.fromBlocks_add]
    commutes' r := by
      ext (i | i) (j | j) <;> simp [Matrix.algebraMap_matrix_apply] }

/-- The trace of `diag (g, g)`. -/
theorem trace_double (g : Matrix (Fin n) (Fin n) ℂ) : (double g).trace = 2 * g.trace := by
  show (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 0 g)).trace = _
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← finSumFinEquiv.sum_comp]
  simp [two_mul]

/-- The map to `diag (g, g)` is continuous. -/
def doubleL : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin (n + n)) (Fin (n + n)) ℂ :=
  LinearMap.toContinuousLinearMap (double (n := n)).toLinearMap

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The same connection, for the same group written as the matrices `diag (g, g)`. -/
def doubleConnection (A : Connection (𝓡 3) M G) :
    Connection (𝓡 3) M (G.map (double (n := n)).toRingHom.toMonoidHom) where
  toFun x := doubleL.compContinuousAlternatingMap (A x)
  smooth' := IsSmoothForm.clm_comp (L := fun _ => doubleL) contMDiff_const A.smooth'
  mem_lieAlgebra' x v t := by
    refine ⟨_, A.mem_lieAlgebra' x v t, ?_⟩
    show double _ = _
    rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (double (n := n)) (doubleL (n := n)).continuous _
      ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix (Fin n) (Fin n) ℂ)).symm ▸ edist_lt_top _ _)]
    exact congrArg NormedSpace.exp (map_smul double t _)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Products of forms go to products. -/
theorem wedgeOne_double {k : ℕ}
    (a : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (b : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
    wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ _)
      (fun x => doubleL.compContinuousAlternatingMap (a x))
      (fun x => doubleL.compContinuousAlternatingMap (b x)) =
    fun x => doubleL.compContinuousAlternatingMap
      (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ _) a b x) := by
  funext x
  ext1 v
  simp only [wedgeOne, wedgeOneAt]
  erw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  erw [ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 1
  exact (map_mul (double (n := n)) _ _).symm

/-- The Chern–Simons form doubles. -/
theorem form_double (A : Connection (𝓡 3) M G) :
    chernSimons.form (doubleConnection A) = (2 : ℝ) • chernSimons.form A := by
  have hd : extDeriv (𝓡 3) (doubleConnection A).toFun =
      fun x => doubleL.compContinuousAlternatingMap (extDeriv (𝓡 3) A.toFun x) :=
    funext fun x => extDeriv_comp_continuousLinearMap doubleL A.smooth' x
  have ha : (doubleConnection A).toFun =
    fun x => doubleL.compContinuousAlternatingMap (A.toFun x) := rfl
  funext x
  ext1 v
  unfold chernSimons.form
  rw [hd, ha, wedgeOne_double, wedgeOne_double, wedgeOne_double]
  have h (X Y : Matrix (Fin n) (Fin n) ℂ) :
      (doubleL X + (2 / 3 : ℝ) • doubleL Y).trace = (2 : ℝ) • (X + (2 / 3 : ℝ) • Y).trace := by
    rw [← map_smul, ← map_add]
    exact (trace_double _).trans (by simp [Complex.real_smul, mul_add])
  exact h _ _

/-- The group `U(1)`. -/
abbrev u1 : Submonoid (Matrix (Fin 1) (Fin 1) ℂ) := Matrix.unitaryGroup (Fin 1) ℂ

/-- The entry of a unitary matrix of size one has absolute value one. -/
theorem norm_u1 (g : u1) : ‖g.1 0 0‖ = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 g.2) 0) 0
  have h1 : g.1 0 0 * star (g.1 0 0) = 1 := by simpa [Matrix.mul_apply] using h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_star, norm_one] at h2
  nlinarith [norm_nonneg (g.1 0 0)]

/-- The unitary matrices of size one are the circle. -/
def u1Circle : u1 ≃ₜ Circle where
  toFun g := ⟨g.1 0 0, mem_sphere_zero_iff_norm.2 (norm_u1 g)⟩
  invFun z := ⟨Matrix.of fun _ _ => (z : ℂ), Matrix.mem_unitaryGroup_iff.2 <| by
    ext i j
    fin_cases i; fin_cases j
    have : (z : ℂ) * star (z : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    simpa [Matrix.mul_apply] using this⟩
  left_inv g := by
    ext i j
    fin_cases i; fin_cases j; rfl
  right_inv z := rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun _ => continuous_pi fun _ => continuous_subtype_val

/-- **The group `U(1)` is left out**: it is a compact group of matrices and not simply connected. -/
theorem not_simplyConnectedSpace_u1 : (∀ g ∈ u1, IsUnit g) ∧
    IsCompact (u1 : Set (Matrix (Fin 1) (Fin 1) ℂ)) ∧ ¬ SimplyConnectedSpace u1 := by
  refine ⟨fun g hg => (Unitary.toUnits (⟨g, hg⟩ : u1)).isUnit, ?_, fun h => ?_⟩
  · have : CompactSpace u1 := u1Circle.symm.compactSpace
    exact isCompact_iff_compactSpace.2 this
  · exact Circle.not_simplyConnectedSpace u1Circle.symm.toHomotopyEquiv.simplyConnectedSpace

end Representation

end Gauge.ChernSimonsTheorySanity

end

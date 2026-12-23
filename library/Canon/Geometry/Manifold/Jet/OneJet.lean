import Canon.Geometry.Manifold.GenericMap.Cerf
import Canon.Lemmas.Geometry.Manifold.JetBundle.SpaceTimeChart
import Canon.Lemmas.Geometry.Manifold.KernelFrame
import Canon.Lemmas.Topology.VectorBundle.SubbundleFrame
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Topology.VectorBundle.Constructions

/-!
# The kernel bundle over a first-order singular stratum of maps into `ℝ² × I`

A stratum `S_α`, `α = (0,0,1)` or `(0,1,1)`, of the 1-jets of maps `X → ℝ² × I` of a 3-manifold
`X` is cut out in every fibre `Hom(T_x X, T_y (ℝ² × I))` by rank conditions in which the base
point does not enter. Its normal bundle is therefore the quotient of the fibre by the tangent
space of the stratum in the fibre. For a map `f` with 2-jet `σ` over `S_α` at `x`, the
differential of `j¹f` at `x`, followed by this quotient, is `v ↦ [D²f(v, -)]`. Where this map has
maximal rank its kernel varies in a vector bundle.

## Main definitions

* `Manifold.JetSpace.StratumTangentBundle`: the bundle `C_α` of these kernels over `S_α^{(2),0}`,
  a subbundle of the pullback of `TX` with frames smooth in the coordinates of the jets.
-/

open Set Bundle Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.JetSpace

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (Fin 3 → ℝ) H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The symbols of the two first-order strata over which the kernel bundle is formed, told apart
by their middle entry: `(0,0,1)` and `(0,1,1)`. -/
abbrev KernelSymbol : Type := Fin 2

namespace KernelSymbol

/-- The symbol `(0,0,1)`. -/
@[match_pattern] def fold : KernelSymbol := 0

/-- The symbol `(0,1,1)`. -/
@[match_pattern] def morse : KernelSymbol := 1

/-- The stratum `S_α` of the 1-jets, in coordinates `(y₀, y₁, y₂)` of the target. -/
def stratum [FiniteDimensional ℝ E] : KernelSymbol → Set (JetSpace I I' M N 1)
  | fold => flagStratum 0 0 1
  | morse => flagStratum 0 1 1

/-- The projection of the target whose composite with the differential drops rank along `S_α`:
the identity for `(0,0,1)`, and `(y₀, y₁, y₂) ↦ (0, y₁, y₂)` for `(0,1,1)`. -/
def flagProjection : KernelSymbol → ((Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)
  | fold => ContinuousLinearMap.id ℝ _
  | morse => ContinuousLinearMap.pi ![0, ContinuousLinearMap.proj 1, ContinuousLinearMap.proj 2]

/-- The subspace on which the rank drops at a differential `φ` in `S_α`: the kernel of `φ` for
`(0,0,1)`, that of `φ` followed by `(y₀, y₁, y₂) ↦ (y₁, y₂)` for `(0,1,1)`. -/
def kernelDirections (α : KernelSymbol) (φ : E →L[ℝ] Fin 3 → ℝ) : Submodule ℝ E :=
  LinearMap.ker (α.flagProjection.comp φ).toLinearMap

/-- The tangent space at `φ` of the part of `S_α` in the fibre `Hom(T_x X, T_y N)`: the linear
maps taking the directions in which the rank drops into the image of `φ`. -/
def fibreTangent (α : KernelSymbol) (φ : E →L[ℝ] Fin 3 → ℝ) :
    Submodule ℝ (E →ₗ[ℝ] Fin 3 → ℝ) where
  carrier := {A | ∀ u ∈ α.kernelDirections φ, A u ∈ LinearMap.range φ.toLinearMap}
  add_mem' := fun hA hB u hu => add_mem (hA u hu) (hB u hu)
  zero_mem' := fun _ _ => zero_mem _
  smul_mem' := fun c _ hA u hu => Submodule.smul_mem _ c (hA u hu)

/-- The normal space of `S_α` at the 1-jet under a 2-jet. -/
abbrev NormalSpace (α : KernelSymbol) (σ : JetSpace I I' M N 2) : Type _ :=
  (E →ₗ[ℝ] Fin 3 → ℝ) ⧸ α.fibreTangent (differential one_le_two σ)

/-- The second derivative of a 2-jet as the map `v ↦ D²σ(v, -)`, the fibre part of the
differential of the 1-jet of a representative. -/
def secondDerivative (σ : JetSpace I I' M N 2) : E →ₗ[ℝ] E →ₗ[ℝ] Fin 3 → ℝ :=
  let D := iteratedDerivative 2 le_rfl σ
  LinearMap.mk₂ ℝ (fun v u => D ![v, u])
    (fun v₁ v₂ u => D.cons_add ![u] v₁ v₂)
    (fun c v u => D.cons_smul ![u] c v)
    (fun v u₁ u₂ => (D.curryLeft v).cons_add ![] u₁ u₂)
    (fun c v u => (D.curryLeft v).cons_smul ![] c u)

/-- The composite `T_x X → νS_α` of the differential of `j¹f` at `x` with the quotient by the
tangent space of `S_α`, as it depends on the 2-jet of `f`. -/
def normalMap (α : KernelSymbol) (σ : JetSpace I I' M N 2) : E →ₗ[ℝ] α.NormalSpace σ :=
  (α.fibreTangent (differential one_le_two σ)).mkQ ∘ₗ secondDerivative σ

/-- The locus `S_α^{(2),0}`: the 2-jets over `S_α` whose map to the normal space has minimal
corank, that is, the largest rank a map between these spaces can have. -/
def minimalCorankLocus [FiniteDimensional ℝ E] (α : KernelSymbol) :
    Set (JetSpace I I' M N 2) :=
  {σ | truncate one_le_two σ ∈ α.stratum ∧
    α.normalMap σ ∈ LinearMap.corankLocus ℝ E (α.NormalSpace σ) 0}

/-- The fibre of `C_α` over a 2-jet with source `x`: the kernel of the map `T_x X → νS_α`. -/
def normalKernel (α : KernelSymbol) (σ : JetSpace I I' M N 2) :
    Submodule ℝ (TangentSpace I σ.ends.1) :=
  LinearMap.ker (α.normalMap σ)

/-- The dimension of the normal space is that of `Hom` from the directions in which the rank
drops to the cokernel of the differential. -/
theorem finrank_normalSpace [FiniteDimensional ℝ E] (α : KernelSymbol) (σ : JetSpace I I' M N 2) :
    Module.finrank ℝ (α.NormalSpace σ) =
      Module.finrank ℝ (α.kernelDirections (differential one_le_two σ)) *
        Module.finrank ℝ (Cokernel one_le_two σ) := by
  set φ := differential one_le_two σ
  let K := α.kernelDirections φ
  let R : (E →ₗ[ℝ] Fin 3 → ℝ) →ₗ[ℝ] (K →ₗ[ℝ] (Fin 3 → ℝ) ⧸ LinearMap.range φ.toLinearMap) :=
    { toFun := fun A => (LinearMap.range φ.toLinearMap).mkQ ∘ₗ A ∘ₗ K.subtype
      map_add' := fun A B => by ext; simp
      map_smul' := fun c A => by ext; simp }
  have hker : LinearMap.ker R = α.fibreTangent φ := by
    ext A
    simp only [LinearMap.mem_ker, LinearMap.ext_iff]
    constructor
    · intro h u hu
      exact (Submodule.Quotient.mk_eq_zero _).1 (h ⟨u, hu⟩)
    · intro h u
      exact (Submodule.Quotient.mk_eq_zero _).2 (h u u.2)
  have hsurj : Function.Surjective R := by
    intro g
    obtain ⟨s, hs⟩ := (LinearMap.range φ.toLinearMap).mkQ.exists_rightInverse_of_surjective
      (Submodule.range_mkQ _)
    obtain ⟨A, hA⟩ := (s ∘ₗ g).exists_extend
    refine ⟨A, LinearMap.ext fun u => ?_⟩
    have h1 : A u = s (g u) := LinearMap.congr_fun hA u
    change (LinearMap.range φ.toLinearMap).mkQ (A u) = g u
    rw [h1]
    exact LinearMap.congr_fun hs (g u)
  have e := LinearMap.quotKerEquivOfSurjective R hsurj
  rw [hker] at e
  rw [e.finrank_eq, Module.finrank_linearMap]

/-- On a 3-manifold the directions in which the rank drops along `S_α` have dimension `1` for
`(0,0,1)` and `2` for `(0,1,1)`, and the cokernel of the differential is a line. -/
theorem finrank_of_mem_stratum [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (α : KernelSymbol) {σ : JetSpace I I' M N 2} (hσ : truncate one_le_two σ ∈ α.stratum) :
    Module.finrank ℝ (α.kernelDirections (differential one_le_two σ)) = α.val + 1 ∧
      Module.finrank ℝ (Cokernel one_le_two σ) = 1 := by
  have hdt : differential le_rfl (truncate one_le_two σ) = differential one_le_two σ :=
    Quotient.inductionOn σ fun _ => rfl
  set φ := differential one_le_two σ with hφ
  let p : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
    ContinuousLinearMap.pi fun i : Fin 2 => ContinuousLinearMap.proj i.succ
  obtain ⟨hp, hd⟩ :
      Module.finrank ℝ (LinearMap.range (p.comp φ : E →ₗ[ℝ] Fin 2 → ℝ)) + α.val = 2 ∧
        Module.finrank ℝ (LinearMap.range (φ : E →ₗ[ℝ] Fin 3 → ℝ)) + 1 = 3 := by
    fin_cases α <;>
    · obtain ⟨⟨-, h⟩, h'⟩ := hσ
      change Module.finrank ℝ _ + _ = min _ (Module.finrank ℝ (Fin 2 → ℝ)) at h
      change Module.finrank ℝ _ + _ = min _ (Module.finrank ℝ (Fin 3 → ℝ)) at h'
      rw [Module.finrank_fin_fun, hdt, hdim] at h h'
      exact ⟨h, h'⟩
  have hn := LinearMap.finrank_range_add_finrank_ker (φ : E →ₗ[ℝ] Fin 3 → ℝ)
  have hnp := LinearMap.finrank_range_add_finrank_ker (p.comp φ : E →ₗ[ℝ] Fin 2 → ℝ)
  refine ⟨?_, ?_⟩
  · have e₁ : Module.finrank ℝ (LinearMap.ker (φ : E →ₗ[ℝ] Fin 3 → ℝ)) = 1 := by omega
    have e₂ : Module.finrank ℝ (LinearMap.ker (p.comp φ : E →ₗ[ℝ] Fin 2 → ℝ)) = α.val + 1 := by
      omega
    fin_cases α
    · exact e₁
    · have e : kernelDirections morse φ = LinearMap.ker (p.comp φ).toLinearMap :=
        Submodule.ext fun u => by
          simp [kernelDirections, flagProjection, p, funext_iff, Fin.forall_fin_succ]
      change Module.finrank ℝ (kernelDirections morse φ) = _
      rw [e]
      exact e₂
  · have h := Submodule.finrank_quotient_add_finrank
      (LinearMap.range (φ : E →ₗ[ℝ] Fin 3 → ℝ))
    rw [Module.finrank_fin_fun] at h
    unfold Cokernel
    rw [← hφ]
    omega

/-- Over the locus of minimal corank of a 3-manifold the kernel is a plane for `(0,0,1)` and a
line for `(0,1,1)`. -/
theorem finrank_ker_normalMap [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 3)
    (α : KernelSymbol) {σ : JetSpace I I' M N 2} (hσ : σ ∈ α.minimalCorankLocus) :
    Module.finrank ℝ (LinearMap.ker (α.normalMap σ)) = 2 - α.val := by
  obtain ⟨h1, h2⟩ := α.finrank_of_mem_stratum hdim hσ.1
  have h := hσ.2
  simp only [LinearMap.corankLocus, mem_ofPred_eq, finrank_normalSpace, h1, h2, hdim] at h
  have := LinearMap.finrank_range_add_finrank_ker (α.normalMap σ)
  have := α.isLt
  omega

/-- A vector is in the kernel exactly when its second derivatives along the directions in which
the rank drops lie in the image of the differential. -/
theorem mem_ker_normalMap (α : KernelSymbol) (σ : JetSpace I I' M N 2) (v : E) :
    v ∈ LinearMap.ker (α.normalMap σ) ↔ ∀ u ∈ α.kernelDirections (differential one_le_two σ),
      iteratedDerivative 2 le_rfl σ ![v, u] ∈
        LinearMap.range (differential one_le_two σ).toLinearMap := by
  rw [LinearMap.mem_ker]
  exact Submodule.Quotient.mk_eq_zero _

end KernelSymbol

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

variable [FiniteDimensional ℝ E]

/-- The source projection of the locus of minimal corank. -/
def KernelSymbol.sourceMap (α : KernelSymbol) : C(↥(α.minimalCorankLocus :
    Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2)), M) :=
  ⟨fun σ => σ.1.ends.1,
    ((continuous_ends I spaceTimeModel 2).comp continuous_subtype_val).fst⟩

/-- The first two derivatives of a jet `σ` in the preferred charts at the source and the target of
a jet `σ₀`. -/
def KernelSymbol.derivativesNear (α : KernelSymbol) (σ₀ σ : ↥(α.minimalCorankLocus :
    Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2))) :
    (E →L[ℝ] Fin 3 → ℝ) × (E →L[ℝ] E →L[ℝ] Fin 3 → ℝ) :=
  (differentialIn (chartAt H σ₀.1.ends.1)
      (chartAt (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) σ₀.1.ends.2) σ.1,
    secondDerivativeIn (chartAt H σ₀.1.ends.1)
      (chartAt (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) σ₀.1.ends.2) σ.1)

/-- A family of subspaces of the tangent spaces at the sources has smooth frames: near every jet,
read in the preferred charts there, its subspaces have bases which are smooth functions of the
coordinates of the jets. -/
def KernelSymbol.HasSmoothFrames (α : KernelSymbol) (r : ℕ)
    (C : ∀ σ : ↥(α.minimalCorankLocus :
      Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2)),
      Submodule ℝ (TangentSpace I σ.1.ends.1)) : Prop :=
  ∀ σ₀, ∃ g : Fin r → (E →L[ℝ] Fin 3 → ℝ) × (E →L[ℝ] E →L[ℝ] Fin 3 → ℝ) → E,
    (∀ i, ContDiffAt ℝ ∞ (g i) (α.derivativesNear I M σ₀ σ₀)) ∧
    ∀ᶠ σ in 𝓝 σ₀, σ.1.ends.1 ∈ (chartAt H σ₀.1.ends.1).source ∧
      LinearIndependent ℝ (fun i => g i (α.derivativesNear I M σ₀ σ)) ∧
      (show Submodule ℝ E from C σ) = Submodule.span ℝ (range fun i =>
        tangentCoordChange I σ₀.1.ends.1 σ.1.ends.1 σ.1.ends.1
          (g i (α.derivativesNear I M σ₀ σ)))

/-- The kernels over the locus of minimal corank have smooth frames. -/
theorem KernelSymbol.hasSmoothFrames_normalKernel (hdim : Module.finrank ℝ E = 3)
    (α : KernelSymbol) :
    α.HasSmoothFrames I M (2 - α.val) fun σ => α.normalKernel σ.1 := by
  intro σ₀
  set x₀ := σ₀.1.ends.1 with hx₀
  set y₀ := σ₀.1.ends.2 with hy₀
  set e := chartAt H x₀
  set e' := chartAt (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) y₀
  have he : e ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  have he' : e' ∈ IsManifold.maximalAtlas spaceTimeModel ∞ _ :=
    IsManifold.chart_mem_maximalAtlas y₀
  have hends : Continuous fun σ : ↥(α.minimalCorankLocus :
      Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2)) => σ.1.ends :=
    (continuous_ends I spaceTimeModel 2).comp continuous_subtype_val
  have hnear : ∀ᶠ σ in 𝓝 σ₀, σ.1.ends.1 ∈ e.source ∧ σ.1.ends.2 ∈ e'.source :=
    ((hends.fst.continuousAt).eventually (e.open_source.mem_nhds (mem_chart_source H x₀))).and
      ((hends.snd.continuousAt).eventually (e'.open_source.mem_nhds (mem_chart_source _ y₀)))
  let φ := fun σ : ↥(α.minimalCorankLocus :
      Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2)) =>
    differentialIn e e' σ.1
  let D := fun σ : ↥(α.minimalCorankLocus :
      Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2)) =>
    secondDerivativeIn e e' σ.1
  have hcont : ∀ᶠ σ in 𝓝 σ₀, ContinuousAt φ σ ∧ ContinuousAt D σ := by
    filter_upwards [hnear] with σ hσ
    obtain ⟨h1, h2⟩ := continuousAt_differentialIn_secondDerivativeIn he he' hσ.1 hσ.2
    exact ⟨h1.comp continuousAt_subtype_val, h2.comp continuousAt_subtype_val⟩
  -- the change to the preferred charts
  have hchange : ∀ σ, σ.1.ends.1 ∈ e.source → σ.1.ends.2 ∈ e'.source → ∃ T : E ≃ₗ[ℝ] E,
      (∀ v, T v = tangentCoordChange I σ.1.ends.1 x₀ σ.1.ends.1 v) ∧
      (∀ w, T.symm w = tangentCoordChange I x₀ σ.1.ends.1 σ.1.ends.1 w) ∧
      α.kernelDirections (differential one_le_two σ.1) =
        (α.kernelDirections (φ σ)).comap T.toLinearMap ∧
      Module.finrank ℝ (LinearMap.range (differential one_le_two σ.1).toLinearMap) =
        Module.finrank ℝ (LinearMap.range (φ σ).toLinearMap) ∧
      ∀ v, v ∈ LinearMap.ker (α.normalMap σ.1) ↔ ∀ u ∈ α.kernelDirections (φ σ),
        D σ (T v) u ∈ LinearMap.range (φ σ).toLinearMap := by
    intro σ hx hy
    obtain ⟨ε, hε, hd, hdd⟩ := exists_derivatives_eq_chart one_le_two le_rfl x₀ y₀ hx hy
    set x := σ.1.ends.1 with hxdef
    have hxx : x ∈ (extChartAt I x).source := mem_extChartAt_source x
    have hx₀' : x ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    let T : E ≃ₗ[ℝ] E :=
      { toFun := tangentCoordChange I x x₀ x
        map_add' := map_add _
        map_smul' := map_smul _
        invFun := tangentCoordChange I x₀ x x
        left_inv := fun v => (tangentCoordChange_comp ⟨⟨hxx, hx₀'⟩, hxx⟩).trans
          (tangentCoordChange_self hxx)
        right_inv := fun v => (tangentCoordChange_comp ⟨⟨hx₀', hxx⟩, hx₀'⟩).trans
          (tangentCoordChange_self hx₀') }
    have hzero : ∀ z : Fin 3 → ℝ, ε * z = 0 ↔ z = 0 := fun z => by
      simp [funext_iff, hε]
    have hπ : ∀ z, α.flagProjection (ε * z) = ε * α.flagProjection z := fun z => by
      fin_cases α
      · rfl
      · funext i
        fin_cases i <;> simp [flagProjection]
    have hd' : ∀ v, differential one_le_two σ.1 v = ε * φ σ (T v) := hd
    have hrange : ∀ z, ε * z ∈ LinearMap.range (differential one_le_two σ.1).toLinearMap ↔
        z ∈ LinearMap.range (φ σ).toLinearMap := fun z => by
      constructor
      · rintro ⟨v, hv⟩
        refine ⟨T v, funext fun i => mul_left_cancel₀ (hε i) ?_⟩
        exact congrFun ((hd' v).symm.trans hv) i
      · rintro ⟨w, rfl⟩
        exact ⟨T.symm w, (hd' _).trans (by rw [T.apply_symm_apply]; rfl)⟩
    have hK : α.kernelDirections (differential one_le_two σ.1) =
        (α.kernelDirections (φ σ)).comap T.toLinearMap := by
      ext u
      change α.flagProjection (differential one_le_two σ.1 u) = 0 ↔
        α.flagProjection (φ σ (T u)) = 0
      rw [hd', hπ, hzero]
    refine ⟨T, fun v => rfl, fun w => rfl, hK, ?_, fun v => ?_⟩
    · let L : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ := LinearMap.pi fun i => ε i • LinearMap.proj i
      have hL : Function.Injective L := fun a b h =>
        funext fun i => mul_left_cancel₀ (hε i) (congrFun h i)
      have : LinearMap.range (differential one_le_two σ.1).toLinearMap =
          (LinearMap.range (φ σ).toLinearMap).map L := by
        refine le_antisymm ?_ ?_
        · rintro _ ⟨v, rfl⟩
          exact ⟨φ σ (T v), ⟨T v, rfl⟩, (hd' v).symm⟩
        · rintro _ ⟨z, hz, rfl⟩
          exact (hrange z).2 hz
      rw [this]
      exact (Submodule.equivMapOfInjective L hL _).finrank_eq.symm
    · rw [KernelSymbol.mem_ker_normalMap, hK]
      constructor
      · intro h u hu
        obtain ⟨w, hw⟩ := hdd v (T.symm u)
        have h' := h (T.symm u) (by simpa using hu)
        rw [hw, ← mul_add, hrange] at h'
        change D σ (T v) (T (T.symm u)) + φ σ w ∈ _ at h'
        rw [T.apply_symm_apply] at h'
        exact (Submodule.add_mem_iff_left _ (LinearMap.mem_range_self (φ σ).toLinearMap w)).1 h'
      · intro h u hu
        obtain ⟨w, hw⟩ := hdd v u
        rw [hw, ← mul_add, hrange]
        exact Submodule.add_mem _ (h (T u) hu) (LinearMap.mem_range_self (φ σ).toLinearMap w)
  -- ranks
  have hKrank : ∀ σ, σ.1.ends.1 ∈ e.source → σ.1.ends.2 ∈ e'.source →
      Module.finrank ℝ (α.kernelDirections (φ σ)) =
        Module.finrank ℝ (α.kernelDirections (differential one_le_two σ.1)) ∧
      Module.finrank ℝ (LinearMap.range (φ σ).toLinearMap) =
        Module.finrank ℝ (LinearMap.range (differential one_le_two σ.1).toLinearMap) := by
    intro σ hx hy
    obtain ⟨T, -, -, hK, hR, -⟩ := hchange σ hx hy
    refine ⟨?_, hR.symm⟩
    rw [hK, Submodule.comap_equiv_eq_map_symm]
    exact (T.symm.finrank_map_eq _).symm
  have h₀ := hnear.self_of_nhds
  have hdims := fun (σ : ↥(α.minimalCorankLocus :
      Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2))) =>
    α.finrank_of_mem_stratum hdim σ.2.1
  have hπrank : ∀ᶠ σ in 𝓝 σ₀,
      Module.finrank ℝ (LinearMap.range (α.flagProjection.comp (φ σ)).toLinearMap) =
        Module.finrank ℝ (LinearMap.range (α.flagProjection.comp (φ σ₀)).toLinearMap) := by
    filter_upwards [hnear] with σ hσ
    have h1 := LinearMap.finrank_range_add_finrank_ker (α.flagProjection.comp (φ σ)).toLinearMap
    have h2 := LinearMap.finrank_range_add_finrank_ker (α.flagProjection.comp (φ σ₀)).toLinearMap
    have h3 := (hKrank σ hσ.1 hσ.2).1
    have h4 := (hKrank σ₀ h₀.1 h₀.2).1
    have h5 := (hdims σ).1
    have h6 := (hdims σ₀).1
    unfold KernelSymbol.kernelDirections at h3 h4 h5 h6
    omega
  have hφrank : ∀ᶠ σ in 𝓝 σ₀, Module.finrank ℝ (LinearMap.range (φ σ).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (φ σ₀).toLinearMap) := by
    filter_upwards [hnear] with σ hσ
    rw [(hKrank σ hσ.1 hσ.2).2, (hKrank σ₀ h₀.1 h₀.2).2]
    have h1 := Submodule.finrank_quotient_add_finrank
      (LinearMap.range (differential one_le_two σ.1).toLinearMap)
    have h2 := Submodule.finrank_quotient_add_finrank
      (LinearMap.range (differential one_le_two σ₀.1).toLinearMap)
    have h3 := (hdims σ).2
    have h4 := (hdims σ₀).2
    unfold Cokernel at h3 h4
    omega
  obtain ⟨hφ₀, hD₀⟩ := hcont.self_of_nhds
  obtain ⟨P, _, hP, -, hPK⟩ := LinearFamily.exists_contDiffAt_projections
    (fun σ => α.flagProjection.comp (φ σ)) σ₀ (continuousAt_const.clm_comp hφ₀) hπrank
  obtain ⟨_, Q, -, hQ, hQR⟩ := LinearFamily.exists_contDiffAt_projections φ σ₀ hφ₀ hφrank
  -- the kernel as a kernel in fixed coordinates
  let F : (E →L[ℝ] Fin 3 → ℝ) × (E →L[ℝ] E →L[ℝ] Fin 3 → ℝ) → E →L[ℝ] E →L[ℝ] Fin 3 → ℝ :=
    fun z => ((ContinuousLinearMap.compL ℝ E (Fin 3 → ℝ) (Fin 3 → ℝ) (Q z.1)).comp
      ((ContinuousLinearMap.compL ℝ E E (Fin 3 → ℝ)).flip (P (α.flagProjection.comp z.1)))).comp z.2
  have hF : ContDiffAt ℝ ∞ F (φ σ₀, D σ₀) := by
    let L₁ := ContinuousLinearMap.compL ℝ E (Fin 3 → ℝ) (Fin 3 → ℝ)
    let L₂ := (ContinuousLinearMap.compL ℝ E E (Fin 3 → ℝ)).flip
    have h₁ : ContDiffAt ℝ ∞ (fun z : (E →L[ℝ] Fin 3 → ℝ) × (E →L[ℝ] E →L[ℝ] Fin 3 → ℝ) =>
        Q z.1) (φ σ₀, D σ₀) :=
      ContDiffAt.comp (g := Q) (f := Prod.fst) _ hQ contDiffAt_fst
    have hπ : ContDiffAt ℝ ∞ (fun z : (E →L[ℝ] Fin 3 → ℝ) × (E →L[ℝ] E →L[ℝ] Fin 3 → ℝ) =>
        α.flagProjection.comp z.1) (φ σ₀, D σ₀) :=
      contDiffAt_const.clm_comp contDiffAt_fst
    have h₂ : ContDiffAt ℝ ∞ (fun z : (E →L[ℝ] Fin 3 → ℝ) × (E →L[ℝ] E →L[ℝ] Fin 3 → ℝ) =>
        P (α.flagProjection.comp z.1)) (φ σ₀, D σ₀) :=
      ContDiffAt.comp (g := P) _ hP hπ
    have h₃ : ContDiffAt ℝ ∞ (fun z : (E →L[ℝ] Fin 3 → ℝ) × (E →L[ℝ] E →L[ℝ] Fin 3 → ℝ) =>
        L₁ (Q z.1))
        (φ σ₀, D σ₀) :=
      ContDiffAt.comp (g := L₁) _ (ContinuousLinearMap.contDiff (𝕜 := ℝ)
        (E := (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (F := ((E →L[ℝ] Fin 3 → ℝ) →L[ℝ] E →L[ℝ] Fin 3 → ℝ))
          L₁).contDiffAt h₁
    have h₄ : ContDiffAt ℝ ∞ (fun z : (E →L[ℝ] Fin 3 → ℝ) × (E →L[ℝ] E →L[ℝ] Fin 3 → ℝ) =>
        L₂ (P (α.flagProjection.comp z.1))) (φ σ₀, D σ₀) :=
      ContDiffAt.comp (g := L₂) _ (ContinuousLinearMap.contDiff (𝕜 := ℝ)
        (E := E →L[ℝ] E) (F := ((E →L[ℝ] Fin 3 → ℝ) →L[ℝ] E →L[ℝ] Fin 3 → ℝ)) L₂).contDiffAt h₂
    have h₅ := h₃.clm_comp h₄
    exact h₅.clm_comp contDiffAt_snd
  let Ψ := fun σ => F (φ σ, D σ)
  have hΨcont : ContinuousAt Ψ σ₀ :=
    ContinuousAt.comp (g := F) (f := fun σ => (φ σ, D σ)) hF.continuousAt (hφ₀.prodMk hD₀)
  have hΨ : ∀ᶠ σ in 𝓝 σ₀, σ.1.ends.1 ∈ e.source ∧ ∃ T : E ≃ₗ[ℝ] E,
      (∀ w, T.symm w = tangentCoordChange I x₀ σ.1.ends.1 σ.1.ends.1 w) ∧
      LinearMap.ker (Ψ σ).toLinearMap = (LinearMap.ker (α.normalMap σ.1)).map T.toLinearMap := by
    filter_upwards [hnear, hPK, hQR] with σ hσ hp hq
    obtain ⟨T, -, hTs, -, -, hv⟩ := hchange σ hσ.1 hσ.2
    refine ⟨hσ.1, T, hTs, ?_⟩
    ext w
    rw [Submodule.mem_map_equiv, hv, T.apply_symm_apply, LinearMap.mem_ker]
    constructor
    · intro h u hu
      obtain ⟨z, hz⟩ := hp.1.ge hu
      have h1 : Q (φ σ) (D σ w (P (α.flagProjection.comp (φ σ)) z)) = 0 :=
        congrArg (fun A : E →L[ℝ] Fin 3 → ℝ => A z) h
      rw [show P (α.flagProjection.comp (φ σ)) z = u from hz] at h1
      exact hq.2.le h1
    · intro h
      refine ContinuousLinearMap.ext fun z => ?_
      exact hq.2.ge (h (P (α.flagProjection.comp (φ σ)) z) (hp.1.le ⟨z, rfl⟩))
  have hΨrank : ∀ᶠ σ in 𝓝 σ₀, Module.finrank ℝ (LinearMap.range (Ψ σ).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (Ψ σ₀).toLinearMap) := by
    filter_upwards [hΨ] with σ hσ
    obtain ⟨-, T, -, hT⟩ := hσ
    obtain ⟨-, T', -, hT'⟩ := hΨ.self_of_nhds
    have h1 := LinearMap.finrank_range_add_finrank_ker (Ψ σ).toLinearMap
    have h2 := LinearMap.finrank_range_add_finrank_ker (Ψ σ₀).toLinearMap
    rw [hT, T.finrank_map_eq] at h1
    rw [hT', T'.finrank_map_eq] at h2
    have h3 := α.finrank_ker_normalMap hdim σ.2
    have h4 := α.finrank_ker_normalMap hdim σ₀.2
    omega
  obtain ⟨P', _, hP', -, hPK'⟩ :=
    LinearFamily.exists_contDiffAt_projections Ψ σ₀ hΨcont hΨrank
  have hP'rank : ∀ᶠ σ in 𝓝 σ₀, Module.finrank ℝ (LinearMap.range (P' (Ψ σ)).toLinearMap) =
      Module.finrank ℝ (LinearMap.range (P' (Ψ σ₀)).toLinearMap) := by
    filter_upwards [hPK', hΨrank] with σ hσ hr
    rw [hσ.1, hPK'.self_of_nhds.1]
    have h1 := LinearMap.finrank_range_add_finrank_ker (Ψ σ).toLinearMap
    have h2 := LinearMap.finrank_range_add_finrank_ker (Ψ σ₀).toLinearMap
    omega
  have hG : ContDiffAt ℝ ∞ (fun z => P' (F z)) (φ σ₀, D σ₀) :=
    ContDiffAt.comp (g := P') (f := F) _ hP' hF
  obtain ⟨r, v, hv⟩ := LinearFamily.exists_frame (fun σ => P' (Ψ σ)) σ₀
    (ContinuousAt.comp (g := P') (f := Ψ) hP'.continuousAt hΨcont) hP'rank
  have hr : r = 2 - α.val := by
    obtain ⟨hli, hspan⟩ := hv.self_of_nhds
    obtain ⟨-, T, -, hT⟩ := hΨ.self_of_nhds
    have h := finrank_span_eq_card hli
    rw [hspan, hPK'.self_of_nhds.1, hT, T.finrank_map_eq, α.finrank_ker_normalMap hdim σ₀.2,
      Fintype.card_fin] at h
    exact h.symm
  subst hr
  refine ⟨fun i z => P' (F z) (v i), fun i => hG.clm_apply contDiffAt_const, ?_⟩
  filter_upwards [hv, hPK', hΨ] with σ hσ hker hT'
  obtain ⟨hxs, T, hTs, hT⟩ := hT'
  refine ⟨hxs, hσ.1, ?_⟩
  have hs : (fun i => (tangentCoordChange I x₀ σ.1.ends.1 σ.1.ends.1
      (P' (Ψ σ) (v i)) : E)) = T.symm.toLinearMap ∘ fun i => P' (Ψ σ) (v i) :=
    funext fun i => (hTs _).symm
  change LinearMap.ker (α.normalMap σ.1) = Submodule.span ℝ (range fun i =>
    (tangentCoordChange I x₀ σ.1.ends.1 σ.1.ends.1 (P' (Ψ σ) (v i)) : E))
  rw [hs, range_comp, ← Submodule.map_span, hσ.2, hker.1, hT, ← Submodule.map_comp]
  simp

/-- A family with smooth frames is a vector subbundle of the pullback of `TX`. -/
theorem KernelSymbol.HasSmoothFrames.isVectorSubbundle {α : KernelSymbol} {r : ℕ}
    {C : ∀ σ : ↥(α.minimalCorankLocus :
      Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2)),
      Submodule ℝ (TangentSpace I σ.1.ends.1)} (h : α.HasSmoothFrames I M r C) :
    IsVectorSubbundle ℝ E (Fin r → ℝ)
      (E := ⇑(α.sourceMap I M) *ᵖ (TangentSpace I : M → Type _)) C := by
  refine isVectorSubbundle_of_frames _ _ fun σ₀ => ?_
  obtain ⟨g, hg, hev⟩ := h σ₀
  set x₀ := σ₀.1.ends.1
  set y₀ := σ₀.1.ends.2
  have he : chartAt H x₀ ∈ IsManifold.maximalAtlas I ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  have he' : chartAt (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) y₀ ∈
      IsManifold.maximalAtlas spaceTimeModel ∞ _ := IsManifold.chart_mem_maximalAtlas y₀
  have hends : Continuous fun σ : ↥(α.minimalCorankLocus :
      Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2)) => σ.1.ends :=
    (continuous_ends I spaceTimeModel 2).comp continuous_subtype_val
  have hz : ∀ σ : ↥(α.minimalCorankLocus :
      Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2)),
      σ.1.ends.1 ∈ (chartAt H x₀).source →
      σ.1.ends.2 ∈ (chartAt (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) y₀).source →
      ContinuousAt (α.derivativesNear I M σ₀) σ := fun σ h1 h2 => by
    obtain ⟨d1, d2⟩ := continuousAt_differentialIn_secondDerivativeIn he he' h1 h2
    exact (d1.comp continuousAt_subtype_val).prodMk (d2.comp continuousAt_subtype_val)
  have hy : ∀ᶠ σ in 𝓝 σ₀, σ.1.ends.2 ∈
      (chartAt (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) y₀).source :=
    hends.snd.continuousAt.eventually
      ((chartAt (ModelProd (Fin 2 → ℝ) (EuclideanHalfSpace 1)) y₀).open_source.mem_nhds
        (mem_chart_source _ y₀))
  have hgc : ∀ i, ∀ᶠ z in 𝓝 (α.derivativesNear I M σ₀ σ₀), ContinuousAt (g i) z := fun i =>
    (((hg i).of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)).mono
      fun _ hz => hz.continuousAt
  have hgσ : ∀ᶠ σ in 𝓝 σ₀, ∀ i, ContinuousAt (g i) (α.derivativesNear I M σ₀ σ) :=
    eventually_all.2 fun i => (hz σ₀ (mem_chart_source H x₀)
      (mem_chart_source _ y₀)).eventually (hgc i)
  refine ⟨_, hev.and (hy.and hgσ),
    fun i σ => tangentCoordChange I x₀ σ.1.ends.1 σ.1.ends.1 (g i (α.derivativesNear I M σ₀ σ)),
    fun i σ hσ => ?_, fun σ hσ => ?_⟩
  · obtain ⟨⟨hxs, -⟩, hys, hgi⟩ := hσ
    refine ContinuousAt.continuousWithinAt ?_
    rw [(inducing_pullbackTotalSpaceEmbedding E (TangentSpace I : M → Type _) _).continuousAt_iff]
    refine continuousAt_id.prodMk ?_
    have hmem : (σ.1.ends.1, g i (α.derivativesNear I M σ₀ σ)) ∈
        (trivializationAt E (TangentSpace I) x₀).target := by
      rw [TangentBundle.trivializationAt_target]
      exact ⟨hxs, mem_univ _⟩
    exact ContinuousAt.comp (g := (trivializationAt E (TangentSpace I) x₀).toPartialEquiv.symm)
      (f := fun τ => (τ.1.ends.1, g i (α.derivativesNear I M σ₀ τ)))
      ((trivializationAt E (TangentSpace I) x₀).toOpenPartialHomeomorph.continuousAt_symm hmem)
      (hends.fst.continuousAt.prodMk
        (ContinuousAt.comp (g := g i) (hgi i) (hz σ hxs hys)))
  · obtain ⟨⟨hxs, hli, hspan⟩, -, -⟩ := hσ
    refine ⟨?_, hspan.symm⟩
    have hx : σ.1.ends.1 ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
    refine LinearIndependent.map' hli
      (tangentCoordChange I x₀ σ.1.ends.1 σ.1.ends.1).toLinearMap (LinearMap.ker_eq_bot.2 ?_)
    refine Function.LeftInverse.injective
      (g := tangentCoordChange I σ.1.ends.1 x₀ σ.1.ends.1) fun w => ?_
    exact (tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source _⟩, hx⟩).trans
      (tangentCoordChange_self hx)

/-- The bundle `C_α` over the locus `S_α^{(2),0}` of minimal corank in the 2-jets of maps
`X → ℝ² × I`, for a 3-manifold `X` such as `Σ × I`: over a jet `σ` with source `x` the kernel of
the map from `T_x X` to the normal space of `S_α`, a vector subbundle of the pullback of `TX`
along the source projection whose local frames are smooth in the coordinates of the jets.

See more: schommer-pries-thesis-2d-extended-tqft p.79; schommer-pries-thesis-2d-extended-tqft p.79
Convention: `α` is `(0,0,1)` or `(0,1,1)`; coordinates `(y₀, y₁, t)` on `ℝ² × I` as in the strata; `νS_α` is written fibrewise, the stratum containing the base directions; `X` is any smooth 3-manifold, with boundary or corners allowed. -/
def StratumTangentBundle (hdim : Module.finrank ℝ E = 3) (α : KernelSymbol) :
    {C : ∀ σ : ↥(α.minimalCorankLocus :
        Set (JetSpace I spaceTimeModel M ((Fin 2 → ℝ) × unitInterval) 2)),
      Submodule ℝ (TangentSpace I σ.1.ends.1) //
        IsVectorSubbundle ℝ E (Fin (2 - α.val) → ℝ)
            (E := ⇑(α.sourceMap I M) *ᵖ (TangentSpace I : M → Type _)) C ∧
          α.HasSmoothFrames I M (2 - α.val) C} :=
  ⟨fun σ => α.normalKernel σ.1,
    (α.hasSmoothFrames_normalKernel I M hdim).isVectorSubbundle I M,
    α.hasSmoothFrames_normalKernel I M hdim⟩

end

end Manifold.JetSpace

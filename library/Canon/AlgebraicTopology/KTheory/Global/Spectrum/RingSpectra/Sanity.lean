import Canon.AlgebraicTopology.KTheory.Global.Spectrum.RingSpectra
import Canon.AlgebraicTopology.KTheory.Global.Spectrum.Sanity
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

open OnePoint
open scoped TensorProduct ZeroAtInfty

noncomputable section

namespace KTheoryGlobalSpectrumSanity

variable {V W U : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The unit `ι ∈ KU(0)` is the point `f ↦ f(0)·(1 ⊗ p₀)`. -/
theorem periodicGlobalKTheory_level_unit (K : PeriodicGlobalKTheory) (f : C₀(ℝ, ℂ)) :
    (K.level 0 K.ι).toStarHom f = f 0 • ((1 : ComplexCliffordAlgebra (EuclideanSpace ℝ (Fin 0)))
      ⊗ₜ[ℂ] (K.hilbert 0).vacuumProjection) := by
  have hσ : K.σ 0 0 0 (Nat.zero_add 0) K.ι ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = K.ι :=
    K.σ_zero 0 K.ι
  have h := K.level_unit 0 0 f
  rw [hσ] at h
  rw [h, TensorProduct.smul_tmul']
  congr 1
  have h0 : (WithLp.toLp 2 (0 : Fin 0 → ℝ) : EuclideanSpace ℝ (Fin 0)) = 0 := WithLp.toLp_zero 2
  have hfc : ComplexCliffordAlgebra.functionalCalculus (EuclideanSpace ℝ (Fin 0))
      (0 : EuclideanSpace ℝ (Fin 0)) f =
      ((f ‖(0 : EuclideanSpace ℝ (Fin 0))‖ + f (-‖(0 : EuclideanSpace ℝ (Fin 0))‖)) / 2) • 1 +
      ((f ‖(0 : EuclideanSpace ℝ (Fin 0))‖ - f (-‖(0 : EuclideanSpace ℝ (Fin 0))‖)) / 2) •
        ComplexCliffordAlgebra.ι _ (‖(0 : EuclideanSpace ℝ (Fin 0))‖⁻¹ •
          (0 : EuclideanSpace ℝ (Fin 0))) := rfl
  rw [h0, hfc, norm_zero, neg_zero, sub_self, zero_div, zero_smul, add_zero, add_self_div_two]

/-- `KU(0)` has two distinct points: the unit `ι` is not the basepoint. -/
theorem periodicGlobalKTheory_unit_ne_base (K : PeriodicGlobalKTheory) : K.ι ≠ K.base 0 := by
  intro h
  have hu := periodicGlobalKTheory_level_unit K ZeroAtInftyContinuousMap.cayleyGenerator
  have h0 : (0 : KULevel (K.hilbert 0)).toStarHom ZeroAtInftyContinuousMap.cayleyGenerator = 0 :=
    rfl
  rw [h, K.level_base, h0] at hu
  rcases smul_eq_zero.1 hu.symm with h1 | h1
  · exact cayley_ne_zero 0 h1
  · exact one_tmul_vacuumProjection_ne_zero _ h1

/-- The map of `level_j`, `Sym(ℂⁿ) → Sym((ℝⁿ)_ℂ) → H_{ℝⁿ}`,
`emb ∘ Sym(eᵢ ↦ 1 ⊗ eᵢ) ∘ symEquiv⁻¹`. -/
abbrev symToHilbert (K : GlobalConnectiveKTheory) (n : ℕ) :
    K.ku.Sym n →ₗ[ℂ] (K.KU.hilbert n).carrier :=
  (K.KU.hilbert n).emb ∘ₗ (SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ _ ∘ₗ
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.constr ℂ
      fun i => (1 : ℂ) ⊗ₜ[ℝ] EuclideanSpace.single i (1 : ℝ))).toLinearMap ∘ₗ
    (K.ku.symEquiv n).symm.toLinearMap

/-- The images in `H_{ℝⁿ}` of the subspaces of a level configuration of `ku` have orthogonal
projections (they are finite-dimensional). -/
local instance hasOrthogonalProjection_symToHilbert (K : GlobalConnectiveKTheory) (n : ℕ)
    (x : K.ku.X n) (v : OnePoint (Fin n → ℝ)) :
    ((OrthogonalConfiguration.space (K.ku.level n x) v).map
      (symToHilbert K n)).HasOrthogonalProjection := by
  have := (K.ku.level n x).finiteDimensional_iSup
  have : FiniteDimensional ℂ (OrthogonalConfiguration.space (K.ku.level n x) v) :=
    Submodule.finiteDimensional_of_le (le_iSup _ v)
  have := FiniteDimensional.complete ℂ
    ((OrthogonalConfiguration.space (K.ku.level n x) v).map (symToHilbert K n))
  infer_instance

/-- The `KU`-component of `ι(x)` is `j(x)`. -/
theorem ofConnective_projKU (K : GlobalConnectiveKTheory) (n : ℕ) (x : K.ku.X n) :
    (K.level n (K.ofConnective.f n x)).1.2.1 = K.j.f n x := by
  simp only [GlobalConnectiveKTheory.ofConnective, Homeomorph.apply_symm_apply]

/-- The projection `kuc → KU` commutes with the structure maps `σ` (`σ = μ(-, σ(ι, -))`, `μ` and the
unit maps componentwise). -/
theorem kuc_projKU_σ (K : GlobalConnectiveKTheory) (n m : ℕ) (x : K.X n)
    (v : OnePoint (Fin m → ℝ)) :
    (K.level (n + m) (K.σ n m (n + m) rfl x v)).1.2.1 =
      K.KU.σ n m (n + m) rfl (K.level n x).1.2.1 v := by
  rw [K.σ_eq_μ, (K.level_μ n m x _).2, K.level_unit m v, K.KU.σ_eq_μ n m (n + m) rfl]

/-- At time `0` the path of `μ(x, y)` is `i_KU` of the product of the `KU`-components: the
multiplication is compatible with the homotopy-pullback condition. -/
theorem kuc_μ_path_zero (K : GlobalConnectiveKTheory) (n m : ℕ) (x : K.X n) (y : K.X m) :
    (K.level (n + m) (K.μ n m (n + m) rfl x y)).1.1 0 =
      K.bKU.μ n m (n + m) rfl (K.iKU.f n (K.level n x).1.2.1) (K.iKU.f m (K.level m y).1.2.1) := by
  rw [(K.level_μ n m x y).1 0, (K.level n x).2.1, (K.level m y).2.1]
  rfl

/-- `kuc(0)` has two distinct points: the `KU`-component of the unit `ι` is the unit of `KU`, which
is not the basepoint of `KU(0)`. -/
theorem kuc_unit_ne_base (K : GlobalConnectiveKTheory) : K.ι ≠ K.base 0 := by
  intro h
  have hu := K.level_unit 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  rw [K.σ_zero, K.KU.σ_zero, h, K.level_base] at hu
  exact periodicGlobalKTheory_unit_ne_base K.KU (congrArg (fun p => p.2.1) hu).symm

/-- `j ∘ η = η` read through `level_j`: on the unit configuration `η(v) ∈ ku(ℝⁿ)` the formula
`Σ_w f[w] ⊗ p_{E_w}` of Construction 6.4.13 is the unit `f ↦ f[v] ⊗ p₀` of `KU`. -/
theorem kuc_j_unit_level (K : GlobalConnectiveKTheory) (n : ℕ) (v : Fin n → ℝ)
    (f : C₀(ℝ, ℂ)) :
    ∑ᶠ w : Fin n → ℝ, ComplexCliffordAlgebra.functionalCalculus _ (WithLp.toLp 2 w) f ⊗ₜ[ℂ]
      ((OrthogonalConfiguration.space
        (K.ku.level n (K.ku.σ 0 n n (Nat.zero_add n) K.ku.ι (v : OnePoint (Fin n → ℝ))))
        (w : OnePoint (Fin n → ℝ))).map (symToHilbert K n)).starProjection =
      ComplexCliffordAlgebra.functionalCalculus _ (WithLp.toLp 2 v) f ⊗ₜ[ℂ]
        (K.KU.hilbert n).vacuumProjection := by
  refine (K.level_j n
    (K.ku.σ 0 n n (Nat.zero_add n) K.ku.ι (v : OnePoint (Fin n → ℝ))) f).symm.trans ?_
  rw [K.j.f_σ, K.j.f_ι, K.KU.level_unit]

/-- The projection to `b(ku)` of `ι(x)` is `i_ku(x)`. -/
theorem ofConnective_projbku (K : GlobalConnectiveKTheory) (n : ℕ) (x : K.ku.X n) :
    (K.level n (K.ofConnective.f n x)).1.2.2 = K.iku.f n x := by
  simp only [GlobalConnectiveKTheory.ofConnective, Homeomorph.apply_symm_apply]

/-- `ι(x)` is the basepoint of `kuc` iff `j(x)` and `i_ku(x)` are the basepoints of `KU` and
`b(ku)`. -/
theorem ofConnective_eq_base_iff (K : GlobalConnectiveKTheory) (n : ℕ) (x : K.ku.X n) :
    K.ofConnective.f n x = K.base n ↔ K.j.f n x = K.KU.base n ∧ K.iku.f n x = K.bku.base n := by
  constructor
  · intro h
    have h' := congrArg (fun y => (K.level n y).1) h
    simp only [GlobalConnectiveKTheory.ofConnective, Homeomorph.apply_symm_apply,
      K.level_base] at h'
    exact ⟨congrArg (fun p => p.2.1) h', congrArg (fun p => p.2.2) h'⟩
  · rintro ⟨hj, hi⟩
    refine (K.level n).injective (Subtype.ext ?_)
    simp only [GlobalConnectiveKTheory.ofConnective, Homeomorph.apply_symm_apply, K.level_base,
      hj, hi, K.iKU.f_base]

/-- The `KU`-component of `ι(x)`, read in `KULevel`, is the formula of Construction 6.4.13,
`f ↦ Σ_v f[v] ⊗ p_{E_v}` for the configuration `x = [E; v]` carried into `H_{ℝⁿ}`. -/
theorem ofConnective_projKU_level (K : GlobalConnectiveKTheory) (n : ℕ) (x : K.ku.X n)
    (f : C₀(ℝ, ℂ)) :
    (K.KU.level n (K.level n (K.ofConnective.f n x)).1.2.1).toStarHom f =
      ∑ᶠ v : Fin n → ℝ, ComplexCliffordAlgebra.functionalCalculus _ (WithLp.toLp 2 v) f ⊗ₜ
        ((OrthogonalConfiguration.space (K.ku.level n x) (v : OnePoint (Fin n → ℝ))).map
          (symToHilbert K n)).starProjection := by
  rw [ofConnective_projKU]
  exact K.level_j n x f

/-- `dim_c` factors through `b(ku)`: a point whose `b(ku)`-component is the basepoint goes to the
basepoint of `b(HZ)`. -/
theorem dimension_eq_base_of_projbku (K : GlobalConnectiveKTheory) {HZ : OrthogonalRingSpectrum.{0}}
    (dim : MatrixGroupRingSpectrum.Hom K.ku.toMatrixGroupRingSpectrum HZ) (n : ℕ)
    (x : K.X n) (hx : (K.level n x).1.2.2 = K.bku.base n) :
    (K.dimension dim).f n x = (ComplementaryLemmas.borelTheory HZ).base n := by
  show (ComplementaryLemmas.borelTheoryMap dim).f n (K.level n x).1.2.2 = _
  rw [hx]
  exact (ComplementaryLemmas.borelTheoryMap dim).f_base n

/-- `dim_c ∘ ι` is `i_HZ ∘ dim`: on the points of `ku` it is the constant map at the dimension. -/
theorem dimension_ofConnective (K : GlobalConnectiveKTheory) {HZ : OrthogonalRingSpectrum.{0}}
    (dim : MatrixGroupRingSpectrum.Hom K.ku.toMatrixGroupRingSpectrum HZ) (n : ℕ) (x : K.ku.X n) :
    (K.dimension dim).f n (K.ofConnective.f n x) =
      (ComplementaryLemmas.toBorelTheory HZ).f n (dim.f n x) := by
  show (ComplementaryLemmas.borelTheoryMap dim).f n (K.level n (K.ofConnective.f n x)).1.2.2 = _
  rw [ofConnective_projbku]
  rfl

/-- The unit maps of `ku` are injective on the finite vectors. -/
theorem connective_unit_injective (K : ConnectiveKTheory) (n : ℕ) :
    Function.Injective fun v : Fin n → ℝ => K.σ 0 n n (Nat.zero_add n) K.ι v := by
  intro v w h
  have h' : OrthogonalConfiguration.space (OrthogonalConfiguration.single (K.symEquiv n 1) v) v =
      OrthogonalConfiguration.space (OrthogonalConfiguration.single (K.symEquiv n 1) w) v := by
    rw [← K.level_unit, ← K.level_unit]
    exact congrArg (fun x => OrthogonalConfiguration.space (K.level n x) v) h
  by_contra hvw
  have h0 : K.symEquiv n 1 = 0 := Submodule.span_singleton_eq_bot.1
    ((if_pos rfl).symm.trans (h'.trans (if_neg fun hc => hvw (coe_injective hc))))
  have h1 := congrArg (SymmetricAlgebra.lift (0 : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] ℂ))
    ((LinearEquiv.map_eq_zero_iff _).1 h0)
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

/-- The map `ku → kuᶜ` is injective on every level. -/
theorem ofConnective_injective (K : GlobalConnectiveKTheory) (n : ℕ) :
    Function.Injective (K.ofConnective.f n) := by
  intro x y h
  have h' : K.iku.f n x = K.iku.f n y := by
    rw [← ofConnective_projbku, ← ofConnective_projbku, h]
  obtain ⟨v⟩ : Nonempty (RealInfinity.OrthonormalFrames n) := inferInstance
  exact congrArg (fun f : C(RealInfinity.OrthonormalFrames n, K.ku.X n) => f v) h'

/-- Global connective K-theory is not periodic K-theory: the map `kuᶜ → KU` is not injective. Over
the unit at `0 ∈ ℝ` lie the unit at `0` of `ku` with the constant path and the unit at `1` with the
path of the units at the points between. -/
theorem not_injective_projKU (K : GlobalConnectiveKTheory) :
    ¬ Function.Injective fun x : K.X 1 => (K.level 1 x).1.2.1 := by
  intro h
  let η : (Fin 1 → ℝ) → K.ku.X 1 := fun v => K.ku.σ 0 1 1 rfl K.ku.ι v
  have hη : Continuous η := (K.ku.continuous_σ 0 1 1 rfl).comp (continuous_const.prodMk
    continuous_coe)
  let γ : C(unitInterval, K.bKU.X 1) := ⟨fun t => K.iKU.f 1 (K.j.f 1 (η fun _ => t)),
    (K.iKU.continuous_f 1).comp ((K.j.continuous_f 1).comp
      (hη.comp (continuous_pi fun _ => continuous_subtype_val)))⟩
  let x := (K.level 1).symm ⟨(γ, K.j.f 1 (η fun _ => 0), K.iku.f 1 (η fun _ => 1)), rfl, rfl⟩
  have hx := h (a₁ := x) (a₂ := K.ofConnective.f 1 (η fun _ => 0)) (by
    simp only [x, Homeomorph.apply_symm_apply, ofConnective_projKU])
  have hy : K.iku.f 1 (η fun _ => 1) = K.iku.f 1 (η fun _ => 0) := by
    rw [← ofConnective_projbku K 1 (η fun _ => 0), ← hx]
    simp only [x, Homeomorph.apply_symm_apply]
  obtain ⟨v⟩ : Nonempty (RealInfinity.OrthonormalFrames 1) := inferInstance
  have h1 : η (fun _ => 1) = η fun _ => 0 :=
    congrArg (fun f : C(RealInfinity.OrthonormalFrames 1, K.ku.X 1) => f v) hy
  exact one_ne_zero (congrFun (connective_unit_injective K.ku 1 h1) 0)

/-- In dimension `0` (`Gr(0) = {0}`), `c` is the constant map at the basepoint. -/
theorem realEigenspaceMap_dim_zero {K : ConnectiveKTheory} {ko : OrthogonalRingSpectrum.{0}}
    {cx : K.Complexification ko} (c : RealEigenspaceMap K cx)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin 0))) (v : OnePoint (Fin 0 → ℝ)) :
    c.c 0 L v = ko.base 0 := by
  have hL : L = ⊥ := (Submodule.eq_bot_iff L).2 fun x _ => by
    exact PiLp.ext fun i => i.elim0
  rw [hL, c.c_bot]

/-- `c(L)(v) ≠ *` for `L ≠ 0` and finite `v`: its complexification carries `L_ℂ ≠ 0` at `v`. -/
theorem realEigenspaceMap_ne_base {K : ConnectiveKTheory} {ko : OrthogonalRingSpectrum.{0}}
    {cx : K.Complexification ko} (c : RealEigenspaceMap K cx) (n : ℕ)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : L ≠ ⊥) (v : Fin n → ℝ) :
    c.c n L v ≠ ko.base n := by
  intro h
  have hc := c.level_c n L v v
  rw [if_pos rfl, h, cx.toHom.f_base, K.level_base] at hc
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
  set xc : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i => (WithLp.ofLp x i : ℂ) with hxc
  have hmem : K.symEquiv n (SymmetricAlgebra.ι ℂ _ xc) ∈ (⊥ : Submodule ℂ (K.Sym n)) := by
    rw [show (⊥ : Submodule ℂ (K.Sym n)) = OrthogonalConfiguration.space
      (OrthogonalConfiguration.empty : LabelledConfiguration (K.Sym n) (OnePoint (Fin n → ℝ)) ∞)
        (v : OnePoint (Fin n → ℝ)) from rfl, hc]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, hx, rfl⟩)
  rw [Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hmem
  have h2 := congrArg (SymmetricAlgebra.lift (innerSL ℂ xc).toLinearMap) hmem
  rw [SymmetricAlgebra.lift_ι_apply, map_zero, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    inner_self_eq_zero] at h2
  refine hx0 (PiLp.ext fun i => ?_)
  have h3 := congrArg (fun y : EuclideanSpace ℂ (Fin n) => WithLp.ofLp y i) h2
  simpa [hxc] using h3

end KTheoryGlobalSpectrumSanity


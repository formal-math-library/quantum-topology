import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic

/-!
# Spaces of linear isometric embeddings

Facts about the set of linear isometric embeddings `V →ₗᵢ[ℝ] W` between real inner product
spaces, as a subset of the normed space of bounded linear maps.

* `LinearIsometry.isCompact_range_toContinuousLinearMap`: for `V` and `W` of finite dimension the
  isometric embeddings form a compact set of linear maps.
* `LinearIsometry.exists_linearIsometryEquiv_comp_eq`: any two isometric embeddings of `V` in a
  space `W` of finite dimension differ by an orthogonal transformation of `W`.
* `LinearIsometry.nonempty_iff_finrank_le`: there is an isometric embedding of `V` in `W` exactly
  when `dim V ≤ dim W`.
* `LinearIsometry.range_frame`: the images of an orthonormal basis under the isometric
  embeddings are exactly the orthonormal frames.
* `LinearIsometry.infinite_real_complex`: there are infinitely many isometric embeddings of `ℝ`
  in `ℂ`.
* `LinearIsometry.not_finiteDimensional_lp`: the real sequence space `ℓ²(ℕ)` is not
  finite-dimensional.
-/

open scoped InnerProductSpace

namespace LinearIsometry

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- The bounded linear maps that come from isometric embeddings are those preserving the norm. -/
theorem range_toContinuousLinearMap :
    Set.range (toContinuousLinearMap : (V →ₗᵢ[ℝ] W) → V →L[ℝ] W) = {T | ∀ x, ‖T x‖ = ‖x‖} := by
  ext T
  constructor
  · rintro ⟨f, rfl⟩ x
    exact f.norm_map x
  · intro hT
    exact ⟨⟨T.toLinearMap, hT⟩, rfl⟩

/-- The isometric embeddings form a closed set of bounded linear maps. -/
theorem isClosed_range_toContinuousLinearMap :
    IsClosed (Set.range (toContinuousLinearMap : (V →ₗᵢ[ℝ] W) → V →L[ℝ] W)) := by
  rw [range_toContinuousLinearMap]
  have h : {T : V →L[ℝ] W | ∀ x, ‖T x‖ = ‖x‖} = ⋂ x, {T : V →L[ℝ] W | ‖T x‖ = ‖x‖} := by
    ext T
    exact (Set.mem_iInter (s := fun x => {T : V →L[ℝ] W | ‖T x‖ = ‖x‖})).symm
  rw [h]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_norm.comp (ContinuousLinearMap.apply ℝ W x).continuous)
      continuous_const

/-- For spaces of finite dimension, the isometric embeddings form a compact set of linear
maps. -/
theorem isCompact_range_toContinuousLinearMap [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    IsCompact (Set.range (toContinuousLinearMap : (V →ₗᵢ[ℝ] W) → V →L[ℝ] W)) := by
  have hproper : ProperSpace (V →L[ℝ] W) := FiniteDimensional.proper ℝ (V →L[ℝ] W)
  refine Metric.isCompact_of_isClosed_isBounded isClosed_range_toContinuousLinearMap ?_
  refine (Metric.isBounded_closedBall (x := (0 : V →L[ℝ] W)) (r := 1)).subset ?_
  rintro _ ⟨f, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact f.norm_toContinuousLinearMap_le

/-- Two isometric embeddings of `V` in a space `W` of finite dimension differ by an orthogonal
transformation of `W`. -/
theorem exists_linearIsometryEquiv_comp_eq [FiniteDimensional ℝ W] (φ ψ : V →ₗᵢ[ℝ] W) :
    ∃ A : W ≃ₗᵢ[ℝ] W, ∀ v, A (φ v) = ψ v := by
  let e : V ≃ₗ[ℝ] LinearMap.range φ.toLinearMap := LinearEquiv.ofInjective φ.toLinearMap φ.injective
  have he : ∀ s : LinearMap.range φ.toLinearMap, φ (e.symm s) = s := fun s =>
    congrArg Subtype.val (e.apply_symm_apply s)
  let L : LinearMap.range φ.toLinearMap →ₗᵢ[ℝ] W :=
    ⟨ψ.toLinearMap ∘ₗ e.symm.toLinearMap, fun s => by
      change ‖ψ (e.symm s)‖ = ‖(s : W)‖
      rw [ψ.norm_map, ← φ.norm_map (e.symm s), he s]⟩
  refine ⟨L.extend.toLinearIsometryEquiv rfl, fun v => ?_⟩
  rw [toLinearIsometryEquiv_apply]
  have h1 : L.extend (φ v) = L ⟨φ v, LinearMap.mem_range_self φ.toLinearMap v⟩ :=
    L.extend_apply ⟨φ v, LinearMap.mem_range_self φ.toLinearMap v⟩
  rw [h1]
  change ψ (e.symm ⟨φ v, _⟩) = ψ v
  congr 1
  exact e.symm_apply_eq.mpr rfl

/-- There is an isometric embedding of `V` in `W` exactly when `dim V ≤ dim W`. -/
theorem nonempty_iff_finrank_le [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] :
    Nonempty (V →ₗᵢ[ℝ] W) ↔ Module.finrank ℝ V ≤ Module.finrank ℝ W := by
  constructor
  · rintro ⟨f⟩
    exact LinearMap.finrank_le_finrank_of_injective (f := f.toLinearMap) f.injective
  · intro h
    let bV := stdOrthonormalBasis ℝ V
    let bW := stdOrthonormalBasis ℝ W
    let g : V →ₗ[ℝ] W := bV.toBasis.constr ℝ fun i => bW (Fin.castLE h i)
    have hg : ∀ i, g (bV i) = bW (Fin.castLE h i) := fun i => by
      have h1 := bV.toBasis.constr_basis ℝ (fun i => bW (Fin.castLE h i)) i
      rwa [OrthonormalBasis.coe_toBasis] at h1
    have hcomp : g ∘ bV.toBasis = fun i => bW (Fin.castLE h i) := by
      funext i
      rw [Function.comp_apply, OrthonormalBasis.coe_toBasis]
      exact hg i
    refine ⟨g.isometryOfOrthonormal (v := bV.toBasis) ?_ ?_⟩
    · rw [OrthonormalBasis.coe_toBasis]
      exact bV.orthonormal
    · rw [hcomp]
      exact bW.orthonormal.comp _ (Fin.castLE_injective h)

/-- The images of an orthonormal basis of `V` under the isometric embeddings of `V` in `W` are
exactly the orthonormal families of `W`. -/
theorem range_frame {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    Set.range (fun (φ : V →ₗᵢ[ℝ] W) (i : ι) => φ (b i)) = {w : ι → W | Orthonormal ℝ w} := by
  ext w
  constructor
  · rintro ⟨φ, rfl⟩
    exact b.orthonormal.comp_linearIsometry φ
  · intro hw
    let g : V →ₗ[ℝ] W := b.toBasis.constr ℝ w
    have hg : ∀ i, g (b i) = w i := fun i => by
      have h1 := b.toBasis.constr_basis ℝ w i
      rwa [OrthonormalBasis.coe_toBasis] at h1
    have hcomp : g ∘ b.toBasis = w := by
      funext i
      rw [Function.comp_apply, OrthonormalBasis.coe_toBasis]
      exact hg i
    have hb : Orthonormal ℝ b.toBasis := by
      rw [OrthonormalBasis.coe_toBasis]
      exact b.orthonormal
    refine ⟨g.isometryOfOrthonormal hb (by rw [hcomp]; exact hw), ?_⟩
    funext i
    exact hg i

/-- An isometric embedding is determined by its values on an orthonormal basis. -/
theorem frame_injective {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    Function.Injective (fun (φ : V →ₗᵢ[ℝ] W) (i : ι) => φ (b i)) := by
  intro φ ψ h
  refine LinearIsometry.toLinearMap_injective (b.toBasis.ext fun i => ?_)
  rw [OrthonormalBasis.coe_toBasis]
  exact congrFun h i

/-- The isometric embedding of the line in `W` that sends `1` to a given unit vector. -/
noncomputable def ofUnitVector (u : W) (hu : ‖u‖ = 1) : ℝ →ₗᵢ[ℝ] W :=
  ⟨LinearMap.toSpanSingleton ℝ W u, fun x => by
    rw [LinearMap.toSpanSingleton_apply, norm_smul, hu, mul_one]⟩

/-- The embedding `ofUnitVector u hu` sends the real number `x` to `x • u`. -/
theorem ofUnitVector_apply (u : W) (hu : ‖u‖ = 1) (x : ℝ) : ofUnitVector u hu x = x • u :=
  rfl

/-- There are infinitely many isometric embeddings of `ℝ` in `ℂ`. -/
theorem infinite_real_complex : Infinite (ℝ →ₗᵢ[ℝ] ℂ) := by
  have hinf : Infinite (Set.Icc (0 : ℝ) 1) :=
    Set.infinite_coe_iff.mpr (Set.Icc_infinite zero_lt_one)
  have hnorm : ∀ a : Set.Icc (0 : ℝ) 1, ‖(⟨a, Real.sqrt (1 - (a : ℝ) ^ 2)⟩ : ℂ)‖ = 1 := fun a => by
    have h0 : 0 ≤ 1 - (a : ℝ) ^ 2 := by nlinarith [a.2.1, a.2.2]
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    rw [Real.sq_sqrt h0]
    simp
  refine Infinite.of_injective (fun a : Set.Icc (0 : ℝ) 1 => ofUnitVector _ (hnorm a)) ?_
  intro a a' h
  have h1 : ofUnitVector _ (hnorm a) 1 = ofUnitVector _ (hnorm a') 1 :=
    congrArg (fun f : ℝ →ₗᵢ[ℝ] ℂ => f 1) h
  rw [ofUnitVector_apply, ofUnitVector_apply, one_smul, one_smul] at h1
  exact Subtype.ext (congrArg Complex.re h1)

/-- The coordinate vectors of the real sequence space `ℓ²(ℕ)` are orthonormal. -/
theorem orthonormal_single_lp :
    Orthonormal ℝ (fun i : ℕ => (lp.single 2 i (1 : ℝ) : lp (fun _ : ℕ => ℝ) 2)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, lp.single_apply_self]
    simp
  · rw [if_neg h, lp.single_apply_ne _ _ _ h, inner_zero_right]

/-- The real sequence space `ℓ²(ℕ)` is not finite-dimensional. -/
theorem not_finiteDimensional_lp : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ => ℝ) 2) := fun _ => by
  have : Finite ℕ := orthonormal_single_lp.linearIndependent.finite
  exact not_finite ℕ

end LinearIsometry

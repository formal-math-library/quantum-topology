import Canon.AlgebraicTopology.Spectrum.Equivariant.SModule.Comparison
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Subsets
import Canon.Lemmas.FoundationalLemmas.Hopkins.PowerEquiv

/-!
# The linear isometry `V ⊗ U → U`

For a representation `V` there is a linear isometry `V ⊗ U → U`. It gives a point of the Thom
spectrum `M_V`, and of the sphere module `N_*(V)`.
-/

open CategoryTheory CoordinateFree OnePoint TensorProduct

noncomputable section

namespace ComplementaryLemmas

open GLSpectrum

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- There is a linear isometry `V ⊗ U → U`. -/
theorem nonempty_tensorIsometry (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [IsUniverse U] : Nonempty (V ⊗[ℝ] U →ₗᵢ[ℝ] U) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · have h (x : V ⊗[ℝ] U) : x = 0 := by
      induction x with
      | zero => rfl
      | add x y hx hy => rw [hx, hy, add_zero]
      | tmul v u => rw [Subsingleton.elim v 0, TensorProduct.zero_tmul]
    exact ⟨⟨0, fun x => by rw [h x, map_zero, norm_zero, norm_zero]⟩⟩
  let b := stdOrthonormalBasis ℝ V
  obtain ⟨e⟩ := FoundationalLemmas.Hopkins.nonempty_isometryEquiv_pi (U := U) _
    (Module.finrank_pos (R := ℝ) (M := V))
  let φ : V ⊗[ℝ] U →ₗ[ℝ] PiLp 2 fun _ : Fin (Module.finrank ℝ V) => U :=
    TensorProduct.lift (LinearMap.mk₂ ℝ
      (fun v u => WithLp.toLp 2 fun i => (inner ℝ (b i) v : ℝ) • u)
      (fun v w u => PiLp.ext fun i => by
        change (inner ℝ (b i) (v + w) : ℝ) • u = _
        rw [inner_add_right, add_smul]
        rfl)
      (fun c v u => PiLp.ext fun i => by
        change (inner ℝ (b i) (c • v) : ℝ) • u = _
        rw [inner_smul_right, mul_smul]
        rfl)
      (fun v u u' => PiLp.ext fun i => smul_add _ u u')
      (fun c v u => PiLp.ext fun i => smul_comm _ c u))
  refine ⟨e.toLinearIsometry.comp (φ.isometryOfInner fun x y => ?_)⟩
  induction x with
  | zero => rw [map_zero, inner_zero_left, inner_zero_left]
  | add x x' hx hx' => rw [map_add, inner_add_left, inner_add_left, hx, hx']
  | tmul v u =>
    induction y with
    | zero => rw [map_zero, inner_zero_right, inner_zero_right]
    | add y y' hy hy' => rw [map_add, inner_add_right, inner_add_right, hy, hy']
    | tmul w u' =>
      rw [TensorProduct.inner_tmul, ← b.sum_inner_mul_inner v w, Finset.sum_mul, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change inner ℝ ((inner ℝ (b i) v : ℝ) • u) ((inner ℝ (b i) w : ℝ) • u') = _
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm v, mul_assoc]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {𝒰 : GUniverse G U} (e : FixedUnitVector 𝒰)

/-- The images of the origin are a family of points of the `𝕃`-spectrum of subsets. -/
def originFamily {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V : Submodule ℝ E) :
    ThomFamily V (subsetGL 𝒰).obj where
  map p := ComplementSubset.image p ⟨{0}, Set.singleton_subset_iff.2 (zero_mem _)⟩
  map_comp q p := ComplementSubset.image_comp q p _
  continuous_map _ _ _ := continuous_top

end ComplementaryLemmas

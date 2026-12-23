/-
Lemmas only: the value of the curves does not depend on the symplectic form.
-/
import Canon.Lemmas.BareCurves.Value.BraneUnique
import Canon.Lemmas.BareCurves.Value.Existence
import Canon.Lemmas.BareCurves.Value.Local
import Canon.Lemmas.BareCurves.Value.NearForm

/-!
# The value for near symplectic forms

## Main result

* `BareCurves.IsValue.of_isNearForm`: near symplectic forms give the same value.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ σ' : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {i : M → X} {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **The value for a near form**: near symplectic forms that vanish on the threefold give the
curves the same value. -/
theorem IsValue.of_isNearForm (h : IsAdmissiblePath closes σ (fun _ => J) i)
    (hinv : ∀ x, ∀ v w : TangentSpace 𝓘(ℝ, E) x, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w])
    (hσ : IsNearForm σ J σ') (hi : σ'.IsLagrangianEmbedding (𝓡 3) i)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {K : Set X}
    (hK : IsCompact K) {a ε : ℝ} (hε : 0 < ε) (hA : IsConfined σ J 𝒜 n K a ε)
    {f : BareMap (range i) → V} (hf : IsCurveValue (fun _ => J) i o fun q => f q.2)
    (hf0 : ∀ u, eulerCharacteristic u.carrier < n → f u = 0) {x : V}
    (hx : IsValue closes 𝒜 n σ J f x) : IsValue closes 𝒜 n σ' J f x := by
  have hJ := (h.isSmoothFamily 0).isAlmostComplexStructure
  obtain ⟨τ, rfl, rfl, hτ, h1⟩ := hσ.exists_path (h.isTamed 0) hJ
  choose Ω hΩ using h.exists_isRealVolumeForm
  obtain ⟨W, _, _, _, w, hw⟩ := h.exists_isSmoothEmbedding
  obtain ⟨d, hd⟩ := h.exists_isLocalDiffeomorph
  obtain ⟨y, hy⟩ := exists_isValue h.isSpinTest h.isSmoothFamily
    (fun t => (h1 t).1.isTamed (h.isTamed 0) hJ) hτ
    (fun t => ⟨hi.1, hi.2.1, fun m v v' => (h1 t).2 _ _ _ (h.isLagrangianEmbedding.2.2 m v v')
      (hi.2.2 m v v')⟩) h.isClosed_range hd hΩ hw hK (ε₀ := min (ε / 2) (1 / 40)) (by positivity)
    (fun t _ => (h1 t).1.isConfined (h.isTamed 0) hJ hinv hε hA) (T := fun q => f q.2)
    (fun _ _ => hf) fun q => hf0 q.2
  rw [hx.eq_of_le (hy 0 ⟨le_rfl, zero_le_one⟩) le_rfl hf0]
  exact hy 1 ⟨zero_le_one, le_rfl⟩

end BareCurves

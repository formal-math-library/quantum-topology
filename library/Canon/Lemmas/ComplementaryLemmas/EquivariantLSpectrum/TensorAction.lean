import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.ThomSpectrum
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Tensor products of representations with a universe

For an orthogonal representation `V` of `G` the group acts on `V ⊗ U` by `g (v ⊗ u) = g v ⊗ g u`. A
unit vector `e` of `U` that is fixed by `G` gives the copy `V ⊗ e` of `V`.

## Main definitions

* `ComplementaryLemmas.tensorAct`: the action on `V ⊗ U`.
* `ComplementaryLemmas.tensorCopy`: the subspace `V ⊗ e`.
* `ComplementaryLemmas.ThomPoint.tensor`: the pair `(f ⊗ 1, w ⊗ e)` of a pair `(f, w)`.
-/

open CategoryTheory CoordinateFree OnePoint Topology TensorProduct

noncomputable section

namespace ComplementaryLemmas

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {V W Z : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- The action `g (v ⊗ u) = g v ⊗ g u` on `V ⊗ U`. -/
def tensorAct (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (𝒰 : GUniverse G U) : G →* (V ⊗[ℝ] U ≃ₗᵢ[ℝ] V ⊗[ℝ] U) where
  toFun g := congrIsometry (ρ g) (𝒰.act g)
  map_one' := by
    rw [map_one, map_one]
    exact congrIsometry_refl_refl
  map_mul' g h := LinearIsometryEquiv.ext fun x => by
    induction x with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | tmul v u =>
      change ρ (g * h) v ⊗ₜ[ℝ] 𝒰.act (g * h) u = ρ g (ρ h v) ⊗ₜ[ℝ] 𝒰.act g (𝒰.act h u)
      rw [map_mul, map_mul]
      rfl

/-- The action on `V ⊗ U` is tame. -/
theorem isTameAction_tensorAct {ρ : G →* (V ≃ₗᵢ[ℝ] V)} [FiniteDimensional ℝ V]
    (hρ : ∀ v, Continuous fun g => ρ g v) (𝒰 : GUniverse G U) : IsTameAction (tensorAct ρ 𝒰) where
  continuous_apply x := by
    induction x with
    | zero => exact continuous_const.congr fun g => (map_zero (tensorAct ρ 𝒰 g)).symm
    | add x y hx hy => exact (hx.add hy).congr fun g => (map_add (tensorAct ρ 𝒰 g) x y).symm
    | tmul v u => exact continuous_tmul.comp ((hρ v).prodMk (𝒰.continuous_act u))
  exists_invariant_le A hA := by
    obtain ⟨s, hs⟩ := hA.fg_top
    obtain ⟨B, hB, hAB⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
      (Subtype.val '' (s : Set A)) (s.finite_toSet.image _)
    obtain ⟨C, hC, hinv, hBC⟩ := 𝒰.exists_invariant_le B hB
    refine ⟨LinearMap.range (C.subtype.lTensor V), inferInstance, ?_, ?_⟩
    · rintro g _ ⟨x, rfl⟩
      induction x with
      | zero =>
        rw [map_zero, map_zero]
        exact zero_mem _
      | add x y hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
      | tmul v c => exact ⟨ρ g v ⊗ₜ[ℝ] ⟨𝒰.act g c, hinv g c c.2⟩, rfl⟩
    · have hA' : A = Submodule.span ℝ (Subtype.val '' (s : Set A)) := by
        refine Eq.trans ?_ (Submodule.map_span A.subtype (s : Set A))
        rw [hs, Submodule.map_top, Submodule.range_subtype]
      rw [hA']
      refine Submodule.span_le.2 (hAB.trans ?_)
      rintro _ ⟨x, rfl⟩
      refine ⟨(Submodule.inclusion hBC).lTensor V x, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
      rfl

/-- The copy `V ⊗ e` of `V` in `V ⊗ U`. -/
def tensorCopy (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (e : U) :
    Submodule ℝ (V ⊗[ℝ] U) :=
  LinearMap.range ((TensorProduct.mk ℝ V U).flip e)

instance (e : U) [FiniteDimensional ℝ V] : FiniteDimensional ℝ (tensorCopy V e) :=
  inferInstanceAs (FiniteDimensional ℝ (LinearMap.range ((TensorProduct.mk ℝ V U).flip e)))

theorem tensorAct_mem_tensorCopy (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (𝒰 : GUniverse G U) {e : U}
    (he : ∀ g, 𝒰.act g e = e) (g : G) (x : V ⊗[ℝ] U) (hx : x ∈ tensorCopy V e) :
    tensorAct ρ 𝒰 g x ∈ tensorCopy V e := by
  obtain ⟨v, rfl⟩ := hx
  exact ⟨ρ g v, congrArg (ρ g v ⊗ₜ[ℝ] ·) (he g).symm⟩

/-- The pair `(f ⊗ 1, w ⊗ e)` of a pair `(f, w)`. -/
def ThomPoint.tensor (e : U) (p : ThomPoint (⊤ : Submodule ℝ V) (⊤ : Submodule ℝ W)) :
    ThomPoint (tensorCopy V e) (tensorCopy W e) where
  isometry := ⟨p.isometry.toLinearIsometry.rTensor U⟩
  vector := p.vector ⊗ₜ e
  map_mem := by
    rintro _ ⟨v, rfl⟩
    exact ⟨p.isometry v, rfl⟩
  vector_mem := ⟨p.vector, rfl⟩
  inner_eq_zero := by
    rintro _ ⟨v, rfl⟩
    refine (inner_tmul (𝕜 := ℝ) (p.isometry v) p.vector e e).trans ?_
    rw [p.inner_eq_zero v trivial, zero_mul]

theorem ThomPoint.tensor_comp (e : U) (q : ThomPoint (⊤ : Submodule ℝ W) (⊤ : Submodule ℝ Z))
    (p : ThomPoint (⊤ : Submodule ℝ V) (⊤ : Submodule ℝ W)) :
    (q.comp p).tensor e = (q.tensor e).comp (p.tensor e) := by
  refine ThomPoint.ext (fun x => ?_) (TensorProduct.add_tmul _ _ _)
  induction x with
  | zero =>
    exact (map_zero (((q.comp p).tensor e).isometry.toLinearIsometry)).trans
      (map_zero (((q.tensor e).comp (p.tensor e)).isometry.toLinearIsometry)).symm
  | add x y hx hy =>
    exact (map_add (((q.comp p).tensor e).isometry.toLinearIsometry) x y).trans
      ((congrArg₂ (· + ·) hx hy).trans
        (map_add (((q.tensor e).comp (p.tensor e)).isometry.toLinearIsometry) x y).symm)
  | tmul v u => rfl

end ComplementaryLemmas

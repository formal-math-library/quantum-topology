import Canon.AlgebraicTopology.Spectrum.Equivariant.SModule.Basic
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Subsets

/-!
# Fat subsets

Call a subset of `U` fat if it contains a translate of a subspace of finite codimension. The unit
family of the `𝕃`-spectrum of subsets reaches only sets that lie in a translate of `f(0 ⊕ U)`,
for a linear isometry `f` of `U ⊕ U`, and these are not fat. The sets that are not fat are closed
under linear isometries and under inverses of adjoint structure maps.
-/

open CategoryTheory CoordinateFree OnePoint
open FoundationalLemmas.Hopkins (summand)

noncomputable section

namespace ComplementaryLemmas

open GLSpectrum

variable {G : Type} [Group G] [TopologicalSpace G]
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- A set is fat if it contains a translate of a subspace of finite codimension. -/
def IsFat (s : Set U) : Prop :=
  ∃ (F : Type) (_ : AddCommGroup F) (_ : Module ℝ F) (_ : FiniteDimensional ℝ F) (φ : U →ₗ[ℝ] F)
    (z : U), ∀ h, φ h = 0 → z + h ∈ s

theorem IsFat.of_image {V W : Submodule ℝ U} {p : ThomPoint V W} {s : ComplementSubset V}
    (h : IsFat (s.image p).1) : IsFat s.1 := by
  obtain ⟨F, _, _, _, φ, z, hz⟩ := h
  obtain ⟨-, x, -, hx⟩ := hz 0 (map_zero φ)
  refine ⟨F, _, _, inferInstance, φ ∘ₗ p.isometry.toLinearIsometry.toLinearMap, x, fun h hh => ?_⟩
  obtain ⟨-, y, hy, e⟩ := hz (p.isometry h) hh
  have : y = x + h := p.isometry.toLinearIsometry.injective (e.trans (by
    rw [map_add, ← add_assoc]
    exact congrArg (· + _) ((congrArg (p.vector + ·) (add_zero z).symm).trans hx.symm)))
  exact this ▸ hy

theorem IsFat.exists_shift {V W : Submodule ℝ U} [FiniteDimensional ℝ W] (h : V ≤ W)
    {s : ComplementSubset V} (hs : IsFat s.1) : ∃ a : ↥(W ⊓ Vᗮ), IsFat (s.shift W a).1 := by
  obtain ⟨F, _, _, _, φ, x, hx⟩ := hs
  obtain ⟨y, hy, z, hz, rfl⟩ := W.exists_add_mem_mem_orthogonal x
  refine ⟨⟨y, hy, ?_⟩, F × W, _, _, inferInstance,
    φ.prod W.orthogonalProjectionOnto.toLinearMap, z, fun h hh => ?_⟩
  · have := sub_mem (s.2 (hx 0 (map_zero φ))) (Submodule.orthogonal_le h hz)
    rwa [add_zero, add_sub_cancel_right] at this
  · have hW := Submodule.orthogonalProjectionOnto_eq_zero_iff.1 (congrArg Prod.snd hh)
    exact ⟨add_mem hz hW, (add_assoc y z h) ▸ hx h (congrArg Prod.fst hh)⟩

/-- The sets in a translate of `f(0 ⊕ U)` are not fat. -/
theorem not_isFat_unitFamily [IsUniverse U] {V : Submodule ℝ U} {W : Submodule ℝ U}
    (p : ThomPoint (sumSubspace (⊥ : Submodule ℝ U) V) W) (s : ComplementSubset V) :
    ¬ IsFat (s.image (p.comp (.second V))).1 := by
  rintro ⟨F, _, _, _, φ, z, hz⟩
  let f := p.isometry.toLinearIsometry
  have hj (a : U) (ha : φ (f (summand 0 a)) = 0) : a = 0 := by
    obtain ⟨-, x, -, hx⟩ := hz _ ha
    obtain ⟨-, y, -, hy⟩ := hz 0 (map_zero φ)
    replace hx : f (summand 1 x) = (p.comp (.second V)).vector + (z + f (summand 0 a)) := hx
    replace hy : f (summand 1 y) = (p.comp (.second V)).vector + (z + 0) := hy
    have h : f (summand 0 a) = f (summand 1 (x - y)) := by
      rw [map_sub, map_sub, hx, hy, add_zero, ← add_assoc, add_sub_cancel_left]
    refine norm_eq_zero.1 (((f.comp (summand 0)).norm_map a).symm.trans (norm_eq_zero.2 ?_))
    refine inner_self_eq_zero (𝕜 := ℝ).1 ?_
    change inner ℝ (f (summand 0 a)) (f (summand 0 a)) = 0
    nth_rw 2 [h]
    rw [f.inner_map_map, PiLp.inner_apply, Fin.sum_univ_two]
    exact (congrArg₂ (· + ·) (inner_zero_right a) (inner_zero_left (x - y))).trans (add_zero 0)
  have : FiniteDimensional ℝ U := FiniteDimensional.of_injective
    (φ ∘ₗ (f.comp (summand 0)).toLinearMap) ((injective_iff_map_eq_zero _).2 hj)
  exact absurd (Module.rank_lt_aleph0 ℝ U) (IsUniverse.rank_eq_aleph0 (U := U)).not_lt

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]

end ComplementaryLemmas

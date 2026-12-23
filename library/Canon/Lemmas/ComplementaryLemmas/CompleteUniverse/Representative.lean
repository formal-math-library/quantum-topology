import Canon.Lemmas.ComplementaryLemmas.CompleteUniverse.CloseRepresentations
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Representative functions of a compact group

The representative functions of a compact group `G` are the linear combinations of the matrix
coefficients `g ↦ ⟪ρ(g) v, w⟫` of its orthogonal representations. Left translation preserves them,
each lies in a finite-dimensional invariant subspace, and for a second countable group they have
countable dimension.
-/

universe u

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

noncomputable section

namespace ComplementaryLemmas.CompleteUniverse

variable {G : Type u} [Group G] [TopologicalSpace G] {n : ℕ}

/-- The matrix coefficient `g ↦ ⟪ρ(g) v, w⟫` of an orthogonal representation `ρ`. -/
def OrthogonalRep.coefficient (ρ : OrthogonalRep G n) (v w : Coord n) : C(G, ℝ) :=
  ⟨fun g => ⟪ρ.act g v, w⟫_ℝ, (ρ.continuous_act v).inner continuous_const⟩

/-- The matrix coefficient as a bilinear map. -/
def OrthogonalRep.coefficientHom (ρ : OrthogonalRep G n) : Coord n →ₗ[ℝ] Coord n →ₗ[ℝ] C(G, ℝ) :=
  LinearMap.mk₂ ℝ ρ.coefficient
    (fun v v' w => ContinuousMap.ext fun g => by
      change ⟪ρ.act g (v + v'), w⟫_ℝ = ⟪ρ.act g v, w⟫_ℝ + ⟪ρ.act g v', w⟫_ℝ
      rw [map_add, inner_add_left])
    (fun c v w => ContinuousMap.ext fun g => by
      change ⟪ρ.act g (c • v), w⟫_ℝ = c * ⟪ρ.act g v, w⟫_ℝ
      rw [map_smul, real_inner_smul_left])
    (fun v w w' => ContinuousMap.ext fun g => by
      change ⟪ρ.act g v, w + w'⟫_ℝ = ⟪ρ.act g v, w⟫_ℝ + ⟪ρ.act g v, w'⟫_ℝ
      rw [inner_add_right])
    (fun c v w => ContinuousMap.ext fun g => by
      change ⟪ρ.act g v, c • w⟫_ℝ = c * ⟪ρ.act g v, w⟫_ℝ
      rw [real_inner_smul_right])

theorem OrthogonalRep.coefficientHom_apply (ρ : OrthogonalRep G n) (v w : Coord n) :
    ρ.coefficientHom v w = ρ.coefficient v w := rfl

/-- The span of the matrix coefficients of one representation. -/
def OrthogonalRep.coefficients (ρ : OrthogonalRep G n) : Submodule ℝ C(G, ℝ) :=
  Submodule.span ℝ (Set.range fun p : Fin n × Fin n =>
    ρ.coefficient (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1))

instance (ρ : OrthogonalRep G n) : FiniteDimensional ℝ ρ.coefficients :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem OrthogonalRep.coefficient_mem (ρ : OrthogonalRep G n) (v w : Coord n) :
    ρ.coefficient v w ∈ ρ.coefficients := by
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp
  rw [← ρ.coefficientHom_apply, hv, hw]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ <|
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j, i), rfl⟩)

/-- Isomorphic representations have the same matrix coefficients. -/
theorem OrthogonalRep.coefficients_le (ρ σ : OrthogonalRep G n) (A : (Coord n →L[ℝ] Coord n)ˣ)
    (hA : ∀ g, ρ.toEnd g * A = A * σ.toEnd g) : ρ.coefficients ≤ σ.coefficients := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨p, rfl⟩
  have h : ρ.coefficient (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) =
      σ.coefficient (A.inv (EuclideanSpace.single p.1 1))
        (ContinuousLinearMap.adjoint A.val (EuclideanSpace.single p.2 1)) := by
    ext g
    change ⟪ρ.toEnd g _, _⟫_ℝ = ⟪σ.toEnd g _, _⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right]
    congr 1
    have h1 := congrArg (fun T : Coord n →L[ℝ] Coord n =>
      T (A.inv (EuclideanSpace.single p.1 1))) (hA g)
    refine Eq.trans ?_ h1
    change _ = ρ.toEnd g ((A.val * A.inv) _)
    rw [A.val_inv]
    rfl
  change ρ.coefficient _ _ ∈ σ.coefficients
  rw [h]
  exact σ.coefficient_mem _ _

variable (G) in
/-- The representative functions of `G`. -/
def representative : Submodule ℝ C(G, ℝ) :=
  ⨆ n, ⨆ ρ : OrthogonalRep G n, ρ.coefficients

theorem OrthogonalRep.coefficients_le_representative (ρ : OrthogonalRep G n) :
    ρ.coefficients ≤ representative G :=
  le_iSup_of_le n (le_iSup (fun ρ : OrthogonalRep G n => ρ.coefficients) ρ)

/-- The representative functions of a compact second countable group have countable dimension. -/
theorem rank_representative_le [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] : Module.rank ℝ (representative G) ≤ Cardinal.aleph0 := by
  choose S hS h using fun n => OrthogonalRep.exists_countable (G := G) n
  let C : Set C(G, ℝ) := ⋃ n, ⋃ ρ ∈ S n, Set.range fun p : Fin n × Fin n =>
    ρ.coefficient (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1)
  have hC : C.Countable := Set.countable_iUnion fun n => (hS n).biUnion fun ρ _ =>
    Set.countable_range _
  have hle : representative G ≤ Submodule.span ℝ C := by
    refine iSup_le fun n => iSup_le fun ρ => ?_
    obtain ⟨σ, hσ, A, hA⟩ := h n ρ
    refine (ρ.coefficients_le σ A hA).trans (Submodule.span_mono ?_)
    exact Set.subset_iUnion_of_subset n (Set.subset_biUnion_of_mem
      (u := fun ρ : OrthogonalRep G n => Set.range fun p : Fin n × Fin n =>
        ρ.coefficient (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1)) hσ)
  exact (Submodule.rank_mono hle).trans ((rank_span_le C).trans hC.le_aleph0)

/-- Left translation of functions, `(L_h f)(g) = f(h⁻¹ g)`. -/
def translate [IsTopologicalGroup G] (h : G) : C(G, ℝ) →ₗ[ℝ] C(G, ℝ) where
  toFun f := f.comp ⟨fun g => h⁻¹ * g, continuous_const_mul h⁻¹⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem translate_apply [IsTopologicalGroup G] (h : G) (f : C(G, ℝ)) (g : G) :
    translate h f g = f (h⁻¹ * g) := rfl

theorem translate_coefficient [IsTopologicalGroup G] (ρ : OrthogonalRep G n) (h : G)
    (v w : Coord n) : translate h (ρ.coefficient v w) = ρ.coefficient v (ρ.act h w) := by
  ext g
  change ⟪ρ.act (h⁻¹ * g) v, w⟫_ℝ = ⟪ρ.act g v, ρ.act h w⟫_ℝ
  rw [← (ρ.act h).inner_map_map (ρ.act (h⁻¹ * g) v)]
  congr 1
  rw [map_mul, map_inv]
  exact (ρ.act h).apply_symm_apply _

theorem translate_mem_coefficients [IsTopologicalGroup G] (ρ : OrthogonalRep G n) (h : G)
    {f : C(G, ℝ)} (hf : f ∈ ρ.coefficients) : translate h f ∈ ρ.coefficients := by
  have : ρ.coefficients ≤ ρ.coefficients.comap (translate h) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨p, rfl⟩
    change translate h _ ∈ ρ.coefficients
    rw [translate_coefficient]
    exact ρ.coefficient_mem _ _
  exact this hf

theorem translate_mem_representative [IsTopologicalGroup G] (h : G) {f : C(G, ℝ)}
    (hf : f ∈ representative G) : translate h f ∈ representative G := by
  have : representative G ≤ (representative G).comap (translate h) :=
    iSup_le fun n => iSup_le fun ρ => fun f hf =>
      ρ.coefficients_le_representative (translate_mem_coefficients ρ h hf)
  exact this hf

end ComplementaryLemmas.CompleteUniverse

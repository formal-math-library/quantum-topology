import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Mathlib.Geometry.Manifold.SmoothEmbedding

open scoped Manifold ContDiff

noncomputable section

namespace ExtendedSimplex

/-- The chart of `∆̄^l` followed back by the inclusion is the affine map `s ↦ (1 - ∑ sᵢ, s)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
theorem val_chart_symm (l : ℕ) (s : EuclideanSpace ℝ (Fin l)) :
    ((ExtendedSimplex.chart l).symm s).1 =
      Fin.cons (α := fun _ => ℝ) (1 - ∑ i, s i) (fun i => s i) :=
  rfl

/-- The chart of `∆̄^l` is the restriction of the continuous linear map `t ↦ (t₁, …, t_l)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
theorem chart_apply_eq_clm (l : ℕ) (t : ExtendedSimplex l) :
    ExtendedSimplex.chart l t =
      ((EuclideanSpace.equiv (Fin l) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin l =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l + 1) => ℝ) i.succ)) t.1 :=
  rfl

/-- The chart's inverse followed by the inclusion, `s ↦ (1 - ∑ sᵢ, s)`, is `C^∞`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
theorem contDiff_val_chart_symm (l : ℕ) :
    ContDiff ℝ ∞ fun s : EuclideanSpace ℝ (Fin l) => ((ExtendedSimplex.chart l).symm s).1 := by
  have hcons : ContDiff ℝ ∞
      (fun s : Fin l → ℝ => (Fin.cons (1 - ∑ i, s i) s : Fin (l + 1) → ℝ)) :=
    contDiff_pi.2 fun i => Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
      (fun j => by simp only [Fin.cons_succ]; exact contDiff_apply ℝ ℝ j) i
  exact hcons.comp (EuclideanSpace.equiv (Fin l) ℝ).contDiff

/-- The inclusion `∆̄^l → ℝ^{l+1}` is `C^∞` for the charted structure of `∆̄^l`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
theorem contMDiff_val (l : ℕ) :
    ContMDiff (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ) ∞
      (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val, fun x y => ?_⟩
  exact (contDiff_val_chart_symm l).contDiffOn

/-- The inclusion `∆̄^l → ℝ^{l+1}` is a closed embedding.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
theorem isClosedEmbedding_val (l : ℕ) :
    Topology.IsClosedEmbedding (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) :=
  .subtypeVal (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i)
    continuous_const)

/-- The map `t ↦ chart⁻¹ (t₁, …, t_l)`, `ℝ^{l+1} → ∆̄^l`, is `C^∞` and a left inverse of the
inclusion.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
theorem contMDiff_leftInverse_val (l : ℕ) :
    ContMDiff 𝓘(ℝ, Fin (l + 1) → ℝ) (𝓡 l) ∞
        (fun t : Fin (l + 1) → ℝ =>
          (ExtendedSimplex.chart l).symm
            ((EuclideanSpace.equiv (Fin l) ℝ).symm fun i => t i.succ)) ∧
      ∀ t : ExtendedSimplex l,
        (ExtendedSimplex.chart l).symm
          ((EuclideanSpace.equiv (Fin l) ℝ).symm fun i => t.1 i.succ) = t := by
  refine ⟨?_, fun t => (ExtendedSimplex.chart l).symm_apply_apply t⟩
  have hsymm : ContMDiff (𝓡 l) (𝓡 l) ∞ (ExtendedSimplex.chart l).symm := by
    rw [contMDiff_iff]
    refine ⟨(ExtendedSimplex.chart l).symm.continuous, fun x y => ?_⟩
    refine (contDiff_id.contDiffOn).congr fun s _ => ?_
    exact ((ExtendedSimplex.chart l).apply_symm_apply s)
  have htail : ContDiff ℝ ∞ fun t : Fin (l + 1) → ℝ =>
      (EuclideanSpace.equiv (Fin l) ℝ).symm fun i => t i.succ :=
    (EuclideanSpace.equiv (Fin l) ℝ).symm.contDiff.comp
      (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ j.succ)
  exact hsymm.comp htail.contMDiff

/-- The linear isomorphism `ℝ^l × ℝ ≃ ℝ^{l+1}`, `(s, c) ↦ (c - ∑ sᵢ, s)`: on `ℝ^l × 0` it is the
linear part of the chart's inverse.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
def immersionEquiv (l : ℕ) : (EuclideanSpace ℝ (Fin l) × ℝ) ≃L[ℝ] (Fin (l + 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.cons (α := fun _ => ℝ) (p.2 - ∑ i, p.1 i) fun i => p.1 i
      invFun := fun t => ((EuclideanSpace.equiv (Fin l) ℝ).symm fun i => t i.succ,
        t 0 + ∑ i : Fin l, t i.succ)
      map_add' := fun p q => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Prod.fst_add, Prod.snd_add, Fin.cons_zero, Pi.add_apply, PiLp.add_apply,
            Finset.sum_add_distrib]
          ring
        · simp only [Prod.fst_add, Fin.cons_succ, Pi.add_apply, PiLp.add_apply]
      map_smul' := fun c p => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Prod.smul_fst, Prod.smul_snd, Fin.cons_zero, Pi.smul_apply,
            PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
          ring
        · simp only [Prod.smul_fst, Fin.cons_succ, Pi.smul_apply, PiLp.smul_apply,
            RingHom.id_apply]
      left_inv := fun p => by
        ext i
        · rfl
        · change p.2 - ∑ i, p.1 i + ∑ i : Fin l, p.1 i = p.2
          ring
      right_inv := fun t => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · change t 0 + ∑ i : Fin l, t i.succ - ∑ i : Fin l, t i.succ = t 0
          ring
        · rfl }

/-- `immersionEquiv l (s, c) = (c - ∑ sᵢ, s)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
theorem immersionEquiv_apply (l : ℕ) (p : EuclideanSpace ℝ (Fin l) × ℝ) :
    immersionEquiv l p = Fin.cons (α := fun _ => ℝ) (p.2 - ∑ i, p.1 i) fun i => p.1 i :=
  rfl

/-- The inclusion `∆̄^l → ℝ^{l+1}` is a smooth embedding with closed image: in the chart of `∆̄^l`
and the translate of `ℝ^{l+1}` by `-(1, 0, …, 0)` it reads `s ↦ immersionEquiv l (s, 0)`.
See more: Grady–Pavlov, Extended field theories are local, Definition 2.5.2.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
theorem isSmoothEmbedding_val (l : ℕ) :
    Manifold.IsSmoothEmbedding (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ) ∞
        (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) ∧
      Topology.IsClosedEmbedding (Subtype.val : ExtendedSimplex l → Fin (l + 1) → ℝ) := by
  refine ⟨⟨?_, (isClosedEmbedding_val l).isEmbedding⟩, isClosedEmbedding_val l⟩
  let e₀ : Fin (l + 1) → ℝ := Fin.cons (α := fun _ => ℝ) 1 0
  let τ : OpenPartialHomeomorph (Fin (l + 1) → ℝ) (Fin (l + 1) → ℝ) :=
    (Homeomorph.addRight (-e₀)).toOpenPartialHomeomorph
  have hτ : τ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (l + 1) → ℝ) ∞ (Fin (l + 1) → ℝ) := by
    refine τ.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
    · exact (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  refine Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    continuous_subtype_val.continuousAt (immersionEquiv l) (chartAt _ x) τ
    (mem_chart_source _ x) (by simp [τ]) (IsManifold.chart_mem_maximalAtlas x) hτ ?_
  intro s _
  change ((ExtendedSimplex.chart l).symm s).1 + -e₀ = immersionEquiv l (s, 0)
  rw [val_chart_symm, immersionEquiv_apply]
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [e₀, Pi.add_apply, Pi.neg_apply, Fin.cons_zero]
    ring
  · simp only [e₀, Pi.add_apply, Pi.neg_apply, Fin.cons_succ, Pi.zero_apply, neg_zero,
      add_zero]

end ExtendedSimplex

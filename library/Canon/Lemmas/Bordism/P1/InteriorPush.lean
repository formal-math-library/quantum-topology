/-
Tangent data on the interior of a bounding manifold, pushed to the whole of it.
-/
import Canon.Lemmas.Bordism.CollarTwist
import Canon.Lemmas.Bordism.P1.PairPullback

/-!
# Data on the interior of a bounding manifold

A bounding manifold is squeezed into its interior along the collar.  So local tangent data on the
interior pull back to tangent data on the whole manifold.

## Main results

* `BordismB.Bounding.exists_tangentData_of_interior`.
-/

open scoped Manifold ContDiff Topology
open Filter Set Function Manifold

noncomputable section

namespace BordismB.Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [CompactSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} (W : Bounding I P o)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Data on the interior give data on a bounding manifold**, pulled back along the squeezing of
the collar by a function `φ`, which is `t + δ` up to the height `δ` and the identity from `4 δ`
on. -/
theorem exists_tangentData_of_interior
    {p : W.carrier → (EuclideanSpace ℝ (Fin 1) × E →L[ℝ] F) ×
      (F →L[ℝ] EuclideanSpace ℝ (Fin 1) × E)}
    (hp : ∀ x, x ∉ ((𝓡∂ 1).prod I).boundary W.carrier → IsDataAt ((𝓡∂ 1).prod I) p x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (φ : ℝ → ℝ) (D : TangentData ((𝓡∂ 1).prod I) W.carrier F),
      ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, t ≤ δ → φ t = t + δ) ∧
      (∀ t, 4 * δ ≤ t → φ t = t) ∧
      ∀ x, PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p (collarTwist W.collar φ) x (D.toPair x) := by
  obtain ⟨φ, hφ, hφ', hφ0, hφ1⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := δ) (b := 4 * δ) (α₀ := 1) (β₀ := δ) (α₁ := 1) (β₁ := 0) (by linarith) one_pos one_pos
    (by linarith)
  have hmono : StrictMono φ := strictMono_of_deriv_pos hφ'
  have h0 : φ 0 = δ := by rw [hφ0 0 hδ.le]; ring
  have hnn : ∀ t, 0 ≤ t → δ ≤ φ t := fun t ht => h0 ▸ hmono.monotone ht
  have hnn0 : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht => hδ.le.trans (hnn t ht)
  have hR : ∀ t, 4 * δ ≤ t → φ t = t := fun t ht => by rw [hφ1 t ht]; ring
  set T : W.carrier → W.carrier := collarTwist W.collar φ
  have hT : ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ T :=
    contMDiff_collarTwist W.isLocalDiffeomorph_collar W.injective_collar hφ hnn0 hR
  have hTi : ∀ x, Injective (show EuclideanSpace ℝ (Fin 1) × E →L[ℝ] EuclideanSpace ℝ (Fin 1) × E
      from mfderiv ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) T x) := fun x =>
    injective_mfderiv_collarTwist W.isLocalDiffeomorph_collar W.injective_collar hφ hnn0 hR
      (fun t => (hφ' t).ne') x
  have hTinv : ∀ x, (show EuclideanSpace ℝ (Fin 1) × E →L[ℝ] EuclideanSpace ℝ (Fin 1) × E
      from mfderiv ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) T x).IsInvertible := fun x =>
    ⟨(LinearEquiv.ofInjectiveEndo _ (hTi x)).toContinuousLinearEquiv, by ext <;> rfl⟩
  have hTb : ∀ x, T x ∉ ((𝓡∂ 1).prod I).boundary W.carrier := by
    intro x hx
    rw [W.boundary_eq] at hx
    obtain ⟨r, hr, hrx⟩ := hx
    by_cases hxc : x ∈ range W.collar
    · obtain ⟨q, rfl⟩ := hxc
      rw [show T (W.collar q) = _ from collarTwist_apply W.injective_collar φ q] at hrx
      have h1 := congrArg (fun z => halfLineCoord z.1) (W.injective_collar hrx)
      have h2 : halfLineCoord r.1 = 0 := hr
      simp only [h2, halfLineCoord_map (hnn0 _ (halfLineCoord_nonneg q.1))] at h1
      linarith [hnn _ (halfLineCoord_nonneg q.1)]
    · have h1 : T x = x := collarTwist_of_notMem_range hxc φ
      exact hxc ⟨r, hrx.trans h1⟩
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨p', hp'⟩ := exists_isDataAt_of_local (I := (𝓡∂ 1).prod I) (M := W.carrier) (F := F)
    (R := fun x q => PullsBack ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) p T x q) isOpen_univ
    (fun x _ q q' h h' => h.unique h' (hTi x)) fun x _ =>
      (hp _ (hTb x)).exists_pullsBack (hT x) (Eventually.of_forall hTinv)
  exact ⟨φ, TangentData.ofPair fun x => (hp' x (mem_univ x)).1, hφ, hφ',
    fun t ht => by rw [hφ0 t ht, one_mul], hR, fun x => (hp' x (mem_univ x)).2⟩

end BordismB.Bounding

end

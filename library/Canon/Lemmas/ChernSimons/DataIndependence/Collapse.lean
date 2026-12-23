/-
The change of a functional on three-chains when simplices are collapsed near their faces.
-/
import Canon.Lemmas.Geometry.Manifold.LowDimensionalCycles

/-!
# Functionals on three-chains and the collapse of simplices

An additive function on smooth three-chains that vanishes on cycles changes by a function of the
faces when a simplex is made constant near its faces, in the direction across them.  If the function
takes equal values on simplices that are related at each point, so does the function of the faces.

## Main results

* `Manifold.exists_apply_collapse_sub`: the change.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  {A : Type*} [AddCommGroup A]

/-- The straight path from the points of affine space to their images by the collapse. -/
def collapsePath (n k : ℕ) (q : ℝ × (Fin k → ℝ)) : Fin k → ℝ :=
  (1 - q.1) • q.2 + q.1 • Fin.tail (faceCollapseIter n (barycentric q.2)).1

/-- The path is smooth. -/
theorem contMDiff_collapsePath (n : ℕ) {k : ℕ} (hk : k ≤ 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin k → ℝ) ∞ (collapsePath n k) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine (((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
    (contDiff_fst.smul (contDiff_pi.2 fun j => contDiff_iff_contDiffAt.2 fun q => ?_))).contMDiff
  exact contDiffAt_pi.1 ((contDiffAt_faceCollapseIter hk n
    (hasLargeCoord_of_sum hk (sum_barycentric q.2))).comp q
    ((contDiff_barycentric k).comp contDiff_snd).contDiffAt) j.succ

/-- The path stays in the simplex. -/
theorem exists_collapsePath_eq (n : ℕ) {k : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (u : stdSimplex ℝ (Fin (k + 1))) : ∃ y : stdSimplex ℝ (Fin (k + 1)),
      y.1 = (1 - t) • u.1 + t • (faceCollapseIter n u.1).1 ∧
        collapsePath n k (t, Fin.tail u.1) = Fin.tail y.1 :=
  ⟨⟨_, convex_stdSimplex ℝ _ u.2 (faceCollapseIter n u.1).2 (by linarith [ht.2]) ht.1
    (sub_add_cancel 1 t)⟩, rfl, by rw [collapsePath, barycentric_tail u.2.2]; rfl⟩

/-- **The change of a functional when a simplex is collapsed near its faces** is a sum over the
faces, of a function that takes equal values on pointwise related simplices if the functional
does. -/
theorem exists_apply_collapse_sub [IsManifold J ∞ N] (hext : HasSmoothExtensions J N)
    (T : (SmoothSimplex J N 3 →₀ ℤ) →+ A) (hT : ∀ c, chainBoundary 2 c = 0 → T c = 0) (n : ℕ) :
    ∃ W : SmoothSimplex J N 2 → A,
      (∀ τ τ' : SmoothSimplex J N 3, (∀ x, τ'.1 x = τ.1 (faceCollapseIter n x.1)) →
        T (Finsupp.single τ' 1) - T (Finsupp.single τ 1) =
          ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • W (τ.comap i.succAbove)) ∧
      ∀ r : N → N → Prop, (∀ τ τ' : SmoothSimplex J N 3, (∀ x, r (τ.1 x) (τ'.1 x)) →
          T (Finsupp.single τ 1) = T (Finsupp.single τ' 1)) →
        ∀ ν ν' : SmoothSimplex J N 2, (∀ x, r (ν.1 x) (ν'.1 x)) → W ν = W ν' := by
  choose F hF hFu using fun ν : SmoothSimplex J N 2 =>
    ν.exists_contMDiff_extension hext (by norm_num)
  have hP (ν : SmoothSimplex J N 2) : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) J ∞
      fun q => F ν (collapsePath n 2 q) :=
    (hF ν).comp (contMDiff_collapsePath n (by norm_num))
  refine ⟨fun ν => T (prismImage (hP ν)), fun τ τ' h => ?_, fun r hr ν ν' hν => ?_⟩
  · obtain ⟨f, hf, hfu⟩ := τ.exists_contMDiff_extension hext le_rfl
    have e := apply_ends_sub T (fun g hg x hx => hT _ (by
        rw [chainBoundary_pushChain, hx, map_zero])) hf (contMDiff_collapsePath n le_rfl)
      (fun i => hP (τ.comap i.succAbove)) fun i t ht u => by
        obtain ⟨y, hy, hyc⟩ := exists_collapsePath_eq n ht u
        obtain ⟨z, hz, hzc⟩ := exists_collapsePath_eq n ht (stdSimplex.map i.succAbove u)
        have hzy : z = stdSimplex.map i.succAbove y := Subtype.ext (by
          rw [hz, faceCollapseIter_map_succAbove le_rfl]
          change _ = FunOnFinite.linearMap ℝ ℝ i.succAbove y.1
          rw [hy, map_add, map_smul, map_smul]
          rfl)
        rw [hzc, hfu, hyc, hFu, hzy]
        rfl
    refine Eq.trans (congrArg₂ (fun a b => T (Finsupp.single a 1) - T (Finsupp.single b 1))
      (Subtype.ext (funext fun u => Eq.symm ?_)) (Subtype.ext (funext fun u => Eq.symm ?_))) e
    · change f ((1 - (1 : ℝ)) • Fin.tail u.1 +
        (1 : ℝ) • Fin.tail (faceCollapseIter n (barycentric (Fin.tail u.1))).1) = τ'.1 u
      rw [sub_self, zero_smul, zero_add, one_smul, barycentric_tail u.2.2, hfu, h]
    · change f ((1 - (0 : ℝ)) • Fin.tail u.1 + (0 : ℝ) • _) = τ.1 u
      rw [sub_zero, one_smul, zero_smul, add_zero, hfu]
  · simp only [prismImage, crossOne_single, one_mul, one_smul, map_sum, map_smul, map_zsmul,
      pushChain_single]
    refine Finset.sum_congr rfl fun j _ => congrArg ((-1 : ℤ) ^ (j : ℕ) • ·) (hr _ _ fun x => ?_)
    obtain ⟨y, -, hy⟩ := exists_collapsePath_eq n
      (t := SmoothSimplex.unitPath.1 (stdSimplex.map (edgeMap j) x))
      ⟨(stdSimplex.map (edgeMap j) x).2.1 1, stdSimplex.le_one (stdSimplex.map (edgeMap j) x) 1⟩
      (stdSimplex.map j.predAbove x)
    refine (congrArg₂ r ?_ ?_).mpr (hν y)
    · exact (congrArg (F ν) hy).trans (hFu ν y)
    · exact (congrArg (F ν') hy).trans (hFu ν' y)

end Manifold

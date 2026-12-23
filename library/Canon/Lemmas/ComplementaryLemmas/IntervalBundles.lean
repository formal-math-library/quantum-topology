import Canon.Geometry.Manifold.Bordism.Interval
import Canon.Lemmas.Bordism.ExtendedSimplex

/-!
# The simplices of the simplicial sets of interval bundles

The `l`-simplices of the simplicial set `Bordism.intervalBundles` at level `k` are smooth maps in
the affine coordinates `x_1, …, x_l` of the extended simplex. Here they are described by their end
points, as functions on the extended simplex itself.

## Main results

* `ComplementaryLemmas.IntervalBundles.exists_bundle_iff`: which functions are the end points of a simplex.
* `ComplementaryLemmas.IntervalBundles.bundle_ext`: the end points determine the simplex.
-/

open CategoryTheory Opposite HigherBord
open scoped Manifold ContDiff Simplicial

noncomputable section

namespace ComplementaryLemmas.IntervalBundles

/-- The inverse of the chart of the extended simplex is smooth as a map to `ℝ^(l+1)`. -/
theorem contDiff_chart_symm (l : ℕ) :
    ContDiff ℝ ∞ fun y => ((ExtendedSimplex.chart l).symm y).1 := by
  have h : ContDiff ℝ ∞ fun y : Fin l → ℝ =>
      (Fin.cons (1 - ∑ i, y i) y : Fin (l + 1) → ℝ) := by
    refine contDiff_pi.2 (Fin.cases ?_ fun j => ?_)
    · simp only [Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum fun j _ => contDiff_apply ℝ ℝ j)
    · simp only [Fin.cons_succ]
      exact contDiff_apply ℝ ℝ j
  exact h.comp (EuclideanSpace.equiv (Fin l) ℝ).contDiff

/-- The `l`-simplices of `Bordism.intervalBundles` at level `k`, written out: smooth maps from the
affine coordinates of the extended simplex to ordered tuples of intervals. -/
abbrev Bundle (k l : ℕ) : Type :=
  {f : C^∞⟮𝓡 l, (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin l)));
      𝓘(ℝ, Fin (k + 1) → ℝ × ℝ), Fin (k + 1) → ℝ × ℝ⟯ // ∀ s, Bordism.IsOrderedTuple (f s)}

/-- The value of a bundle is a smooth function on the extended simplex. -/
theorem Bundle.isSmooth {k l : ℕ} (f : Bundle k l) :
    ExtSimplex.IsSmooth fun s => f.1 ⟨ExtendedSimplex.chart l s, trivial⟩ := by
  have hmk : ContMDiff (𝓡 l) (𝓡 l) ∞ (fun x => ⟨x, trivial⟩ :
      EuclideanSpace ℝ (Fin l) → (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin l)))) :=
    fun x => (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 l) (I' := 𝓡 l) ⊤ _ x).1 contMDiffAt_id
  exact ⟨fun x => f.1 ⟨(EuclideanSpace.equiv (Fin l) ℝ).symm fun i => x i.succ, trivial⟩,
    (f.1.contMDiff.comp hmk).contDiff.comp ((EuclideanSpace.equiv (Fin l) ℝ).symm.contDiff.comp
      (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ)), fun _ => rfl⟩

/-- **The simplices of `Bordism.intervalBundles`.** Functions `a_j` and `b_j` on the extended
`l`-simplex are the end points of an `l`-simplex at level `k` exactly when they are smooth and
`[a_0(s), b_0(s)] ≤ ⋯ ≤ [a_k(s), b_k(s)]` are ordered intervals with non-empty interior at every
parameter `s`. -/
theorem exists_bundle_iff {k l : ℕ} (a b : Fin (k + 1) → ExtSimplex l → ℝ) :
    (∃ f : (Bordism.intervalBundles.obj (op ⦋k⦌)).obj (op ⦋l⦌),
      ∀ s j, f.1 ⟨ExtendedSimplex.chart l s, trivial⟩ j = (a j s, b j s)) ↔
    (∀ j, ExtSimplex.IsSmooth (a j)) ∧ (∀ j, ExtSimplex.IsSmooth (b j)) ∧
      (∀ j s, a j s < b j s) ∧ (∀ i j, i ≤ j → ∀ s, a i s ≤ a j s) ∧
        ∀ i j, i ≤ j → ∀ s, b i s ≤ b j s := by
  constructor
  · rintro ⟨(f : Bundle k l), hf⟩
    have ha (j s) : a j s = (f.1 ⟨ExtendedSimplex.chart l s, trivial⟩ j).1 :=
      (congrArg Prod.fst (hf s j)).symm
    have hb (j s) : b j s = (f.1 ⟨ExtendedSimplex.chart l s, trivial⟩ j).2 :=
      (congrArg Prod.snd (hf s j)).symm
    obtain ⟨G, hG, hGf⟩ := f.isSmooth
    refine ⟨fun j => ⟨fun x => (G x j).1,
        contDiff_fst.comp ((contDiff_apply ℝ (ℝ × ℝ) j).comp hG),
        fun s => (congrArg (fun z => (z j).1) (hGf s)).trans (ha j s).symm⟩,
      fun j => ⟨fun x => (G x j).2, contDiff_snd.comp ((contDiff_apply ℝ (ℝ × ℝ) j).comp hG),
        fun s => (congrArg (fun z => (z j).2) (hGf s)).trans (hb j s).symm⟩,
      fun j s => ?_, fun i j h s => ?_, fun i j h s => ?_⟩
    · rw [ha, hb]; exact (f.2 _).1 j
    · rw [ha, ha]; exact (f.2 _).2.1 h
    · rw [hb, hb]; exact (f.2 _).2.2 h
  · rintro ⟨ha, hb, hlt, hma, hmb⟩
    let f : Bundle k l :=
      ⟨⟨fun y j => (a j ((ExtendedSimplex.chart l).symm y.1),
          b j ((ExtendedSimplex.chart l).symm y.1)),
        (contDiff_pi.2 fun j => ((ha j).comp_curve (contDiff_chart_symm l)).prodMk
          ((hb j).comp_curve (contDiff_chart_symm l))).contMDiff.comp contMDiff_subtype_val⟩,
        fun _ => ⟨fun j => hlt j _, fun i j h => hma i j h _, fun i j h => hmb i j h _⟩⟩
    exact ⟨f, fun s j =>
      congrArg (fun s => (a j s, b j s)) ((ExtendedSimplex.chart l).symm_apply_apply s)⟩

/-- An `l`-simplex of `Bordism.intervalBundles` is determined by its end points. -/
theorem bundle_ext {k l : ℕ} {f g : (Bordism.intervalBundles.obj (op ⦋k⦌)).obj (op ⦋l⦌)}
    (h : ∀ s j, f.1 ⟨ExtendedSimplex.chart l s, trivial⟩ j =
      g.1 ⟨ExtendedSimplex.chart l s, trivial⟩ j) : f = g := by
  refine Subtype.ext (ContMDiffMap.ext fun y => funext fun j => ?_)
  have e : (⟨ExtendedSimplex.chart l ((ExtendedSimplex.chart l).symm y.1), trivial⟩ :
      (ExtendedSimplex.cartesianSpace l).carrier) = y :=
    Subtype.ext ((ExtendedSimplex.chart l).apply_symm_apply y.1)
  exact e ▸ h ((ExtendedSimplex.chart l).symm y.1) j

end ComplementaryLemmas.IntervalBundles

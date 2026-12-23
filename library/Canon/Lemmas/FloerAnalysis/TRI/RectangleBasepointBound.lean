/-
Bounds for rectangles of every multiplicity at the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEnergy
import Canon.Lemmas.FloerAnalysis.TRI.RectangleLevels
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedAssociativity

/-!
# Bounds for rectangles with bounded multiplicities at the basepoints

In an admissible multi-diagram the classes of rectangles between four generators whose windings
are non-negative at the marked points and at most `b` at the basepoints have bounded windings at
the marked points.  So holomorphic rectangles in these classes have bounded energy, as the count
of rectangles with every multiplicity at the basepoint needs (Ozsváth and Szabó, Lemma 8.9).

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_winding_bound_rectangle_le`: the bound on the windings.
* `FloerAnalysis.MultiAnalyticData.exists_energy_bound_rectangle_le`: the bound on the energy.
-/

open Complex Set Metric HeegaardFloer Finsupp
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {a b e o : Fin n}
  (hadm : D.IsAdmissible) (hab : a ≠ b) (hbe : b ≠ e) (heo : e ≠ o) (hao : a ≠ o)

include hadm hab hbe heo hao in
/-- The non-negative windings of classes of rectangles between four generators, at most `β` at
the basepoints, are bounded at the marked points. -/
theorem exists_winding_bound_rectangle_le (x : D.Generator a b) (y : D.Generator b e)
    (z : D.Generator e o) (v : D.Generator a o) (β : ℕ) :
    ∃ M : ℕ, ∀ R : D.RectClass x y z v,
      (∀ m k, HasRectangleWinding (D.w m) R k → k ≤ (β : ℤ)) →
      (∀ p ∈ Δ.marked, ∀ k, HasRectangleWinding p R k → 0 ≤ k) →
      ∀ p ∈ Δ.marked, ∀ k, HasRectangleWinding p R k → k ≤ (M : ℤ) := by
  classical
  have hoff := Δ.marked_finite_and_off
  let s : (Fin D.k → Fin (β + 1)) → Set (D.Surface → ℤ) := fun c =>
    {f | ContinuousOn f (⋃ a, familySet D.curve a)ᶜ ∧ (∀ m, f (D.w m) = ((c m).1 : ℤ)) ∧
      ∀ i j p κ δ Ψ, i ≠ j → IsCrossingData D.curve i j p κ δ Ψ →
        2 * (f (pencilPoint p κ) - f (pencilPoint p (I * κ)) + f (pencilPoint p (-κ)) -
          f (pencilPoint p (-(I * κ)))) = linearCombination ℤ (D.crossWeight i j p)
            (single ⟨(a, b), x⟩ 1 + single ⟨(b, e), y⟩ 1 + single ⟨(e, o), z⟩ 1 -
              single ⟨(a, o), v⟩ 1)}
  choose M hM using fun c => D.exists_bound_of_alternating (Q := ∅)
    (fun _ hφ _ h0 _ => hadm.eq_zero_of_nonneg hφ h0) hoff.1 hoff.2 Δ.meetsEveryRegion (s c)
    (fun f hf => hf.1) (fun f hf f' hf' m => (hf.2.1 m).trans (hf'.2.1 m).symm)
    (fun _ _ _ _ _ hq => hq.elim)
    fun f hf f' hf' i j p κ δ Ψ hij hd => mul_left_cancel₀ two_ne_zero
      ((hf.2.2 i j p κ δ Ψ hij hd).trans (hf'.2.2 i j p κ δ Ψ hij hd).symm)
  refine ⟨∑ c, M c, fun R hβ h0 p hp k hk => ?_⟩
  obtain ⟨f, hfc, halt, hf⟩ := D.exists_rectangleDomain_of_class hab hbe heo hao R
  have hw : ∀ m, 0 ≤ f (D.w m) ∧ f (D.w m) ≤ (β : ℤ) := fun m =>
    have hm := (hf _ (D.w_notMem_familySet m) _).2 rfl
    ⟨h0 _ (Δ.w_mem m) _ hm, hβ m _ hm⟩
  set c : Fin D.k → Fin (β + 1) := fun m => ⟨(f (D.w m)).toNat, by have := hw m; omega⟩ with hc
  rw [(hf p (hoff.2 p hp) k).1 hk]
  refine (hM c f ⟨hfc, fun m => (Int.toNat_of_nonneg (hw m).1).symm, halt⟩
    (fun q hq => h0 q hq _ ((hf q (hoff.2 q hq) _).2 rfl)) p hp).trans ?_
  exact_mod_cast Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)

variable (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
  fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

include hadm hab hbe heo hao in
/-- **The energy bound for rectangles of bounded multiplicity at the basepoints.**  Rectangles of
finite energy of every modulus between four generators that wind at most `β` times about the
basepoints and are holomorphic for structures tamed with the constant `C` have bounded energy. -/
theorem exists_energy_bound_rectangle_le (C : ℝ≥0) (x : D.Generator a b) (y : D.Generator b e)
    (z : D.Generator e o) (v : D.Generator a o) (β : ℕ) :
    ∃ A : ℝ≥0, ∀ (l m : ℝ) (J : ℂ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (h : -1 < l ∧ l < m ∧ m < 1)
      (hu : BoundaryIn (rectangleBoundary l m (torus (range ∘ D.curve a))
        (torus (range ∘ D.curve b)) (torus (range ∘ D.curve e)) (torus (range ∘ D.curve o))
        x.1 y.1 z.1 v.1) u),
      (∀ q k, HasRectangleWinding (D.w q) (rectangleClassAt h u hu) k → k ≤ (β : ℤ)) →
      (∀ ζ ∈ ball (0 : ℂ) 1, IsTamedField Δ.metric G Δ.nearDiagonal C (J ζ) ∧
        ∀ p ∈ Δ.nearDiagonal, ∀ w : Fin D.d → ℂ, J ζ p w = I • w) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension u) (ball 0 1) →
      (∀ ζ ∈ ball (0 : ℂ) 1, planeDeriv (diskExtension u) ζ I =
        J ζ (diskExtension u ζ) (planeDeriv (diskExtension u) ζ 1)) →
      energy G (ball 0 1) (diskExtension u) ≠ ⊤ →
      energy G (ball 0 1) (diskExtension u) ≤ A := by
  obtain ⟨hV, -, hB, -⟩ := Δ.data_conditions
  obtain ⟨K, hK⟩ := Δ.exists_energy_le_rectangle G (a := a) (b := b) (e := e) (o := o) C
  obtain ⟨M, hM⟩ := Δ.exists_winding_bound_rectangle_le hadm hab hbe heo hao x y z v β
  refine ⟨K * M, fun l m J u h hu hw hJ hsm hhol hfin => hK M x y z v l m J u hu hJ hsm hhol hfin
    fun p hp k hk => ?_⟩
  have hiff : ∀ {q}, q ∈ Δ.marked → ∀ r,
      HasRectangleWinding q (rectangleClassAt h u hu) r ↔
        HasDiscWinding SymmetricProductSpace.mk q (diskExtension u) r := fun hq _ =>
    have hq' := Δ.marked_finite_and_off.2 _ hq
    hasRectangleWinding_rectangleClassAt_iff (D.notMem_circle hq' a) (D.notMem_circle hq' b)
      (D.notMem_circle hq' e) (D.notMem_circle hq' o) h hu
  refine hM _ hw (fun q hq r hr => ?_) p hp k ((hiff hp k).2 hk)
  exact (discWinding_nonneg_and_le (N := ⋃ i, familySet D.curve i) (B := Δ.marked)
    Δ.meetsEveryRegion hV hB (fun ζ hζ => (hJ ζ hζ).2) hsm hhol
    (fun ζ hζ q hq => mem_circles_of_boundaryIn hu hζ hq) (Δ.marked_finite_and_off.2 q hq)
    ((hiff hq r).1 hr)).1

end FloerAnalysis.MultiAnalyticData

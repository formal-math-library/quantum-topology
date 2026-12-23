/-
The square of the minus differential for data whose marked points need not contain the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.MinusSquare
import Canon.Lemmas.FloerAnalysis.Grid.RegionBasepoints

/-!
# The square of the minus differential at unmarked basepoints

The multiplicities of a class are constant on a region, so moving the basepoints to the marked
points of their regions keeps the minus differential, and the data become analytic data.  Hence
the square of the minus differential of a doubly pointed diagram of a knot in the three-sphere is
a multiple of `U` on the diagonal for a generic path of any data with a marked point in every
region (Manolescu, Ozsváth and Sarkar, Section 2).

## Main results

* `FloerAnalysis.Link.minusDifferential_eq_of_mem_region`: moving a basepoint inside its region.
* `FloerAnalysis.Link.holdsForGenericPath_sq_single_eq`: the square.
-/

open Set Metric HeegaardFloer
open FloerAnalysis.Grid (moveBasepoints)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Link

/-- **Basepoints may move inside their regions**: the minus differential does not change. -/
theorem minusDifferential_eq_of_mem_region (D : PointedDiagram) {l : ℕ} (w w' : Fin l → D.Surface)
    (hw : ∀ i, w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hw' : ∀ i, w' i ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (w i))
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    minusDifferential (range ∘ D.lower) (range ∘ D.upper) w' J =
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) w J := by
  unfold minusDifferential minusDifferential.model
  refine congrArg _ (funext fun x => finsum_congr fun y => congrArg _
    (finsum_congr fun m => congrArg _ ?_))
  congr 1
  funext φ
  exact propext (and_congr_right fun _ => forall_congr' fun i => forall_congr' fun n =>
    iff_congr (Grid.isClassMultiplicity_iff_of_mem_region D (hw i) (hw' i) φ n) Iff.rfl)

variable {D : PointedDiagram}
  {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {z : Fin D.k → D.Surface}

/-- **The square at a generic path of any data.** -/
theorem holdsForGenericPath_sq_single_eq (i₀ : Fin D.k) (A : NearlySymmetricData D)
    (hA : Disjoint (closure A.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)))
    (hk : D.k = 1)
    (hD : D.IsKnotDiagramOf o z K) :
    A.HoldsForGenericPath fun J => ∀ x : D.Generator, ∃ a : ZMod 2,
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
        (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
          (Finsupp.single x 1)) =
        Finsupp.single x (MvPolynomial.C a * MvPolynomial.X 0) := by
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨w', hw'A, hw'⟩ := Grid.exists_marked_mem_region D A
  let a : AnalyticData (moveBasepoints D w' hw') :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := hA
      w_mem := hw'A }
  have heq := fun J => minusDifferential_eq_of_mem_region D (fun _ : Fin 1 => D.w i₀)
    (fun _ : Fin 1 => w' i₀) (fun _ => D.w_notMem i₀) (fun _ => hw' i₀) J
  obtain ⟨M, hM⟩ := Grid.exists_relativeMaslov hk hD i₀
  obtain ⟨H₁, H₂, ι, hι, -⟩ := id hD
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  refine TR.holdsForGenericPath_regularDiscs a (p := 3) (by norm_num) (by norm_num)
    (TR.hasDiscIndex_of_smooth (by norm_num) (by norm_num) (TR.hasSmoothDiscs a))
    fun J hreg x => ?_
  have h := Grid.exists_sq_single_eq (D := moveBasepoints D w' hw') i₀ a (J := J) (p := 3) (by norm_num)
    (by norm_num) (fun f hf => PointedDiagram.IsDiagramOf.eq_zero_of_forall_isNull
      ⟨H₁, H₂, ι, hι⟩ hk Diag.isNull_sphere_three
        ((Grid.isPeriodicDomain_moved D w' hw' f).1 hf)) (fun a' b φ u hu => ?_)
    (fun x' y φ μ nw hμ hn => hM x' y φ μ nw hμ fun j =>
      (Grid.isClassMultiplicity_moved D w' hw' i₀ φ (nw j)).1 (hn j)) x
  · simpa only [heq J.1] using h
  · rintro ⟨c, hc⟩
    obtain ⟨hd, -⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
    exact hreg a' b u hd ⟨c, StripPath.bottomPoint, by rwa [hd.1.1 StripPath.bottomPoint rfl]⟩

end FloerAnalysis.Link

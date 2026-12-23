/-
Three circles on the torus without a common point, and systems of orientations of their triangles.
-/
import Canon.Lemmas.BorderedFloer.DiagonalDiagram
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Nonempty
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Laws
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem
import Canon.Lemmas.FloerAnalysis.Grid.TorusCircles
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# A triple of circles on the torus

The circles of slopes zero, infinity and one on the torus, placed without a common point, cross
pairwise.  The complex structure is a tamed path for each pair, so there are systems of
orientations for the triangles of all tamed families.

## Main results

* `FarFloer.ContactIndependence.TorusTriple.isTamedPath`: the complex structure is tamed.
* `FarFloer.ContactIndependence.TorusTriple.exists_triangleOrientation`: such systems.
-/

open scoped Manifold ContDiff
open Set hiding diagonal
open HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open BorderedFloer.AnalyticDiagramTest (diagonal range_diagonal velocity_diagonal)

noncomputable section

namespace FarFloer.ContactIndependence.TorusTriple

/-- The circle of slope zero. -/
abbrev first : Fin 1 → Circle → AngleTorus := FloerAnalysis.Grid.horizontal 1

/-- The circle of infinite slope. -/
abbrev middle : Fin 1 → Circle → AngleTorus := FloerAnalysis.Grid.vertical 1

/-- The circle of slope one, missing the crossing of the other two. -/
def last : Fin 1 → Circle → AngleTorus := fun _ => diagonal

theorem contMDiff_last (k : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => last k (Circle.exp θ) :=
  AngleTorus.contMDiff_of_eq_proj (c := diagonal)
    (φ := fun θ : ℝ => ((((0 : ℝ) + 1 * θ : ℝ) : ℂ) +
      (((Real.pi + 1 * θ : ℝ) : ℝ) : ℂ) * Complex.I))
    (fun θ => by
      rw [AngleTorus.proj_ofReal_add, one_mul, zero_add, Circle.exp_add, diagonal, mul_comm])
    (AngleTorus.contDiff_affine _ _ 1 1)

theorem isCurveFamily_last : IsCurveFamily last where
  injective _ _ _ h := congrArg Prod.fst h
  disjoint i j h := absurd (Subsingleton.elim i j) h
  contMDiff k := (contMDiff_last k).of_le (WithTop.coe_le_coe.2 le_top)
  velocity_ne_zero _ s := by
    show velocity diagonal s ≠ 0
    rw [velocity_diagonal]
    exact fun h => by simpa using congrArg Complex.re h

/-- The three circles have no common point. -/
theorem no_common_point (i j k : Fin 1) :
    range (first i) ∩ range (middle j) ∩ range (last k) = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  have h2 := FloerAnalysis.Grid.mem_range_horizontal.1 hq.1.1
  have h1 := FloerAnalysis.Grid.mem_range_vertical.1 hq.1.2
  have h : q.2 = q.1 * Circle.exp Real.pi :=
    (show q ∈ {q : AngleTorus | q.2 = q.1 * Circle.exp Real.pi} from range_diagonal ▸ hq.2)
  rw [h1, h2] at h
  simp only [FloerAnalysis.Grid.gridAngle, Fin.val_eq_zero, Nat.cast_zero, mul_zero, zero_div,
    Circle.exp_zero, one_mul] at h
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  simp at this
  linarith

/-- The tangent spaces of a circle are isotropic for the standard form. -/
theorem standardForm_tangentVectors {c : Fin 1 → Circle → AngleTorus} (hc : IsCurveFamily c)
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    {z : SymmetricProductSpace AngleTorus 1} (hz : z ∈ torus (range ∘ c)) {v w : Fin 1 → ℂ}
    (hv : v ∈ tangentVectors (torus (range ∘ c)) z)
    (hw : w ∈ tangentVectors (torus (range ∘ c)) z) : standardForm 1 v w = 0 := by
  obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus hz
  rw [← hσ, tangentVectors_torus hc hcs] at hv hw
  obtain ⟨p, rfl⟩ := hv
  obtain ⟨q, rfl⟩ := hw
  set e := torusVector SymmetricProductSpace.mk c σ fun _ => (1 : ℂ)
  have h0 : torusVector SymmetricProductSpace.mk c σ 0 = 0 := by
    simp [torusVector, ← Pi.zero_def]
  have hlin : ∀ r : Fin 1 → ℝ,
      torusVector SymmetricProductSpace.mk c σ (fun k => (r k : ℂ)) = r 0 • e := fun r => by
    rw [show (fun k => (r k : ℂ)) = (r 0 : ℂ) • (fun _ => (1 : ℂ)) + 0 from
      funext fun k => by simp [Subsingleton.elim k 0], torusVector_add_smul, h0, add_zero,
      Complex.coe_smul]
  have hs := (isTamingForm_standardForm 1).skew e e
  simp only [hlin, map_smul, smul_apply, show standardForm 1 e e = 0 by linarith, smul_zero]

/-- The complex structure is tamed for any two of the circles. -/
theorem isTamedPath {a b : Fin 1 → Circle → AngleTorus} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ)) :
    IsTamedPath (torus (range ∘ a)) (torus (range ∘ b))
      (complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1)) :=
  ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, fun _ => ⟨standardForm 1,
    isTamingForm_standardForm 1, fun _ _ v hv => (isTamingForm_standardForm 1).pos v hv,
    fun h _ hv _ hw => standardForm_tangentVectors ha has h hv hw,
    fun h _ hv _ hw => standardForm_tangentVectors hb hbs h hv hw⟩⟩

/-- Systems of orientations exist for the triangles of the tamed families of the three circles. -/
theorem exists_triangleOrientation :
    ∃ (oab : CoherentOrientation
          {J | IsTamedPath (torus (range ∘ first)) (torus (range ∘ middle)) J}
        (torus (range ∘ first)) (torus (range ∘ middle)))
      (obc : CoherentOrientation {J | IsTamedPath (torus (range ∘ middle)) (torus (range ∘ last)) J}
        (torus (range ∘ middle)) (torus (range ∘ last)))
      (oac : CoherentOrientation {J | IsTamedPath (torus (range ∘ first)) (torus (range ∘ last)) J}
        (torus (range ∘ first)) (torus (range ∘ last))),
      complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1) ∈
          {J | IsTamedPath (torus (range ∘ middle)) (torus (range ∘ last)) J} ∧
      ∃ G, Nonempty (TriangleOrientation oab obc oac
        (complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1))
        (complexStructurePath (SymmetricProductSpace AngleTorus 1))
        (complexStructurePath (SymmetricProductSpace AngleTorus 1))
        {K | Signs.IsTamedTriangleFamily (torus (range ∘ first)) (torus (range ∘ middle))
          (torus (range ∘ last)) K} G) := by
  have hf : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => first k (Circle.exp θ) :=
    fun k => AngleTorus.contMDiff_fst _
  have hm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => middle k (Circle.exp θ) :=
    fun k => AngleTorus.contMDiff_snd _
  have ha := FloerAnalysis.Grid.isCurveFamily_horizontal (n := 1)
  have hb := FloerAnalysis.Grid.isCurveFamily_vertical (n := 1)
  have hne : ∀ k t, velocity (last k) t = 1 + Complex.I := fun _ t => velocity_diagonal t
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion 1
  obtain ⟨sgn, hsgn⟩ := Signs.exists_isTriangleSignSystem hs hins
  obtain ⟨oab, obc, oac, h⟩ := Signs.exists_systems_triangleOrientation ha hb isCurveFamily_last
    FloerAnalysis.Grid.crosses_horizontal_vertical
    (fun i j s t _ => by
      simp [hne, FloerAnalysis.Grid.velocity_vertical])
    (fun i j s t _ => by
      simp [hne, FloerAnalysis.Grid.velocity_horizontal]) hf hm contMDiff_last
    (Signs.torus_inter_inter_eq_empty one_pos no_common_point) hs hins
    (fun F hF => Signs.exists_triangleDeterminantOrientation hF hsgn.isModelSign)
    fun F hF => Signs.hasTriangleGlueLaws hF hs hsgn
  exact ⟨oab, obc, oac, isTamedPath hb isCurveFamily_last hm contMDiff_last,
    ∅, h _ _ _ (isTamedPath ha hb hf hm)⟩

end FarFloer.ContactIndependence.TorusTriple

end

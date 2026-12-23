/-
Systems of orientations of the triangles of three lines of the plane.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.PlaneRigid
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Nonempty
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.Laws
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSystem
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.HeegaardFloer.StandardPath

/-!
# Systems for three lines of the plane

Lines through the origin have constant frames, the multiplications by `e^{iθ}`, and the complex
structure is tamed for them.  So the triangles of tamed families for the lines at the angles `0`,
`π/3`, `2π/3` have systems of orientations, and the constant triangle has a sign in each.

## Main results

* `FarFloer.ContactIndependence.TrianglePlane.exists_plane_hasTriangleSign`: the sign.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Complex HeegaardFloer SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation (scalarMul scalarMul_apply IsGeneric IsTamedPath standardForm
  isTamingForm_standardForm tangentVectors_line exists_isSignSystem_insertion IsTamingForm)

noncomputable section

namespace FarFloer.ContactIndependence.TrianglePlane

/-- The frame of the line at the angle `θ`. -/
def lineFrame (θ : ℝ) : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) :=
  exp (θ * I) • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)

theorem bijective_lineFrame (θ : ℝ) : Function.Bijective (lineFrame θ) :=
  ⟨fun v w h => smul_right_injective _ (exp_ne_zero (θ * I)) h,
    fun w => ⟨(exp (θ * I))⁻¹ • w, by simp [lineFrame, smul_smul]⟩⟩

theorem tangentVectors_lineAt {θ : ℝ} {q : Fin 1 → ℂ} (hq : q ∈ lineAt θ) :
    tangentVectors (lineAt θ) q = lineAt θ :=
  tangentVectors_line (lineForm θ) hq

theorem image_lineFrame {θ : ℝ} {q : Fin 1 → ℂ} (hq : q ∈ lineAt θ) :
    lineFrame θ '' realVectors 1 = tangentVectors (lineAt θ) q := by
  rw [tangentVectors_lineAt hq, ← tangentVectors_lineAt (θ := θ) (q := 0) (lineForm θ).map_zero,
    ← image_realVectors θ]
  rfl

theorem smooth_lineFrame (θ : ℝ) (γ : ℝ → Fin 1 → ℂ) (s : Set ℝ)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ) ∞ γ s) (v : Fin 1 → ℂ) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℂ).tangent ∞
      (fun t => (⟨γ t, lineFrame θ v⟩ : TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))) s := by
  intro t ht
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨hγ t ht, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact contMDiffWithinAt_const

/-- The frames of two lines. -/
def lineTori (α β : ℝ) (h : IsGeneric (d := 1) fun _ => α - β) :
    FloerAnalysis.Orientation.FramedTori (d := 1) (lineAt α) (lineAt β) where
  frameα _ := lineFrame α
  frameβ _ := lineFrame β
  angle _ _ := α - β
  bijective_α _ _ := bijective_lineFrame α
  bijective_β _ _ := bijective_lineFrame β
  image_α _ hx := image_lineFrame hx
  image_β _ hx := image_lineFrame hx
  smooth_α γ s hγ _ := smooth_lineFrame α γ s hγ
  smooth_β γ s hγ _ := smooth_lineFrame β γ s hγ
  isGeneric _ _ := h
  rotation _ _ v := funext fun k => by
    simp only [lineFrame, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
      TR.endRotation_apply]
    rw [← mul_assoc, ← exp_add]
    congr 2
    push_cast
    ring

theorem extendsLocally_lineFrame (θ : ℝ) :
    FloerAnalysis.Orientation.ExtendsLocallyAlong (lineAt θ) fun _ => lineFrame θ := fun x _ =>
  ⟨univ, isOpen_univ, trivial, by rw [extChartAt_model_space_eq_id]; exact subset_univ _,
    fun _ => (lineFrame θ).restrictScalars ℝ, contDiffOn_const, fun z _ => by
    show (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x) z).comp _ = _
    rw [extChartAt_model_space_eq_id]
    show (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) id z).comp _ = _
    rw [mfderiv_id]
    exact ContinuousLinearMap.id_comp _⟩

/-- The frames of the three lines. -/
def lineTriple :
    Signs.FramedTriple (d := 1) (lineAt 0) (lineAt (π / 3)) (lineAt (2 * (π / 3))) where
  ab := lineTori 0 (π / 3) (by simpa using isGeneric_first)
  bc := lineTori (π / 3) (2 * (π / 3)) (by convert isGeneric_first using 2; ring)
  ac := lineTori 0 (2 * (π / 3)) (by simpa using isGeneric_last)
  frame_α _ _ := rfl
  frame_β _ _ := rfl
  frame_γ _ _ := rfl

theorem extendsLocally_lineTriple : lineTriple.ExtendsLocally :=
  ⟨⟨extendsLocally_lineFrame _, extendsLocally_lineFrame _⟩,
    ⟨extendsLocally_lineFrame _, extendsLocally_lineFrame _⟩,
    ⟨extendsLocally_lineFrame _, extendsLocally_lineFrame _⟩⟩

/-- The standard form vanishes on the real multiples of a vector. -/
theorem standardForm_image_lineFrame {θ : ℝ} {u w : Fin 1 → ℂ}
    (hu : u ∈ lineFrame θ '' realVectors 1) (hw : w ∈ lineFrame θ '' realVectors 1) :
    standardForm 1 u w = 0 := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hw
  have e : ∀ c ∈ realVectors 1, lineFrame θ c = (c 0).re • lineFrame θ 1 := fun c hc =>
    funext fun k => by
      rw [Subsingleton.elim k 0]
      simp only [lineFrame, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, real_smul, mul_one]
      rw [mul_comm]
      congr 1
      exact Complex.ext rfl (by simp [show (c 0).im = 0 from hc 0])
  have hs := (isTamingForm_standardForm 1).skew (lineFrame θ 1) (lineFrame θ 1)
  rw [e a ha, e b hb]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [show standardForm 1 (lineFrame θ 1) (lineFrame θ 1) = 0 by linarith, mul_zero, mul_zero]

theorem standardForm_lineAt {θ : ℝ} {q u w : Fin 1 → ℂ} (hq : q ∈ lineAt θ)
    (hu : u ∈ tangentVectors (lineAt θ) q) (hw : w ∈ tangentVectors (lineAt θ) q) :
    standardForm 1 u w = 0 :=
  standardForm_image_lineFrame (image_lineFrame hq ▸ hu) (image_lineFrame hq ▸ hw)

/-- The crossing at the origin of the lines at the angles `θ` and `θ'`. -/
abbrev crossing (θ θ' : ℝ) : ↥(lineAt θ ∩ lineAt θ') :=
  ⟨0, (lineForm θ).map_zero, (lineForm θ').map_zero⟩

/-- The complex structure of the plane as a path. -/
abbrev flatPlanePath : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ) := fun _ _ => Gauge.mulI 1

theorem isTamedPath_flat (α β : ℝ) : IsTamedPath (lineAt α) (lineAt β) flatPlanePath :=
  ⟨PlaneModel.isAlmostComplexPath_smul_I 1, fun _ => ⟨standardForm 1, isTamingForm_standardForm 1,
    fun _ _ v hv => (isTamingForm_standardForm 1).pos v hv,
    fun h _ hv _ hw => standardForm_lineAt h hv hw,
    fun h _ hv _ hw => standardForm_lineAt h hv hw⟩⟩

theorem isTamedTriangleFamily_flat :
    Signs.IsTamedTriangleFamily (lineAt 0) (lineAt (π / 3)) (lineAt (2 * (π / 3))) flatFamily where
  contDiffOn x₀ := by
    refine (contDiffOn_const (c := Gauge.mulI 1)).congr fun a _ => ?_
    show (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x₀) _).comp
      ((Gauge.mulI 1).comp _) = _
    rw [extChartAt_model_space_eq_id]
    simp [mfderiv_id]
    rfl
  sq p _ q w := by
    have h : ∀ u : Fin 1 → ℂ, I • I • u = -u := fun u => by rw [smul_smul, I_mul_I, neg_one_smul]
    exact h w
  tamed q := ⟨standardForm 1, isTamingForm_standardForm 1,
    fun _ _ w hw => (isTamingForm_standardForm 1).pos w hw, fun T hT hq u hu w hw => by
      rcases hT with rfl | rfl | rfl <;> exact standardForm_lineAt hq hu hw⟩
  static := ⟨1, le_rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- **The constant triangle has a sign**: for the complex structure there are systems of
orientations of the triangles of the three lines, and in each it has one, `1` or `-1`. -/
theorem exists_plane_hasTriangleSign :
    ∃ (oab : CoherentOrientation {J | IsTamedPath (lineAt 0) (lineAt (π / 3)) J}
        (lineAt 0) (lineAt (π / 3)))
      (obc : CoherentOrientation {J | IsTamedPath (lineAt (π / 3)) (lineAt (2 * (π / 3))) J}
        (lineAt (π / 3)) (lineAt (2 * (π / 3))))
      (oac : CoherentOrientation {J | IsTamedPath (lineAt 0) (lineAt (2 * (π / 3))) J}
        (lineAt 0) (lineAt (2 * (π / 3))))
      (o : TriangleOrientation oab obc oac flatPlanePath flatPlanePath flatPlanePath
        {K | Signs.IsTamedTriangleFamily (lineAt 0) (lineAt (π / 3)) (lineAt (2 * (π / 3))) K} ∅)
      (ε : ℤˣ), o.HasTriangleSign (x := crossing _ _) (y := crossing _ _) (v := crossing _ _)
        flatFamily planeClass (ContinuousMap.const _ 0) ε := by
  obtain ⟨s, hs, hins⟩ := exists_isSignSystem_insertion 1
  obtain ⟨sgn, hsgn⟩ := Signs.exists_isTriangleSignSystem hs hins
  obtain ⟨o₀, ho₀⟩ := Signs.exists_triangleDeterminantOrientation extendsLocally_lineTriple
    hsgn.isModelSign
  obtain ⟨o⟩ := Signs.nonempty_triangleOrientation (Jab := flatPlanePath) (Jbc := flatPlanePath)
    (Jac := flatPlanePath) (G := ∅) extendsLocally_lineTriple hs hins o₀ ho₀
    (Signs.hasTriangleGlueLaws extendsLocally_lineTriple hs hsgn) (isTamedPath_flat _ _)
    (fun x hx => absurd hx (notMem_empty x))
  obtain ⟨ε, hε, hsign, -⟩ := Signs.exists_hasTriangleSign o (x := crossing _ _)
    (y := crossing _ _) (v := crossing _ _) (ψ := planeClass) (u := ContinuousMap.const _ 0)
    isTamedTriangleFamily_flat (by rw [triangleModuli_flat]; exact mem_singleton _)
    isOverTriangle_flat (fun p _ => by simp [planeRep, StripRep.map, diskExtension])
    isTriangleLinearization_flat bijOn_flat
  exact ⟨_, _, _, o, (Int.isUnit_iff.2 hε).unit, hsign⟩

end FarFloer.ContactIndependence.TrianglePlane

end

/-
The diagram of genus one of the three-sphere, its conjugate and a rotation between them.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage.Sanity
import Canon.HeegaardFloer.Conjugation
import Canon.Lemmas.FloerAnalysis.Naturality.StabilisedVertex
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.HeegaardFloer.VanishingDifferential
import Canon.Models.FloerAnalysis.CliffordGradientCurves

/-!
# The torus pair of the three-sphere

The standard diagram of genus one of the sphere based at the point of both angles zero and the
diagram with the two solid tori exchanged, with their complex structures as paths, are conjugate
vertices.  The exchange of the two complex coordinates is the rotation by a straight angle of the
plane orthogonal to the two fixed axes through that point, so it is isotopic to the identity there,
and it carries the second vertex back to the first.

## Main definitions and results

* `HeegaardFloer.ConjugateTorusPair.vertex`, `conjVertex`: the two vertices.
* `HeegaardFloer.ConjugateTorusPair.isConjugate`: they are conjugate.
* `HeegaardFloer.ConjugateTorusPair.isIsotopicToId_exchangeBack`,
  `HeegaardFloer.ConjugateTorusPair.isTransport_exchangeBack`: the move back.
* `HeegaardFloer.ConjugateTorusPair.chainDifferential_eq_zero`: no disc is counted.
-/

open scoped Manifold ContDiff Real
open Set Metric FloerAnalysis FloerAnalysis.ConjugateTorus
open FloerAnalysis.StabilisationExample

noncomputable section

namespace HeegaardFloer

namespace ConjugateTorusPair

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-! ### The rotation that exchanges the coordinates -/

/-- The rotation by the angle `t` of the plane spanned by `e₀ - e₂` and `e₁ - e₃`, as a linear
map. -/
def antiTurnLinear (t : ℝ) : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun x := !₂[(x 0 + x 2) / 2 + (Real.cos t * (x 0 - x 2) - Real.sin t * (x 1 - x 3)) / 2,
    (x 1 + x 3) / 2 + (Real.sin t * (x 0 - x 2) + Real.cos t * (x 1 - x 3)) / 2,
    (x 0 + x 2) / 2 - (Real.cos t * (x 0 - x 2) - Real.sin t * (x 1 - x 3)) / 2,
    (x 1 + x 3) / 2 - (Real.sin t * (x 0 - x 2) + Real.cos t * (x 1 - x 3)) / 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The rotation keeps lengths. -/
theorem norm_antiTurnLinear (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ‖antiTurnLinear t x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, antiTurnLinear, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((x 0 - x 2) ^ 2 + (x 1 - x 3) ^ 2) / 2 * Real.sin_sq_add_cos_sq t

/-- The rotation as an isometry. -/
def antiTurn (t : ℝ) : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometry.toLinearIsometryEquiv ⟨antiTurnLinear t, norm_antiTurnLinear t⟩ rfl

/-- The coordinates of a turned point. -/
theorem antiTurn_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    antiTurn t x = !₂[(x 0 + x 2) / 2 + (Real.cos t * (x 0 - x 2) - Real.sin t * (x 1 - x 3)) / 2,
      (x 1 + x 3) / 2 + (Real.sin t * (x 0 - x 2) + Real.cos t * (x 1 - x 3)) / 2,
      (x 0 + x 2) / 2 - (Real.cos t * (x 0 - x 2) - Real.sin t * (x 1 - x 3)) / 2,
      (x 1 + x 3) / 2 - (Real.sin t * (x 0 - x 2) + Real.cos t * (x 1 - x 3)) / 2] :=
  rfl

/-- By a straight angle the rotation exchanges the two complex coordinates. -/
theorem antiTurn_pi (x : EuclideanSpace ℝ (Fin 4)) :
    antiTurn π x = Manifold.swapPairs x := by
  rw [antiTurn_apply, Manifold.swapPairs_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- A rotation has positive determinant, as it is the square of one. -/
theorem det_antiTurn_pos (t : ℝ) :
    0 < LinearMap.det ((antiTurn t).toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
  have h : ((antiTurn t).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      ((antiTurn (t / 2)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
      ((antiTurn (t / 2)).toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    refine LinearMap.ext fun x => ?_
    show antiTurn t x = antiTurn (t / 2) (antiTurn (t / 2) x)
    rw [show t = t / 2 + t / 2 by ring, antiTurn_apply, antiTurn_apply, antiTurn_apply,
      Real.cos_add, Real.sin_add]
    ext i
    fin_cases i <;> simp <;> ring
  rw [h, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' _).ne_zero

/-- The rotation fixes the point of both angles zero. -/
theorem antiTurn_torusEmbed_one (t : ℝ) :
    antiTurn t (torusEmbed (AngleTorus.mk 1 1)).1 = (torusEmbed (AngleTorus.mk 1 1)).1 := by
  rw [coe_torusEmbed, antiTurn_apply]
  ext i
  fin_cases i <;> simp

/-- The rotation as a diffeomorphism of the sphere based at that point. -/
def turnBy (t : ℝ) : BasedDiffeomorphism cliffordSphere cliffordSphere where
  toDiffeomorph :=
    { toEquiv := Manifold.sphereEquiv (antiTurn t)
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  preserves := (Manifold.preserves_sphereEquiv_iff 3 _).2 (det_antiTurn_pos t)
  map_basepoint := Subtype.ext (antiTurn_torusEmbed_one t)

/-- The exchange of the coordinates as a based diffeomorphism. -/
def exchangeBack : BasedDiffeomorphism cliffordSphere cliffordSphere :=
  turnBy π

/-- The exchange is isotopic to the identity through rotations about the basepoint. -/
theorem isIsotopicToId_exchangeBack : exchangeBack.IsIsotopicToId := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 4) => antiTurn (p.1 * π) p.2 := by
    simp only [antiTurn_apply]
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        Manifold.sphereEquiv (antiTurn (p.1 * π)) p.2 :=
    (hs.contMDiff.comp (contMDiff_fst.prodMk_space
      ((contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4)) (m := ∞)).comp
        (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (M := ℝ))))).codRestrict_sphere _
  refine ⟨turnBy 0, fun x => Subtype.ext ?_, fun u => turnBy (u * π), hm,
    fun x => ?_, fun x => ?_⟩
  · show antiTurn 0 x.1 = x.1
    rw [antiTurn_apply]
    ext i
    fin_cases i <;> simp <;> ring
  · show turnBy (0 * π) x = turnBy 0 x
    rw [zero_mul]
  · show turnBy (1 * π) x = turnBy π x
    rw [one_mul]

/-- The based exchange is the exchange of the coordinates. -/
theorem exchangeBack_eq : (⇑exchangeBack.toDiffeomorph : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = exchange :=
  funext fun x => Subtype.ext (antiTurn_pi x.1)

/-! ### The two vertices -/

/-- The complex structure is a generic path on a diagram on the torus with these circles. -/
theorem path_mem_genericPaths {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {z : AngleTorus}
    (hz : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 H₁ H₂
      (fun i => ι ∘ TorusSphereMaps.lowerCircle i) (fun i => ι ∘ TorusSphereMaps.upperCircle i)
      (fun _ => ι z) ι) {y : AngleTorus} (hy : (fun _ => y) ∈ awayFromCircles) :
    (fun _ => complexStructure (diagramAt hz y hy).SymProduct) ∈
      GenericPaths (diagramAt hz y hy) := by
  obtain ⟨J₀, hd, hJ₀⟩ := (diagramAt hz y hy).exists_isNearlySymmetric
  have hp := isNearlySymmetric_complexPath (diagramAt hz y hy) rfl
  have h0 : IsNearlySymmetric (range ∘ (diagramAt hz y hy).lower)
      (range ∘ (diagramAt hz y hy).upper) (diagramAt hz y hy).marked
      (diagramAt hz y hy).nearDiagonal (diagramAt hz y hy).metric
      (complexStructure (diagramAt hz y hy).SymProduct) :=
    ⟨hd, hp⟩
  refine ⟨hp, ⟨{F | IsNearlySymmetric (range ∘ (diagramAt hz y hy).lower)
      (range ∘ (diagramAt hz y hy).upper) (diagramAt hz y hy).marked
      (diagramAt hz y hy).nearDiagonal (diagramAt hz y hy).metric F},
      ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩, h0, ?_, TorusSpheres.isSphereFree _ _ _ _⟩,
      fun _ _ => h0⟩, StabilisedVertex.isTransverse⟩
  have := NearlySymmetricContractible.contractibleSpace hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
  exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩ :
    {F : EndomorphismField 𝓘(ℝ, Fin ((diagramAt hz y hy).genus + 1 - 1) → ℂ)
      (diagramAt hz y hy).SymProduct | IsNearlySymmetric (range ∘ (diagramAt hz y hy).lower)
        (range ∘ (diagramAt hz y hy).upper) (diagramAt hz y hy).marked
        (diagramAt hz y hy).nearDiagonal (diagramAt hz y hy).metric F} =
      NearlySymmetricContractible.structures (diagramAt hz y hy).nearDiagonal
        (diagramAt hz y hy).metric)).contractibleSpace

/-- The vertex on the standard diagram. -/
def vertex (f : Flavour) (s : cliffordSphere.SpinClass) : FloerVertex cliffordSphere f s :=
  ⟨diagram, path, rfl, isAdmissibleFor_of_marked diagram rfl f s, path_mem_genericPaths _ _⟩

/-- The vertex on the conjugate diagram. -/
def conjVertex (f : Flavour) (s : cliffordSphere.SpinClass) : FloerVertex cliffordSphere f s :=
  ⟨conjDiagram, conjPathTorus, rfl, isAdmissibleFor_of_marked conjDiagram rfl f s,
    path_mem_genericPaths _ _⟩

/-- The two vertices are conjugate. -/
theorem isConjugate (f : Flavour) (s s' : cliffordSphere.SpinClass) :
    (vertex f s).IsConjugate (conjVertex f s') diagramSwap :=
  ⟨⟨rfl, rfl, rfl, conjDiagram_inclusion_swap, ⟨contMDiff_swap, mfderiv_swap_mul_I⟩, rfl, rfl,
    rfl⟩, intertwinesPaths_neg⟩

/-- The exchange carries the conjugate vertex to the standard one by the identity of the torus. -/
theorem isTransport_exchangeBack :
    IsTransport (X := cliffordSphere) (X' := cliffordSphere) exchangeBack.toDiffeomorph
      conjDiagram conjPathTorus diagram path (Homeomorph.refl AngleTorus) := by
  have h : ∀ p : AngleTorus, exchange ((torusEmbed ∘ swapHomeomorph) p) = torusEmbed p := fun p =>
    (exchange_torusEmbed _).trans (congrArg torusEmbed (Prod.ext rfl rfl))
  have hc : ∀ c : Circle → AngleTorus, exchange '' range ((torusEmbed ∘ swapHomeomorph) ∘ c) =
      range (torusEmbed ∘ c) := fun c => by
    rw [← range_comp]
    exact congrArg range (funext fun u => h (c u))
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩, mdifferentiable_id, mdifferentiable_id,
    DiagramImageSanity.intertwinesPaths_id _⟩
  · rw [exchangeBack_eq]; exact exchange_image.2
  · rw [exchangeBack_eq]; exact exchange_image.1
  · rw [exchangeBack_eq]; exact funext fun p => (h p).symm
  · rw [exchangeBack_eq]; exact congrArg range (funext fun i => hc _)
  · rw [exchangeBack_eq]; exact congrArg range (funext fun i => hc _)

/-! ### Generators and counts -/

/-- The generator of a diagram on the torus with these circles is the crossing. -/
theorem coe_generator {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {z : AngleTorus}
    {hz : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 H₁ H₂
      (fun i => ι ∘ TorusSphereMaps.lowerCircle i) (fun i => ι ∘ TorusSphereMaps.upperCircle i)
      (fun _ => ι z) ι} {y : AngleTorus} {hy : (fun _ => y) ∈ awayFromCircles}
    (x : (diagramAt hz y hy).Generator) :
    (x.1 : SymmetricProductSpace AngleTorus 1) = StabilisedVertex.crossing := by
  have h : x.1 ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
      torus (range ∘ TorusSphereMaps.upperCircle) := x.2
  rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle,
    TorusModel.torus_inter_torus] at h
  exact h

/-- No class between two points of both tori has index one. -/
theorem not_hasClassMaslovIndex_one
    (u v : ↥(torus (range ∘ TorusSphereMaps.lowerCircle) ∩
      torus (range ∘ TorusSphereMaps.upperCircle) : Set (SymmetricProductSpace AngleTorus 1)))
    (φ : WhitneyClass (torus (range ∘ TorusSphereMaps.lowerCircle))
      (torus (range ∘ TorusSphereMaps.upperCircle)) u.1 v.1) :
    ¬ HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ TorusSphereMaps.lowerCircle)
      (range ∘ TorusSphereMaps.upperCircle) φ 1 := by
  suffices ∀ (a b : Fin 1 → Set AngleTorus) (u v : SymmetricProductSpace AngleTorus 1),
      a = TorusModel.meridian (Circle.exp π) → b = TorusModel.longitude (Circle.exp π) →
      u ∈ torus a ∩ torus b → v ∈ torus a ∩ torus b →
      ∀ ψ : WhitneyClass (torus a) (torus b) u v,
        ¬ HasClassMaslovIndex SymmetricProductSpace.mk a b ψ 1 from
    this _ _ _ _ TorusSphereMaps.range_lowerCircle TorusSphereMaps.range_upperCircle u.2 v.2 φ
  rintro _ _ u v rfl rfl hu hv ψ hψ
  exact one_ne_zero ((TorusModel.isMaslovIndex_iff hu hv ψ 1).1 hψ)

/-- The images of the circles are the parts of the Clifford torus with `x₂ < 0 = x₃` and with
`x₀ < 0 = x₁`. -/
theorem range_circles (i : Fin (1 + 1 - 1)) :
    range (diagram.inclusion ∘ diagram.lower i) = CliffordGradient.lowerPoints ∧
      range (diagram.inclusion ∘ diagram.upper i) = CliffordGradient.upperPoints := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hr : 0 < (√2 : ℝ) := by positivity
  have hu : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := fun u => by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    linarith
  have hpt : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 / 2 → ∃ u : Circle,
      (u : ℂ).re = a * √2 ∧ (u : ℂ).im = b * √2 := fun a b e =>
    ⟨⟨⟨a * √2, b * √2⟩, mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_def, Complex.normSq_mk]
      rw [show a * √2 * (a * √2) + b * √2 * (b * √2) = 1 by
        linear_combination (a ^ 2 + b ^ 2) * h2 + 2 * e, Real.sqrt_one])⟩, rfl, rfl⟩
  constructor <;> ext q <;> constructor
  · rintro ⟨u, rfl⟩
    show torusEmbed (AngleTorus.mk u (Circle.exp π)) ∈ _
    simp only [CliffordGradient.lowerPoints, Set.mem_ofPred_eq, CliffordGradient.normFst,
      CliffordGradient.normSnd, coe_torusEmbed]
    simp [Circle.coe_exp, div_pow, h2]
    exact ⟨by linarith [hu u], div_neg_of_neg_of_pos (by norm_num) hr⟩
  · rintro ⟨e, h3, hneg⟩
    have hs := Manifold.sum_sq_of_mem_sphere_fin_four q
    simp only [CliffordGradient.normFst, CliffordGradient.normSnd] at e
    rw [h3] at e hs
    obtain ⟨u, ha, hb⟩ := hpt ((q : EuclideanSpace ℝ (Fin 4)) 0)
      ((q : EuclideanSpace ℝ (Fin 4)) 1) (by linarith)
    refine ⟨u, Subtype.ext ?_⟩
    show (torusEmbed (AngleTorus.mk u (Circle.exp π))).1 = q.1
    rw [coe_torusEmbed, ha, hb]
    have h22 : (q : EuclideanSpace ℝ (Fin 4)) 2 * √2 = -1 := by
      rcases sq_eq_one_iff.1 (show ((q : EuclideanSpace ℝ (Fin 4)) 2 * √2) ^ 2 = 1 by
        linear_combination ((q : EuclideanSpace ℝ (Fin 4)) 2) ^ 2 * h2 - e + hs) with r | r
      · nlinarith
      · exact r
    ext k
    fin_cases k <;> simp [Circle.coe_exp, h3]
    rw [eq_comm, ← mul_left_inj' hr.ne', h22]
    field_simp
  · rintro ⟨u, rfl⟩
    show torusEmbed (AngleTorus.mk (Circle.exp π) u) ∈ _
    simp only [CliffordGradient.upperPoints, Set.mem_ofPred_eq, CliffordGradient.normFst,
      CliffordGradient.normSnd, coe_torusEmbed]
    simp [Circle.coe_exp, div_pow, h2]
    exact ⟨by linarith [hu u], div_neg_of_neg_of_pos (by norm_num) hr⟩
  · rintro ⟨e, h1, hneg⟩
    have hs := Manifold.sum_sq_of_mem_sphere_fin_four q
    simp only [CliffordGradient.normFst, CliffordGradient.normSnd] at e
    rw [h1] at e hs
    obtain ⟨u, ha, hb⟩ := hpt ((q : EuclideanSpace ℝ (Fin 4)) 2)
      ((q : EuclideanSpace ℝ (Fin 4)) 3) (by linarith)
    refine ⟨u, Subtype.ext ?_⟩
    show (torusEmbed (AngleTorus.mk (Circle.exp π) u)).1 = q.1
    rw [coe_torusEmbed, ha, hb]
    have h00 : (q : EuclideanSpace ℝ (Fin 4)) 0 * √2 = -1 := by
      rcases sq_eq_one_iff.1 (show ((q : EuclideanSpace ℝ (Fin 4)) 0 * √2) ^ 2 = 1 by
        linear_combination ((q : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 * h2 + e + hs) with r | r
      · nlinarith
      · exact r
    ext k
    fin_cases k <;> simp [Circle.coe_exp, h1]
    rw [eq_comm, ← mul_left_inj' hr.ne', h00]
    field_simp

/-- In every structure of the sphere the standard vertex has the crossing as its generator. -/
theorem nonempty_generator (f : Flavour) (s : cliffordSphere.SpinClass) :
    Nonempty ((vertex f s).diagram.spinGenerators s) := by
  have hx : (StabilisedVertex.crossing : SymmetricProductSpace AngleTorus 1) ∈
      torus (range ∘ TorusSphereMaps.lowerCircle) ∩
        torus (range ∘ TorusSphereMaps.upperCircle) := by
    rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle,
      TorusModel.torus_inter_torus]
    rfl
  have hw : IsGeneratorSpinClass.IsCompatibleField diagram.lowerBody diagram.upperBody
      (fun i => diagram.inclusion ∘ diagram.lower i) (fun i => diagram.inclusion ∘ diagram.upper i)
      (SphereVectorField.field CliffordGradient.V) :=
    CliffordGradient.isCompatibleField (range_circles 0).1 (range_circles 0).2
  obtain ⟨s₀, hs₀⟩ := SpinClass.exists_mem_spinGenerators diagram hw ⟨_, hx⟩
  obtain rfl : s₀ = s := SphereVectorField.subsingleton_vectorFieldClass.elim _ _
  exact ⟨⟨_, hs₀⟩⟩

/-- No disc is counted on either diagram, so the differentials vanish. -/
theorem chainDifferential_eq_zero {f : Flavour} {s : cliffordSphere.SpinClass}
    (n : FloerVertex cliffordSphere f s)
    (hn : (⟨n.diagram, n.path⟩ :
        (D : AnalyticDiagram cliffordSphere.orientation) × D.StructurePath) = ⟨diagram, path⟩ ∨
      (⟨n.diagram, n.path⟩ : (D : AnalyticDiagram cliffordSphere.orientation) × D.StructurePath) =
        ⟨conjDiagram, conjPathTorus⟩) :
    n.chainDifferential = 0 := by
  have key : ∀ {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {z : AngleTorus}
      (hz : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 H₁ H₂
        (fun i => ι ∘ TorusSphereMaps.lowerCircle i) (fun i => ι ∘ TorusSphereMaps.upperCircle i)
        (fun _ => ι z) ι) {y : AngleTorus} (hy : (fun _ => y) ∈ awayFromCircles)
      (J : (diagramAt hz y hy).StructurePath),
      levelDifferential (fun a b : (diagramAt hz y hy).spinGenerators s =>
        levelCount SymmetricProductSpace.mk (range ∘ (diagramAt hz y hy).lower)
          (range ∘ (diagramAt hz y hy).upper) (diagramAt hz y hy).basepoint J
          (a.1 : (diagramAt hz y hy).SymProduct) (b.1 : (diagramAt hz y hy).SymProduct)) f.levels =
        0 := by
    intro H₁ H₂ ι z hz y hy J
    refine (congrArg (fun c => levelDifferential c f.levels) (funext fun a => funext fun b =>
      funext fun k => ?_)).trans (Finsupp.lhom_ext fun p r => by simp [levelDifferential] :
        levelDifferential (fun _ _ _ => (0 : ZMod 2)) f.levels = 0)
    unfold levelCount
    split_ifs
    · rfl
    · exact VanishingDifferential.diskCount_eq_zero _ (fun φ => not_hasClassMaslovIndex_one _ _ φ) _
  obtain ⟨D, J, hb, ha, hJ⟩ := n
  rcases hn with e | e <;> obtain ⟨rfl, eJ⟩ := Sigma.mk.inj_iff.1 e
  · exact key isComplexHeegaardDiagram_standard one_mem_away _
  · exact key isComplexHeegaardDiagram_conj one_mem_away _

end ConjugateTorusPair

end HeegaardFloer

end

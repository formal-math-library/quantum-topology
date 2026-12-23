/-
A drawn graph near a face, carried into a manifold across the collar of the face.
-/
import Canon.Lemmas.CGP.GluingExists.CoreFigure
import Canon.Lemmas.CGP.GluingExists.Ends
import Canon.Lemmas.CGP.GluingExists.Tubes

/-!
# One side of a seam

A graph is drawn with product ends in a collar, and a map of its manifold carries the collar to
one half of a bicollared surface.  Near the face the figure is then the figure over the marked
points, the lifts of the germs preserve orientation, and retractions of the cube to a slab carry
all this into the slab.

## Main definitions

* `CGP.GluingExists.pushPoint`: the image of a coloured point with two vectors.
* `CGP.GluingExists.retract`: a retraction of the cube to a slab.

## Main results

* `CGP.GluingExists.FaceGerm.preservesAt_lift`: the lift of a germ preserves orientation.
* `CGP.GluingExists.FaceGerm.image_eq_coreFigure`: the figure over a marked point.
* `CGP.GluingExists.pushPoint_retract`: pushing from a slab.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set Filter Manifold

noncomputable section

namespace CGP.GluingExists

variable {r : ℕ} {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The image of a coloured point of space with two vectors under a map into a manifold. -/
def pushPoint (φ : ℝ × ℝ × ℝ → X)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) :
    Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r :=
  ⟨φ z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z.1 z.2.1,
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z.1 z.2.2.1, z.2.2.2⟩

/-- The retraction of space which is affine in the height, with the factor `k` and the shift
`b`. -/
def retract (k b : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (x.1, x.2.1, k * x.2.2 + b)

/-- A retracted coloured point with two vectors. -/
def retractPoint {C : Type*} (k b : ℝ) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
  (retract k b z.1, retract k 0 z.2.1, retract k 0 z.2.2.1, z.2.2.2)

/-- The derivative of a retraction is the retraction without shift. -/
theorem hasFDerivAt_retract (k b : ℝ) (x : ℝ × ℝ × ℝ) :
    ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (retract k b) L x ∧
      ∀ v, L v = retract k 0 v := by
  refine ⟨_, hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp x hasFDerivAt_snd).prodMk
    (((hasFDerivAt_snd.comp x hasFDerivAt_snd).const_mul k).add_const b)), fun v => ?_⟩
  simp [retract]

theorem retract_retract {k : ℝ} (hk : k ≠ 0) (b : ℝ) (x : ℝ × ℝ × ℝ) :
    retract k⁻¹ (-(b / k)) (retract k b x) = x := by
  simp only [retract]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  field_simp
  ring

/-- **Pushing from a slab.**  A map which near a retracted point is a map composed with the
inverse retraction pushes the retracted point to the image of the point. -/
theorem pushPoint_retract {f φ : ℝ × ℝ × ℝ → X} {k b : ℝ} (hk : k ≠ 0)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f z.1)
    (h : φ =ᶠ[𝓝 (retract k b z.1)] f ∘ retract k⁻¹ (-(b / k))) :
    pushPoint φ (retractPoint k b z) = pushPoint f z := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_retract k⁻¹ (-(b / k)) (retract k b z.1)
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f
      (retract k⁻¹ (-(b / k)) (retract k b z.1)) := by
    rw [retract_retract hk]; exact hf
  have hd : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ (retract k b z.1) (retract k 0 v) :
      EuclideanSpace ℝ (Fin (2 + 1))) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f z.1 v := by
    intro v
    rw [h.mfderiv_eq, mfderiv_comp _ hf' hL.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
      hL.fderiv]
    show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (retract k⁻¹ (-(b / k)) (retract k b z.1))
      (L (retract k 0 v)) = _
    have e : L (retract k 0 v) = v := by
      rw [hLv]
      simpa using retract_retract hk 0 v
    rw [e, retract_retract hk]
  have hp : φ (retract k b z.1) = f z.1 := by
    rw [h.self_of_nhds, Function.comp_apply, retract_retract hk]
  exact MarkDiscs.figurePoint_ext hp (hd _) (hd _) _

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
  {c : EuclideanHalfSpace 1 × F.carrier → Y} {N : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → Y}
  {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool} {p : MarkedPoint r F}

namespace FaceGerm

variable (G : FaceGerm c N φ top a p) {Ψ : ℝ × F.carrier → X} {j : Y → X}
  (hjc : ∀ u : ℝ, 0 ≤ u → ∀ y, j (c (halfLineMk u, y)) = Ψ (-outward top * u, y))

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] in
include hjc in
/-- Near the face the map is the bicollar on the germ. -/
theorem eventuallyEq_side {q : ℝ × ℝ} {z : ℝ} (hq : q ∈ G.dom)
    (hz : z ∈ nearLevel top G.width) :
    j ∘ φ =ᶠ[𝓝 ((q.1, q.2, z) : ℝ × ℝ × ℝ)]
      fun x => Ψ (-outward top * G.height x.2.2, G.map (x.1, x.2.1)) := by
  have hq' : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (q.1, q.2, z), (x.1, x.2.1) ∈ G.dom :=
    (Continuous.continuousAt (by fun_prop)).eventually_mem (G.isOpen_dom.mem_nhds hq)
  have hz' : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (q.1, q.2, z), x.2.2 ∈ nearLevel top G.width :=
    (Continuous.continuousAt (by fun_prop)).eventually_mem
      ((isOpen_nearLevel top G.width).mem_nhds hz)
  filter_upwards [hq', hz'] with x h1 h2
  show j (φ x) = _
  have e := (G.product _ h1 _ h2).2
  rw [show ((x.1, x.2.1).1, (x.1, x.2.1).2, x.2.2) = x from rfl] at e
  rw [e, hjc _ (G.height_pos _ h2).le]

variable [IsManifold (𝓡∂ (2 + 1)) ∞ X]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] in
include hjc in
/-- **The lift of a germ preserves orientation.** -/
theorem preservesAt_lift (hΨ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ Ψ)
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {z : ℝ} (hz : z ∈ nearLevel top G.width)
    (hp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
      (j ∘ φ) (a.1.1, a.1.2, z)) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o
      (lift Ψ G.map) (a.1.1, a.1.2, -outward top * G.height z) := by
  set T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => (x.1, x.2.1, -outward top * G.height x.2.2)
  set x : ℝ × ℝ × ℝ := (a.1.1, a.1.2, z)
  have hh : DifferentiableAt ℝ G.height x.2.2 :=
    (G.contDiffOn_height.contDiffAt ((isOpen_nearLevel top G.width).mem_nhds hz)).differentiableAt
      (by simp)
  have hT : HasFDerivAt T _ x :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp x hasFDerivAt_snd).prodMk
      ((hh.hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_snd.comp x hasFDerivAt_snd)).const_mul
        (-outward top)))
  have hTp : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) T x := by
    refine preservesAt_of_area_pos (A₁ := (1, 0)) (A₂ := (0, 1)) ?_ ?_ (by simp [area]) ?_ <;>
      simp [hT.fderiv]
    simpa using G.height_deriv z hz
  exact Manifold.Orientation.PreservesAt.of_comp_right (j := T) (ψ := lift Ψ G.map) (w := x)
    hTp (hp.congr_of_eventuallyEq (G.eventuallyEq_side hjc G.mem_dom hz))
    ((isLocalDiffeomorphAt_lift hΨ G.isOpen_dom G.contMDiffOn_map G.mem_dom G.bijective_map
      (-outward top * G.height z)).mdifferentiableAt (by simp))
    hT.differentiableAt.mdifferentiableAt

variable [NeZero r] {A B : Boundary (WeightModuleB r)} {D : Diagram A B}
  (hvert : ∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ nearLevel top G.width,
    D.strand ρ s = (a.1.1, a.1.2, z) → D.IsVerticalAt top ρ s)
  (hcover : ∀ z ∈ nearLevel top G.width, ∃ ρ, ∃ s ∈ Icc (0 : ℝ) 1,
    D.strand ρ s = (a.1.1, a.1.2, z))
  (ha : a ∈ (if top then B else A).pts) (hcol : a.2.2.1 = p.colour) (hpos : a.2.2.2 = p.positive)

omit [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] in
include hvert hcover ha hcol hpos in
/-- The vertical vectors over the point, at any scale, are vectors of the figure. -/
theorem vertical_mem {z : ℝ} (hz : z ∈ nearLevel top G.width) {t : ℝ} (ht : 0 < t) :
    ((((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ), (t * outward p.positive) • ((0, 0, 1) : ℝ × ℝ × ℝ),
      ((a.2.1.1, a.2.1.2, 0) : ℝ × ℝ × ℝ), p.colour) :
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) ∈ D.figure.1 := by
  obtain ⟨ρ, s, hs, e⟩ := hcover z hz
  obtain ⟨b, hb, ex, ey, hf, hc, k, hk, hsgn⟩ := hvert ρ s hs z hz e
  obtain rfl : b = a := (if top then B else A).position_injective b hb a ha (by
    rw [e] at ex ey
    exact Prod.ext ex.symm ey.symm)
  have hk0 : k ≠ 0 := by rintro rfl; simp at hsgn
  refine ⟨ρ, s, hs, t / |k|, div_pos ht (abs_pos.2 hk0), 1, one_pos, 0, ?_⟩
  rw [e, hf, hk, hc, hcol, one_smul, zero_smul, add_zero]
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq, true_and, and_true]
  rw [hpos] at hsgn
  have hpk : (t / |k| * outward (D.graph.dir ρ)) * k = t * outward p.positive := by
    rcases lt_or_gt_of_ne hk0 with h | h <;> cases hp : p.positive <;>
      cases hd : D.graph.dir ρ <;>
      simp [outward, abs_of_neg, abs_of_pos, hp, hd, h] at hsgn ⊢ <;>
      first | linarith | field_simp
  exact hpk.symm

omit [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X] in
include hvert hcover ha hcol hpos hjc in
/-- **The figure over a marked point.** -/
theorem image_eq_coreFigure (hΨ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ Ψ)
    {z : ℝ} (hz : z ∈ nearLevel top G.width)
    (hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ φ) (a.1.1, a.1.2, z)) :
    pushPoint (j ∘ φ) '' {w ∈ D.figure.1 | w.1 = (a.1.1, a.1.2, z)} =
      coreFigure Ψ p (-outward top * G.height z) := by
  have hh := G.contDiffOn_height.contDiffAt ((isOpen_nearLevel top G.width).mem_nhds hz)
  refine image_at_core (γ := fun _ => a.1) (γ' := 0) (A := fun x => (x.1, x.2.1))
    (l := fun t => -outward top * G.height t) (g := G.map) (ν := a.2.1) (a := a.1)
    (v := a.2.1) D (fun y => (hΨ y).mdifferentiableAt (by simp)) hd
    (G.eventuallyEq_side hjc G.mem_dom hz) (by fun_prop)
    ((G.contMDiffOn_map.contMDiffAt (G.isOpen_dom.mem_nhds G.mem_dom)).mdifferentiableAt (by simp))
    ((hh.differentiableAt (by simp)).const_mul _) ?_ (hasDerivAt_const _ _)
    (Eventually.of_forall fun _ => rfl) ?_ G.map_eq G.mfderiv_map ?_
  · rw [deriv_const_mul _ (hh.differentiableAt (by simp))]
    simpa using G.height_deriv z hz
  · have hπ : HasFDerivAt (fun x : ℝ × ℝ × ℝ => (x.1, x.2.1)) _ (a.1.1, a.1.2, z) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ (hasFDerivAt_snd (𝕜 := ℝ)))
    simp [hπ.fderiv]
  · have := G.vertical_mem hvert hcover ha hcol hpos hz one_pos
    rw [one_mul] at this
    simpa using this

end FaceGerm

end CGP.GluingExists

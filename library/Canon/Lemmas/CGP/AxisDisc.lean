/-
Flat discs across a ribbon which is mapped into the first axis of space.
-/
import Canon.CGP.Pants
import Canon.Lemmas.AlgebraicTopology.RelativePath
import Canon.Lemmas.CGP.Modification.DiscWinding
import Canon.Lemmas.CGP.PuncturedDisc
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# Discs across a ribbon on the first axis

Let the manifold of a decorated cobordism be mapped into space, smoothly and preserving
orientation, so that a ribbon runs along the first axis towards negative first coordinate.  Then
the part `(x₁, x₂)` across the axis winds once clockwise along the boundary of every flat disc
of the drawing which meets this part's zeros only at a point of the ribbon.

## Main results

* `CGP.DecoratedCobordism.spaceMap`: the drawing of the graph read in space.
* `CGP.DecoratedCobordism.strand_mem_image_figure`: the points of the strands in the image of the
  figure of the graph.
* `CGP.DecoratedCobordism.winding_transverse_of_disc`: the winding of the part across the axis.
* `AlgebraicTopology.relativeCohomology.evalLoop_map_eq_zero_of_winding_neg_one`: a class which
  vanishes on the image of a loop of the circle of winding number `-1` vanishes on the image of
  every loop of the circle.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set Filter

noncomputable section

namespace AlgebraicTopology

universe u v w

/-- A class which vanishes on the image of a loop of the circle of winding number `-1` vanishes
on the image of every loop of the circle. -/
theorem relativeCohomology.evalLoop_map_eq_zero_of_winding_neg_one {R : Type w} [CommRing R]
    {X : Type} [TopologicalSpace X] {A : Type v} [AddCommGroup A] [Module R A] (T : Set X)
    (f : C(Circle, X)) {z : Circle} (L : Path z z)
    (hL : Circle.fundamentalGroupEquiv z
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) = Multiplicative.ofAdd (-1))
    (c : relativeCohomology R X A T 1) (hc : evalLoop R A T (L.map f.continuous) c = 0)
    {w : Circle} (γ : Path w w) : evalLoop R A T (γ.map f.continuous) c = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g = (Circle.fundamentalGroupEquiv z).symm
      (Circle.fundamentalGroupEquiv w
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := ⟨_, rfl⟩
  obtain ⟨γ', hγ'⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg' : g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ') := by
    change g = FundamentalGroup.fromPath (Quotient.mk _ γ')
    rw [hγ']
  rw [CGP.puncturedDisc.evalLoop_map_circle_eq_of_winding_eq T f γ γ'
    (by rw [← hg', hg, MulEquiv.apply_symm_apply]) c]
  have hgen : ∀ n : ℤ, (Circle.fundamentalGroupEquiv z).symm (Multiplicative.ofAdd n) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L) ^ (-n) := by
    intro n
    rw [MulEquiv.symm_apply_eq, map_zpow, hL, ← ofAdd_zsmul]
    simp
  induction c using Submodule.Quotient.induction_on with
  | H φ =>
    have hφ := relativeCocycles_mem_oneCocycles T φ
    let ψ : SingularCochain.oneCocycles X A := ⟨φ.1, hφ⟩
    let F : Additive (FundamentalGroup Circle z) →+ A :=
      (SingularCochain.loopHom (f z) ψ).comp (MonoidHom.toAdditive (FundamentalGroup.map f z))
    have hF : ∀ q : Path z z, F (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))) =
          (φ : singularCochain X A 1) (SingularSimplex.ofPath (q.map f.continuous)) :=
      fun q => rfl
    have h0 : F (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L))) = 0 :=
      (hF L).trans hc
    have h1 := hgen (Multiplicative.toAdd (Circle.fundamentalGroupEquiv w
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))))
    rw [ofAdd_toAdd, ← hg, hg'] at h1
    change (φ : singularCochain X A 1) (SingularSimplex.ofPath (γ'.map f.continuous)) = 0
    rw [← hF γ', h1, ofMul_zpow, map_zsmul, h0, smul_zero]

end AlgebraicTopology

namespace CGP

open BordismB QuantumGroup.UnrolledSl2 AlgebraicTopology

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r}

namespace DecoratedCobordism

variable (M : DecoratedCobordism S S') (ι : M.toBordismB.carrier → ℝ × ℝ × ℝ)
  (hn : M.graph.nhd.Nonempty)

/-- The embedding of the drawing of the graph of `M`, followed by a map to space. -/
def spaceMap : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  ι ∘ M.graph.chart hn

variable {M ι}

/-- The drawing read in space is differentiable on the neighbourhood of the drawing, with
derivative the differential of the map to space after that of the embedding. -/
theorem hasFDerivAt_spaceMap (hι : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ M.graph.nhd) :
    DifferentiableAt ℝ (M.spaceMap ι hn) x ∧ ∀ w : ℝ × ℝ × ℝ,
      fderiv ℝ (M.spaceMap ι hn) x w =
        mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι (M.graph.chart hn x)
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (M.graph.chart hn) x w) := by
  have h1 : MDifferentiableAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι (M.graph.chart hn x) :=
    (hι (M.graph.chart hn x)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (M.graph.chart hn) x :=
    ((M.graph.contMDiffOn_chart hn x hx).contMDiffAt
      (M.graph.isOpen_nhd.mem_nhds hx)).mdifferentiableAt (by simp)
  refine ⟨mdifferentiableAt_iff_differentiableAt.1 (h1.comp x h2), fun w => ?_⟩
  rw [← mfderiv_eq_fderiv]
  exact DFunLike.congr_fun (mfderiv_comp x h1 h2) w

/-- When the map to space preserves orientation, the drawing read in space has everywhere on its
neighbourhood a derivative of positive determinant. -/
theorem det3_fderiv_spaceMap_pos (hι : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι)
    (ho : M.toBordismB.orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ M.graph.nhd) :
    0 < det3 (fderiv ℝ (M.spaceMap ι hn) x (1, 0, 0)) (fderiv ℝ (M.spaceMap ι hn) x (0, 1, 0))
      (fderiv ℝ (M.spaceMap ι hn) x (0, 0, 1)) :=
  det3_fderiv_pos_of_preservesAt_space ((ho (M.graph.chart hn x)).comp
    (M.graph.preservesAt_chart hn x hx) ((hι _).mdifferentiableAt (by simp))
    (((M.graph.contMDiffOn_chart hn x hx).contMDiffAt
      (M.graph.isOpen_nhd.mem_nhds hx)).mdifferentiableAt (by simp)))

/-- When the map to space preserves orientation, the derivative of the drawing read in space is
surjective on the neighbourhood of the drawing. -/
theorem surjective_fderiv_spaceMap (hι : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι)
    (ho : M.toBordismB.orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ M.graph.nhd) :
    Function.Surjective (fderiv ℝ (M.spaceMap ι hn) x) := by
  obtain ⟨A, hA, -⟩ := (ho (M.graph.chart hn x)).comp (M.graph.preservesAt_chart hn x hx)
    ((hι _).mdifferentiableAt (by simp))
    (((M.graph.contMDiffOn_chart hn x hx).contMDiffAt
      (M.graph.isOpen_nhd.mem_nhds hx)).mdifferentiableAt (by simp))
  intro w
  obtain ⟨v, hv⟩ := A.surjective w
  refine ⟨v, ?_⟩
  rw [← mfderiv_eq_fderiv]
  exact (hA v).symm.trans hv

/-- Where the manifold is mapped into the closed ball of radius `R` around a point `q`, the
drawing is mapped into the open ball. -/
theorem spaceMap_sq_lt (hι : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι)
    (ho : M.toBordismB.orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι)
    {q : ℝ × ℝ × ℝ} {R : ℝ} (hR : 0 < R)
    (hr : ∀ w, ((ι w).1 - q.1) ^ 2 + ((ι w).2.1 - q.2.1) ^ 2 + ((ι w).2.2 - q.2.2) ^ 2 ≤ R)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ M.graph.nhd) :
    ((M.spaceMap ι hn x).1 - q.1) ^ 2 + ((M.spaceMap ι hn x).2.1 - q.2.1) ^ 2 +
      ((M.spaceMap ι hn x).2.2 - q.2.2) ^ 2 < R := by
  refine lt_of_le_of_ne (hr _) fun he => ?_
  set g := M.spaceMap ι hn with hg
  obtain ⟨v, hv⟩ := surjective_fderiv_spaceMap hn hι ho hx (g x - q)
  have hd := (hasFDerivAt_spaceMap hn hι hx).1.hasFDerivAt
  have hmax : IsLocalMax (fun y => ((g y).1 - q.1) ^ 2 + ((g y).2.1 - q.2.1) ^ 2 +
      ((g y).2.2 - q.2.2) ^ 2) x :=
    Eventually.of_forall fun y => (hr (M.graph.chart hn y)).trans he.ge
  have hline : HasDerivAt (fun t : ℝ => g (x + t • v)) (g x - q) 0 := by
    rw [← hv]
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact hd.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have h1 : HasDerivAt (fun t : ℝ => (g (x + t • v)).1) (g x - q).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hline
  have h2 : HasDerivAt (fun t : ℝ => (g (x + t • v)).2) (g x - q).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hline
  have h21 : HasDerivAt (fun t : ℝ => (g (x + t • v)).2.1) (g x - q).2.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h2
  have h22 : HasDerivAt (fun t : ℝ => (g (x + t • v)).2.2) (g x - q).2.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h2
  have hF := (((h1.sub_const q.1).pow 2).add ((h21.sub_const q.2.1).pow 2)).add
    ((h22.sub_const q.2.2).pow 2)
  have hmax' : IsLocalMax (fun t : ℝ => ((g (x + t • v)).1 - q.1) ^ 2 +
      ((g (x + t • v)).2.1 - q.2.1) ^ 2 + ((g (x + t • v)).2.2 - q.2.2) ^ 2) 0 := by
    have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
    have e : x = x + (0 : ℝ) • v := by simp
    rw [e] at hmax
    have h2 := hmax.comp_continuous (g := fun t : ℝ => x + t • v) (b := 0) hc.continuousAt
    simpa only [Function.comp_def] using h2
  have h0 := hmax'.hasDerivAt_eq_zero hF
  simp only [zero_smul, add_zero, Prod.fst_sub, Prod.snd_sub] at h0
  have h3 : (2 : ℝ) * R = 0 := by
    rw [← he, ← h0]
    push_cast
    ring
  linarith

/-- A point of a strand between its ends lies in the open cube and in the neighbourhood of the
drawing. -/
theorem strand_mem_nhd (ρ : Fin M.graph.diagram.graph.ribbons) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    M.graph.diagram.strand ρ s ∈ openCube ∧ M.graph.diagram.strand ρ s ∈ M.graph.nhd := by
  have hc : M.graph.diagram.strand ρ s ∈ openCube :=
    M.graph.diagram.strand_mem_openCube ρ s ⟨hs.1.le, hs.2.le⟩ fun e _ => by
      cases e <;> norm_num [level] <;> linarith [hs.1, hs.2]
  exact ⟨hc, M.graph.support_subset_nhd
    ⟨Or.inl (mem_iUnion.2 ⟨ρ, s, ⟨hs.1.le, hs.2.le⟩, rfl⟩), hc⟩⟩

/-- A point of a strand between its ends gives a point of the image of the figure of the graph
in space: its image, with the images of the directed velocity and of the framing vector, and
the colour of the ribbon. -/
theorem strand_mem_image_figure (hι : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι)
    (ρ : Fin M.graph.diagram.graph.ribbons) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (M.spaceMap ι hn (M.graph.diagram.strand ρ s),
      fderiv ℝ (M.spaceMap ι hn) (M.graph.diagram.strand ρ s)
        (outward (M.graph.diagram.graph.dir ρ) • deriv (M.graph.diagram.strand ρ) s),
      fderiv ℝ (M.spaceMap ι hn) (M.graph.diagram.strand ρ s) (M.graph.diagram.framing ρ s),
      M.graph.diagram.colouring.ribbon ρ) ∈ (M.graph.figure.image ι).1 := by
  obtain ⟨hc, hx⟩ := strand_mem_nhd ρ hs
  have h2 : M.graph.figure = ManifoldFigure.ofChart (M.graph.chart hn)
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2) :=
    iSup_pos (f := fun h' => ManifoldFigure.ofChart (M.graph.chart h')
      ({z ∈ M.graph.diagram.figure.1 | z.1 ∈ openCube}, M.graph.diagram.figure.2)) hn
  obtain ⟨-, hd⟩ := hasFDerivAt_spaceMap hn hι hx
  rw [h2, hd, hd]
  refine ⟨_, ⟨(M.graph.diagram.strand ρ s,
    outward (M.graph.diagram.graph.dir ρ) • deriv (M.graph.diagram.strand ρ) s,
    M.graph.diagram.framing ρ s, M.graph.diagram.colouring.ribbon ρ),
    ⟨⟨ρ, s, ⟨hs.1.le, hs.2.le⟩, 1, one_pos, 1, one_pos, 0, ?_⟩, hc⟩, rfl⟩, rfl⟩
  simp

/-- **A disc across a ribbon on the axis.**  Let the flat disc `p + x u + y v` lie in the
neighbourhood of the drawing, let the directed velocity `τ` at its centre form with `u`, `v` a
right-handed basis, and let, read in space, the centre lie on the first axis, `τ` point to
negative first coordinate along it, and no other point of the disc lie on the axis.  Then the
part across the axis winds once clockwise along the boundary of the disc. -/
theorem winding_transverse_of_disc (hι : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι)
    (ho : M.toBordismB.orientation.Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι)
    {p u v τ : ℝ × ℝ × ℝ}
    (hdisc : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 → p + a • u + b • v ∈ M.graph.nhd)
    (hdet : 0 < det3 u v τ) (h0 : (M.spaceMap ι hn p).2 = 0) {a : ℝ} (ha : 0 < a)
    (hτ : fderiv ℝ (M.spaceMap ι hn) p τ = (-a, 0, 0))
    (hmeet : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → (M.spaceMap ι hn (p + x • u + y • v)).2 = 0 →
      x = 0 ∧ y = 0)
    {z : Circle} (δ : Path z z)
    (hδ : ∀ s : unitInterval, ∃ c : ℝ, 0 < c ∧
      (⟨(M.spaceMap ι hn (p + Real.cos (2 * Real.pi * s) • u +
          Real.sin (2 * Real.pi * s) • v)).2.1,
        (M.spaceMap ι hn (p + Real.cos (2 * Real.pi * s) • u +
          Real.sin (2 * Real.pi * s) • v)).2.2⟩ : ℂ) = c * (δ s : ℂ)) :
    Circle.fundamentalGroupEquiv z (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
      Multiplicative.ofAdd (-1) := by
  set g := M.spaceMap ι hn with hg
  have hp : p ∈ M.graph.nhd := by simpa using hdisc 0 0 (by norm_num)
  have hgd : ∀ x ∈ M.graph.nhd, DifferentiableAt ℝ g x := fun x hx =>
    (hasFDerivAt_spaceMap hn hι hx).1
  have hsq : ∀ w : ℂ, ‖w‖ ≤ 1 → w.re ^ 2 + w.im ^ 2 ≤ 1 := fun w hw => by
    have h1 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [h1]
    exact pow_le_one₀ (norm_nonneg _) hw
  let T : ℝ × ℝ × ℝ →L[ℝ] ℂ :=
    Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hT : ∀ q : ℝ × ℝ × ℝ, T q = (⟨q.2.1, q.2.2⟩ : ℂ) := fun q => rfl
  let P : ℂ →L[ℝ] ℝ × ℝ × ℝ := Complex.reCLM.smulRight u + Complex.imCLM.smulRight v
  have hP : ∀ w : ℂ, p + P w = p + w.re • u + w.im • v := fun w => (add_assoc _ _ _).symm
  let h : ℂ → ℂ := fun w => T (g (p + P (Sphere3.clampDisc w)))
  have hclamp : ∀ w : ℂ, ‖w‖ ≤ 1 →
      h w = T (g (p + w.re • u + w.im • v)) := fun w hw => by
    simp only [h, Sphere3.clampDisc_of_norm_le hw, hP]
  have hcont : Continuous h := by
    refine T.continuous.comp ?_
    have h1 : ∀ w, p + P (Sphere3.clampDisc w) ∈ M.graph.nhd := fun w => by
      rw [hP]
      exact hdisc _ _ (hsq _ (Sphere3.norm_clampDisc_le w))
    refine continuous_iff_continuousAt.2 fun w => (hgd _ (h1 w)).continuousAt.comp
      (f := fun w => p + P (Sphere3.clampDisc w)) ?_
    exact (continuous_const.add (P.continuous.comp Sphere3.continuous_clampDisc)).continuousAt
  have hh0 : h 0 = 0 := by
    rw [hclamp 0 (by simp), hT]
    simp [h0, Complex.ext_iff]
  have hne : ∀ w, w ≠ 0 → ‖w‖ ≤ 1 → h w ≠ 0 := by
    intro w hw hw1 he
    rw [hclamp w hw1, hT, Complex.ext_iff] at he
    obtain ⟨h1, h2⟩ := hmeet w.re w.im (hsq w hw1) (Prod.ext he.1 he.2)
    exact hw (Complex.ext h1 h2)
  have hA : HasFDerivAt h ((T.comp (fderiv ℝ g p)).comp P) 0 := by
    have h1 : HasFDerivAt (fun w => T (g (p + P w))) ((T.comp (fderiv ℝ g p)).comp P) 0 := by
      have h2 : HasFDerivAt (fun w => p + P w) P 0 := P.hasFDerivAt.const_add p
      have h3 : HasFDerivAt g (fderiv ℝ g p) (p + P 0) := by
        simpa using (hgd p hp).hasFDerivAt
      have h4 : HasFDerivAt (T ∘ g) (T.comp (fderiv ℝ g p)) (p + P 0) :=
        T.hasFDerivAt.comp (p + P 0) h3
      exact h4.comp (f := fun w => p + P w) 0 h2
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
    simp only [h, Sphere3.clampDisc_of_norm_le (mem_ball_zero_iff.1 hw).le]
  refine Circle.winding_of_hasFDerivAt_neg hcont hh0 hne hA ?_ δ ?_
  · have hpos : 0 < det3 (fderiv ℝ g p u) (fderiv ℝ g p v) (fderiv ℝ g p τ) := by
      rw [det3_map]
      exact mul_pos (det3_fderiv_spaceMap_pos hn hι ho hp) hdet
    have e1 : P 1 = u := by simp [P]
    have e2 : P Complex.I = v := by simp [P]
    simp only [ContinuousLinearMap.comp_apply, e1, e2, hT]
    rw [hτ] at hpos
    simp only [det3] at hpos
    nlinarith
  · intro s
    obtain ⟨c, hc, hcs⟩ := hδ s
    refine ⟨c, hc, ?_⟩
    have he : (2 * Real.pi * s * Complex.I : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [← hcs, hclamp _ (by rw [he, Complex.norm_exp_ofReal_mul_I]), hT, he,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

end DecoratedCobordism

end CGP

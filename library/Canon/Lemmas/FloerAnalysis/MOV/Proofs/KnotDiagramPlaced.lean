/-
A Heegaard diagram of a knot is placed at the interior of its lower handlebody.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Placed
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedPair
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceCollar
import Canon.Lemmas.FloerAnalysis.MOV.SurfaceBall
import Canon.Lemmas.FloerAnalysis.MOV.SurfaceCrossing
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold3.CrossingFrame

/-!
# Knot diagrams are placed

A complex structure on a Heegaard surface is read from the signs of crossings. At any point of the
surface two circles through the point with independent velocities cross, so that the surface is
oriented with the normal out of the lower handlebody last. Hence a diagram of a knot is placed at
the interior of its lower handlebody as soon as its circles bound discs off the knot.

## Main results

* `FloerAnalysis.MOV.isPositiveFrame_of_isSurfaceComplexStructure`.
* `FloerAnalysis.MOV.isPlaced_of_isKnotDiagram`: any number of pairs of basepoints.
* `FloerAnalysis.MOV.isKnotPlaced_of_isKnotDiagram`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] [CompactSpace S]

/-- The value of an alternating form on the first two images of the basis and a third one. -/
private theorem alternating_last
    (f : EuclideanSpace ℝ (Fin 3) [⋀^Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))]→ₗ[ℝ] ℝ)
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    f (fun i => ![P (EuclideanSpace.single 0 1), P (EuclideanSpace.single 1 1), P y]
        (Fin.cast finrank_euclideanSpace_fin i)) =
      y 2 * f (fun i => P (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1)) := by
  let e : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) ≃ Fin 3 :=
    finCongr finrank_euclideanSpace_fin
  set G := (f.domDomCongr e).compLinearMap P.toLinearMap
  have h : ∀ w : Fin 3 → EuclideanSpace ℝ (Fin 3),
      G w = f (fun i => P (w (Fin.cast finrank_euclideanSpace_fin i))) := fun w => rfl
  have h1 : ![P (EuclideanSpace.single 0 1), P (EuclideanSpace.single 1 1), P y] = fun i =>
      P (![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, y] i) := by
    funext i; fin_cases i <;> rfl
  rw [h1, ← h, ← h fun i => EuclideanSpace.single i 1,
    G.eq_smul_basis_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, Module.Basis.det_apply, Matrix.det_fin_three,
    Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  simp
  ring

variable {g : ℕ} {H₁ H₂ : Set M.carrier} {ι : S → M.carrier}

omit [CompactSpace S] in
/-- The frontier of the interior of the lower handlebody is the Heegaard surface and its closure
is the handlebody. -/
theorem closure_interior_fst (h : Manifold3.IsHeegaardSplitting g H₁ H₂) :
    closure (interior H₁) = H₁ ∧ frontier (interior H₁) = H₁ ∩ H₂ := by
  have hU := interior_fst_eq h
  have hcl : closure (interior H₁) = H₁ := by
    refine subset_antisymm (h.isClosed_fst.closure_subset_iff.2 interior_subset) fun x hx => ?_
    by_cases hx₂ : x ∈ H₂
    · exact closure_mono (by rw [hU]; exact fun y hy => hy.2)
        (mem_closure_diff_of_mem_inter h ⟨hx, hx₂⟩)
    · exact subset_closure (hU.ge hx₂)
  refine ⟨hcl, ?_⟩
  rw [isOpen_interior.frontier_eq, hcl, hU, sdiff_eq, compl_compl]

omit [CompactSpace S] in
/-- A complex structure on a Heegaard surface orients it with the normal out of the lower
handlebody last. -/
theorem isPositiveFrame_of_isSurfaceComplexStructure
    (h : HeegaardFloer.IsSurfaceComplexStructure (Manifold.Orientation.ofOther M.orientation) g
      H₁ H₂ ι) (x : S) (v : EuclideanSpace ℝ (Fin 3))
    (hv : ∃ f : M.carrier → ℝ, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (ι x) ∧
      (∀ᶠ y in 𝓝 (ι x), y ∈ interior H₁ ↔ f y < 0) ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f (ι x) v) :
    IsPositiveFrame (M.orientation.orient (ι x)) fun i =>
      ![differential 𝓘(ℝ, ℂ) (𝓡 3) ι x 1, differential 𝓘(ℝ, ℂ) (𝓡 3) ι x Complex.I, v]
        (Fin.cast finrank_euclideanSpace_fin i) := by
  obtain ⟨ψ, hψ, hψi, hψo, hψ0, -, hψ1, hψ2⟩ := exists_ball_at_surface h x univ_mem
  -- the surface in the ball
  obtain ⟨κ, hκeq, hκd, hLne⟩ := exists_planeLift h hψ hψ1 hψ2
  have hκ0 : κ 0 = x := h.isEmbedding.injective ((congrFun hκeq 0).trans (by simp [hψ0]))
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 with hL
  set A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := differential 𝓘(ℝ, ℂ) (𝓡 3) ι x with hA
  set P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    differential (𝓡 3) (𝓡 3) ψ 0 with hP
  have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ 0 := hψ.contMDiff.mdifferentiable (by simp) 0
  have hAL : ∀ w, A (L w) = P (plane w) := fun w => by
    have e1 := differential_comp (I := 𝓘(ℝ, ℂ)) (x := (0 : ℂ))
      (h.contMDiff.mdifferentiable (by simp) (κ 0)) hκd
    have e2 := differential_comp (I := 𝓘(ℝ, ℂ)) (x := (0 : ℂ))
      (g := ψ) (f := (plane : ℂ → EuclideanSpace ℝ (Fin 3))) (by rw [map_zero]; exact hψd)
      plane.differentiableAt.mdifferentiableAt
    rw [hκeq] at e1
    have hp : differential 𝓘(ℝ, ℂ) (𝓡 3) (plane : ℂ → EuclideanSpace ℝ (Fin 3)) 0 = plane := by
      simp [differential]
    rw [hp, map_zero] at e2
    rw [hκ0] at e1
    exact DFunLike.congr_fun (e1.symm.trans e2) w
  have hPbij : Bijective P := bijective_differential (hψ 0) (by simp)
  -- two circles through the point, whose velocities are a positive frame
  obtain ⟨c, c', hvel, hvel', hsign⟩ :=
    exists_isHeegaardCrossing_of_ball h hψ hψi hψo hψ1 hψ2 hκeq hκd
  replace hvel : HeegaardFloer.velocity c 1 = L 1 := hvel
  replace hvel' : HeegaardFloer.velocity c' 1 = L Complex.I := hvel'
  have hdet := h.frame c c' 1 1 1 (by rw [hvel]; exact hLne _ one_ne_zero)
    (by rw [hvel']; exact hLne _ Complex.I_ne_zero) hsign
  rw [hvel, hvel'] at hdet
  simp at hdet
  -- the normal in the ball
  obtain ⟨y, hy⟩ := hPbij.2 v
  obtain ⟨f, hf, hside, hpos⟩ := hv
  have hU : ∀ w, ψ w ∈ interior H₁ ↔ w 2 < 0 := fun w => by
    rw [interior_fst_eq h.isHeegaardSplitting, mem_compl_iff, hψ2, not_le]
  rw [← hψ0] at hf hside hpos
  have hline : ∀ u : EuclideanSpace ℝ (Fin 3), ∀ᶠ t : ℝ in 𝓝 0,
      (t * u 2 < 0 ↔ f (ψ (t • u)) < 0) := fun u => by
    have : Tendsto (fun t : ℝ => ψ (t • u)) (𝓝 0) (𝓝 (ψ 0)) :=
      (hψ.contMDiff.continuous.comp (continuous_id.smul continuous_const)).tendsto' 0 _ (by simp)
    filter_upwards [this.eventually hside] with t ht
    rw [← ht, hU]; simp
  have hf0 : f (ψ 0) = 0 := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (not_lt.1 fun hlt => ?_)
    · have hc2 : Tendsto (fun t : ℝ => ψ (t • EuclideanSpace.single 2 1)) (𝓝 0) (𝓝 (ψ 0)) :=
        (hψ.contMDiff.continuous.comp (continuous_id.smul continuous_const)).tendsto' 0 _ (by simp)
      have h1 : ∀ᶠ t : ℝ in 𝓝 0, 0 < f (ψ (t • EuclideanSpace.single 2 1)) :=
        (hf.continuousAt.tendsto.comp hc2).eventually (eventually_gt_nhds hlt)
      obtain ⟨t, ⟨h2, h3⟩, ht⟩ := (((h1.and (hline (EuclideanSpace.single 2 1))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
      exact absurd (h3.1 (by simpa using ht)) (not_lt.2 h2.le)
    · have := (hline 0).self_of_nhds.2 (by simpa using hlt)
      simp at this
  have hy2 : 0 < y 2 := by
    have hd : HasDerivAt (fun t : ℝ => f (ψ (t • y)))
        (differential (𝓡 3) 𝓘(ℝ, ℝ) f (ψ 0) v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • y) y 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
      have h2 : HasFDerivAt (f ∘ ψ) (differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ ψ) 0) 0 :=
        hasMFDerivAt_iff_hasFDerivAt.1 (hf.comp 0 hψd).hasMFDerivAt
      rw [differential_comp hf hψd] at h2
      rw [show (0 : EuclideanSpace ℝ (Fin 3)) = (0 : ℝ) • y by simp] at h2
      refine (h2.comp_hasDerivAt (0 : ℝ) h1).congr_deriv ?_
      simp [← hy, hP]
    have hneg : ∀ᶠ t in 𝓝[<] (0 : ℝ), f (ψ (t • y)) < 0 := by
      have hs := hasDerivAt_iff_tendsto_slope.1 hd
      filter_upwards [(hs.mono_left (nhdsWithin_mono _ fun t (ht : t < 0) => ne_of_lt ht)).eventually
        (eventually_gt_nhds hpos), self_mem_nhdsWithin] with t ht (hneg : t < 0)
      rw [slope_def_field, sub_zero, zero_smul, hf0, sub_zero] at ht
      exact (div_pos_iff.1 ht).elim (fun h' => absurd h'.2 (not_lt.2 hneg.le)) fun h' => h'.1
    obtain ⟨t, ⟨ht, ht'⟩, hneg'⟩ := ((hneg.and ((hline y).filter_mono nhdsWithin_le_nhds)).and
      self_mem_nhdsWithin).exists
    exact pos_of_mul_neg_right (ht'.2 ht) (le_of_lt hneg')
  -- the comparison
  induction horient : M.orientation.orient (ι x) using Module.Ray.ind with | h F hF =>
  change IsPositiveFrame (rayOfNeZero ℝ F hF) _
  rw [isPositiveFrame_rayOfNeZero]
  have hstd : 0 < F fun i => P (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := by
    obtain ⟨hn, hiff⟩ := (Manifold.Orientation.preservesAt_iff_other _ _ ψ 0).1 (hψo 0)
    rw [hψ0, Manifold.Orientation.ofOther_toFun, horient] at hiff
    refine (isPositiveFrame_rayOfNeZero hF).1 ((hiff fun i =>
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1).1 ?_)
    set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm) with hb
    have he : (Manifold.Orientation.euclidean 3).toFun 0 =
        b.orientation :=
      (Module.Basis.orientation_reindex _ _).symm
    rw [he]
    refine (Canon.Basis.isPositiveFrame_orientation b).2 ?_
    refine lt_of_lt_of_eq one_pos ((Module.Basis.det_self b).symm.trans ?_)
    congr 1
    funext i
    simp [hb]
  have key := alternating_pair_eq F (A 1) (A Complex.I) v (L 1).re (L 1).im (L Complex.I).re
    (L Complex.I).im
  have hsplit : ∀ w : ℂ, A w = w.re • A 1 + w.im • A Complex.I := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [← hsplit, ← hsplit, hAL, hAL] at key
  have hp1 : plane 1 = EuclideanSpace.single 0 1 := by ext i; fin_cases i <;> simp [plane]
  have hpI : plane Complex.I = EuclideanSpace.single 1 1 := by ext i; fin_cases i <;> simp [plane]
  rw [hp1, hpI, ← hy, alternating_last] at key
  rw [← hy]
  exact pos_of_mul_pos_right (key ▸ mul_pos hy2 hstd) (by linarith)

/-- A diagram of a knot with any number of pairs of basepoints is placed at the interior of its
lower handlebody off the knot, once its circles bound discs off the knot, and the knot crosses
the surface outwards at `w`, inwards at `z` and nowhere else. -/
theorem isPlaced_of_isKnotDiagram {D : PointedDiagram} {z : Fin D.k → D.Surface}
    {K : Knot.Link (𝓡 3) M.carrier 1} {ι : D.Surface → M.carrier}
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hK : Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z) K)
    (hlower : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
      range F ⊆ H₁ \ range (K.toCircle 0) ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = ι (D.lower i u))
    (hupper : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
      range F ⊆ H₂ \ range (K.toCircle 0) ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = ι (D.upper i u)) :
    IsPlaced D (range (K.toCircle 0)) (interior H₁) ι ∧
      (∀ i, CrossesOut (K.toCircle 0) (interior H₁) (ι (D.w i))) ∧
      (∀ x ∈ range z, CrossesIn (K.toCircle 0) (interior H₁) (ι x)) ∧
      range (K.toCircle 0) ∩ frontier (interior H₁) = ι '' (range D.w ∪ range z) := by
  have h := hD.complexStructure
  obtain ⟨hcl, hfr⟩ := closure_interior_fst h.isHeegaardSplitting
  have hU : (interior H₁)ᶜ = H₂ := by
    rw [interior_fst_eq h.isHeegaardSplitting, compl_compl]
  have hUmem : ∀ y, y ∉ H₂ → y ∈ interior H₁ := fun y hy =>
    (interior_fst_eq h.isHeegaardSplitting).ge hy
  refine ⟨⟨h.isEmbedding, h.contMDiff, h.injective_mfderiv, h.range_eq.trans hfr.symm,
    isPositiveFrame_of_isSurfaceComplexStructure h, by rw [hcl]; exact hlower,
    by rw [hU]; exact hupper⟩, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨s, t, ε, hε, hs, -, hu⟩ := hK.crosses i
    refine ⟨s, by rw [Knot.Link.toCircle_exp, hs]; rfl, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
    rw [hcl, Knot.Link.toCircle_exp, Knot.Link.toCircle_exp]
    exact ⟨(hu u hu').2.1, hUmem _ (hu u hu').1⟩
  · rintro - ⟨i, rfl⟩
    obtain ⟨s, t, ε, hε, -, ht, hu⟩ := hK.crosses i
    refine ⟨t, by rw [Knot.Link.toCircle_exp, ht]; rfl, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hε] with u hu'
    rw [hcl, Knot.Link.toCircle_exp, Knot.Link.toCircle_exp]
    exact ⟨hUmem _ (hu u hu').2.2.2, (hu u hu').2.2.1⟩
  · rw [hfr, image_union, ← range_comp, ← range_comp, ← hK.carrier_inter,
      Knot.Link.carrier_eq_iUnion_range_toCircle]
    congr 1
    ext q
    simp [Fin.exists_fin_one]

/-- A diagram of a knot is placed at the interior of its lower handlebody, once its circles bound
discs off the knot in the two handlebodies. -/
theorem isKnotPlaced_of_isKnotDiagram {D : PointedDiagram} {z : Fin D.k → D.Surface}
    {K : Knot.Link (𝓡 3) M.carrier 1} (hk : D.k = 1) {ι : D.Surface → M.carrier}
    (hD : HeegaardFloer.IsComplexHeegaardDiagram (Manifold.Orientation.ofOther M.orientation)
      D.genus D.k H₁ H₂ (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι)
    (hK : Manifold3.IsKnotDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ z) K)
    (hlower : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
      range F ⊆ H₁ \ range (K.toCircle 0) ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = ι (D.lower i u))
    (hupper : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
      range F ⊆ H₂ \ range (K.toCircle 0) ∧
        ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = ι (D.upper i u)) :
    IsKnotPlaced D (range z) (K.toCircle 0) (interior H₁) ι := by
  obtain ⟨h, hout, hin, hinter⟩ := isPlaced_of_isKnotDiagram hD hK hlower hupper
  refine ⟨h, hk, ?_, hout, hin, hinter⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  exact subsingleton_range z

end FloerAnalysis.MOV

end

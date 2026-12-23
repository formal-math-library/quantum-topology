/-
Capped balls and the Hauptvermutung for spheres.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CellBoundary
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.PuncturedPL
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SideBalls
import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Capped balls

A ball in `E` capped by the cone from `(0, 1)` over its boundary is a three-sphere in `E × ℝ`.  By
the Hauptvermutung two finite polyhedra which are topological three-spheres are matched by a
piecewise-affine bijection.

## Main results

* `Canon.Ends.capped`, `Canon.Ends.isPLCell_capCone`: the cap.
* `Canon.Ends.nonempty_homeomorph_capped`: a capped ball is a sphere.
* `Canon.Ends.exists_bijOn_of_homeomorph_sphere`: the Hauptvermutung for three-spheres.
-/

noncomputable section

open Set Topology Metric Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X L : Set E} {n : ℕ}

/-- The inclusion at height zero. -/
def flatten : E →ᴬ[ℝ] E × ℝ :=
  (ContinuousLinearMap.inl ℝ E ℝ).toContinuousAffineMap

/-- Its value. -/
theorem flatten_apply (y : E) : flatten y = (y, (0 : ℝ)) :=
  rfl

/-- It is injective. -/
theorem flatten_injective : Function.Injective (flatten : E → E × ℝ) := fun _ _ h ↦
  congrArg Prod.fst h

/-- The cone from height one over a set at height zero. -/
def capCone (L : Set E) : Set (E × ℝ) :=
  coneOver ((0 : E), (1 : ℝ)) (flatten '' L)

/-- A set at height zero capped by the cone over a part of it. -/
def capped (X L : Set E) : Set (E × ℝ) :=
  flatten '' X ∪ capCone L

/-- The segments of the cap meet only at the apex. -/
theorem capCone_ray_unique {y z : E × ℝ} (hy : y ∈ flatten '' L) (hz : z ∈ flatten '' L) {s t : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1)
    (h : ((0 : E), (1 : ℝ)) + s • (y - (0, 1)) = (0, 1) + t • (z - (0, 1))) : y = z ∧ s = t := by
  obtain ⟨a, -, rfl⟩ := hy
  obtain ⟨b, -, rfl⟩ := hz
  have h2 := congrArg Prod.snd h
  simp only [flatten_apply, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, zero_sub, smul_eq_mul,
    mul_neg, mul_one, add_right_inj, neg_inj] at h2
  subst h2
  have h1 := congrArg Prod.fst h
  simp only [flatten_apply, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, sub_zero, zero_add] at h1
  exact ⟨by rw [smul_right_injective E hs.1.ne' h1], rfl⟩

/-- The cap over a sphere is a cell with the sphere as boundary. -/
theorem isPLCell_capCone {ψ : (Fin (n + 1) → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere n) L) :
    IsPLCell n (capCone L) (flatten '' L) :=
  isPLCell_coneOver ((IsPiecewiseAffineBijOn.of_affine flatten
    flatten_injective.injOn.bijOn_image).comp hψ) _
      fun _ hy _ hz _ hs _ _ h ↦ capCone_ray_unique hy hz hs h

/-- The cap meets height zero in its base. -/
theorem mem_image_of_mem_capCone {p : E × ℝ} (hp : p ∈ capCone L) (h0 : p.2 = 0) :
    p ∈ flatten '' L := by
  obtain ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hz
  simp only [flatten_apply, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, zero_sub, smul_eq_mul,
    mul_neg, mul_one] at h0
  obtain rfl : t = 1 := by linarith
  exact ⟨y, hy, by simp⟩

/-- Two balls along their boundaries are a round three-sphere. -/
theorem nonempty_homeomorph_sphere_of_two_balls {G : Type*} [NormedAddCommGroup G]
    {f₁ f₂ : (Fin 3 → ℝ) → G} (hf₁ : ContinuousOn f₁ (closedBall 0 1))
    (hf₂ : ContinuousOn f₂ (closedBall 0 1)) (if₁ : InjOn f₁ (closedBall 0 1))
    (if₂ : InjOn f₂ (closedBall 0 1)) (hfS : f₁ '' sphere 0 1 = f₂ '' sphere 0 1)
    (hfI : f₁ '' closedBall 0 1 ∩ f₂ '' closedBall 0 1 ⊆ f₁ '' sphere 0 1) :
    Nonempty (↥(f₁ '' closedBall 0 1 ∪ f₂ '' closedBall 0 1) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  -- the hemispheres
  let z : ℝ → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 4) := fun σ x ↦
    WithLp.toLp 2 (Fin.snoc x (σ * (1 - ‖x‖)) : Fin 4 → ℝ)
  let g : ℝ → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 4) := fun σ x ↦ ‖z σ x‖⁻¹ • z σ x
  have hz0 : ∀ σ, |σ| = 1 → ∀ x, z σ x ≠ 0 := fun σ hσ x h ↦ by
    have h' : (Fin.snoc x (σ * (1 - ‖x‖)) : Fin 4 → ℝ) = 0 := by simpa [z] using h
    have hx : x = 0 := funext fun i ↦ by
      simpa using congrFun h' i.castSucc
    have := congrFun h' (Fin.last 3)
    rw [Fin.snoc_last, hx] at this
    simp only [norm_zero, sub_zero, mul_one, Pi.zero_apply] at this
    simp [this] at hσ
  have hg : ∀ σ, |σ| = 1 → Continuous (g σ) := fun σ hσ ↦ by
    have hzc : Continuous (z σ) := (PiLp.continuous_toLp 2 _).comp (by fun_prop)
    exact (hzc.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (hz0 σ hσ x)).smul hzc
  have hprop : ∀ σ τ, |σ| = 1 → |τ| = 1 → ∀ x ∈ closedBall (0 : Fin 3 → ℝ) 1,
      ∀ y ∈ closedBall (0 : Fin 3 → ℝ) 1, g σ x = g τ y → x = y ∧ (‖x‖ = 1 ∨ σ = τ) := by
    intro σ τ hσ hτ x hx y hy he
    rw [mem_closedBall_zero_iff] at hx hy
    set c : ℝ := ‖z σ x‖ * ‖z τ y‖⁻¹
    have hc : 0 ≤ c := by positivity
    have hzz : z σ x = c • z τ y := by
      have := congrArg (fun w ↦ ‖z σ x‖ • w) he
      simp only [g, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hz0 σ hσ x)), one_smul] at this
      exact this
    have h' : (Fin.snoc x (σ * (1 - ‖x‖)) : Fin 4 → ℝ) =
        c • (Fin.snoc y (τ * (1 - ‖y‖)) : Fin 4 → ℝ) := by
      have := congrArg WithLp.ofLp hzz
      simpa [z] using this
    have hxy : x = c • y := funext fun i ↦ by simpa using congrFun h' i.castSucc
    have hlast : σ * (1 - ‖x‖) = c * (τ * (1 - ‖y‖)) := by
      have := congrFun h' (Fin.last 3)
      rwa [Pi.smul_apply, Fin.snoc_last, Fin.snoc_last, smul_eq_mul] at this
    have hn : ‖x‖ = c * ‖y‖ := by rw [hxy, norm_smul, Real.norm_of_nonneg hc]
    have habs : 1 - ‖x‖ = c * (1 - ‖y‖) := by
      have := congrArg abs hlast
      rwa [abs_mul, hσ, abs_mul c, abs_of_nonneg hc, abs_mul τ, hτ, one_mul, one_mul,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at this
    have hc1 : c = 1 := by linear_combination (-1 : ℝ) * habs - hn
    rw [hc1, one_mul] at hlast habs
    refine ⟨by rw [hxy, hc1, one_smul], or_iff_not_imp_left.2 fun h1 ↦ ?_⟩
    rw [← habs] at hlast
    exact mul_right_cancel₀ (sub_ne_zero.2 fun h ↦ h1 h.symm) hlast
  have hsph : ∀ x ∈ sphere (0 : Fin 3 → ℝ) 1, g 1 x = g (-1) x := fun x hx ↦ by
    have h0 : 1 - ‖x‖ = 0 := by rw [mem_sphere_zero_iff_norm.1 hx, sub_self]
    simp [g, z, h0]
  have hun : g 1 '' closedBall 0 1 ∪ g (-1) '' closedBall 0 1 =
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    refine Subset.antisymm (union_subset ?_ ?_) fun w hw ↦ ?_
    · rintro _ ⟨x, -, rfl⟩
      exact mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hz0 1 abs_one x))
    · rintro _ ⟨x, -, rfl⟩
      exact mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hz0 (-1) (by simp) x))
    have hw1 := mem_sphere_zero_iff_norm.1 hw
    let a : Fin 3 → ℝ := fun i ↦ w.ofLp i.castSucc
    let t : ℝ := w.ofLp (Fin.last 3)
    have hd : 0 < ‖a‖ + |t| := by
      refine lt_of_le_of_ne (by positivity) fun h ↦ ?_
      have ha : a = 0 := norm_eq_zero.1 (by linarith [norm_nonneg a, abs_nonneg t])
      have ht : t = 0 := abs_eq_zero.1 (by linarith [norm_nonneg a, abs_nonneg t])
      have hw0 : w = 0 := by
        ext i
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · exact ht
        · exact congrFun ha i
      simp [hw0] at hw1
    set x : Fin 3 → ℝ := (‖a‖ + |t|)⁻¹ • a
    have hx : 1 - ‖x‖ = (‖a‖ + |t|)⁻¹ * |t| := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
      field_simp
      ring
    have hxmem : x ∈ closedBall (0 : Fin 3 → ℝ) 1 := mem_closedBall_zero_iff.2 <| by
      linarith [show 0 ≤ (‖a‖ + |t|)⁻¹ * |t| by positivity]
    have key : ∀ σ, σ * |t| = t → g σ x = w := fun σ hσt ↦ by
      have hz : z σ x = (‖a‖ + |t|)⁻¹ • w := by
        ext i
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · show (Fin.snoc x (σ * (1 - ‖x‖)) : Fin 4 → ℝ) (Fin.last 3) = (‖a‖ + |t|)⁻¹ * t
          rw [Fin.snoc_last, hx, mul_left_comm, hσt]
        · simp [z, x, a]
      show ‖z σ x‖⁻¹ • z σ x = w
      rw [hz, norm_smul, norm_inv, Real.norm_of_nonneg hd.le, hw1, mul_one, inv_inv, smul_smul,
        mul_inv_cancel₀ hd.ne', one_smul]
    rcases le_total 0 t with ht | ht
    · exact .inl ⟨x, hxmem, key 1 (by rw [abs_of_nonneg ht, one_mul])⟩
    · exact .inr ⟨x, hxmem, key (-1) (by rw [abs_of_nonpos ht]; ring)⟩
  have hinj : ∀ σ, |σ| = 1 → InjOn (g σ) (closedBall 0 1) := fun σ hσ x hx y hy he ↦
    (hprop σ σ hσ hσ x hx y hy he).1
  obtain ⟨e⟩ := nonempty_homeomorph_two_balls hf₁ hf₂ (hg 1 abs_one).continuousOn
    (hg (-1) (by simp)).continuousOn if₁ if₂ (hinj 1 abs_one) (hinj (-1) (by simp)) hfS
    (image_congr hsph) hfI (by
      rintro _ ⟨⟨x, hx, rfl⟩, y, hy, he⟩
      obtain ⟨rfl, h | h⟩ := hprop (-1) 1 (by simp) abs_one y hy x hx he
      · exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h)
      · norm_num at h)
  exact ⟨e.trans (Homeomorph.setCongr hun)⟩

/-- A capped ball is a three-sphere. -/
theorem nonempty_homeomorph_capped [FiniteDimensional ℝ E] {f : (Fin 3 → ℝ) → E}
    (hfc : ContinuousOn f (closedBall 0 1)) (hf : BijOn f (closedBall 0 1) X)
    (hfS : f '' sphere 0 1 = L) {ψ : (Fin 3 → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere 2) L) :
    Nonempty (capped X L ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨j, hj, hjR⟩ := isPLCell_capCone hψ
  rw [plBall_eq_closedBall] at hj
  rw [plSphere_eq_sphere] at hjR
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_two_balls
    (flatten.continuous.comp_continuousOn hfc) hj.isPiecewiseAffineOn.1
    (flatten_injective.comp_injOn hf.injOn) hj.bijOn.injOn
    (by rw [image_comp, hfS, hjR]) (by
      rw [image_comp, hf.image_eq, hj.bijOn.image_eq, image_comp, hfS]
      rintro p ⟨⟨y, -, rfl⟩, hp⟩
      exact mem_image_of_mem_capCone hp rfl)
  exact ⟨(Homeomorph.setCongr (by rw [image_comp, hf.image_eq, hj.bijOn.image_eq]; rfl)).trans e⟩

/-- The union of the spaces of two finite complexes is the space of one. -/
theorem exists_complex_union [FiniteDimensional ℝ E] {K K' : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hK' : K'.faces.Finite) :
    ∃ Q : SimplicialComplex ℝ E, Q.faces.Finite ∧ Q.space = K.space ∪ K'.space := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_isSignClosed_convexHull (hK.union hK')
  refine ⟨signComplex Λ (K.space ∪ K'.space), finite_faces_signComplex _ _, ?_⟩
  refine IsSignClosed.space_signComplex ?_ ((isBounded_space hK).union (isBounded_space hK'))
  rw [SimplicialComplex.space, SimplicialComplex.space, ← biUnion_union]
  exact IsSignClosed.biUnion hΛ

/-- A finite complex moved by an injective affine map. -/
theorem exists_complex_image [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (a : E →ᴬ[ℝ] F) : ∃ Q : SimplicialComplex ℝ F, Q.faces.Finite ∧ Q.space = a '' K.space := by
  classical
  obtain ⟨Λ, hΛ⟩ := exists_isSignClosed_convexHull (hK.image fun s ↦ s.image a)
  have hcomp : IsCompact (a '' K.space) :=
    (hK.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image a.continuous
  refine ⟨signComplex Λ (a '' K.space), finite_faces_signComplex _ _,
    IsSignClosed.space_signComplex ?_ hcomp.isBounded⟩
  have heq : a '' K.space =
      ⋃ t ∈ (fun s : Finset E ↦ s.image a) '' K.faces, convexHull ℝ (t : Set F) := by
    rw [SimplicialComplex.space, image_iUnion₂, biUnion_image]
    refine iUnion₂_congr fun s _ ↦ ?_
    rw [Finset.coe_image]
    exact (a : E →ᵃ[ℝ] F).image_convexHull _
  rw [heq]
  exact IsSignClosed.biUnion hΛ

/-- A finite complex on a capped ball. -/
theorem exists_complex_capped [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}
    (hK : K.faces.Finite) {ψ : (Fin (n + 1) → ℝ) → E}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere n) L) :
    ∃ Q : SimplicialComplex ℝ (E × ℝ), Q.faces.Finite ∧ Q.space = capped K.space L := by
  obtain ⟨A, hA, hAs⟩ := exists_complex_image hK flatten
  obtain ⟨B, hB, hBs⟩ := (isPLCell_capCone hψ).exists_complex
  obtain ⟨Q, hQ, hQs⟩ := exists_complex_union hA hB
  exact ⟨Q, hQ, by rw [hQs, hAs, hBs]; rfl⟩

/-- Finite polyhedra which are topological three-spheres are matched piecewise affinely. -/
theorem exists_bijOn_of_homeomorph_sphere [FiniteDimensional ℝ E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : SimplicialComplex ℝ E}
    {K' : SimplicialComplex ℝ F} (hK : K.faces.Finite) (hK' : K'.faces.Finite)
    (e : K.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (e' : K'.space ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ g : E → F, IsPiecewiseAffineBijOn g K.space K'.space := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have h0 : ∀ {G : Type _} (s : Set G), s \ ((∅ : Finset G) : Set G) = s := fun s ↦ by simp
  let c : ↥(K.space \ ((∅ : Finset E) : Set E)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (Homeomorph.setCongr (h0 _)).trans e
  let c' : ↥(K'.space \ ((∅ : Finset F) : Set F)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    (Homeomorph.setCongr (by simp)).trans e'
  let := c.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 3))
  let := c'.symm.chartedSpace (H := EuclideanSpace ℝ (Fin 3))
  obtain ⟨g, g', hg, -, hga, -⟩ := exists_piecewiseAffine_bijection_off (V := ∅) (V' := ∅) hK
    (by simp) hK' (by simp) (c.trans c'.symm)
  exact ⟨g, by simpa using hga, by simpa using hg⟩

end Canon.Ends

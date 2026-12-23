/-
The Maslov index of a disc carried by a partial biholomorphism of surfaces.
-/
import Canon.Lemmas.FloerAnalysis.Stab.AppendIndex

/-!
# Discs carried by a partial biholomorphism

A biholomorphism `e` of an open set of one surface with an open set of another acts on the
unordered tuples of points of its domain.  A disc with values in these tuples and its image have
the same Maslov index for families of curves in the domain that `e` carries into each other: the
derivative of the action carries the frame, the derivative of `e` multiplies tangent vectors by
non-zero numbers, and so the determinants and the angles are the same.

## Main results

* `FloerAnalysis.OneHandle.hasMaslovIndex_mapped`: the index of the image.
* `FloerAnalysis.OneHandle.hasClassMaslovIndex_mapped_iff`: the indices of the classes.
-/

open Set Metric SymmetricProductSpace Filter Topology HeegaardFloer

open scoped Manifold ContDiff

namespace FloerAnalysis.OneHandle

open Stab

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d : ℕ} {e : OpenPartialHomeomorph S S'}
  (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
  {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
  {x y : SymmetricProductSpace S d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d)}
  (hu : ∀ z, u z ∈ (mapPoints d e).source) (hv : ∀ z, v z = mapPoints d e (u z))

include he hes

/-- The derivative of the inverse action undoes that of the action. -/
theorem mfderiv_mapPoints_symm_mfderiv {p : SymmetricProductSpace S d}
    (hp : p ∈ (mapPoints d e).source) (w : Fin d → ℂ) :
    (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (mapPoints d e).symm (mapPoints d e p)
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (mapPoints d e) p w) : Fin d → ℂ) = w := by
  have hd : (mapPoints d e).MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) :=
    ⟨(contMDiffOn_mapPoints he hes).mdifferentiableOn (by simp),
      (contMDiffOn_mapPoints_symm he hes).mdifferentiableOn (by simp)⟩
  exact DFunLike.congr_fun (hd.symm_comp_deriv hp) w

/-- The derivative of the action undoes that of the inverse action. -/
theorem mfderiv_mapPoints_mfderiv_symm {p : SymmetricProductSpace S d}
    (hp : p ∈ (mapPoints d e).source) (w : Fin d → ℂ) :
    (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (mapPoints d e) p
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (mapPoints d e).symm (mapPoints d e p) w) :
        Fin d → ℂ) = w := by
  have hd : (mapPoints d e).MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) :=
    ⟨(contMDiffOn_mapPoints he hes).mdifferentiableOn (by simp),
      (contMDiffOn_mapPoints_symm he hes).mdifferentiableOn (by simp)⟩
  have h := DFunLike.congr_fun (hd.comp_symm_deriv ((mapPoints d e).map_source hp)) w
  rw [(mapPoints d e).left_inv hp] at h
  exact h

/-- The derivative of the action after that of the quotient map multiplies every entry. -/
theorem mfderiv_mapPoints_mk {P : Fin d → S} (hP : ∀ k, P k ∈ e.source) (w : Fin d → ℂ) :
    (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (mapPoints d e) (mk P)
        (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
          (mk : (Fin d → S) → SymmetricProductSpace S d) P w) : Fin d → ℂ) =
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (mk : (Fin d → S') → SymmetricProductSpace S' d) (e ∘ P)
        (fun k => (mfderiv 𝓘(ℂ) 𝓘(ℂ) e (P k) (w k) : ℂ)) := by
  have hm : mk P ∈ (mapPoints d e).source := fun p hp => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    exact hP k
  have hg := hasMFDerivAt_pi (g := fun p : Fin d → S => e ∘ p) (P := P) fun k =>
    hasMFDerivAt_comp_apply (h := e) k
      (((he.contMDiffAt (e.open_source.mem_nhds (hP k))).mdifferentiableAt (by simp)).hasMFDerivAt)
  have h1 := HasMFDerivAt.comp P (mdifferentiable_mk (e ∘ P)).hasMFDerivAt hg
  have h2 := HasMFDerivAt.comp P
    (((contMDiffOn_mapPoints he hes).contMDiffAt
      ((mapPoints d e).open_source.mem_nhds hm)).mdifferentiableAt (by simp)).hasMFDerivAt
    (mdifferentiable_mk P).hasMFDerivAt
  have hfun : (mapPoints d e : SymmetricProductSpace S d → SymmetricProductSpace S' d) ∘
      (mk : (Fin d → S) → SymmetricProductSpace S d) = mk ∘ fun p => e ∘ p :=
    funext fun p => map_mk e p
  rw [hfun] at h2
  exact DFunLike.congr_fun (h2.mfderiv.symm.trans h1.mfderiv) w

include hu hv

/-- The frame of a disc carried by the action. -/
theorem isTrivialization_mapped {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hΨ : IsTrivialization u Ψ) :
    IsTrivialization v fun z => (Ψ z).comp (show (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) from
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (mapPoints d e).symm (diskExtension v z)) := by
  intro z₀ hz₀
  have hsrc : ∀ z, diskExtension u z ∈ (mapPoints d e).source := fun z => by
    simp only [diskExtension]
    split_ifs <;> exact hu _
  have hext : ∀ z, diskExtension v z = mapPoints d e (diskExtension u z) := fun z => by
    simp only [diskExtension]
    split_ifs <;> exact hv _
  have hback : ∀ z, (mapPoints d e).symm (diskExtension v z) = diskExtension u z := fun z => by
    rw [hext, (mapPoints d e).left_inv (hsrc z)]
  obtain ⟨⟨Φ₀, hΦ₀⟩, hcont⟩ := hΨ z₀ hz₀
  refine ⟨⟨(show (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) from
    mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (mapPoints d e) (diskExtension u z₀)).comp Φ₀, ?_⟩, ?_⟩
  · ext1 w
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id',
      id_eq]
    have h1 := DFunLike.congr_fun hΦ₀ ((show (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) from
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (mapPoints d e).symm (diskExtension v z₀)) w)
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id',
      id_eq] at h1
    have h2 := mfderiv_mapPoints_mfderiv_symm he hes (hsrc z₀) w
    rw [← hext z₀] at h2
    refine Eq.trans ?_ h2
    exact congrArg _ h1
  · have hmem : diskExtension v z₀ ∈ (mapPoints d e).target := by
      rw [hext]
      exact (mapPoints d e).map_source (hsrc z₀)
    refine continuousWithinAt_comp_mfderiv (g := (mapPoints d e).symm) hz₀
      (MultiplicityUnique.continuousOn_diskExtension v z₀ hz₀)
      (((contMDiffOn_mapPoints_symm he hes).contMDiffAt
        ((mapPoints d e).open_target.mem_nhds hmem)).of_le le_top) (A := Ψ) ?_
    exact hcont.congr (fun z _ => by rw [hback z, hback z₀]) (by rw [hback z₀])

omit hu in
/-- An angle along the disc is one along its image. -/
theorem isBoundaryAngle_mapped (ha : ∀ k, a k ⊆ e.source) (ha' : ∀ k, MapsTo e (a k) (a' k))
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}
    (h : IsBoundaryAngle mk a u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle mk a' v (fun z => (Ψ z).comp (show (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) from
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) (mapPoints d e).symm (diskExtension v z)))
      t₀ t₁ ϑ := by
  obtain ⟨hc, P, τ, D, hD⟩ := h
  refine ⟨hc, fun t => e ∘ P t, fun t k => (mfderiv 𝓘(ℂ) 𝓘(ℂ) e (P t k) (τ t k) : ℂ), D,
    fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD t ht
  have hP : ∀ k, P t k ∈ e.source := fun k => ha k (h2 k).1
  have hext : ∀ z, diskExtension v z = mapPoints d e (diskExtension u z) := fun z => by
    simp only [diskExtension]
    split_ifs <;> exact hv _
  refine ⟨?_, fun k => ⟨ha' k (h2 k).1, isTangentVector_image (ha' k)
    ((he.contMDiffAt (e.open_source.mem_nhds (hP k))).mdifferentiableAt (by simp)) (h2 k).2⟩,
    ?_, h4, h5⟩
  · rw [hext, ← h1]
    exact (map_mk e _).symm
  · rw [h3]
    congr 1
    ext i k
    simp only [Matrix.of_apply]
    refine congrArg (fun w => Ψ (Complex.exp (t * Complex.I)) w i) ?_
    have hm : mk (P t) ∈ (mapPoints d e).source := fun p hp => by
      obtain ⟨j, rfl⟩ := mem_points_mk.1 hp
      exact hP j
    have key : ∀ L : Fin d → ℂ →L[ℂ] ℂ, (fun j => L j ((Pi.single k (τ t k) : Fin d → ℂ) j)) =
        (Pi.single k (L k (τ t k)) : Fin d → ℂ) := fun L => funext fun j => by
      rcases eq_or_ne j k with rfl | hjk <;> simp [*]
    have hsingle : (fun j => (mfderiv 𝓘(ℂ) 𝓘(ℂ) e (P t j) ((Pi.single k (τ t k) :
        Fin d → ℂ) j) : ℂ)) =
        (Pi.single k (mfderiv 𝓘(ℂ) 𝓘(ℂ) e (P t k) (τ t k) : ℂ) : Fin d → ℂ) :=
      key fun j => (show ℂ →L[ℂ] ℂ from mfderiv 𝓘(ℂ) 𝓘(ℂ) e (P t j))
    rw [hext, ← h1, ← hsingle, ← mfderiv_mapPoints_mk he hes hP]
    exact (mfderiv_mapPoints_symm_mfderiv he hes hm _).symm

omit hu hv [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- A corner angle at a tuple is one at its image. -/
theorem isCornerAngle_mapped (ha : ∀ k, a k ⊆ e.source) (ha' : ∀ k, MapsTo e (a k) (a' k))
    (hb' : ∀ k, MapsTo e (b k) (b' k)) {Θ : ℝ} (h : IsCornerAngle mk a b x Θ) :
    IsCornerAngle mk a' b' (mapPoints d e x) Θ := by
  obtain ⟨p, ta, tb, hp, hk, hΘ⟩ := h
  choose α hα hmul _ using fun k => mfderiv_eq_mul he hes (ha k (hk k).1)
  refine ⟨e ∘ p, fun k => α k * ta k, fun k => α k * tb k,
    (map_mk e p).symm.trans (congrArg _ hp), fun k => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hk k
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (p k) :=
      (he.contMDiffAt (e.open_source.mem_nhds (ha k h1))).mdifferentiableAt (by simp)
    simp only [← hmul]
    refine ⟨ha' k h1, isTangentVector_image (ha' k) hmd h2, ?_,
      isTangentVector_image (fun q hq => ?_) hmd h4, ?_⟩
    · exact fun h0 => mul_ne_zero (hα k) h3 ((hmul k (ta k)).symm.trans h0)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨j, hb' j hj⟩
    · exact fun h0 => mul_ne_zero (hα k) h5 ((hmul k (tb k)).symm.trans h0)
  · rw [hΘ]
    exact Finset.sum_congr rfl fun k _ => (lineAngle_mul_left (hα k) _ _).symm

/-- **The image of a disc has the index of the disc.** -/
theorem hasMaslovIndex_mapped (ha : ∀ k, a k ⊆ e.source) (hb : ∀ k, b k ⊆ e.source)
    (ha' : ∀ k, MapsTo e (a k) (a' k)) (hb' : ∀ k, MapsTo e (b k) (b' k)) {μ : ℤ}
    (h : HasMaslovIndex mk a b x y u μ) :
    HasMaslovIndex mk a' b' (mapPoints d e x) (mapPoints d e y) v μ := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hx, hy, hμ⟩ := h
  exact ⟨_, ϑα, ϑβ, Θx, Θy, isTrivialization_mapped he hes hu hv hΨ,
    isBoundaryAngle_mapped he hes hv ha ha' hα, isBoundaryAngle_mapped he hes hv hb hb' hβ,
    isCornerAngle_mapped he hes ha ha' hb' hx, isCornerAngle_mapped he hes ha ha' hb' hy, hμ⟩

/-- **The class of the image has the indices of the class of the disc**, for crossing families of
curves. -/
theorem hasClassMaslovIndex_mapped_iff {α β : Fin d → Circle → S}
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β) {α' β' : Fin d → Circle → S'}
    (hα' : CurveFamily.IsCurveFamily α') (hβ' : CurveFamily.IsCurveFamily β')
    (hαβ' : CurveFamily.Crosses α' β')
    (ha : ∀ k, range (α k) ⊆ e.source) (hb : ∀ k, range (β k) ⊆ e.source)
    (ha' : ∀ k, MapsTo e (range (α k)) (range (α' k)))
    (hb' : ∀ k, MapsTo e (range (β k)) (range (β' k)))
    (hw : IsWhitneyDisk (torus fun k => range (α k)) (torus fun k => range (β k)) x y u)
    (hw' : IsWhitneyDisk (torus fun k => range (α' k)) (torus fun k => range (β' k))
      (mapPoints d e x) (mapPoints d e y) v) (μ : ℤ) :
    HasClassMaslovIndex mk (fun k => range (α' k)) (fun k => range (β' k))
        (Quot.mk _ ⟨v, hw'⟩ : WhitneyClass (torus fun k => range (α' k))
          (torus fun k => range (β' k)) (mapPoints d e x) (mapPoints d e y)) μ ↔
      HasClassMaslovIndex mk (fun k => range (α k)) (fun k => range (β k))
        (Quot.mk _ ⟨u, hw⟩ : WhitneyClass (torus fun k => range (α k))
          (torus fun k => range (β k)) x y) μ := by
  obtain ⟨ν, hν, -⟩ := ClassMaslov.exists_maslovIndex_family contMDiff_mk mk_eq_mk_iff
    (fun p hp => bijective_mfderiv_mk hp) hα hβ (ContinuousMap.HomotopicWith.refl u hw)
  have hν' := hasMaslovIndex_mapped he hes hu hv ha hb ha' hb' hν
  have hold := DiagramClasses.existsUnique_hasClassMaslovIndex hα hβ hαβ
    (Quot.mk _ ⟨u, hw⟩ : WhitneyClass (torus fun k => range (α k))
      (torus fun k => range (β k)) x y)
  have hnew := DiagramClasses.existsUnique_hasClassMaslovIndex hα' hβ' hαβ'
    (Quot.mk _ ⟨v, hw'⟩ : WhitneyClass (torus fun k => range (α' k))
      (torus fun k => range (β' k)) (mapPoints d e x) (mapPoints d e y))
  constructor
  · intro hμ
    rw [hnew.unique hμ ⟨_, hw', rfl, hν'⟩]
    exact ⟨u, hw, rfl, hν⟩
  · intro hμ
    rw [hold.unique hμ ⟨u, hw, rfl, hν⟩]
    exact ⟨_, hw', rfl, hν'⟩

end FloerAnalysis.OneHandle

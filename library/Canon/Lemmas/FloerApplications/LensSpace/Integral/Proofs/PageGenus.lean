/-
Lemmas only: the arcs that cut a page of an open book with one binding circle in the sphere.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.ArcBasis
import Canon.Lemmas.FloerApplications.KnotFibred.CircleMap
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.FibreGenus
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling

/-!
# The genus of a page

A page of an open book of the three-sphere with a knot as binding is a fibre surface of the knot,
so it has the genus of the knot and is cut into a disc along twice as many arcs.

## Main results

* `FarFloer.LensSpace.exists_im_conj_mul_mvfderiv_ne_zero`: a map into the unit circle with
  non-zero differential has regular angle.
* `FarFloer.LensSpace.isFibreSurface_page`: the page with the knot is a fibre surface.
* `FarFloer.LensSpace.exists_arcBasis_genus`: the basis of `2 g` arcs.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarFloer.LensSpace

/-- A map to the plane of modulus one with non-zero differential has regular angle. -/
theorem exists_im_conj_mul_mvfderiv_ne_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {P : M → ℂ} {x : M}
    (hP : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) P x) (h1 : ∀ᶠ y in 𝓝 x, ‖P y‖ = 1)
    (hd : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) P x ≠ 0) :
    ∃ v : TangentSpace (𝓡 3) x, (conj (P x) * mvfderiv (𝓡 3) P x v).im ≠ 0 := by
  by_contra! him
  refine hd (ContinuousLinearMap.ext fun v => ?_)
  have hn := (hasStrictFDerivAt_norm_sq (P x)).hasFDerivAt
  have hc : (fun u : ℂ => ‖u‖ ^ 2) ∘ P =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [h1] with y hy
    simp [hy]
  have h := mfderiv_comp x hn.differentiableAt.mdifferentiableAt hP
  rw [hc.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, hn.fderiv] at h
  have hre : (conj (P x) * mvfderiv (𝓡 3) P x v).re = 0 := by
    have hv : (0 : ℝ) = (2 • innerSL ℝ (P x)) (mvfderiv (𝓡 3) P x v) :=
      congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L v) h
    simp only [smul_apply, innerSL_apply_apply, Complex.inner] at hv
    simp only [nsmul_eq_mul, Nat.cast_ofNat, Complex.mul_re, Complex.conj_re,
      Complex.conj_im] at hv ⊢
    linarith
  have h0 : conj (P x) * mvfderiv (𝓡 3) P x v = 0 := Complex.ext hre (him v)
  have hx : conj (P x) ≠ 0 := by
    rw [ne_eq, map_eq_zero, ← norm_eq_zero, h1.self_of_nhds]
    norm_num
  exact (mul_eq_zero.1 h0).resolve_left hx

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}

/-- **A page is a fibre surface.**  The closed page of angle `π` of an open book of the sphere with
binding `K` is a fibre surface of `K` once it is a surface with one boundary circle. -/
theorem isFibreSurface_page
    (hsm : ∀ x ∉ ⋃ i, range (K i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → θ (T i (t, w)) = w / (‖w‖ : ℂ)) {g : ℕ}
    (hg : Surface.IsOfType ↥((⋃ i, range (K i)) ∪ {q | θ q = -1}) g 1 0) :
    Knot.IsFibreSurface K ((⋃ i, range (K i)) ∪ {q | θ q = -1}) := by
  set σ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun q => T 0 (Complex.arg (q.1 : ℂ), -q.2) with hσ
  have hd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ σ := fun q =>
    (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph q.1).prodMap
      ((LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
        q.2)).comp _ _ (SeibergWitten.TorsionSide.isLocalDiffeomorph_apply_arg T 0 _)
  have hinj : Function.Injective σ := fun p q he => by
    obtain ⟨-, hw, m, hm⟩ := T.injective he
    refine Prod.ext ?_ (neg_injective hw)
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  have he : IsOpenEmbedding σ := .of_continuous_injective_isOpenMap hd.contMDiff.continuous hinj
    hd.isLocalHomeomorph.isOpenMap
  have hcore : range (fun z : Circle => σ (z, 0)) = ⋃ i, range (K i) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact mem_iUnion.2 ⟨0, Complex.arg (z : ℂ), by rw [← T.core]; simp [hσ]⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      obtain rfl := Subsingleton.elim i 0
      refine ⟨Circle.exp t, ?_⟩
      rw [← T.core]
      simp only [hσ, neg_zero]
      exact T.apply_arg_exp _ _ _
  have hset : {q | θ q = -1} = {q | (fun y => -θ y) q = 1} := by
    ext q
    simp only [mem_ofPred_eq]
    rw [neg_eq_iff_eq_neg]
  rw [hset] at hg ⊢
  refine FibredDetection.isFibreSurface_of_circleMap (P := fun y => -θ y) he hd hcore one_pos
    (fun x hx => (hsm x hx).1.neg) (fun x hx => by rw [norm_neg]; exact (hsm x hx).2.1)
    (fun x hx => exists_im_conj_mul_mvfderiv_ne_zero
      ((hsm x hx).1.neg.mdifferentiableAt (by simp)) ?_ ?_)
    (fun z w hw _ => ?_) hg
  · filter_upwards [K.isClosed_carrier.isOpen_compl.mem_nhds hx] with y hy
    rw [norm_neg]
    exact (hsm y hy).2.1
  · intro h0
    exact (hsm x hx).2.2 (neg_eq_zero.1 ((mfderiv_neg (f := θ) (x := x)).symm.trans h0))
  · show -θ (T 0 (_, -w)) = _
    rw [hπ 0 _ _ (neg_ne_zero.2 hw), norm_neg, neg_div, neg_neg]

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **A basis of `2 g` arcs.**  The closed page of angle `π` of an open book of the sphere with
binding a knot of genus `g` is cut into a disc along `2 g` arcs, the middle lines of straight
strips. -/
theorem exists_arcBasis_genus
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (K i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → θ (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ (F : Fin (2 * Knot.genus K) → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (δ : ℝ)
      (Q : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (a : Fin (2 * Knot.genus K) × Bool → ℝ → ℂ),
      Contact.IsStripSystem θ T δ F ∧
        Contact.IsPageCut (⋃ i, range (K i)) θ Q a (fun i σ => F i ((σ + 1) / 2, 0)) := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  obtain ⟨d, F, δ, Q, a, hF, hQ, g, hd, hg⟩ := Contact.exists_arcBasis one_pos hT hsm hπ
  obtain rfl : g = Knot.genus K :=
    (FibredDetection.genus_eq_of_isFibreSurface (isFibreSurface_page hsm hπ hg) hg).symm
  obtain rfl : d = 2 * Knot.genus K := by omega
  exact ⟨F, δ, Q, a, hF, hQ⟩

end FarFloer.LensSpace

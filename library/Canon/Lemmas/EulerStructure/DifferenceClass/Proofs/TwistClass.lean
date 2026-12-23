/-
A twist of a vector field along a knot adds the knot to the class of the field.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.Classification
import Canon.Lemmas.EulerStructure.DifferenceClass.TubeCap

/-!
# The class of a twisted vector field

In an oriented three-manifold the cochains of a vector field and of the field twisted along a knot
agree off the solid torus and differ by one on a meridian disc.  So the cap products with the
fundamental cycle differ by the knot.

## Main results

* `SpinorCocycle.capChain_sub_sub_mem_of_isTwist`: a twist adds the knot.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology SingularSimplex PoleDegree
  Module FloerAnalysis.SpinClass SmoothEulerStructure FurtherTheory.IsEulerChernClass
open scoped Real Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace SpinorCocycle

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {V : ℝ × ℂ → M} {u v : ∀ x : M, TangentSpace (𝓡 3) x}

section OppositeDiscs

variable (hV : IsSolidTorus (𝓡 3) V)

include hV

/-- The opposite discs give a solid torus, too. -/
theorem isSolidTorus_conj : IsSolidTorus (𝓡 3) fun p : ℝ × ℂ => V (p.1, conj p.2) := by
  let E : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) :=
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE).toDiffeomorph
  refine ⟨fun p => (E.isLocalDiffeomorph p).comp _ _ (hV.1 _), fun p q => (hV.2 _ _).trans ?_⟩
  rw [(starRingEnd ℂ).injective.eq_iff]

/-- The differential of the coordinates with the opposite discs. -/
theorem mfderiv_conj (p v : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p : ℝ × ℂ => V (p.1, conj p.2)) p v :
      EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) V (p.1, conj p.2) (v.1, conj v.2) := by
  let L : ℝ × ℂ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap Complex.conjCLE
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun p : ℝ × ℂ => (p.1, conj p.2)) p L :=
    L.hasFDerivAt.hasMFDerivAt
  have h := ((hV.contMDiff (p.1, conj p.2)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p hd
  exact congrArg (fun A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v) h.mfderiv

end OppositeDiscs

/-- A twist is one in the coordinates with the opposite discs. -/
theorem isTwist_conj (h : IsTwist V u v) : IsTwist (fun p : ℝ × ℂ => V (p.1, conj p.2)) u v := by
  refine ⟨isSolidTorus_conj h.1, fun θ w hw => ?_, fun x hx => h.2.2 x fun p hp => ?_⟩
  · obtain ⟨h1, h2⟩ := h.2.1 θ (conj w) (by simpa using hw)
    refine ⟨h1.trans (Eq.trans ?_ (mfderiv_conj h.1 (θ, w) _).symm),
      h2.trans (Eq.trans ?_ (mfderiv_conj h.1 (θ, w) _).symm)⟩
    · simp
    · rw [map_mul, Complex.conj_ofReal, RCLike.norm_conj]
  · simpa using hx (p.1, conj p.2) (by simpa using hp)

variable [IsManifold (𝓡 3) ∞ M]

section Frame

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hV : IsSolidTorus (𝓡 3) V)

include hV

/-- The differential of the coordinates is continuous. -/
theorem continuous_tubeFrame (v : ℝ × ℂ) : Continuous fun p => tubeFrame he V p v := by
  have h : Continuous fun p : ℝ × ℂ => tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) V ⟨p, v⟩ :=
    (hV.contMDiff.continuous_tangentMap (by simp)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
        (f := fun p : ℝ × ℂ => (p, v)) (by fun_prop))
  exact ((continuous_frameCoord_totalSpace he).comp h).congr fun p => rfl

/-- The determinant of the coordinates has no zeros. -/
theorem det₃_tubeFrame_ne_zero (p : ℝ × ℂ) : det₃ (tubeFrame he V p (1, 0))
    (tubeFrame he V p (0, 1)) (tubeFrame he V p (0, Complex.I)) ≠ 0 := by
  have hs := LinearMap.injective_iff_surjective.1 (tubeFrame_injective he hV p)
  obtain ⟨u, hu⟩ := hs (1, 0)
  obtain ⟨v, hv⟩ := hs (0, 1)
  obtain ⟨w, hw⟩ := hs (0, Complex.I)
  have h := det₃_map (tubeFrame he V p) u v w
  rw [hu, hv, hw] at h
  exact right_ne_zero_of_mul (h.symm.trans_ne (by simp [det₃]))

/-- The coordinates are positive everywhere if they are at one point. -/
theorem det₃_tubeFrame_pos {q : ℝ × ℂ} (hq : 0 < det₃ (tubeFrame he V q (1, 0))
    (tubeFrame he V q (0, 1)) (tubeFrame he V q (0, Complex.I))) (p : ℝ × ℂ) :
    0 < det₃ (tubeFrame he V p (1, 0)) (tubeFrame he V p (0, 1))
      (tubeFrame he V p (0, Complex.I)) := by
  have hd : ∀ f g h : ℝ × ℂ → ℝ × ℂ, Continuous f → Continuous g → Continuous h →
      Continuous fun p => det₃ (f p) (g p) (h p) := fun f g h hf hg hh => by
    unfold det₃
    fun_prop
  have hc := hd _ _ _ (continuous_tubeFrame he hV (1, 0)) (continuous_tubeFrame he hV (0, 1))
    (continuous_tubeFrame he hV (0, Complex.I))
  by_contra h
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨p, not_lt.1 h⟩ ⟨q, hq.le⟩
  exact det₃_tubeFrame_ne_zero he hV r hr

omit hV in
/-- The cochains of a field and of its twist differ by one on a positive meridian disc. -/
theorem cochain_sub_meridianTriangle (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) (h : IsTwist V u v)
    (hp : 0 < det₃ (tubeFrame he V (π, 0) (1, 0)) (tubeFrame he V (π, 0) (0, 1))
      (tubeFrame he V (π, 0) (0, Complex.I))) :
    (cochain (fieldMap he v hv) - cochain (fieldMap he u hu))
      (meridianTriangle ⟨V, h.1.continuous⟩) = 1 := by
  let ι : C(ℂ, M) := ⟨fun z => V (0, z), h.1.continuous.comp (by fun_prop)⟩
  have hc : ∀ G : C(M, ℝ × ℂ), cochain G (meridianTriangle ⟨V, h.1.continuous⟩) =
      cochain (G.comp ι) discTriangle := fun G => by
    rw [← singularCochainMap_cochain, singularCochainMap_apply]
    rfl
  rw [Pi.sub_apply, hc, hc]
  refine cochain_sub_discTriangle (A := fun w => tubeFrame he V (0, w))
    (fun v => ((continuous_tubeFrame he h.1 v).comp (by fun_prop)).continuousOn)
    (fun w => tubeFrame_injective he h.1 (0, w)) (fun w _ => det₃_tubeFrame_pos he h.1 hp (0, w))
    (fun z => fieldMap_ne_zero he hu _) (fun z => fieldMap_ne_zero he hv _) (fun z hz => ?_)
    (fun z hz => ?_) fun z hz => ?_
  · exact congrArg (frameCoord he (V (0, z))) (h.2.1 0 z (mem_closedBall_zero_iff.1 hz)).1
  · exact congrArg (frameCoord he (V (0, z))) (h.2.1 0 z (mem_closedBall_zero_iff.1 hz)).2
  · refine congrArg (frameCoord he (V (0, z))) ?_
    rcases hz.eq_or_lt with hz | hz
    · refine (h.2.1 0 z hz.ge).1.trans (Eq.trans ?_ (h.2.1 0 z hz.ge).2.symm)
      simp [← hz]
    · refine (h.2.2 _ fun p hp hpz => ?_).symm
      rw [((h.1.2 _ _).1 hpz).1] at hp
      exact hz.not_ge hp

end Frame

/-- **A twist adds the knot.**  The cap products of the fundamental cycle with the cochains of a
field and of the field twisted along a knot differ by the knot. -/
theorem capChain_sub_sub_mem_of_isTwist [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (F : InstantonFloer.Closed.OrientedFrame o) {μ : singularChain M 3}
    (hμ : Manifold.IsFundamentalCycle o μ) (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) (h : IsTwist V u v) :
    capChain 1 2 3 (cochain (fieldMap F.isFrame v hv)) μ -
        capChain 1 2 3 (cochain (fieldMap F.isFrame u hu)) μ -
          Finsupp.single (tubeLoop ⟨V, h.1.continuous⟩ 0) 1 ∈
      LinearMap.range (singularChainBoundary M 2) := by
  wlog hp : 0 < det₃ (tubeFrame F.isFrame V (π, 0) (1, 0)) (tubeFrame F.isFrame V (π, 0) (0, 1))
    (tubeFrame F.isFrame V (π, 0) (0, Complex.I)) generalizing V
  · have hA : ∀ w : ℝ × ℂ, tubeFrame F.isFrame (fun p : ℝ × ℂ => V (p.1, conj p.2)) (π, 0) w =
        tubeFrame F.isFrame V (π, 0) (w.1, conj w.2) := fun w => by
      refine (congrArg (frameCoord F.isFrame (V (π, conj 0))) (mfderiv_conj h.1 (π, 0) w)).trans ?_
      show tubeFrame F.isFrame V (π, conj 0) _ = _
      rw [map_zero]
    have h1 := this (isTwist_conj h) (by
      have h2 := (not_lt.1 hp).lt_of_ne (det₃_tubeFrame_ne_zero F.isFrame h.1 (π, 0))
      have h3 : ((0, -Complex.I) : ℝ × ℂ) = -(0, Complex.I) := by simp
      rw [hA, hA, hA, map_zero, map_one, Complex.conj_I, h3, map_neg]
      simp only [det₃, Prod.fst_neg, Prod.snd_neg, Complex.neg_re, Complex.neg_im] at h2 ⊢
      linarith)
    have h4 : tubeLoop ⟨_, (isTwist_conj h).1.continuous⟩ 0 = tubeLoop ⟨V, h.1.continuous⟩ 0 :=
      congrArg ofMap (ContinuousMap.ext fun t => by
        show V (2 * π * t 1, conj 0) = V (2 * π * t 1, 0)
        rw [map_zero])
    rwa [h4] at h1
  have h1 := cochain_sub_meridianTriangle F.isFrame hu hv h hp
  have h2 := capChain_sub_tubeLoop_mem F h.1 hp hμ
    (α := cochain (fieldMap F.isFrame v hv) - cochain (fieldMap F.isFrame u hu))
    (by rw [map_sub, singularCoboundary_cochain_fieldMap, singularCoboundary_cochain_fieldMap,
      sub_self]) fun τ hτ => sub_eq_zero.2 (cochain_congr fun t =>
        congrArg (frameCoord F.isFrame _) (h.2.2 _ fun p hp hpt => hτ t ⟨p, ⟨mem_univ _,
          mem_closedBall_zero_iff.2 hp⟩, hpt⟩))
  rwa [h1, capChain_sub_left] at h2

end SpinorCocycle

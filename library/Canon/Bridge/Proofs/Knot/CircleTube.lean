import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Knot.Framing
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Manifold3.OrientedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Manifold.Casson.ReciprocalSurgery

/-!
# Tubes of period `2π` as tubes on the circle

A component `T i : ℝ × ℂ → M` of a `Knot.Tube` is `2π`-periodic, so it is a map of `Circle × ℂ`,
`Knot.Tube.circleTube T i`. It is a smooth open embedding; when `T` preserves orientation it is a
`Canon.IsOrientedTube` around the component, and its longitude is null-homologous exactly when the
parallel of `T` has trivial class, so zero-framed tubes give `Canon.IsSeifertFramedTube`s.
-/

noncomputable section

open Module Set Topology
open scoped Manifold ContDiff

namespace Knot

/-- The exponential map of the circle is a local diffeomorphism at every angle, by the inverse
function theorem. -/
theorem isLocalDiffeomorphAt_circleExp (t : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp t := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := Fact.mk Complex.finrank_real_complex
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => contMDiff_circleExp.contMDiffAt) ?_
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
      contMDiff_coe_sphere (E := ℂ)
    have hc := mfderiv_comp t ((hcoe (Circle.exp t)).mdifferentiableAt (by simp))
      ((contMDiff_circleExp (m := ∞)).mdifferentiableAt (x := t) (by simp))
    have hd : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
        (Complex.exp (t * Complex.I) * (1 * Complex.I)) t :=
      (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp t)
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => Complex.exp (s * Complex.I)) t v = 0 :=
      (DFunLike.congr_fun hc v).trans ((congrArg A hv).trans A.map_zero)
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h1
    let w : ℝ := v
    have h2 : w • (Complex.exp (t * Complex.I) * (1 * Complex.I)) = 0 := h1
    exact (smul_eq_zero.1 h2).resolve_right
      (mul_ne_zero (Complex.exp_ne_zero _) (by simp))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t).toLinearMap)
    (show finrank ℝ ℝ = finrank ℝ (EuclideanSpace ℝ (Fin 1)) by simp)).1 hinj⟩

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The `i`-th component of a tube, read on `S¹ × ℂ`. -/
def circleTube (T : Tube L) (i : Fin n) (p : Circle × ℂ) : M :=
  T i (Complex.arg (p.1 : ℂ), p.2)

/-- The circle form of a tube at an angle is the tube at that angle. -/
@[simp] theorem circleTube_exp (T : Tube L) (i : Fin n) (t : ℝ) (w : ℂ) :
    T.circleTube i (Circle.exp t, w) = T i (t, w) :=
  T.apply_arg_exp i t w

/-- The circle form of a tube followed by the covering of the circle is the tube. -/
theorem circleTube_comp_exp (T : Tube L) (i : Fin n) :
    T.circleTube i ∘ Prod.map Circle.exp id = T i :=
  funext fun p => T.circleTube_exp i p.1 p.2

/-- The core circle of the circle form is the component of the link. -/
theorem range_circleTube_core (T : Tube L) (i : Fin n) :
    range (fun z : Circle => T.circleTube i (z, 0)) = range (L i) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨Complex.arg (z : ℂ), (T.core i _).symm⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨Circle.exp t, by simp [T.core]⟩

/-- The circle form of a tube is injective. -/
theorem injective_circleTube (T : Tube L) (i : Fin n) : Function.Injective (T.circleTube i) := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ h
  obtain ⟨-, h2, m, hm⟩ := T.injective h
  refine Prod.ext ?_ h2
  change z = z'
  rw [← Circle.exp_arg z, ← Circle.exp_arg z']
  exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩

/-- The circle forms of different components have disjoint images. -/
theorem disjoint_range_circleTube (T : Tube L) {i k : Fin n} (h : i ≠ k) :
    Disjoint (range (T.circleTube i)) (range (T.circleTube k)) :=
  disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ => h (T.injective (hp.trans hq.symm)).1

section Smooth

variable [IsManifold (𝓡 3) ∞ M]

/-- The circle form of a tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circleTube (T : Tube L) (i : Fin n) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T.circleTube i) := by
  rintro ⟨z, w⟩
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
  have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (Prod.map Circle.exp id) (t, w) :=
    (isLocalDiffeomorphAt_circleExp t).prodMap
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph w)
  have hinj := T.mfderiv_injective i (t, w)
  have hfin : finrank ℝ (ℝ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Manifold3.finrank_real_prod_complex, finrank_euclideanSpace_fin]
  have hT : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) (t, w) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => (T.contMDiff i).contMDiffAt)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, w)).toLinearMap) hfin).1 hinj⟩
  have h := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := T.circleTube i) hj hT
    (Filter.Eventually.of_forall fun u : ℝ × ℂ => T.circleTube_exp i u.1 u.2)
  exact h

/-- The circle form of a tube is an open embedding. -/
theorem isOpenEmbedding_circleTube (T : Tube L) (i : Fin n) :
    IsOpenEmbedding (T.circleTube i) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (T.isLocalDiffeomorph_circleTube i).contMDiff.continuous (T.injective_circleTube i)
    (T.isLocalDiffeomorph_circleTube i).isLocalHomeomorph.isOpenMap

/-- The coordinates `(u₀, u₁ + i u₂)` on `ℝ³`. -/
def realComplexCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (EuclideanSpace.proj 0).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
      ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))))

/-- The coordinates on `ℝ³` in components. -/
theorem realComplexCoord_apply (v : EuclideanSpace ℝ (Fin 3)) :
    realComplexCoord v = (v 0, (⟨v 1, v 2⟩ : ℂ)) := by
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [realComplexCoord]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The circle form in the coordinates of `ℝ³` is the tube in those coordinates. -/
theorem circleTube_comp_solidTorusCoord (T : Tube L) (i : Fin n) :
    T.circleTube i ∘ Canon.solidTorusCoord = T i ∘ realComplexCoord := by
  funext v
  refine (T.circleTube_exp i _ _).trans ?_
  have : (⟨v 1, v 2⟩ : ℂ) = (realComplexCoord v).2 := by
    apply Complex.ext <;> simp [realComplexCoord]
  rw [this]
  rfl

/-- An orientation preserving tube gives, on each component, an oriented tube on the circle. -/
theorem isOrientedTube_circleTube (T : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (i : Fin n) :
    Canon.IsOrientedTube o.toOther (range (L i)) (T.circleTube i) where
  isOpenEmbedding := T.isOpenEmbedding_circleTube i
  isLocalDiffeomorph := T.isLocalDiffeomorph_circleTube i
  range_core := T.range_circleTube_core i
  orientation v := by
    refine ⟨finrank_euclideanSpace_fin, ?_⟩
    rw [show T.circleTube i (Canon.solidTorusCoord v) = T i (realComplexCoord v) from
      congrFun (T.circleTube_comp_solidTorusCoord i) v, T.circleTube_comp_solidTorusCoord i]
    have hpres := ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).preservesAt_iff_other o (T i) (realComplexCoord v)).1
        (hT i _)
    obtain ⟨h, hfr⟩ := hpres
    have hstd : Canon.IsPositiveFrame Manifold3.stdOrientationRealComplex
        (Manifold3.realComplexBasis.reindex
          (finCongr Manifold3.finrank_real_prod_complex.symm)) := by
      rw [Manifold3.stdOrientationRealComplex_eq]
      exact Canon.isPositiveFrame_orientation_self _
    have hd : mfderiv (𝓡 3) (𝓡 3) (T i ∘ realComplexCoord) v =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (realComplexCoord v)).comp
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) realComplexCoord v) :=
      mfderiv_comp v ((T.contMDiff_self i).mdifferentiableAt (by simp))
        (realComplexCoord.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)
    have hk := (hfr _).1 hstd
    refine (congrArg (Canon.IsPositiveFrame (o.toFun (T i (realComplexCoord v))))
      (funext fun k => ?_)).mpr hk
    change mfderiv (𝓡 3) (𝓡 3) (T i ∘ realComplexCoord) v _ = _
    rw [hd, mfderiv_eq_fderiv, realComplexCoord.fderiv]
    refine congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (realComplexCoord v)) ?_
    simp only [Basis.reindex_apply, finCongr_symm, finCongr_apply, Fin.cast_cast]
    generalize Fin.cast _ k = j
    refine (realComplexCoord_apply _).trans ?_
    fin_cases j <;>
      simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
        Manifold3.realComplexBasis_two, Complex.ext_iff]

end Smooth

end Tube

/-- Loops with the same points, at base points that are then equal, have trivial homology class
together. -/
theorem abelianization_fromPath_eq_one_congr {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x x) (δ : Path y y) (h : ∀ s, γ s = δ s) :
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 1 ↔
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) = 1 := by
  obtain rfl : x = y := by simpa using h 0
  obtain rfl : γ = δ := Path.ext (funext h)
  rfl

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The longitude of the circle form is null-homologous exactly when the parallel of the tube has
trivial class. -/
theorem isNullHomologousCurve_longitude_iff (T : Tube L) {o : Canon.ManifoldOrientation (𝓡 3) M}
    {i : Fin n} (hτ : Canon.IsOrientedTube o (range (L i)) (T.circleTube i)) :
    Canon.IsNullHomologousCurve hτ.longitude ↔ T.parallelHomology i = 1 := by
  refine Iff.trans (b := Abelianization.of (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (Canon.circlePath.map hτ.longitude.continuous))) = 1) ?_ ?_
  · exact Iff.rfl
  · exact abelianization_fromPath_eq_one_congr _ (T.parallelLoop i) fun s =>
      Subtype.ext (T.circleTube_exp i _ _)

/-- A zero-framed orientation preserving tube gives Seifert-framed tubes on the circle. -/
theorem isSeifertFramedTube_circleTube (T : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (h0 : T.IsZeroFramed) (i : Fin n) :
    Canon.IsSeifertFramedTube o.toOther (range (L i)) (T.circleTube i) :=
  ⟨T.isOrientedTube_circleTube hT i, (T.isNullHomologousCurve_longitude_iff _).2 (h0 i)⟩

/-- An orientation preserving tube is zero-framed exactly when its circle forms are Seifert
framed. -/
theorem isZeroFramed_iff_isSeifertFramedTube (T : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) :
    T.IsZeroFramed ↔
      ∀ i, Canon.IsSeifertFramedTube o.toOther (range (L i)) (T.circleTube i) :=
  ⟨T.isSeifertFramedTube_circleTube hT, fun h i =>
    (T.isNullHomologousCurve_longitude_iff (h i).1).1 (h i).2⟩

end Tube

end Knot

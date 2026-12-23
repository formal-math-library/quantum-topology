/-
Finitely many forms with small support for the jets of fields along a holomorphic curve.
-/
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.EndoFields
import Canon.Lemmas.BareCurves.Linear.JetForms
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Finitely many forms for all jets along a curve

Let `u` be a holomorphic curve with boundary on a totally real threefold, for almost complex
structures that may differ on the sheets of the curve.  There are finitely many forms with support
in a given open set such that the fields along `u` for which the linearised equation is in their
span take all values and first derivatives that the equation allows at given points, for all tuples
of points in a compact set.

The tangent spaces of the target along `u` are a summand of a trivial bundle, so that the statement
follows from the one for functions.  The curve need not be immersed.

## Main results

* `BareCurves.isComplexField_sheets`: the complex structures along the curve.
* `BareCurves.exists_potential_sheets`: the linearised equation on functions.
* `BareCurves.exists_sheetForms_jet`: the forms.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {i : M → X} {u : S → X} {w : S → E}

/-- Where two fields along a curve have the same value, and the linearised equation too, their
derivatives agree if they do along one vector. -/
theorem alongDeriv_eq_of_linearisedEquation_eq {J : EndoField E X} {w' : S → E} {p : S}
    (hJ : IsAlmostComplexStructure J) (h : w p = w' p)
    (h1 : alongDeriv u w p (EuclideanSpace.single 1 1) =
      alongDeriv u w' p (EuclideanSpace.single 1 1))
    (h2 : linearisedEquation J u w p = linearisedEquation J u w' p) :
    alongDeriv u w p = alongDeriv u w' p := by
  have h3 := congrArg
    (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => T (EuclideanSpace.single 1 1)) h2
  simp only [linearisedEquation, add_apply, ContinuousLinearMap.comp_apply, h, h1,
    add_left_inj, add_right_inj] at h3
  have h4 := congrArg (structureAt J (u p)) h3
  rw [structureAt_structureAt hJ, structureAt_structureAt hJ, neg_inj] at h4
  ext v
  have h5 : v = v 1 • EuclideanSpace.single 1 (1 : ℝ) +
      v 0 • turn (EuclideanSpace.single 1 (1 : ℝ)) := by
    ext k
    fin_cases k <;> simp [turn]
  rw [h5]
  simp only [map_add, map_smul, h1, h4]

/-- The linearised equation depends on the structure near the point only. -/
theorem linearisedEquation_congr_structure {J J' : EndoField E X} {p : S}
    (h : ∀ᶠ x in 𝓝 (u p), J x = J' x) :
    linearisedEquation J u w p = linearisedEquation J' u w p := by
  have h1 : structureAt J (u p) = structureAt J' (u p) := h.self_of_nhds
  rw [linearisedEquation, linearisedEquation, fderiv_structureInChart_congr h, h1]

variable {J : S → EndoField E X} (hJ : ∀ p, IsAlmostComplexStructure (J p))
  (hJ' : ∀ p, ∀ᶠ q in 𝓝 (p, u p), J q.1 q.2 = J p q.2) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
include hJ' hu in
private theorem eventually_eq (p₀ : S) :
    ∀ᶠ p in 𝓝 p₀, ∀ᶠ x in 𝓝 (u p), J p x = J p₀ x := by
  have h1 : ContinuousAt (fun p => (p, u p)) p₀ := continuousAt_id.prodMk hu.continuous.continuousAt
  filter_upwards [h1.eventually (hJ' p₀).eventually_nhds] with p hp
  exact (Continuous.prodMk_right p).continuousAt.eventually hp

include hJ hJ' hu

/-- The structures of the sheets carry smooth fields to smooth fields. -/
theorem isSmoothAlong_sheets (hw : IsSmoothAlong u w) :
    IsSmoothAlong u fun p => structureAt (J p) (u p) (w p) := fun p₀ => by
  refine (((hJ p₀).contMDiff.comp hu).clm_bundle_apply hw p₀).congr_of_eventuallyEq ?_
  filter_upwards [eventually_eq hJ' hu p₀] with p hp
  exact congrArg (fun T : E →L[ℝ] E => (⟨u p, T (w p)⟩ : TangentBundle 𝓘(ℝ, E) X)) hp.self_of_nhds

variable [BorderedRiemannSurface S]
  (hh : ∀ p v, curveDeriv u p (turn v) = structureAt (J p) (u p) (curveDeriv u p v))

include hh

/-- For the structures of the sheets the linearised equation along a smooth field is smooth. -/
theorem contMDiff_linearisedEquation_sheets (hw : IsSmoothAlong u w) :
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ fun v : TangentBundle (𝓡∂ 2) S =>
      (⟨u v.1, linearisedEquation (J v.1) u w v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X) := fun v => by
  have h1 := eventually_eq hJ' hu v.1
  refine (contMDiffAt_linearisedEquation (hJ v.1) hw (v := v) ?_).congr_of_eventuallyEq ?_
  · filter_upwards [h1] with p hp b
    exact (hh p b).trans (congrArg (fun T : E →L[ℝ] E => T (curveDeriv u p b)) hp.self_of_nhds)
  · filter_upwards [(FiberBundle.continuous_proj _ _).continuousAt.eventually h1] with b hb
    exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] E =>
      (⟨u b.1, T b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (linearisedEquation_congr_structure hb)

variable [FiniteDimensional ℝ E] {n : ℕ} {a : S → E →L[ℝ] (Fin n → ℂ)}
  {b : S → (Fin n → ℂ) →L[ℝ] E}
  (ha : ∀ w, IsSmoothAlong u w → ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => a p (w p))
  (hb : ∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → IsSmoothAlong u fun p => b p (z p))
  (hab : ∀ p e, b p (a p e) = e)
  (haJ : ∀ p e, a p (structureAt (J p) (u p) e) = Complex.I • a p e)
  (hbJ : ∀ p z, b p (Complex.I • z) = structureAt (J p) (u p) (b p z))

include ha hb hab haJ hbJ

/-- The linearised equation as an equation for functions. -/
theorem exists_potential_sheets :
    ∃ A : potentials S n, ∀ z, ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z → ∀ p v,
      b p (dbar z p v + A.1 p (z p) v) =
        linearisedEquation (J p) u (fun q => b q (z q)) p v := by
  have hD (c : Fin n → ℂ) : IsSmoothAlong u fun p => b p c := hb _ contMDiff_const
  let L (p : S) := (isLinearMap_linearisedEquation (J := J p) hD p).mk'
  let A (p : S) : (Fin n → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    { toFun c := (a p).comp (L p c)
      map_add' c c' := by rw [map_add, ContinuousLinearMap.comp_add]
      map_smul' r c := by rw [map_smul, ContinuousLinearMap.comp_smul]; rfl }
  refine ⟨⟨fun p => LinearMap.toContinuousLinearMap (A p), fun c => ⟨?_, fun p v => ?_⟩⟩,
    fun z hz p v => ?_⟩
  · exact contMDiff_apply_field hu ha (Bundle.contMDiff_proj _)
      (contMDiff_linearisedEquation_sheets hJ hJ' hu hh (hD c))
  · change a p (linearisedEquation (J p) u (fun q => b q c) p (turn v)) =
      -Complex.I • a p (linearisedEquation (J p) u (fun q => b q c) p v)
    rw [linearisedEquation_turn (hJ p) (hh p), map_neg, haJ, neg_smul]
  · have h1 : dbar z p v =
        mvfderiv (𝓡∂ 2) z p v + Complex.I • mvfderiv (𝓡∂ 2) z p (turn v) := rfl
    change b p (dbar z p v + a p (linearisedEquation (J p) u (fun q => b q (z p)) p v)) = _
    rw [linearisedEquation_clm_apply hD (hz.mdifferentiable (by simp) p), map_add, hab, h1, map_add,
      hbJ]

end Sheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X} (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
  {u : BareMap (range i)} {m : ℕ} {K : Set (Fin m → u.carrier)} (hK : IsCompact K)
  {B : Set (Fin m)}
  (hKB : ∀ Q ∈ K, Function.Injective Q ∧ ∀ k, Q k ∈ (𝓡∂ 2).boundary u.carrier ↔ k ∈ B)
  {J : u.carrier → EndoField E X} (hJ : ∀ p, IsAlmostComplexStructure (J p))
  (hJ' : ∀ p, ∀ᶠ q in 𝓝 (p, u.toFun p), J q.1 q.2 = J p q.2)
  (hr : ∀ p m v v', threefoldDeriv (E := E) i m v =
    structureAt (J p) (i m) (threefoldDeriv i m v') → v = 0)
  (hu : u.IsHolomorphic J) {O : Set u.carrier} (hO : IsOpen O)
  (hne : ∀ p, (connectedComponent p ∩ O).Nonempty)

include hi hJ hJ' hr hu

/-- The structures of the sheets of a curve are complex structures along it. -/
theorem isComplexField_sheets :
    IsComplexField (fun p => structureAt (J p) (u.toFun p)) i u.toFun where
  finrank_eq := by rw [hi.2.1, finrank_euclideanSpace_fin]
  isSmoothEmbedding := FurtherNotions.MathlibLinks.isEmbeddedSubmanifold_iff.1 hi.1
  contMDiff := hu.1
  mapsTo := u.mapsTo_boundary
  isSmoothAlong _ := isSmoothAlong_sheets hJ hJ' hu.1
  apply_apply p := structureAt_structureAt (hJ p) _
  isTotallyReal p _ m hm v w h := hr p m v w (hm ▸ h)

include hK hKB hO hne

/-- **Finitely many forms for all jets.** Finitely many forms with support in `O` make the
linearised equation onto, and are enough for all jets at `m` points, for all `m` points in the
compact set `K`. -/
theorem exists_sheetForms_jet :
    ∃ (N : ℕ) (h : Fin N → u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      (∀ j, (ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞
          fun b : TangentBundle (𝓡∂ 2) u.carrier =>
            (⟨u.toFun b.1, h j b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
        (∀ p b, h j p (turn b) = -structureAt (J p) (u.toFun p) (h j p b)) ∧ tsupport (h j) ⊆ O) ∧
      (∀ f : u.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E,
        (ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞
          fun b : TangentBundle (𝓡∂ 2) u.carrier =>
            (⟨u.toFun b.1, f b.1 b.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
        (∀ p b, f p (turn b) = -structureAt (J p) (u.toFun p) (f p b)) →
          ∃ c : Fin N → ℝ, ∃ ξ ∈ bundleSections i u.toFun fun _ => .id ℝ E,
            ∀ p, linearisedEquation (J p) u.toFun ξ p + ∑ j, c j • h j p = f p) ∧
      ∀ Q ∈ K, ∀ ξ ∈ bundleSections i u.toFun fun _ => .id ℝ E,
        (∀ k, linearisedEquation (J (Q k)) u.toFun ξ (Q k) = 0) →
          ∃ c : Fin N → ℝ, ∃ ζ ∈ bundleSections i u.toFun fun _ => .id ℝ E,
            (∀ p, linearisedEquation (J p) u.toFun ζ p + ∑ j, c j • h j p = 0) ∧
            ∀ k, ζ (Q k) = ξ (Q k) ∧
              alongDeriv u.toFun ζ (Q k) = alongDeriv u.toFun ξ (Q k) := by
  have hI := isComplexField_sheets hi hJ hJ' hr hu
  obtain ⟨n, -, a, b, -, ha, hb, hab, hbJ, hab'⟩ := hI.exists_summand (π := fun _ => .id ℝ E)
    (fun _ => id) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun p hp m hm v w h => by
      rw [hI.isTotallyReal p hp m hm v w h]
      exact map_zero (threefoldDeriv (E := E) i m))
  obtain ⟨A, hA⟩ := exists_potential_sheets hJ hJ' hI.contMDiff
    (fun p v => hu.curveDeriv_turn ((hJ p).comp_self _) v) ha hb (fun p e => (hab p e).1)
    (fun p e => (hab p e).2.2) fun p z => (hbJ p z).2
  obtain ⟨N, g, hg, honto, hjet⟩ := exists_forms_jet hK hKB A hO hne
  have hbz {z : u.carrier → Fin n → ℂ} (hz : z ∈ realFunctions u.carrier n) :
      (fun p => b p (z p)) ∈ bundleSections i u.toFun fun _ => .id ℝ E := by
    refine ⟨hb z hz.1, fun _ => rfl, fun p hp => ?_⟩
    obtain ⟨m, hm⟩ := hI.mapsTo hp
    obtain ⟨v, hv⟩ := (hab' p hp m hm).2 fun k => (z p k).re
    exact ⟨m, hm, v, hv ▸ congrArg (b p) (funext fun k => Complex.ext rfl (hz.2 p hp k))⟩
  have hsum {z : u.carrier → Fin n → ℂ} (hz : z ∈ realFunctions u.carrier n) {c : Fin N → ℝ} {p}
      {f : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
      (h : dbar z p + A.1 p (z p) + ∑ j, c j • g j p = f) :
      linearisedEquation (J p) u.toFun (fun q => b q (z q)) p + ∑ j, c j • (b p).comp (g j p) =
        (b p).comp f := by
    ext v
    subst h
    simp [← hA z hz.1]
  refine ⟨N, fun j p => (b p).comp (g j p), fun j => ⟨?_, fun p v => ?_, ?_⟩, fun f hf hfJ => ?_,
    fun Q hQ ξ hξ hξQ => ?_⟩
  · exact contMDiff_field_of_apply (fun z => hb _ contMDiff_const) (Bundle.contMDiff_proj _)
      (hg j).1.1
  · rw [ContinuousLinearMap.comp_apply, (hg j).1.2 p v, neg_smul, map_neg, (hbJ p _).2]
    rfl
  · exact (closure_mono (Function.support_subset_iff'.2 fun p hp =>
      (congrArg (b p).comp (Function.notMem_support.1 hp)).trans
        (ContinuousLinearMap.comp_zero _))).trans (hg j).2
  · obtain ⟨z, hz, c, hc⟩ := honto (fun p => (a p).comp (f p))
      ⟨contMDiff_apply_field hI.contMDiff ha (Bundle.contMDiff_proj _) hf, fun p v => by
        rw [ContinuousLinearMap.comp_apply, hfJ, map_neg, (hab p _).2.2, neg_smul]
        rfl⟩
    refine ⟨c, _, hbz hz, fun p => (hsum hz (hc p)).trans ?_⟩
    ext v
    exact (hab p _).1
  · have hz₀ : (fun p => a p (ξ p)) ∈ realFunctions u.carrier n := by
      refine ⟨ha ξ hξ.1, fun p hp k => ?_⟩
      obtain ⟨m, hm, v, hv⟩ := hξ.2.2 p hp
      exact (congrArg (fun e => (a p e k).im) hv).trans ((hab' p hp m hm).1 v k)
    obtain ⟨z, hz, c, hzQ, hc⟩ := hjet Q hQ (fun k => a (Q k) (ξ (Q k)))
      (fun k => curveDeriv (E := Fin n → ℂ) (fun p => a p (ξ p)) (Q k) (EuclideanSpace.single 1 1))
      fun k hk l => ⟨hz₀.2 _ (((hKB Q hQ).2 k).2 hk) l,
        im_curveDeriv_single hz₀ (((hKB Q hQ).2 k).2 hk) l⟩
    refine ⟨c, _, hbz hz, fun p => (hsum hz (hc p)).trans (ContinuousLinearMap.comp_zero _),
      fun k => ?_⟩
    have h1 : b (Q k) (z (Q k)) = ξ (Q k) := by
      rw [(hzQ k).1]
      exact (hab _ _).1
    have h2 : ξ = fun p => b p (a p (ξ p)) := funext fun p => ((hab p _).1).symm
    refine ⟨h1, alongDeriv_eq_of_linearisedEquation_eq (hJ (Q k)) h1 ?_ ?_⟩
    · have h3 (c : Fin n → ℂ) : IsSmoothAlong u.toFun fun p => b p c := hb _ contMDiff_const
      conv_rhs => rw [h2]
      rw [alongDeriv_clm_apply h3 (hz.1.mdifferentiable (by simp) _),
        alongDeriv_clm_apply h3 (hz₀.1.mdifferentiable (by simp) _), (hzQ k).1]
      exact congrArg (b (Q k) · + _) (hzQ k).2.1
    · rw [hξQ k]
      ext v
      rw [← hA z hz.1]
      exact (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => b (Q k) (T v))
        (hzQ k).2.2).trans (map_zero _)

end BareCurves

end

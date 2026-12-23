/-
The derivatives of a marked family of holomorphic maps are all solutions of the linearised equation.
-/
import Canon.Lemmas.BareCurves.MapFamily.Tilt

/-!
# The tangent vectors of a marked family

The solutions of the linearised equation of a holomorphic map, up to changes of the complex
structure of its domain, are the derivatives of the family that do not move the marked points, up to
fields tangent to the map.

## Main result

* `BareCurves.IsMarkedFamily.existsUnique_tangent`: each solution is given by one derivative.
-/

open Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  {K F : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {J' : P → S → EndoField E X} {Q : Set S} {r : ℝ}
  {j : K → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {y : K × F → P}
  {w : K × F → S → X} {H : S → X → EuclideanSpace ℝ (Fin 2)} {T : Type} [TopologicalSpace T]
  [ChartedSpace (EuclideanHalfSpace 2) T] [BorderedRiemannSurface T] {θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}
  {v : T → X} {x : K × F}

/-- Two equations of tangent vectors together. -/
private theorem eq_add_of_eq {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {D : A →L[ℝ] E} {C : B →L[ℝ] E} {e : E} {a₁ a₂ : A}
    {b₁ b₂ : B} (h₁ : e + C b₁ = D a₁) (h₂ : D a₂ = C b₂) :
    e = D (a₁ + a₂) + C (-(b₁ + b₂)) := by
  rw [map_add, map_neg, map_add, ← h₁, h₂]
  abel

/-- The difference of two equations of tangent vectors. -/
private theorem sub_eq_of_eq {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {D : A →L[ℝ] E} {C : B →L[ℝ] E} {e : E} {a₁ a₂ : A}
    {b₁ b₂ : B} (h₁ : e = D a₁ + C b₁) (h₂ : e = D a₂ + C b₂) : D (a₁ - a₂) = C (b₂ - b₁) := by
  rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, ← h₁, h₂, add_comm]

omit [BorderedRiemannSurface S] [BorderedRiemannSurface T] in
/-- The differentials of a diffeomorphism are onto. -/
private theorem exists_surfaceDeriv_eq
    (θ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (p : S) (b : EuclideanSpace ℝ (Fin 2)) :
    ∃ b', surfaceDeriv θ p b' = b :=
  (θ.mfderivToContinuousLinearEquiv (by simp) p).surjective b

namespace IsMarkedFamily

section Surfaces

variable (h : IsMarkedFamily i J' Q r j y w H) (hx : x ∈ ball 0 r) (hv : v ∘ θ = w x)
include h hx hv

/-- The maps on the surfaces of the slice are immersed at a dense set of points. -/
theorem dense_injective : Dense {q | Injective (curveDeriv (E := E) v q)} := by
  refine (θ.surjective.denseRange.dense_image θ.continuous (h.dense x hx)).mono ?_
  rintro _ ⟨p, hp : Injective (curveDeriv (w x) p), rfl⟩ a b hab
  obtain ⟨a, rfl⟩ := exists_surfaceDeriv_eq θ p a
  obtain ⟨b, rfl⟩ := exists_surfaceDeriv_eq θ p b
  rw [← hv, curveDeriv_comp] at hp
  exact congrArg _ (hp hab)

variable (hθ : Straightens (j x.1) θ)
include hθ

omit [BorderedRiemannSurface T] in
/-- The linearised equation on the surfaces of the slice is complex antilinear. -/
theorem sheetEquation_turn (c : P) (ξ : T → E) (q : T) (b : EuclideanSpace ℝ (Fin 2)) :
    sheetEquation (fun e q => J' e (θ.symm q)) (y x) v c ξ q (turn b) =
      -structureAt (J' (y x) (θ.symm q)) (v q)
        (sheetEquation (fun e q => J' e (θ.symm q)) (y x) v c ξ q b) := by
  have hJ := (h.isSheetFamily x hx).1 (θ.symm q)
  have h1 := h.curveDeriv_turn hx hv hθ q
  have h2 (b) : fderiv ℝ (fun e => structureAt (J' e (θ.symm q)) (v q) (curveDeriv v q b)) (y x) c =
      fderiv ℝ (fun e => structureAt (J' e (θ.symm q)) (v q)) (y x) c (curveDeriv v q b) := by
    rw [((hJ.differentiableAt_structureAt (v q)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (curveDeriv (E := E) v q b) (y x))).fderiv]
    simp
  rw [sheetEquation, sheetEquation, linearisedEquation_turn hJ.isAlmostComplexStructure h1, map_add,
    neg_add, h2, h2, h1 (turn b), hJ.fderiv_structureAt_apply]

/-- A derivative of the family that is tangent to the map and does not move the marked points is
zero. -/
theorem eq_zero_of_tangent {x' : K × F} (hm : ∀ q ∈ Q, fderiv ℝ (fun x => H q (w x q)) x x' = 0)
    (hy : fderiv ℝ y x x' = 0) {η : T → EuclideanSpace ℝ (Fin 2)}
    (hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun q => (⟨q, η q⟩ : TangentBundle (𝓡∂ 2) T))
    (hb : ∀ q ∈ (𝓡∂ 2).boundary T, η q 0 = 0)
    (hd : ∀ p, let d : K × F →L[ℝ] E := mfderiv 𝓘(ℝ, K × F) 𝓘(ℝ, E) (fun x => w x p) x
      d x' = curveDeriv v (θ p) (η (θ p))) : x' = 0 := by
  have hx1 : x.1 ∈ ball (0 : K) r := ((ball_prod_same (0 : K) (0 : F) r).ge hx).1
  obtain ⟨h1, h2⟩ := h.isSolutionFamily.isTangent x hx x'
  have hξ : IsSmoothAlong v fun q => curveDeriv (E := E) v q (η q) :=
    ((h.contMDiff hx hv).contMDiff_tangentMap (m := ∞) (by simp)).comp hη
  let A (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fderiv ℝ (fun m => j m p) x.1 x'.1
  have hA (p) (b : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ (fun m => j m p b) x.1 x'.1 = A p b := by
    rw [(h.isSlice.hasFDerivAt hx1 p b).fderiv]
    rfl
  -- the change of the complex structure
  let γ (q : T) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fieldEquation η q + turn.comp ((surfaceDeriv θ (θ.symm q)).comp
      ((A (θ.symm q)).comp (surfaceDeriv θ.symm q)))
  have hγ (p : S) (b : EuclideanSpace ℝ (Fin 2)) : γ (θ p) (surfaceDeriv θ p b) =
      fieldEquation η (θ p) (surfaceDeriv θ p b) + turn (surfaceDeriv θ p (A p b)) := by
    have h3 : surfaceDeriv θ.symm (θ p) (surfaceDeriv θ p b) = b :=
      DFunLike.congr_fun (surfaceDeriv_symm_comp θ p) b
    simp only [γ, add_apply, ContinuousLinearMap.comp_apply, h3, θ.symm_apply_apply]
  have h0 : γ = 0 := by
    refine eq_zero_of_curveDeriv_eq_zero (h.dense_injective hx hv) (contMDiff_vectors_add
      (contMDiff_fieldEquation hη) ?_) fun q b => ?_
    · refine (contMDiff_turn.comp ((θ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
        ((h.isSlice.contMDiff_fderiv hx1 x'.1).comp
          (θ.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp))))).congr fun b => ?_
      exact congrArg (fun q => (⟨q, turn (surfaceDeriv θ (θ.symm b.1) (A (θ.symm b.1)
        (surfaceDeriv θ.symm b.1 b.2)))⟩ : TangentBundle (𝓡∂ 2) T)) (θ.apply_symm_apply b.1).symm
    · obtain ⟨p, rfl⟩ : ∃ p, θ p = q := ⟨_, θ.apply_symm_apply q⟩
      obtain ⟨b, rfl⟩ := exists_surfaceDeriv_eq θ p b
      have h3 := mapVariation_comp (h.isSheetFamily x hx).1
        (fun p b => (h.isSlice.hasFDerivAt hx1 p b).differentiableAt) hθ
          (h.curveDeriv_turn hx hv hθ) hξ x'.1 0 p b
      rw [h.sheetEquation_curveDeriv hx hv hθ hη, ← map_add, hA, ← hγ] at h3
      refine h3.symm.trans ?_
      have h4 := h2 p b
      rw [hy] at h4
      rw [hv]
      refine Eq.trans (congrArg (fun ξ => mapVariation (fun q : K × P => J' q.2) (fun q => j q.1)
        (x.1, y x) (w x) (x'.1, 0) ξ p b) (funext fun p => (hd p).symm)) h4
  have h5 : ∀ q ∈ Q, η (θ q) = 0 := fun q hq => by
    obtain ⟨b, hb⟩ := exists_surfaceDeriv_eq θ q (η (θ q))
    let d' : E →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (H q) (w x q)
    have h3 : curveDeriv (E := E) v (θ q) (η (θ q)) = curveDeriv (w x) q b := by
      rw [← hb, ← hv, curveDeriv_comp]
      rfl
    have h4 := (h.fderiv_mark hx hq x').symm.trans (hm q hq)
    rw [← hb, h.isMarking.injective q hq x hx (a₁ := b) (a₂ := 0)
      ((congrArg d' ((hd q).trans h3)).symm.trans (h4.trans (map_zero _).symm)), map_zero]
  have h6 : (x'.1, η) = 0 := by
    refine (h.isSlice.existsUnique_tangent x.1 hx1 θ hθ 0 ?_ (by simp)).unique
      ⟨hη, hb, h5, fun p b => ?_⟩
        ⟨Bundle.contMDiff_zeroSection ℝ _, by simp, by simp, fun p b => ?_⟩
    · exact (Bundle.contMDiff_zeroSection ℝ _).comp (Bundle.contMDiff_proj _)
    · refine Eq.trans ?_ ((hγ p b).symm.trans (congrArg (fun γ => γ (θ p) (surfaceDeriv θ p b)) h0))
      exact congrArg (fun e => _ + turn (surfaceDeriv θ p e)) (hA p b)
    · refine (congrArg₂ (fun (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) e =>
        L (surfaceDeriv θ p b) + turn (surfaceDeriv θ p e)) (fieldEquation_zero (θ p))
          (map_zero (fderiv ℝ (fun m => j m p b) x.1))).trans ?_
      rw [map_zero, map_zero, add_zero]
      rfl
  obtain ⟨h7, rfl⟩ := Prod.mk_eq_zero.1 h6
  have h8 := (h.isSolutionFamily.existsUnique_tangent x hx x'.1 0 _ h1
    fun p b => hy ▸ h2 p b).unique (y₁ := x'.2) (y₂ := 0) ⟨hy, fun _ => rfl⟩ ?_
  · exact Prod.ext h7 h8
  · rw [h7]
    refine ⟨map_zero _, fun p => (hd p).trans ?_⟩
    exact (map_zero _).trans (map_zero _).symm

end Surfaces

/-- **The solutions of the linearised equation**, up to changes `β` of the complex structure of the
domain and fields `η` tangent to the map, are the derivatives of the family that do not move the
marked points. -/
theorem existsUnique_tangent (h : IsMarkedFamily i J' Q r j y w H)
    (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) (hx : x ∈ ball 0 r) (hθ : Straightens (j x.1) θ)
    (hv : v ∘ θ = w x) {c : P} {ξ : T → E} (hξ : ξ ∈ bundleSections i v fun _ => .id ℝ E)
    {β : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hβ : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) T =>
      (⟨b.1, β b.1 b.2⟩ : TangentBundle (𝓡∂ 2) T)))
    (hβξ : ∀ q b, sheetEquation (fun e q => J' e (θ.symm q)) (y x) v c ξ q b =
      curveDeriv v q (β q b)) :
    ∃! x' : K × F, (∀ q ∈ Q, fderiv ℝ (fun x => H q (w x q)) x x' = 0) ∧ fderiv ℝ y x x' = c ∧
      ∃ η : T → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
          (fun q => (⟨q, η q⟩ : TangentBundle (𝓡∂ 2) T)) ∧
        (∀ q ∈ (𝓡∂ 2).boundary T, η q 0 = 0) ∧
        ∀ p, let d : K × F →L[ℝ] E := mfderiv 𝓘(ℝ, K × F) 𝓘(ℝ, E) (fun x => w x p) x
          ξ (θ p) = d x' + curveDeriv v (θ p) (η (θ p)) := by
  have hx1 : x.1 ∈ ball (0 : K) r := ((ball_prod_same (0 : K) (0 : F) r).ge hx).1
  -- the form `β` is antilinear
  have h1 : (fun q => (β q).comp turn + turn.comp (β q)) = 0 :=
    eq_zero_of_curveDeriv_eq_zero (h.dense_injective hx hv)
      (contMDiff_vectors_add (hβ.comp contMDiff_turn) (contMDiff_turn.comp hβ)) fun q b => by
        have h1 := h.sheetEquation_turn hx hv hθ c ξ q b
        rw [hβξ, hβξ, ← h.curveDeriv_turn hx hv hθ] at h1
        refine (map_add _ _ _).trans ?_
        exact (congrArg (· + _) h1).trans (neg_add_cancel _)
  have h2 (q : T) (b : EuclideanSpace ℝ (Fin 2)) : β q (turn b) = -turn (β q b) :=
    eq_neg_of_add_eq_zero_left (congrArg (fun γ : T → EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) => γ q b) h1)
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨⟨m', η₁⟩, ⟨hη₁, hη₁b, -, h3⟩, -⟩ := h.isSlice.existsUnique_tangent x.1 hx1 θ hθ
      (fun q => turn.comp (turn.comp (β q))) (contMDiff_turn.comp (contMDiff_turn.comp hβ))
        fun q b => by simp only [ContinuousLinearMap.comp_apply, h2, map_neg]
    have hξ₁ := h.curveDeriv_mem_bundleSections hx hv hi hη₁ hη₁b
    have hξ₂ : (ξ + fun q => curveDeriv (E := E) v q (η₁ q)) ∈
        bundleSections i v fun _ => .id ℝ E := by
      refine ⟨contMDiff_field_add hξ.1 hξ₁.1, fun _ => rfl, fun q hq => ?_⟩
      obtain ⟨m, hm, a, ha⟩ := hξ.2.2 q hq
      obtain ⟨m₁, hm₁, a₁, ha₁⟩ := hξ₁.2.2 q hq
      obtain rfl := hi.isEmbedding.injective (hm₁.trans hm.symm)
      exact ⟨m₁, hm, a + a₁, (congrArg₂ (· + ·) ha ha₁).trans
        (map_add (threefoldDeriv (E := E) i m₁) a a₁).symm⟩
    obtain ⟨a, ⟨h4, h5⟩, -⟩ := h.existsUnique_derivative hx hv hθ (m' := m') hξ₂ fun p b => by
      have h4 := sheetEquation_add (J' := fun e q => J' e (θ.symm q)) (e := y x) c 0 hξ.1 hξ₁.1
        (θ p) (surfaceDeriv θ p b)
      have h5 : fieldEquation η₁ (θ p) (surfaceDeriv θ p b) +
          turn (surfaceDeriv θ p (fderiv ℝ (fun m => j m p b) x.1 m')) =
            turn (turn (β (θ p) (surfaceDeriv θ p b))) := h3 p b
      rw [add_zero, hβξ, h.sheetEquation_curveDeriv hx hv hθ hη₁] at h4
      rw [h4, ← map_add, ← map_add]
      refine (congrArg _ ?_).trans (map_zero _)
      rw [turn_turn] at h5
      linear_combination (norm := module) h5
    obtain ⟨x'', h6, h7, η₂, hη₂, hη₂b, h8⟩ := h.exists_tilt hi hx hθ hv
      fun q => -fderiv ℝ (fun x => H q (w x q)) x (m', a)
    refine ⟨(m', a) + x'', fun q hq => by rw [map_add, h7 q hq, add_neg_cancel],
      by rw [map_add, h4, h6, add_zero], -(η₁ + η₂), (ContMDiff.add_section hη₁ hη₂).neg_section,
        fun q hq => ?_, fun p => ?_⟩
    · exact (congrArg Neg.neg ((congrArg₂ (· + ·) (hη₁b q hq) (hη₂b q hq)).trans
        (add_zero _))).trans neg_zero
    · exact eq_add_of_eq (E := E) (D := mfderiv 𝓘(ℝ, K × F) 𝓘(ℝ, E) (fun x => w x p) x)
        (C := curveDeriv (E := E) v (θ p)) (a₁ := (m', a)) (a₂ := x'') (b₁ := η₁ (θ p))
          (b₂ := η₂ (θ p)) (h5 p) (h8 p)
  · rintro x₁ x₂ ⟨h3, h4, η₁, hη₁, hη₁b, h5⟩ ⟨h6, h7, η₂, hη₂, hη₂b, h8⟩
    refine sub_eq_zero.1 (h.eq_zero_of_tangent hx hv hθ (η := η₂ - η₁)
      (fun q hq => by rw [map_sub, h3 q hq, h6 q hq, sub_zero]) (by rw [map_sub, h4, h7, sub_self])
        (ContMDiff.sub_section hη₂ hη₁) (fun q hq => ?_) fun p => ?_)
    · exact (congrArg₂ (· - ·) (hη₂b q hq) (hη₁b q hq)).trans (sub_zero _)
    · exact sub_eq_of_eq (E := E) (D := mfderiv 𝓘(ℝ, K × F) 𝓘(ℝ, E) (fun x => w x p) x)
        (C := curveDeriv (E := E) v (θ p)) (a₁ := x₁) (a₂ := x₂) (b₁ := η₁ (θ p)) (b₂ := η₂ (θ p))
          (h5 p) (h8 p)

end IsMarkedFamily

end BareCurves

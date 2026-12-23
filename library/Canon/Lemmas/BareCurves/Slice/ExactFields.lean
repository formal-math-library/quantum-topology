/-
Lemmas only: the linearised equation of an isomorphism of surfaces.
-/
import Canon.Lemmas.BareCurves.Slice.Basic
import Canon.Lemmas.BareCurves.Slice.DoubleStructure
import Canon.Lemmas.BareCurves.Slice.Exact
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp

/-!
# The linearised equation of an isomorphism

A diffeomorphism of surfaces that carries one complex structure to another one is a holomorphic map
to the double of the second surface.  The fields along this map are the vector fields of the
surface.

## Main result

* `BareCurves.Double.isExactAt_iff`: the linearised equation of the map has exactly one solution if
  that for vector fields has.
-/

open Manifold SkeinCount Topology
open StatementNotions.OpenModuli (toComplex)
open scoped ContDiff

noncomputable section

namespace BareCurves.Double

variable {R S T V P : Type} [TopologicalSpace R] [ChartedSpace (EuclideanHalfSpace 2) R]
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace T]
  [ChartedSpace (EuclideanHalfSpace 2) T]

section Derivatives

/-- The inverse of a map that carries the structure `j` to the one of the surface. -/
private theorem surfaceDeriv_symm_turn
    {j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {κ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} (hκ : Straightens j κ) (t : T) (v : EuclideanSpace ℝ (Fin 2)) :
    surfaceDeriv κ.symm t (turn v) = j (κ.symm t) (surfaceDeriv κ.symm t v) := by
  have h : surfaceDeriv κ (κ.symm t) (j (κ.symm t) (surfaceDeriv κ.symm t v)) = turn v :=
    (hκ _ _).trans (congrArg turn (surfaceDeriv_apply_symm κ t v))
  have h' := surfaceDeriv_symm_apply κ (κ.symm t) (j (κ.symm t) (surfaceDeriv κ.symm t v))
  rwa [h, κ.apply_symm_apply] at h'

/-- Equal tangent vectors at equal points. -/
private theorem mk_congr {t t' : T} {v v' : EuclideanSpace ℝ (Fin 2)} (h : t = t') (h' : v = v') :
    (⟨t, v⟩ : TangentBundle (𝓡∂ 2) T) = ⟨t', v'⟩ := by
  subst h h'
  rfl

/-- The derivatives of the inverse of a diffeomorphism, with complex values. -/
private def derivEquiv (κ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (t : T) : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  (show EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) from
    κ.symm.mfderivToContinuousLinearEquiv (by simp) t).trans toComplex

/-- The complex values of these derivatives. -/
private theorem derivEquiv_apply (κ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (t : T)
    (v : EuclideanSpace ℝ (Fin 2)) : derivEquiv κ t v = toComplex (surfaceDeriv κ.symm t v) := rfl

/-- The fields along a map to the double are the vector fields of the surface. -/
private def fieldsEquiv (V : Type) [InvolutiveNeg V] (κ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T)
    (θ : R ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) : V × (T → EuclideanSpace ℝ (Fin 2)) ≃ V × (R → ℂ) where
  toFun x := (-x.1, fun p => derivEquiv κ (θ p) (x.2 (θ p)))
  invFun x := (-x.1, fun t => (derivEquiv κ t).symm (x.2 (θ.symm t)))
  left_inv x := by simp
  right_inv x := by simp

/-- The forms along a map to the double are those of the surface. -/
private def formsEquiv (κ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (θ : R ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) :
    (T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ≃
      (R → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) where
  toFun β p := (derivEquiv κ (θ p) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
    ((β (θ p)).comp (surfaceDeriv θ p))
  invFun f t := ((derivEquiv κ t).symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    ((f (θ.symm t)).comp (surfaceDeriv θ.symm t))
  left_inv β := funext fun t => ContinuousLinearMap.ext fun v => by simp [surfaceDeriv_apply_symm]
  right_inv f := funext fun p => ContinuousLinearMap.ext fun v => by simp [surfaceDeriv_symm_apply]

end Derivatives

variable [BorderedRiemannSurface S]

section Copy

variable (κ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T)

/-- The surface `T` in the double of `S`. -/
private def copy (t : T) : Double S := upper (κ.symm t)

/-- The map to the double is smooth. -/
private theorem contMDiff_copy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (copy κ) :=
  isHalf_upper.contMDiff.comp κ.symm.contMDiff

/-- The derivatives of the map to the double. -/
private theorem curveDeriv_copy (t : T) (v : EuclideanSpace ℝ (Fin 2)) :
    curveDeriv (E := ℂ) (copy κ) t v = derivEquiv κ t v := by
  have h : (curveDeriv (upper : S → Double S) (κ.symm t) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) =
      toComplex := (hasMFDerivAt_upper _).mfderiv
  rw [show copy κ = upper ∘ κ.symm from rfl, curveDeriv_comp, h]
  rfl

/-- The structure of the double on the first copy. -/
private theorem structureAt_copy
    {j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (t : T) (z : ℂ) :
    structureAt (upperStructure j) (copy κ t) z = toComplex (j (κ.symm t) (toComplex.symm z)) :=
  upperStructure_upper j (κ.symm t) z

/-- At the boundary a diffeomorphism carries the vectors along it to such vectors. -/
private theorem surfaceDeriv_apply_zero [BorderedRiemannSurface T] {κ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}
    {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) :
    surfaceDeriv κ p v 0 = 0 := by
  have hin {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) : 0 ≤ surfaceDeriv κ p v 0 := by
    let : ChartedSpace (EuclideanHalfSpace (1 + 1)) T :=
      inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) T)
    refine Manifold.mfderiv_apply_zero_nonneg (m := 1) (W := T) (κ.mdifferentiable (by simp) p)
      ((BorderedRiemannSurface.apply_mem_boundary_iff κ p).2 hp) ?_
    have hr := extChartAt_target_subset_range p (mem_extChartAt_target (I := 𝓡∂ 2) p)
    rw [range_modelWithCornersEuclideanHalfSpace] at hr ⊢
    exact add_nonneg hr hv
  refine le_antisymm ?_ (hin hv.ge)
  have h := hin (v := -v) (by simp [hv])
  rw [map_neg] at h
  simpa using h

/-- At the boundary the vectors along it are real in the double. -/
private theorem im_derivEquiv_eq_zero_iff [BorderedRiemannSurface T] {t : T}
    (ht : t ∈ (𝓡∂ 2).boundary T) {v : EuclideanSpace ℝ (Fin 2)} :
    (derivEquiv κ t v).im = 0 ↔ v 0 = 0 := by
  rw [derivEquiv_apply, StatementNotions.OpenModuli.toComplex_apply]
  refine ⟨fun h => ?_, surfaceDeriv_apply_zero (κ := κ.symm) ht⟩
  have h1 := surfaceDeriv_apply_zero (κ := κ)
    ((BorderedRiemannSurface.apply_mem_boundary_iff κ.symm t).2 ht) h
  rwa [surfaceDeriv_apply_symm] at h1

/-- Vectors of the surface are smooth if they are so in the double. -/
private theorem contMDiff_copy_iff [BorderedRiemannSurface T] {G H N : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H] {K : ModelWithCorners ℝ G H}
    [TopologicalSpace N] [ChartedSpace H N] {g : N → T} {a : N → EuclideanSpace ℝ (Fin 2)} :
    ContMDiff K 𝓘(ℝ, ℂ).tangent ∞ (fun n => (⟨copy κ (g n), derivEquiv κ (g n) (a n)⟩ :
        TangentBundle 𝓘(ℝ, ℂ) (Double S))) ↔
      ContMDiff K (𝓡∂ 2).tangent ∞ fun n => (⟨g n, a n⟩ : TangentBundle (𝓡∂ 2) T) := by
  refine Iff.trans (forall_congr' fun n => contMDiffAt_upper_iff.symm) ⟨fun h => ?_, fun h =>
    (κ.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp h⟩
  exact ((κ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp h).congr fun n =>
    mk_congr (κ.apply_symm_apply _).symm (surfaceDeriv_apply_symm κ _ _).symm

end Copy

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {j : V → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  (hj : ContMDiff (𝓘(ℝ, V).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
    fun x : V × TangentBundle (𝓡∂ 2) S =>
      (⟨x.2.1, j x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S))
  (hj' : ∀ m p b, j m p (j m p b) = -b)
  (hb : ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), ∀ m, j m p = turn) {m₀ m : V}
include hj

/-- The complex structures depend smoothly on the parameter. -/
private theorem hasFDerivAt_structure (s : S) (m : V) :
    HasFDerivAt (fun m => j m s) (fderiv ℝ (fun m => j m s) m) m := by
  refine ((contDiff_clm_apply_iff.2 fun b => contDiff_iff_contDiffAt.2 fun m => ?_).differentiable
    (n := ∞) (by simp) m).hasFDerivAt
  have h := (Bundle.contMDiffAt_totalSpace.1 ((hj (m, ⟨s, b⟩)).comp m
    (contMDiffAt_id.prodMk contMDiffAt_const))).2
  exact h.contDiffAt.congr_of_eventuallyEq (.of_forall fun m =>
    (tangentCoordChange_self (mem_extChartAt_source s)).symm)

include hj' in
/-- The changes of the complex structure are antilinear. -/
private theorem fderiv_structure (s : S) (b : EuclideanSpace ℝ (Fin 2)) (c : V) :
    fderiv ℝ (fun m => j m s) m c (j m s b) = -j m s (fderiv ℝ (fun m => j m s b) m c) := by
  have hL := hasFDerivAt_structure hj s m
  have h1 := hL.clm_apply (hasFDerivAt_const b m)
  have h2 := (hL.clm_apply h1).unique
    ((hasFDerivAt_const (-b) m).congr_of_eventuallyEq (.of_forall fun m => hj' m s b))
  have h3 := congrArg (fun L : V →L[ℝ] EuclideanSpace ℝ (Fin 2) => L c) h2
  rw [h1.fderiv]
  simp at h3 ⊢
  exact eq_neg_of_add_eq_zero_right h3

variable {κ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T} {θ : R ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}
  {i : P × V → R → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {q : P × V}

/-- The derivative of the structures of the double, when those of the surface move. -/
private theorem fderiv_structureAt (hi : ∀ c, i (q.1, c) = i q)
    (hd : ∀ p b, DifferentiableAt ℝ (fun q => i q p b) q) (p : R) (v : EuclideanSpace ℝ (Fin 2))
    (c : V) :
    fderiv ℝ (fun q' : P × V => structureAt (upperStructure (j (m₀ + q'.2))) (copy κ (θ p))
      (curveDeriv (E := ℂ) (fun p => copy κ (θ p)) p (i q' p v))) q (0, c) =
    toComplex (fderiv ℝ (fun m => j m (κ.symm (θ p))) (m₀ + q.2) c
      (surfaceDeriv κ.symm (θ p) (surfaceDeriv θ p (i q p v)))) := by
  set s := κ.symm (θ p)
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (surfaceDeriv κ.symm (θ p)).comp (surfaceDeriv θ p)
  have h0 : (fun q' : P × V => structureAt (upperStructure (j (m₀ + q'.2))) (copy κ (θ p))
      (curveDeriv (E := ℂ) (fun p => copy κ (θ p)) p (i q' p v))) =
      fun q' => toComplex (j (m₀ + q'.2) s (A (i q' p v))) := funext fun q' => by
    have h1 : curveDeriv (E := ℂ) (fun p => copy κ (θ p)) p (i q' p v) =
        toComplex (A (i q' p v)) := by
      rw [show (fun p => copy κ (θ p)) = copy κ ∘ θ from rfl, curveDeriv_comp,
        ContinuousLinearMap.comp_apply, curveDeriv_copy]
      rfl
    rw [structureAt_copy, h1, ContinuousLinearEquiv.symm_apply_apply]
  have h1 : HasFDerivAt (fun q' : P × V => m₀ + q'.2) (ContinuousLinearMap.snd ℝ P V) q :=
    hasFDerivAt_snd.const_add m₀
  have h2 : HasFDerivAt (fun q' => i q' p v) (fderiv ℝ (fun q' => i q' p v) q) q :=
    (hd p v).hasFDerivAt
  have h3 : fderiv ℝ (fun q' => i q' p v) q (0, c) = 0 := by
    have h4 : HasFDerivAt (fun c => i (q.1, c) p v) _ q.2 :=
      HasFDerivAt.comp (g := fun q' => i q' p v) q.2 h2 (hasFDerivAt_prodMk_right q.1 q.2)
    exact DFunLike.congr_fun (h4.unique ((hasFDerivAt_const (i q p v) q.2).congr_of_eventuallyEq
      (.of_forall fun c => by simp [hi]))) c
  have h4 : HasFDerivAt (fun q' => toComplex (j (m₀ + q'.2) s (A (i q' p v)))) _ q :=
    (toComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt.comp q
      (((hasFDerivAt_structure hj s _).comp q h1).clm_apply (A.hasFDerivAt.comp q h2))
  rw [h0, h4.fderiv]
  simp [h3, A]

variable [BorderedRiemannSurface T]
include hj' hb

/-- The linearised equation of the map along a vector field of the surface. -/
private theorem mapVariation_eq (hi : ∀ c, i (q.1, c) = i q)
    (hd : ∀ p b, DifferentiableAt ℝ (fun q => i q p b) q) (hm : m₀ + q.2 = m)
    (hκ : Straightens (j m) κ) (hθ : Straightens (i q) θ) {η : T → EuclideanSpace ℝ (Fin 2)}
    (hη : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞ fun t => (⟨t, η t⟩ : TangentBundle (𝓡∂ 2) T)) (c : V)
    (p : R) (v : EuclideanSpace ℝ (Fin 2)) :
    mapVariation (fun q _ => upperStructure (j (m₀ + q.2))) i q (fun p => copy κ (θ p)) (0, c)
        (fun p => derivEquiv κ (θ p) (η (θ p))) p v =
      derivEquiv κ (θ p) (fieldEquation η (θ p) (surfaceDeriv θ p v) -
        turn (surfaceDeriv κ (κ.symm (θ p)) (fderiv ℝ (fun m => j m (κ.symm (θ p))
          (surfaceDeriv κ.symm (θ p) (surfaceDeriv θ p v))) m c))) := by
  subst hm
  have hJ : IsAlmostComplexStructure (upperStructure (j (m₀ + q.2))) := by
    obtain ⟨O, hO, h, -⟩ := isSmoothFamily_upperStructure hj hj' hb (m₀ + q.2)
    exact h _ (mem_of_mem_nhds hO)
  have h1 := linearisedEquation_curveDeriv hJ (contMDiff_copy κ) (fun t v => by
    rw [structureAt_copy, curveDeriv_copy, curveDeriv_copy, derivEquiv_apply,
      surfaceDeriv_symm_turn hκ, derivEquiv_apply, ContinuousLinearEquiv.symm_apply_apply]) hη (θ p)
    (surfaceDeriv θ p v)
  have h2 := (variation_comp (J := upperStructure (j (m₀ + q.2))) (u := fun p => copy κ (θ p))
    (w := fun p => derivEquiv κ (θ p) (η (θ p))) (v := copy κ)
    (ξ := fun t => curveDeriv (E := ℂ) (copy κ) t (η t)) (φ := θ) (r := p)
    (θ.mdifferentiable (by simp) p).hasMFDerivAt
    ((((contMDiff_copy κ).contMDiff_tangentMap (m := ∞) (by simp)).comp hη _).of_le (by simp))
    (.of_forall fun _ => rfl) (.of_forall fun _ => curveDeriv_copy _ _ _) v (i q p v)).2
  have h3 : surfaceDeriv θ p (i q p v) = turn (surfaceDeriv θ p v) := hθ p v
  have h4 (x) : surfaceDeriv κ.symm (θ p) (surfaceDeriv κ (κ.symm (θ p)) x) = x := by
    simpa using surfaceDeriv_symm_apply κ (κ.symm (θ p)) x
  rw [mapVariation, fderiv_structureAt hj hi hd, h3, surfaceDeriv_symm_turn hκ,
    fderiv_structure hj hj', map_sub, derivEquiv_apply κ _ (turn _), surfaceDeriv_symm_turn hκ, h4,
    map_neg, ← sub_eq_add_neg, ← h2]
  exact congrArg (· - _) ((congrArg (variation _ _ _ _ _) h3).trans
    (h1.trans (curveDeriv_copy _ _ _)))

/-- **The linearised equation of an isomorphism** has exactly one solution that vanishes at given
points if that for vector fields has. -/
theorem isExactAt_iff [BorderedRiemannSurface R] {Q : Set S} (hi : ∀ c, i (q.1, c) = i q)
    (hd : ∀ p b, DifferentiableAt ℝ (fun q => i q p b) q) (hm : m₀ + q.2 = m)
    (κ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T) (hκ : Straightens (j m) κ) (θ : R ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T)
    (hθ : Straightens (i q) θ) :
    IsExactAt (fun _ => {e : ℂ | e.im = 0}) (fun q _ => upperStructure (j (m₀ + q.2))) i
        (θ ⁻¹' (κ '' Q)) q (fun p => upper (κ.symm (θ p))) ↔
      ∀ β : T → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ (fun b : TangentBundle (𝓡∂ 2) T =>
          (⟨b.1, β b.1 b.2⟩ : TangentBundle (𝓡∂ 2) T)) →
        (∀ q b, β q (turn b) = -turn (β q b)) →
          ∃! x : V × (T → EuclideanSpace ℝ (Fin 2)),
            ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
              (fun q => (⟨q, x.2 q⟩ : TangentBundle (𝓡∂ 2) T)) ∧
            (∀ q ∈ (𝓡∂ 2).boundary T, x.2 q 0 = 0) ∧ (∀ p ∈ Q, x.2 (κ p) = 0) ∧
            ∀ p b, let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
                mfderiv (𝓡∂ 2) (𝓡∂ 2) κ p
              fieldEquation x.2 (κ p) (d b) + turn (d (fderiv ℝ (fun m => j m p b) m x.1)) =
                β (κ p) (d b) := by
  have hθb (t : T) : θ.symm t ∈ (𝓡∂ 2).boundary R ↔ t ∈ (𝓡∂ 2).boundary T :=
    BorderedRiemannSurface.apply_mem_boundary_iff θ.symm t
  refine ((formsEquiv κ θ).forall_congr fun {β} => ?_).symm
  refine imp_congr ?_ (imp_congr ?_ ((fieldsEquiv V κ θ).existsUnique_congr fun {x} => ?_))
  · refine Iff.trans ⟨fun h => h.comp (θ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)),
      fun h => ?_⟩ (contMDiff_copy_iff κ (N := TangentBundle (𝓡∂ 2) R)
        (g := fun b => θ b.1) (a := fun b => β (θ b.1) (surfaceDeriv θ b.1 b.2))).symm
    exact (h.comp (θ.symm.contMDiff.contMDiff_tangentMap (m := ∞) (by simp))).congr fun b =>
      mk_congr (θ.apply_symm_apply b.1).symm ((congrArg (β _) (surfaceDeriv_apply_symm θ b.1
        b.2)).trans (congrArg (fun t => β t b.2) (θ.apply_symm_apply b.1))).symm
  · have h (p : R) (v : EuclideanSpace ℝ (Fin 2)) :
        formsEquiv κ θ β p (i q p v) = -structureAt (upperStructure (j (m₀ + q.2)))
          (copy κ (θ p)) (formsEquiv κ θ β p v) ↔
        β (θ p) (turn (surfaceDeriv θ p v)) = -turn (β (θ p) (surfaceDeriv θ p v)) := by
      have h1 : surfaceDeriv θ p (i q p v) = turn (surfaceDeriv θ p v) := hθ p v
      rw [← (derivEquiv κ (θ p)).injective.eq_iff, map_neg, derivEquiv_apply κ _ (turn _), hm,
        surfaceDeriv_symm_turn hκ, structureAt_copy, ← h1]
      simp [formsEquiv, derivEquiv_apply]
    refine ⟨fun h' p v => (h p v).2 (h' _ _), fun h' t v => ?_⟩
    simpa [surfaceDeriv_apply_symm] using (h (θ.symm t) (surfaceDeriv θ.symm t v)).1 (h' _ _)
  · have h1 : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
          (fun q => (⟨q, x.2 q⟩ : TangentBundle (𝓡∂ 2) T)) ↔
        IsSmoothAlong (fun p => copy κ (θ p)) (fieldsEquiv V κ θ x).2 := by
      refine Iff.trans ⟨fun h => h.comp θ.contMDiff, fun h => ?_⟩
        (contMDiff_copy_iff κ (g := θ) (a := fun p => x.2 (θ p))).symm
      exact (h.comp θ.symm.contMDiff).congr fun t => mk_congr (θ.apply_symm_apply t).symm
        (congrArg x.2 (θ.apply_symm_apply t).symm)
    have h2 (t : T) : (fieldsEquiv V κ θ x).2 (θ.symm t) = derivEquiv κ t (x.2 t) := by
      simp [fieldsEquiv]
    have h3 (h : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
          (fun q => (⟨q, x.2 q⟩ : TangentBundle (𝓡∂ 2) T))) (s : S) (b : EuclideanSpace ℝ (Fin 2)) :
        fieldEquation x.2 (κ s) (surfaceDeriv κ s b) +
          turn (surfaceDeriv κ s (fderiv ℝ (fun m => j m s b) m x.1)) =
            β (κ s) (surfaceDeriv κ s b) ↔
        mapVariation (fun q _ => upperStructure (j (m₀ + q.2))) i q (fun p => copy κ (θ p))
          (0, (fieldsEquiv V κ θ x).1) (fieldsEquiv V κ θ x).2 (θ.symm (κ s))
            (surfaceDeriv θ.symm (κ s) (surfaceDeriv κ s b)) =
          formsEquiv κ θ β (θ.symm (κ s)) (surfaceDeriv θ.symm (κ s) (surfaceDeriv κ s b)) := by
      have h4 := mapVariation_eq hj hj' hb hi hd hm hκ hθ h (-x.1) (θ.symm (κ s))
        (surfaceDeriv θ.symm (κ s) (surfaceDeriv κ s b))
      have h5 : formsEquiv κ θ β (θ.symm (κ s))
          (surfaceDeriv θ.symm (κ s) (surfaceDeriv κ s b)) =
            derivEquiv κ (κ s) (β (κ s) (surfaceDeriv κ s b)) := by
        simp [formsEquiv, surfaceDeriv_apply_symm]
      rw [surfaceDeriv_apply_symm, θ.apply_symm_apply, κ.symm_apply_apply, surfaceDeriv_symm_apply,
        map_neg, map_neg, map_neg, sub_neg_eq_add] at h4
      rw [h5]
      exact (derivEquiv κ (κ s)).injective.eq_iff.symm.trans (Eq.congr_left h4).symm
    refine ⟨fun ⟨a, b, c, d⟩ => ⟨⟨h1.1 a, fun p hp => ?_⟩, ?_, fun p v => ?_⟩,
      fun ⟨⟨a, b⟩, c, d⟩ => ⟨h1.2 a, fun t ht => (im_derivEquiv_eq_zero_iff κ ht).1 (h2 t ▸
        b _ ((hθb t).2 ht)), fun s hs => ?_, fun s b => (h3 (h1.2 a) s b).2 (d _ _)⟩⟩
    · obtain ⟨t, rfl⟩ := θ.symm.surjective p
      exact h2 t ▸ (im_derivEquiv_eq_zero_iff κ ((hθb t).1 hp)).2 (b t ((hθb t).1 hp))
    · rintro p ⟨s, hs, hsp⟩
      rw [← θ.symm_apply_apply p, ← hsp, h2, c s hs, map_zero]
    · obtain ⟨s, hs : κ s = θ p⟩ := κ.surjective (θ p)
      have h4 := (h3 a s (surfaceDeriv κ.symm (κ s) (surfaceDeriv θ p v))).1 (d _ _)
      have h5 := surfaceDeriv_apply_symm κ (κ s) (surfaceDeriv θ p v)
      rw [κ.symm_apply_apply] at h5
      rwa [h5, hs, θ.symm_apply_apply, surfaceDeriv_symm_apply] at h4
    · exact (derivEquiv κ (κ s)).injective (by
        rw [← h2, map_zero, c _ ⟨s, hs, (θ.apply_symm_apply _).symm⟩])

end BareCurves.Double

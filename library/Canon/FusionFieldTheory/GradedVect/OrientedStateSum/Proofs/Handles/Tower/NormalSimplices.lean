/-
Simplices of bordisms of families of levels with the frames of their normal vectors.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.NormalSystem
import Canon.Lemmas.FusionFieldTheory.Closed.EquationSimplex

/-!
# Families of levels as simplices

The zero sets of a smooth family of functions on space, regular and submersive to the free
coordinates at every cut, are a simplex of planar bordisms with the frames of their normal
vectors, and their products with the last intervals are simplices of bordisms of three dimensions,
also after turning the coordinate `z` in a plane by a smooth angle.

## Main results

* `FusionFieldTheory.Handles.Tower.NormalFrames.exists_planeSimplex`: **the planar simplex.**
* `FusionFieldTheory.Handles.Tower.NormalFrames.exists_liftSimplex`: **the simplex of products.**
-/

open Bundle Module Set Function HigherBord
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- A nonzero vector orthogonal to a normal vector is the first of two such vectors that are
positive with it. -/
theorem exists_positivePlane (w : NormalVector) {a : EuclideanSpace ℝ (Fin 3)}
    (ha : inner ℝ w.1 a = 0) (ha0 : a ≠ 0) :
    ∃ b, inner ℝ w.1 b = 0 ∧ 0 < (Matrix.of fun r j : Fin 3 =>
      (![a, b, w.1] : Fin 3 → EuclideanSpace ℝ (Fin 3)) r j).det := by
  obtain ⟨b, hb0, hb1, hb2⟩ : ∃ b : EuclideanSpace ℝ (Fin 3),
      b 0 = w.1 1 * a 2 - w.1 2 * a 1 ∧ b 1 = w.1 2 * a 0 - w.1 0 * a 2 ∧
        b 2 = w.1 0 * a 1 - w.1 1 * a 0 :=
    ⟨WithLp.toLp 2 ![w.1 1 * a 2 - w.1 2 * a 1, w.1 2 * a 0 - w.1 0 * a 2,
      w.1 0 * a 1 - w.1 1 * a 0], rfl, rfl, rfl⟩
  have hi : ∀ x y : EuclideanSpace ℝ (Fin 3),
      inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  refine ⟨b, ?_, ?_⟩
  · rw [hi, hb0, hb1, hb2]
    ring
  · have hwa := mul_pos (real_inner_self_pos.2 ha0) (real_inner_self_pos.2 w.2)
    rw [hi] at ha
    rw [hi, hi] at hwa
    refine hwa.trans_eq ?_
    rw [Matrix.det_fin_three]
    simp [hb0, hb1, hb2]
    linear_combination (w.1 0 * a 0 + w.1 1 * a 1 + w.1 2 * a 2) * ha

/-- The differential in space of a smooth family of functions is the partial differential. -/
theorem fderiv_family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hG : ContDiff ℝ ∞ fun p : V × EuclideanSpace ℝ (Fin 3) => G p.1 p.2) (s : V)
    (q : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (G s) q = (fderiv ℝ (fun p : V × EuclideanSpace ℝ (Fin 3) => G p.1 p.2) (s, q)).comp
      (ContinuousLinearMap.inr ℝ V (EuclideanSpace ℝ (Fin 3))) :=
  ((hG.differentiable (by simp) (s, q)).hasFDerivAt.comp q (hasFDerivAt_prodMk_right s q)).fderiv

/-- The gradient of a smooth family of functions is continuous. -/
theorem continuous_gradient_family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hG : ContDiff ℝ ∞ fun p : V × EuclideanSpace ℝ (Fin 3) => G p.1 p.2) :
    Continuous fun p : V × EuclideanSpace ℝ (Fin 3) => ∇ (G p.1) p.2 := by
  refine ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
    ((hG.continuous_fderiv (by simp)).clm_comp (continuous_const
      (y := ContinuousLinearMap.inr ℝ V (EuclideanSpace ℝ (Fin 3)))))).congr fun p => ?_
  rw [gradient, fderiv_family hG]
  rfl

/-- The point of space under a point in the coordinates of a turned lift. -/
def turnedBase (θ : ℝ) : (Fin 2 → ℝ) × (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  spaceCoords.comp (((ContinuousLinearMap.pi fun _ : Fin 1 =>
      Real.cos θ • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
        Real.sin θ • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 3 → ℝ))).prod
    ((ContinuousLinearMap.pi (![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1] :
      Fin 2 → (Fin 3 → ℝ) →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 3 → ℝ))))

/-- The coordinate that vanishes on a turned lift. -/
def turnedRest (θ : ℝ) : (Fin 2 → ℝ) × (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (-Real.sin θ • (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) +
    Real.cos θ • (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 3 → ℝ))

/-- The point under a point depends smoothly on it and on the angle. -/
theorem contDiff_turnedBase :
    ContDiff ℝ ∞ fun z : ℝ × ((Fin 2 → ℝ) × (Fin 3 → ℝ)) => turnedBase z.1 z.2 := by
  have e : (fun z : ℝ × ((Fin 2 → ℝ) × (Fin 3 → ℝ)) => turnedBase z.1 z.2) = fun z =>
      spaceCoords (fun _ => Real.cos z.1 * z.2.1 0 + Real.sin z.1 * z.2.1 1,
        ![z.2.2 0, z.2.2 1]) := funext fun z => by
    refine congrArg spaceCoords (Prod.ext rfl (funext fun k => ?_))
    fin_cases k <;> rfl
  rw [e]
  refine spaceCoords.contDiff.comp (ContDiff.prodMk (contDiff_pi.2 fun _ => ?_)
    (contDiff_pi.2 fun k => ?_))
  · fun_prop
  · fin_cases k <;> · simp; fun_prop

/-- A turned lift lies over its point, with last coordinate zero. -/
theorem turnedBase_turnedLift (θ : ℝ) (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    turnedBase θ ((turnedLift θ a).1, ![a 1, a 0, c]) = a ∧
      turnedRest θ ((turnedLift θ a).1, ![a 1, a 0, c]) = 0 := by
  constructor
  · ext k
    fin_cases k <;> simp [turnedBase, turnedLift, spaceCoords]
    linear_combination (a 2) * Real.sin_sq_add_cos_sq θ
  · simp [turnedRest, turnedLift]
    ring

/-- A point with last coordinate zero is the lift of the point under it. -/
theorem turnedLift_turnedBase {θ : ℝ} {v : (Fin 2 → ℝ) × (Fin 3 → ℝ)} (hv : turnedRest θ v = 0) :
    v = ((turnedLift θ (turnedBase θ v)).1,
      ![turnedBase θ v 1, turnedBase θ v 0, v.2 2]) := by
  simp [turnedRest] at hv
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k <;>
    simp [turnedBase, turnedLift, spaceCoords]
  · linear_combination -(v.1 0) * Real.sin_sq_add_cos_sq θ - Real.sin θ * hv
  · linear_combination -(v.1 1) * Real.sin_sq_add_cos_sq θ + Real.cos θ * hv

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E'}

namespace NormalFrames

variable (N : NormalFrames φ φ' Φ f) {l : ℕ}
  {G : (Fin (l + 1) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ}

section Plane

variable [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] [MulAction (Matrix.rotationGroup 2) Q]

/-- The planar frames are injective on the plane. -/
theorem planeMap_eq_zero (w : NormalVector) {a : EuclideanSpace ℝ (Fin 3)} (ha : inner ℝ w.1 a = 0)
    (h : N.planeMap w a = 0) : a = 0 := by
  by_contra ha0
  obtain ⟨b, hb, hd⟩ := exists_positivePlane w ha ha0
  obtain ⟨y, hy⟩ := N.plane_positive w a b ha hb hd
  have hli := y.linearIndependent_vec
  obtain ⟨x, v, hv⟩ := y
  obtain rfl : N.planeBase w = x := congrArg TotalSpace.proj (hy 0)
  exact hli.ne_zero 0 ((TotalSpace.mk_inj.1 (hy 0)).symm.trans h)

/-- **The planar simplex of a family of levels.** Where a smooth family of functions on space
vanishes in the boxes it is bounded, regular and submersive to the free coordinates at every cut;
so its zero sets are a simplex with the frames of their normal vectors. -/
theorem exists_planeSimplex
    (hG : ContDiff ℝ ∞ fun p : (Fin (l + 1) → ℝ) × EuclideanSpace ℝ (Fin 3) => G p.1 p.2)
    {K : Fin 2 → ℕ} (I : ∀ i, IntSimplex (K i) l) {R : ℝ}
    (hR : ∀ (s : ExtSimplex l) q, ((planeCoords q).2, s) ∈ boxFamily I → G s.1 q = 0 → |q 2| ≤ R)
    (hreg : ∀ (s : ExtSimplex l) q, ((planeCoords q).2, s) ∈ boxFamily I → G s.1 q = 0 →
      fderiv ℝ (G s.1) q ≠ 0)
    (hcut : ∀ (s : ExtSimplex l) q, ((planeCoords q).2, s) ∈ boxFamily I → G s.1 q = 0 →
      ∀ i j, (I i).a j s ≤ (planeCoords q).2 i → (planeCoords q).2 i ≤ (I i).b j s →
      ∃ a, fderiv ℝ (G s.1) q a ≠ 0 ∧ ∀ i', i ≤ i' → (planeCoords a).2 i' = 0) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 2)) E 1 2 2 K l, σ.I = I ∧
      σ.graphInf = N.planeGraph (fun s => G s.1) I := by
  let pt : Ambient 1 2 l →L[ℝ] EuclideanSpace ℝ (Fin 3) := spaceCoords.comp
    ((ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let sp : Ambient 1 2 l →L[ℝ] Fin (l + 1) → ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let F : Ambient 1 2 l → Fin 1 → ℝ := fun v _ => G (sp v) (pt v)
  have hF : ContDiff ℝ ∞ F :=
    contDiff_pi.2 fun _ => hG.comp (sp.contDiff.prodMk pt.contDiff)
  have hdF : ∀ (v : Ambient 1 2 l) (u : Fin 1 → ℝ) (t : Fin 2 → ℝ),
      fderiv ℝ F v (u, t, 0) = fun _ => fderiv ℝ (G (sp v)) (pt v) (spaceCoords (u, t)) :=
    fun v u t => by
    have h : HasFDerivAt F (ContinuousLinearMap.pi fun _ : Fin 1 =>
        (fderiv ℝ (fun p : (Fin (l + 1) → ℝ) × EuclideanSpace ℝ (Fin 3) => G p.1 p.2)
          (sp v, pt v)).comp (sp.prod pt)) v :=
      hasFDerivAt_pi.2 fun _ => (hG.differentiable (by simp) _).hasFDerivAt.comp
        (f := fun v => (sp v, pt v)) v (sp.hasFDerivAt.prodMk pt.hasFDerivAt)
    rw [h.fderiv, fderiv_family hG]
    rfl
  have hback : ∀ a, spaceCoords ((planeCoords a).1, (planeCoords a).2) = a :=
    spaceCoords_planeCoords
  have hplane : ∀ p : (Fin 1 → ℝ) × (Fin 2 → ℝ), planeCoords (spaceCoords p) = p := fun p => by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [planeCoords, spaceCoords]
    · fin_cases j <;> simp [planeCoords, spaceCoords]
  have hbox : ∀ x : Total 1 2 l, x.2 ∈ boxFamily I →
      ((planeCoords (pt x.toAmbient)).2, x.2.2) ∈ boxFamily I := fun x hx => by
    rw [show planeCoords (pt x.toAmbient) = (x.1, x.2.1) from hplane _]
    exact hx
  have hsol : ∀ (x : Total 1 2 l) a, fderiv ℝ (G x.2.2.1) (pt x.toAmbient) a ≠ 0 →
      ∀ y : Fin 1 → ℝ, ∃ r : ℝ, fderiv ℝ F x.toAmbient
        ((r • planeCoords a).1, (r • planeCoords a).2, 0) = y := fun x a ha y => by
    refine ⟨y 0 / fderiv ℝ (G x.2.2.1) (pt x.toAmbient) a, ?_⟩
    rw [hdF, Prod.mk.eta, map_smul, spaceCoords_planeCoords, map_smul, smul_eq_mul]
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact div_mul_cancel₀ _ ha
  let M := {x : Total 1 2 l // x.2 ∈ boxFamily I ∧ F x.toAmbient = 0}
  have hne : ∀ x : M, ∇ (G x.1.2.2.1) (pt x.1.toAmbient) ≠ 0 := fun x h0 => by
    refine hreg x.1.2.2 _ (hbox _ x.2.1) (congrFun x.2.2 0) ?_
    rw [gradient] at h0
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.map_eq_zero_iff.1 h0
  have hamb : Continuous (Total.toAmbient : Total 1 2 l → Ambient 1 2 l) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  let w : M → NormalVector := fun x => ⟨_, hne x⟩
  have hw : Continuous w :=
    ((continuous_gradient_family hG).comp ((sp.continuous.comp (hamb.comp
      continuous_subtype_val)).prodMk (pt.continuous.comp (hamb.comp
        continuous_subtype_val)))).subtype_mk _
  obtain ⟨σ, hI, -, hσ⟩ := exists_kernelSimplex (E := E) hF I
    ((Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := max R 0)).subset (by
      rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
      intro j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      refine le_max_of_le_left ?_
      simpa [pt, spaceCoords, Total.toAmbient] using
        hR x.2.2 _ (hbox x h1) (congrFun h2 0)))
    (fun x h1 h2 y => by
      obtain ⟨a, ha⟩ : ∃ a, fderiv ℝ (G x.2.2.1) (pt x.toAmbient) a ≠ 0 := by
        by_contra! h
        exact hreg x.2.2 _ (hbox x h1) (congrFun h2 0) (ContinuousLinearMap.ext h)
      obtain ⟨r, hr⟩ := hsol x a ha y
      exact ⟨_, _, hr⟩)
    (fun x h1 h2 i j h3 h4 y => by
      have hx : (planeCoords (pt x.toAmbient)).2 i = x.2.1 i :=
        congrArg (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) => p.2 i) (hplane _)
      obtain ⟨a, ha, ha'⟩ := hcut x.2.2 _ (hbox x h1) (congrFun h2 0) i j (h3.trans_eq hx.symm)
        (hx.trans_le h4)
      obtain ⟨r, hr⟩ := hsol x a ha y
      exact ⟨_, _, fun i' hi => by simp [ha' i' hi], hr⟩)
    (g := fun x => N.planeBase (w x)) (N.continuous_planeBase.comp hw)
    (fun x => (N.planeMap (w x)).comp spaceCoords.toLinearMap)
    (N.continuous_planeMap.comp ((hw.comp continuous_fst).prodMk
      (spaceCoords.continuous.comp continuous_snd)))
    fun x v hv h => by
      rw [hdF] at hv
      refine LeftInverse.injective hplane ?_
      rw [map_zero]
      exact N.planeMap_eq_zero (w x) (inner_gradient_eq_zero (congrFun hv 0)) h
  refine ⟨σ, hI, hσ.trans (Set.ext fun z => ⟨?_, ?_⟩)⟩
  · rintro ⟨x, v, hv, rfl⟩
    refine ⟨x.1.2.2, pt x.1.toAmbient, spaceCoords v, hne x, congrFun x.2.2 0, hbox _ x.2.1,
      (congrFun ((hdF _ _ _).symm.trans hv) 0), ?_⟩
    rw [show planeCoords (pt x.1.toAmbient) = (x.1.1, x.1.2.1) from hplane _, hplane]
    rfl
  · rintro ⟨s, q, a, hq, hT, hb, ha, rfl⟩
    let x : Total 1 2 l := ((planeCoords q).1, (planeCoords q).2, s)
    have hpx : pt x.toAmbient = q := hback q
    have hFx : F x.toAmbient = 0 := funext fun _ => by
      show G s.1 (pt x.toAmbient) = 0
      rw [hpx]
      exact hT
    refine ⟨⟨x, hb, hFx⟩, planeCoords a, (hdF _ _ _).trans (funext fun _ => ?_), ?_⟩
    · show fderiv ℝ (G s.1) (pt x.toAmbient) (spaceCoords (planeCoords a)) = 0
      rw [hpx, spaceCoords_planeCoords, ha]
    · refine Prod.ext rfl ?_
      have hwx : w ⟨x, hb, hFx⟩ = ⟨_, hq⟩ :=
        Subtype.ext (congrArg (fun y => ∇ (G s.1) y) hpx)
      show _ = TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) _ (N.planeMap _ (spaceCoords _))
      rw [spaceCoords_planeCoords, hwx]

end Plane

section Lift

variable [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  [MulAction (Matrix.rotationGroup 3) Q']

/-- The paths of frames are injective on the plane and the line. -/
theorem spaceMap_eq_zero (i : Fin 2) (t : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (w : NormalVector)
    {a : EuclideanSpace ℝ (Fin 3)} (ha : inner ℝ w.1 a = 0) {c : ℝ}
    (h : N.spaceMap i (t, q, w) (a, c) = 0) : a = 0 ∧ c = 0 := by
  by_cases ha0 : a = 0
  · refine ⟨ha0, ?_⟩
    by_contra hc
    obtain ⟨b₀, hb₀, hb0⟩ : ∃ b : EuclideanSpace ℝ (Fin 3), inner ℝ w.1 b = 0 ∧ b ≠ 0 := by
      by_cases h0 : w.1 0 = 0 ∧ w.1 1 = 0
      · exact ⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.inner_single_right, h0.1],
          fun e => one_ne_zero (α := ℝ) (by simpa using congrArg (fun v => v 0) e)⟩
      · refine ⟨WithLp.toLp 2 ![-w.1 1, w.1 0, 0], ?_, fun e => h0 ?_⟩
        · simp [PiLp.inner_apply, Fin.sum_univ_three]
          ring
        · exact ⟨by simpa using congrArg (fun v => v 1) e,
            by simpa using congrArg (fun v => v 0) e⟩
    obtain ⟨b, hb, hd⟩ := exists_positivePlane w hb₀ hb0
    obtain ⟨y, hy⟩ := N.space_positive i t q w b₀ b hb₀ hb hd
    have hli := y.linearIndependent_vec
    obtain ⟨x, v, hv⟩ := y
    obtain rfl : N.spaceBase i (t, q, w) = x := congrArg TotalSpace.proj (hy 0)
    refine hli.ne_zero 2 ((TotalSpace.mk_inj.1 (hy 2)).symm.trans ?_)
    have h' : c • N.spaceMap i (t, q, w) ((0, 1) : EuclideanSpace ℝ (Fin 3) × ℝ) = 0 := by
      rw [← map_smul, ← h, ha0]
      exact congrArg _ (Prod.ext (smul_zero c) (mul_one c))
    exact (smul_eq_zero.1 h').resolve_left hc
  · exfalso
    obtain ⟨b, hb, hd⟩ := exists_positivePlane w ha ha0
    obtain ⟨y, hy⟩ := N.space_positive i t q w a b ha hb hd
    have hli := y.linearIndependent_vec
    obtain ⟨x, v, hv⟩ := y
    obtain rfl : N.spaceBase i (t, q, w) = x := congrArg TotalSpace.proj (hy 0)
    have e : v = fun r => N.spaceMap i (t, q, w) (![(a, 0), (b, 0), (0, 1)] r) :=
      funext fun r => (TotalSpace.mk_inj.1 (hy r)).symm
    have hs : N.spaceMap i (t, q, w) (a, c) = N.spaceMap i (t, q, w) (a, 0) +
        c • N.spaceMap i (t, q, w) (0, 1) := by
      rw [← map_smul, ← map_add]
      exact congrArg _ (Prod.ext (by simp) (by simp))
    have hz := Fintype.linearIndependent_iff.1 hli ![1, 0, c] (by
      simpa [e, Fin.sum_univ_three, ← hs] using h)
    exact one_ne_zero (α := ℝ) (hz 0)

/-- **The simplex of products of a family of levels.** The zero sets of a family as in the
planar simplex, times the last intervals and with the coordinate `z` turned by a smooth angle, are
a simplex with the paths of frames at a continuous time. -/
theorem exists_liftSimplex (i : Fin 2)
    (hG : ContDiff ℝ ∞ fun p : (Fin (l + 1) → ℝ) × EuclideanSpace ℝ (Fin 3) => G p.1 p.2)
    {θ τ : (Fin (l + 1) → ℝ) → ℝ} (hθ : ContDiff ℝ ∞ θ) (hτ : Continuous τ)
    {K : Fin 3 → ℕ} (I : ∀ j, IntSimplex (K j) l) {R : ℝ}
    (hR : ∀ (s : ExtSimplex l) (q : EuclideanSpace ℝ (Fin 3)) t,
      (![q 1, q 0, t], s) ∈ boxFamily I → G s.1 q = 0 → |q 2| ≤ R)
    (hreg : ∀ (s : ExtSimplex l) (q : EuclideanSpace ℝ (Fin 3)) t,
      (![q 1, q 0, t], s) ∈ boxFamily I → G s.1 q = 0 → fderiv ℝ (G s.1) q ≠ 0)
    (hcut : ∀ (s : ExtSimplex l) (q : EuclideanSpace ℝ (Fin 3)) t,
      (![q 1, q 0, t], s) ∈ boxFamily I → G s.1 q = 0 → ∀ j k,
      (I j).a k s ≤ ![q 1, q 0, t] j → ![q 1, q 0, t] j ≤ (I j).b k s →
      ∃ a : EuclideanSpace ℝ (Fin 3), fderiv ℝ (G s.1) q a ≠ 0 ∧
        ∀ j', j ≤ j' → (![a 1, a 0, 0] : Fin 3 → ℝ) j' = 0) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 3)) E' 2 3 3 K l, σ.I = I ∧
      σ.graphInf = N.liftGraph i (fun s => G s.1) (fun s => θ s.1) (fun s => τ s.1) I := by
  let sp : Ambient 2 3 l →L[ℝ] Fin (l + 1) → ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let pt : Ambient 2 3 l → EuclideanSpace ℝ (Fin 3) := fun v =>
    turnedBase (θ (sp v)) (v.1, v.2.1)
  let rest : Ambient 2 3 l → ℝ := fun v => turnedRest (θ (sp v)) (v.1, v.2.1)
  have hcoord : ContDiff ℝ ∞ fun v : Ambient 2 3 l => (v.1, v.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hsθ : ContDiff ℝ ∞ fun v : Ambient 2 3 l => θ (sp v) := hθ.comp sp.contDiff
  have hpt : ContDiff ℝ ∞ pt :=
    contDiff_turnedBase.comp (f := fun v : Ambient 2 3 l => (θ (sp v), v.1, v.2.1))
      (hsθ.prodMk hcoord)
  let F : Ambient 2 3 l → Fin 2 → ℝ := fun v => ![G (sp v) (pt v), rest v]
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_pi.2 fun k => ?_
    fin_cases k
    · exact hG.comp (sp.contDiff.prodMk hpt)
    · simp only [F, rest, turnedRest]
      simp
      fun_prop
  have hdF : ∀ (v : Ambient 2 3 l) (u : Fin 2 → ℝ) (t : Fin 3 → ℝ), fderiv ℝ F v (u, t, 0) =
      ![fderiv ℝ (G (sp v)) (pt v) (turnedBase (θ (sp v)) (u, t)),
        turnedRest (θ (sp v)) (u, t)] := fun v u t => by
    let ι : (Fin 2 → ℝ) × (Fin 3 → ℝ) →L[ℝ] Ambient 2 3 l :=
      (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).prod 0)
    have hv : ι (v.1, v.2.1) + (0, 0, v.2.2) = v := by simp [ι]
    have h1 : HasFDerivAt (fun p => F (ι p + (0, 0, v.2.2))) ((fderiv ℝ F v).comp ι)
        (v.1, v.2.1) := by
      have h : HasFDerivAt F (fderiv ℝ F v) (ι (v.1, v.2.1) + (0, 0, v.2.2)) := by
        rw [hv]
        exact (hF.differentiable (by simp) v).hasFDerivAt
      exact h.comp (f := fun p => ι p + (0, 0, v.2.2)) _ (ι.hasFDerivAt.add_const _)
    have h2 : HasFDerivAt (fun p => F (ι p + (0, 0, v.2.2)))
        (ContinuousLinearMap.pi ![(fderiv ℝ (G (sp v)) (pt v)).comp (turnedBase (θ (sp v))),
          turnedRest (θ (sp v))]) (v.1, v.2.1) := by
      have hs : ∀ p, sp (ι p + (0, 0, v.2.2)) = sp v := fun p => by simp [sp, ι]
      refine hasFDerivAt_pi'.2 fun k => ?_
      fin_cases k
      · simp only [F, pt, hs, ι]
        simp
        exact ((hG.comp (contDiff_prodMk_right (sp v))).differentiable (by simp)
          _).hasFDerivAt.comp (v.1, v.2.1) (turnedBase (θ (sp v))).hasFDerivAt
      · simp only [F, rest, hs, ι]
        simp
        exact (turnedRest (θ (sp v))).hasFDerivAt
    refine (congrArg (fun T => T (u, t)) (h1.unique h2)).trans (funext fun k => ?_)
    fin_cases k <;> rfl
  let lift : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ → (Fin 2 → ℝ) × (Fin 3 → ℝ) := fun θ a c =>
    ((turnedLift θ a).1, ![a 1, a 0, c])
  have hbox : ∀ x : Total 2 3 l, x.2 ∈ boxFamily I →
      (![pt x.toAmbient 1, pt x.toAmbient 0, x.2.1 2], x.2.2) ∈ boxFamily I := fun x hx => by
    convert hx using 1
    refine Prod.ext (funext fun k => ?_) rfl
    fin_cases k <;> simp [pt, turnedBase, spaceCoords, Total.toAmbient]
  have hsol : ∀ (x : Total 2 3 l) a, fderiv ℝ (G x.2.2.1) (pt x.toAmbient) a ≠ 0 →
      ∀ y : Fin 2 → ℝ, ∃ r : ℝ, fderiv ℝ F x.toAmbient
        (y 1 • ![-Real.sin (θ x.2.2.1), Real.cos (θ x.2.2.1)] + r • (lift (θ x.2.2.1) a 0).1,
          r • (lift (θ x.2.2.1) a 0).2, 0) = y := fun x a ha y => by
    refine ⟨y 0 / fderiv ℝ (G x.2.2.1) (pt x.toAmbient) a, ?_⟩
    rw [hdF, show sp x.toAmbient = x.2.2.1 from rfl]
    set r := y 0 / fderiv ℝ (G x.2.2.1) (pt x.toAmbient) a
    obtain ⟨h1, h2⟩ := turnedBase_turnedLift (θ x.2.2.1) a 0
    have e : (y 1 • ![-Real.sin (θ x.2.2.1), Real.cos (θ x.2.2.1)] +
        r • (lift (θ x.2.2.1) a 0).1, r • (lift (θ x.2.2.1) a 0).2) =
        y 1 • ((![-Real.sin (θ x.2.2.1), Real.cos (θ x.2.2.1)], 0) :
          (Fin 2 → ℝ) × (Fin 3 → ℝ)) + r • lift (θ x.2.2.1) a 0 := Prod.ext rfl (by simp)
    have h3 : turnedBase (θ x.2.2.1) ((![-Real.sin (θ x.2.2.1), Real.cos (θ x.2.2.1)], 0) :
        (Fin 2 → ℝ) × (Fin 3 → ℝ)) = 0 := by
      ext k
      fin_cases k <;> simp [turnedBase, spaceCoords]
      ring
    have h4 : turnedRest (θ x.2.2.1) ((![-Real.sin (θ x.2.2.1), Real.cos (θ x.2.2.1)], 0) :
        (Fin 2 → ℝ) × (Fin 3 → ℝ)) = 1 := by
      simp [turnedRest]
      linear_combination Real.sin_sq_add_cos_sq (θ x.2.2.1)
    rw [e]
    simp only [lift, map_add, map_smul, h1, h2, h3, h4]
    funext k
    fin_cases k <;> simp [r, div_mul_cancel₀ _ ha]
  let M := {x : Total 2 3 l // x.2 ∈ boxFamily I ∧ F x.toAmbient = 0}
  have hne : ∀ x : M, ∇ (G x.1.2.2.1) (pt x.1.toAmbient) ≠ 0 := fun x h0 => by
    refine hreg x.1.2.2 _ _ (hbox _ x.2.1) (congrFun x.2.2 0) ?_
    rw [gradient] at h0
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.map_eq_zero_iff.1 h0
  have hamb : Continuous (Total.toAmbient : Total 2 3 l → Ambient 2 3 l) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have hM : Continuous fun x : M => x.1.toAmbient := hamb.comp continuous_subtype_val
  let w : M → ℝ × EuclideanSpace ℝ (Fin 3) × NormalVector := fun x =>
    (τ x.1.2.2.1, pt x.1.toAmbient, ⟨_, hne x⟩)
  have hw : Continuous w := (hτ.comp (sp.continuous.comp hM)).prodMk
    ((hpt.continuous.comp hM).prodMk (((continuous_gradient_family hG).comp
      ((sp.continuous.comp hM).prodMk (hpt.continuous.comp hM))).subtype_mk _))
  obtain ⟨σ, hI, -, hσ⟩ := exists_kernelSimplex (E := E') hF I
    ((Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := max R 0)).subset (by
      rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
      intro k
      have hu := congrArg Prod.fst (turnedLift_turnedBase (congrFun h2 1))
      have hz : |pt (Total.toAmbient x) 2| ≤ R := hR x.2.2 _ _ (hbox x h1) (congrFun h2 0)
      refine le_max_of_le_left (le_trans ?_ hz)
      rw [show x.1 k = (turnedLift (θ x.2.2.1) (pt (Total.toAmbient x))).1 k from congrFun hu k]
      fin_cases k <;> simp [turnedLift]
      · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
      · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)))
    (fun x h1 h2 y => by
      obtain ⟨a, ha⟩ : ∃ a, fderiv ℝ (G x.2.2.1) (pt x.toAmbient) a ≠ 0 := by
        by_contra! h
        exact hreg x.2.2 _ _ (hbox x h1) (congrFun h2 0) (ContinuousLinearMap.ext h)
      obtain ⟨r, hr⟩ := hsol x a ha y
      exact ⟨_, _, hr⟩)
    (fun x h1 h2 j k h3 h4 y => by
      have hx : (![pt x.toAmbient 1, pt x.toAmbient 0, x.2.1 2] : Fin 3 → ℝ) = x.2.1 := by
        funext k
        fin_cases k <;> simp [pt, turnedBase, spaceCoords, Total.toAmbient]
      obtain ⟨a, ha, ha'⟩ := hcut x.2.2 _ _ (hbox x h1) (congrFun h2 0) j k
        (by rw [hx]; exact h3) (by rw [hx]; exact h4)
      obtain ⟨r, hr⟩ := hsol x a ha y
      exact ⟨_, _, fun j' hj => by simp [lift, ha' j' hj], hr⟩)
    (g := fun x => N.spaceBase i (w x)) ((N.continuous_spaceBase i).comp hw)
    (fun x => (N.spaceMap i (w x)).comp ((turnedBase (θ x.1.2.2.1)).prod
      ((ContinuousLinearMap.proj 2).comp (ContinuousLinearMap.snd ℝ _ _))).toLinearMap)
    ((N.continuous_spaceMap i).comp ((hw.comp continuous_fst).prodMk
      ((contDiff_turnedBase.continuous.comp ((hθ.continuous.comp (sp.continuous.comp
        (hM.comp continuous_fst))).prodMk continuous_snd)).prodMk
          ((continuous_apply 2).comp (continuous_snd.comp continuous_snd)))))
    fun x v hv h => by
      rw [hdF] at hv
      obtain ⟨h1, h2⟩ := N.spaceMap_eq_zero i _ _ _
        (inner_gradient_eq_zero (congrFun hv 0)) h
      change turnedBase (θ x.1.2.2.1) v = 0 at h1
      refine (turnedLift_turnedBase (v := v) (congrFun hv 1)).trans ?_
      rw [show (θ (sp x.1.toAmbient)) = θ x.1.2.2.1 from rfl, h1]
      simp [show v.2 2 = 0 from h2]
  refine ⟨σ, hI, hσ.trans (Set.ext fun z => ⟨?_, ?_⟩)⟩
  · rintro ⟨x, v, hv, rfl⟩
    rw [hdF] at hv
    refine ⟨x.1.2.2, pt x.1.toAmbient, turnedBase (θ x.1.2.2.1) v, x.1.2.1 2, v.2 2, hne x,
      congrFun x.2.2 0, hbox _ x.2.1, congrFun hv 0, ?_⟩
    have ex := turnedLift_turnedBase (congrFun x.2.2 1)
    have ev := turnedLift_turnedBase (congrFun hv 1)
    refine Prod.ext (Prod.ext (congrArg (fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) =>
      Total.toInf ((p.1, p.2, x.1.2.2) : Total 2 3 l)) ex) ?_) rfl
    exact congrArg (extendZeroProd 2 3) ev
  · rintro ⟨s, q, a, t, c, hq, hT, hb, ha, rfl⟩
    let x : Total 2 3 l := ((turnedLift (θ s.1) q).1, ![q 1, q 0, t], s)
    obtain ⟨hq1, hq2⟩ := turnedBase_turnedLift (θ s.1) q t
    obtain ⟨ha1, ha2⟩ := turnedBase_turnedLift (θ s.1) a c
    have hFx : F x.toAmbient = 0 := funext fun k => by
      fin_cases k
      · show G s.1 (turnedBase _ _) = 0
        exact (congrArg (G s.1) hq1).trans hT
      · exact hq2
    refine ⟨⟨x, hb, hFx⟩, lift (θ s.1) a c, (hdF _ _ _).trans (funext fun k => ?_), ?_⟩
    · fin_cases k
      · show fderiv ℝ (G s.1) (turnedBase (θ s.1) _) (turnedBase (θ s.1) _) = 0
        exact (congrArg₂ (fun p b => fderiv ℝ (G s.1) p b) hq1 ha1).trans ha
      · exact ha2
    · refine Prod.ext rfl ?_
      have hwx : w ⟨x, hb, hFx⟩ = (τ s.1, q, ⟨_, hq⟩) :=
        Prod.ext rfl (Prod.ext hq1 (Subtype.ext (congrArg (fun y => ∇ (G s.1) y) hq1)))
      show _ = TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _
        (N.spaceMap i _ (turnedBase _ _, c))
      rw [hwx]
      exact congrArg (fun b => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _
        (N.spaceMap i _ (b, c))) ha1.symm

end Lift

end NormalFrames

end FusionFieldTheory.Handles.Tower

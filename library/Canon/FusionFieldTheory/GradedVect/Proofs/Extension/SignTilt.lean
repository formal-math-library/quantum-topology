/-
The signs of the tilts of framed bordisms.
-/
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.UpperTilt
import Canon.CobordismLow.Structured.Proofs.Opens.Deform
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.OrientedTheory

/-!
# The signs of tilts

A framed bordism tilted to a height `±1` has values on slices whose class of signs does not change,
up to a path, when the last times of the frame are scaled to zero. There it is the class of the
frame with the sign of the height. So the upper tilt followed by the signs is joined to forgetting
a frame to the positive sign, and the tilt to height minus one to forgetting it to the negative one.

## Main definitions

* `FusionFieldTheory.Extension.scaledTilt`: tilts with the last times of the frame scaled.
* `FusionFieldTheory.Extension.framesPath`: a path of maps of values of frames, on bordisms.
* `FusionFieldTheory.Extension.signTiltPath`: the path of diagrams of bordisms of surfaces.

## Main results

* `FusionFieldTheory.Extension.ι₀_signTiltPath_tilt`: it starts at the signs of the tilt.
* `FusionFieldTheory.Extension.ι₀_signTiltPath_upperTilt`: or of the upper tilt.
* `FusionFieldTheory.Extension.ι₁_signTiltPath`: it ends at forgetting the frame to a sign.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat Canon Canon.Bordism
open CobordismLow.Opens (fieldBord fieldBordMap value)
open CobordismGeneral.Slices
open CobordismGeneral.Values
open scoped unitInterval

noncomputable section

namespace FusionFieldTheory.Extension

variable {n : ℕ} (a : {x : ℝ // x * x = 1})

/-- A sign is not zero. -/
theorem sign_ne_zero : a.1 ≠ 0 := fun h ↦ by simpa [h] using a.2

/-- The last times of a frame scaled by a factor, completed by a height. -/
def scaledTimes (z : ℝ × (Fin (n + 1) → Ambient (n + 1))) : LastTimes (n + 1) :=
  ⟨(Fin.snoc (fun i ↦ z.1 * (z.2 i).2 (Fin.last n)) a.1 : Fin (n + 1 + 1) → ℝ), fun h ↦
    sign_ne_zero a (by simpa using congrFun h (Fin.last (n + 1)))⟩

/-- The tilt with the last times of the frame scaled by a factor. -/
def scaledTilt : C(ℝ × (Fin (n + 1) → Ambient (n + 1)), (slicedType (n + 1)).Value) :=
  ⟨fun z ↦ (graphVector (Fin.last (n + 1)) (scaledTimes a z).1 z.2, scaledTimes a z), by
    have hb : Continuous fun z : ℝ × (Fin (n + 1) → Ambient (n + 1)) ↦
        (scaledTimes a z).1 := continuous_pi <| Fin.lastCases
      (by simpa [scaledTimes] using continuous_const) fun i ↦ by
        simp only [scaledTimes, Fin.snoc_castSucc]
        exact continuous_fst.mul ((continuous_apply (Fin.last n)).comp
          (continuous_snd.comp ((continuous_apply i).comp continuous_snd)))
    refine Continuous.prodMk (continuous_pi <| Fin.lastCases ?_ fun i ↦ ?_) (hb.subtype_mk _)
    · simp only [graphVector_self]
      refine (((continuous_apply (Fin.last (n + 1))).comp hb).inv₀ fun z ↦ ?_).neg.smul
        (continuous_finsetSum _ fun i _ ↦ ((continuous_apply _).comp hb).smul
          ((continuous_apply i).comp continuous_snd))
      simpa [scaledTimes] using sign_ne_zero a
    · simp only [graphVector_last, Fin.snoc_castSucc]
      exact (continuous_apply i).comp continuous_snd⟩

/-- With factor one this is the tilt. -/
theorem scaledTilt_one (w : (Fin (n + 1) → Ambient (n + 1))) :
    scaledTilt a (1, w) = tiltValue a.1 (sign_ne_zero a) w := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change graphVector _ (scaledTimes a (1, w)).1 w = Fin.snoc w _
    simp [graphVector_last, scaledTimes]
  · change (scaledTimes a (1, w)).1 = tiltVector a.1 w
    simp [scaledTimes, tiltVector]

/-- With factor minus one and positive height it is the upper tilt. -/
theorem scaledTilt_neg_one (w : (Fin (n + 1) → Ambient (n + 1))) :
    scaledTilt ⟨1, one_mul 1⟩ (-1, w) = descendValue (tiltValue 1 one_ne_zero w) := by
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change graphVector _ (scaledTimes _ (-1, w)).1 w =
      fun j ↦ timeSign (Fin.last (n + 1)) j • (tiltValue 1 one_ne_zero w).1 j
    funext j
    induction j using Fin.lastCases with
    | last =>
      change _ = timeSign (Fin.last (n + 1)) (Fin.last (n + 1)) •
        (Fin.snoc w (-(1 : ℝ)⁻¹ • ∑ i, (w i).2 (Fin.last n) • w i) : Fin (n + 1 + 1) → _) _
      simp [scaledTimes]
    | cast i =>
      change _ = timeSign (Fin.last (n + 1)) i.castSucc •
        (Fin.snoc w (-(1 : ℝ)⁻¹ • ∑ i, (w i).2 (Fin.last n) • w i) : Fin (n + 1 + 1) → _) _
      simp [graphVector_last, timeSign_of_ne _ (Fin.castSucc_ne_last i)]
  · change (scaledTimes _ (-1, w)).1 =
      fun j ↦ -(timeSign (Fin.last (n + 1)) j * tiltVector 1 w j)
    funext j
    induction j using Fin.lastCases with
    | last => simp [scaledTimes, tiltVector]
    | cast i => simp [scaledTimes, tiltVector, timeSign_of_ne _ (Fin.castSucc_ne_last i)]

/-- A frame of a subspace gives admissible values. -/
theorem isAdmissible_scaledTilt (s : ℝ) {W : Submodule ℝ (Ambient (n + 1))}
    {w : Fin (n + 1) → Ambient (n + 1)} (hw : LinearIndependent ℝ w)
    (hspan : Submodule.span ℝ (range w) = W) :
    (slicedType (n + 1)).IsAdmissible W (scaledTilt a (s, w)) :=
  isAdmissible_graphVector _ hw hspan _ (by simpa [scaledTimes] using sign_ne_zero a)

/-- The stable frame which keeps the frame and has the height as direction. -/
def heightFrame : StableFrames (n + 1) :=
  (⟨Matrix.diagonal (Fin.snoc (fun _ ↦ (1 : ℝ)) a.1), (Matrix.mem_orthogonalGroup_iff _ _).2 (by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun j ↦ ?_)
    induction j using Fin.lastCases with
    | last => simpa using a.2
    | cast i => simp)⟩ : Matrix.orthogonalGroup (Fin (n + 2)) ℝ)

/-- **With factor zero the sign of the tilt is the frame with the sign of the height.** -/
theorem signValue_scaledTilt_zero (w : (Fin (n + 1) → Ambient (n + 1))) :
    signValue (scaledTilt a (0, w)) = pairWith (QuotientGroup.mk (signMatrix a)) w := by
  have hA : StableFrames.direction (heightFrame (n := n) a) =
      LastTimes.toDirections (scaledTilt a (0, w)).2 := by
    refine Subtype.ext (funext fun j ↦ ?_)
    change Matrix.diagonal (Fin.snoc (fun _ ↦ (1 : ℝ)) a.1) (Fin.last (n + 1)) j =
      ((Real.sqrt ((scaledTimes a (0, w)).1 ⬝ᵥ (scaledTimes a (0, w)).1))⁻¹ •
        (scaledTimes a (0, w)).1) j
    induction j using Fin.lastCases with
    | last => simp [scaledTimes, dotProduct, Fin.sum_univ_castSucc, a.2]
    | cast i =>
      simp [scaledTimes, Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last i).symm]
  have hpull : pullVectors (heightFrame a) (scaledTilt a (0, w)).1 = w := by
    funext i
    change ∑ j, Matrix.diagonal (Fin.snoc (fun _ ↦ (1 : ℝ)) a.1) i.castSucc j •
      graphVector (Fin.last (n + 1)) (scaledTimes a (0, w)).1 w j = w i
    simp [Matrix.diagonal_apply, graphVector_last]
  change CobordismLow.mapPoint frameSign frameSign_smul (classFun _) = _
  rw [classFun_eq _ (heightFrame a) hA, hpull]
  refine congrArg (fun s ↦ Quotient.mk _ (s, w)) (mk_eq_mk_of_det_eq ?_)
  rw [det_signMatrix, det_signMatrix]
  change (Matrix.diagonal (Fin.snoc (fun _ ↦ (1 : ℝ)) a.1)).det = a.1
  simp [Matrix.det_diagonal, Fin.prod_univ_castSucc]

/-- The class of the positive sign. -/
theorem mk_signMatrix_one :
    (QuotientGroup.mk (signMatrix ⟨1, one_mul 1⟩) : Signs (n + 1)) = QuotientGroup.mk 1 :=
  mk_eq_mk_of_det_eq ((det_signMatrix _).trans Matrix.det_one.symm)

section Deform

variable {E : FieldType (n + 1)} (v : C(I × (frameType (n + 1) (n + 1)).Value, E.Value))
  (hv : ∀ t (W : Submodule ℝ (Ambient (n + 1))) (w : Fin (n + 1) → Ambient (n + 1)),
    LinearIndependent ℝ w → Submodule.span ℝ (range w) = W → E.IsAdmissible W (v (t, w)))

/-- A family of maps of frames to values, as a path of maps of bordisms. -/
def framesPath : fieldBord (frameType (n + 1) (n + 1)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    fieldBord E where
  app d :=
    { app := fun L ↦ ↾fun z ↦
        let τ : StructuredFamily (fieldStructure (frameType (n + 1) (n + 1))) _ _ _ := z.1
        ⟨τ.family, ({
          value := fun p ↦ v (edgeParam z.2 p.1.2, value τ p)
          continuous_value := v.continuous.comp
            (((edgeParam z.2).continuous.comp
              (continuous_snd.comp continuous_subtype_val)).prodMk
              (τ.str : TangentField (frameType (n + 1) (n + 1)) τ.family.total).continuous_value)
          isAdmissible := fun p ↦ hv _ _ _
            ((τ.str : TangentField (frameType (n + 1) (n + 1)) τ.family.total).isAdmissible p).1
            (span_value_frame τ p) } : TangentField E τ.family.total)⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
        exact congrArg (fun t : I ↦ v (t, _)) (DFunLike.congr_fun (edgeParam_map f z.2) p.2) }
  naturality d d' u := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
    refine congrArg (fun t : I ↦ v (t, _)) (congrArg (edgeParam z.2) ?_)
    change p.2 = Canon.TopologicalSimplex.map (𝟙 _) (Canon.TopologicalSimplex.map (𝟙 _) p.2)
    simp only [Canon.TopologicalSimplex.map_id, ContinuousMap.id_apply]

/-- The values of the path at its start. -/
theorem ι₀_framesPath_eq {d : CobordismLow.Local.Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    (x : ((fieldBord (frameType (n + 1) (n + 1))).obj d).obj L)
    (y : ((fieldBord E).obj d).obj L) (hy : y.1 = x.1)
    (h : ∀ p (hp : p ∈ y.1.total) (hp' : p ∈ x.1.total),
      (y.2 : TangentField E _).value ⟨p, hp⟩ =
        v (0, (x.2 : TangentField (frameType (n + 1) (n + 1)) x.1.total).value ⟨p, hp'⟩)) :
    (SSet.ι₀ ≫ (framesPath v hv).app d).app L x = y :=
  StructuredFamily.eq_of_value_eq hy.symm fun p hp hp' ↦
    (congrArg (fun t : I ↦ v (t, _)) (Subtype.ext (edgeParam_ι₀ x p.2) : _ = (0 : I))).trans
      (h p hp' hp).symm

/-- The values of the path at its end. -/
theorem ι₁_framesPath_eq {d : CobordismLow.Local.Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    (x : ((fieldBord (frameType (n + 1) (n + 1))).obj d).obj L)
    (y : ((fieldBord E).obj d).obj L) (hy : y.1 = x.1)
    (h : ∀ p (hp : p ∈ y.1.total) (hp' : p ∈ x.1.total),
      (y.2 : TangentField E _).value ⟨p, hp⟩ =
        v (1, (x.2 : TangentField (frameType (n + 1) (n + 1)) x.1.total).value ⟨p, hp'⟩)) :
    (SSet.ι₁ ≫ (framesPath v hv).app d).app L x = y :=
  StructuredFamily.eq_of_value_eq hy.symm fun p hp hp' ↦
    (congrArg (fun t : I ↦ v (t, _)) (Subtype.ext (edgeParam_ι₁ x p.2) : _ = (1 : I))).trans
      (h p hp' hp).symm

/-- A map of bordisms with the values of the path at time zero is its start. -/
theorem ι₀_framesPath (f : fieldBord (frameType (n + 1) (n + 1)) ⟶ fieldBord E)
    (d : CobordismLow.Local.Index (n + 1))
    (h : ∀ (L : SimplexCategoryᵒᵖ) (x : ((fieldBord (frameType (n + 1) (n + 1))).obj d).obj L),
      ((f.app d).app L x).1 = x.1 ∧ ∀ p (hp : p ∈ ((f.app d).app L x).1.total)
        (hp' : p ∈ x.1.total), (((f.app d).app L x).2 : TangentField E _).value ⟨p, hp⟩ =
          v (0, (x.2 : TangentField (frameType (n + 1) (n + 1)) x.1.total).value ⟨p, hp'⟩)) :
    SSet.ι₀ ≫ (framesPath v hv).app d = f.app d :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    ι₀_framesPath_eq v hv x _ (h L x).1 (h L x).2

/-- A map of bordisms with the values of the path at time one is its end. -/
theorem ι₁_framesPath (f : fieldBord (frameType (n + 1) (n + 1)) ⟶ fieldBord E)
    (d : CobordismLow.Local.Index (n + 1))
    (h : ∀ (L : SimplexCategoryᵒᵖ) (x : ((fieldBord (frameType (n + 1) (n + 1))).obj d).obj L),
      ((f.app d).app L x).1 = x.1 ∧ ∀ p (hp : p ∈ ((f.app d).app L x).1.total)
        (hp' : p ∈ x.1.total), (((f.app d).app L x).2 : TangentField E _).value ⟨p, hp⟩ =
          v (1, (x.2 : TangentField (frameType (n + 1) (n + 1)) x.1.total).value ⟨p, hp'⟩)) :
    SSet.ι₁ ≫ (framesPath v hv).app d = f.app d :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    ι₁_framesPath_eq v hv x _ (h L x).1 (h L x).2

end Deform

variable (s : ℝ)

/-- The signs of the tilts with factors falling from `s` to zero. -/
def signTiltValue : C(I × (frameType 2 2).Value,
    (structureClassType 2 (Signs 2)).Value) :=
  (signValue.comp (scaledTilt (n := 1) a)).comp
    ⟨fun z ↦ ((1 - (z.1 : ℝ)) * s, z.2),
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        continuous_const).prodMk continuous_snd⟩

/-- They are admissible. -/
theorem isAdmissible_signTiltValue (t : I) (W : Submodule ℝ (Ambient 2))
    (w : Fin 2 → Ambient 2) (hw : LinearIndependent ℝ w)
    (hspan : Submodule.span ℝ (range w) = W) :
    (structureClassType 2 (Signs 2)).IsAdmissible W (signTiltValue a s (t, w)) :=
  isAdmissible_signValue _ _ (isAdmissible_scaledTilt (n := 1) a _ hw hspan)

/-- At time one they are the frame with the sign of the height. -/
theorem signTiltValue_one (w : Fin 2 → Ambient 2) :
    signTiltValue a s (1, w) = pairWith (QuotientGroup.mk (signMatrix a)) w := by
  refine Eq.trans (congrArg (fun t : ℝ ↦ signValue (scaledTilt a (t, w))) ?_)
    (signValue_scaledTilt_zero a w)
  simp

/-- At time zero they are those of the tilt with the factor. -/
theorem signTiltValue_zero (w : Fin 2 → Ambient 2) :
    signTiltValue a s (0, w) = signValue (scaledTilt a (s, w)) := by
  refine congrArg (fun t : ℝ ↦ signValue (scaledTilt a (t, w))) ?_
  simp

/-- **The signs of tilts along falling factors**, from the factor `s` to zero. -/
def signTiltPath : fieldBord (frameType 2 2) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    fieldBord (structureClassType 2 (Signs 2)) :=
  framesPath (signTiltValue a s) (isAdmissible_signTiltValue a s)

/-- **The path ends at the frame with the sign of the height.** -/
theorem ι₁_signTiltPath (d : CobordismLow.Local.Index 2) :
    SSet.ι₁ ≫ (signTiltPath a s).app d =
      (frameAt (QuotientGroup.mk (signMatrix a) : Signs 2)).app d :=
  ι₁_framesPath (signTiltValue a s) (isAdmissible_signTiltValue a s) _ d fun _ x ↦
    ⟨(value_frameAt _ x).1, fun p hp hp' ↦
      ((value_frameAt _ x).2 p hp hp').trans (signTiltValue_one a s _).symm⟩

/-- **From factor one it starts at the sign of the tilt.** -/
theorem ι₀_signTiltPath_tilt (a : {x : ℝ // x * x = 1}) (d : CobordismLow.Local.Index 2) :
    SSet.ι₀ ≫ (signTiltPath a 1).app d =
      (tilt 1 a.1 (sign_ne_zero a) ≫ signMap 1).app d :=
  ι₀_framesPath (signTiltValue a 1) (isAdmissible_signTiltValue a 1) _ d
    fun _ _ ↦ ⟨rfl, fun _ _ _ ↦
      (congrArg signValue (scaledTilt_one a _).symm).trans (signTiltValue_zero a 1 _).symm⟩

/-- **From factor minus one at the positive height it starts at the sign of the upper tilt.** -/
theorem ι₀_signTiltPath_upperTilt (d : CobordismLow.Local.Index 2) :
    SSet.ι₀ ≫ (signTiltPath ⟨1, one_mul 1⟩ (-1)).app d =
      (upperTilt 1 ≫ (halfSub 1 1).ι ≫ signMap 1).app d :=
  ι₀_framesPath (signTiltValue ⟨1, one_mul 1⟩ (-1))
    (isAdmissible_signTiltValue ⟨1, one_mul 1⟩ (-1)) _ d fun _ _ ↦ ⟨rfl, fun _ _ _ ↦
      (congrArg signValue (scaledTilt_neg_one _).symm).trans (signTiltValue_zero _ (-1) _).symm⟩

end FusionFieldTheory.Extension

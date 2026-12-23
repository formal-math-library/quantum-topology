/-
The based loops of juxtaposed tangles.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorLoops

/-!
# The based loops of juxtaposed tangles

The longitudes and meridians of the top components, as loops of the dug top face.  When a tangle
is put beside another they become conjugates of those of the sum by a segment of the front edge,
as the based loops of a summand of a surface do; so the images asked in the definition of a
presentation pass to juxtaposed tangles.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.homotopicWithin_of_summand`.
-/

open Set
open scoped unitInterval Real

noncomputable section

namespace FiniteTypeFoundations.BottomTopTangle

open IsSummandMap (foot)

variable {g f : ℕ} (T : BottomTopTangle g f)

/-- The front of the dug top face. -/
def dugFront : C(frontSquare, T.dugFace true) :=
  ⟨fun k => ⟨T.param (facePoint true k.1.1 k.1.2),
    Or.inl ⟨⟨_, facePoint_apply_two true _ _, rfl⟩, T.param_mem_exterior _ k.2.2.1 k.2.2.2⟩⟩,
    (T.param.continuous.comp ((continuous_facePoint true).comp continuous_subtype_val)).subtype_mk
      _⟩

/-- A point of the side of the tube around a top component. -/
def dugTubePoint (i : Fin g) (t : I) (θ : ℝ) : T.dugFace true :=
  ⟨T.tube (.inl i) (TubeDomain.of t (Circle.exp θ) (by rw [Circle.norm_coe]; norm_num)),
    Or.inr (mem_iUnion₂.2 ⟨.inl i, rfl, _, Circle.norm_coe _, rfl⟩)⟩

theorem continuous_dugTubePoint (i : Fin g) :
    Continuous fun p : I × ℝ => T.dugTubePoint i p.1 p.2 := by
  refine ((T.tube (.inl i)).continuous.comp ?_).subtype_mk _
  exact Continuous.prodMk continuous_fst (Continuous.subtype_mk (by fun_prop) _)

theorem dugTubePoint_end (i : Fin g) (e : Bool) {θ : ℝ} (hθ : (Circle.exp θ : ℂ) = 1) :
    T.dugTubePoint i (if e then 1 else 0) θ = T.dugFront (foot i e) := by
  refine Subtype.ext ?_
  show T.tube (.inl i) (_, ⟨(Circle.exp θ : ℂ), _⟩) = T.param (facePoint true _ _)
  cases e
  · exact (T.tube_zero _ _).trans (congrArg T.param (by rw [hθ, endPoint_one]; rfl))
  · exact (T.tube_one _ _).trans (congrArg T.param (by rw [hθ, endPoint_one]; rfl))

/-- The approach to an end, in the dug face. -/
def dugApproach (i : Fin g) (e : Bool) :
    Path (T.dugFront frontBase) (T.dugFront (foot i e)) :=
  (frontSeg frontBase (foot i e)).map T.dugFront.continuous

/-- The parallel, in the dug face. -/
def dugParallel (i : Fin g) : Path (T.dugFront (foot i false)) (T.dugFront (foot i true)) where
  toFun t := T.dugTubePoint i t 0
  continuous_toFun := (T.continuous_dugTubePoint i).comp (continuous_id.prodMk continuous_const)
  source' := T.dugTubePoint_end i false (by simp)
  target' := T.dugTubePoint_end i true (by simp)

/-- The circle around the final point, in the dug face. -/
def dugCircle (i : Fin g) : Path (T.dugFront (foot i true)) (T.dugFront (foot i true)) where
  toFun t := T.dugTubePoint i 1 (2 * π * t)
  continuous_toFun := (T.continuous_dugTubePoint i).comp (by fun_prop :
    Continuous fun t : I => ((1 : I), 2 * π * (t : ℝ)))
  source' := T.dugTubePoint_end i true (by simp)
  target' := T.dugTubePoint_end i true (by simp)

/-- The longitude, in the dug face. -/
def dugLongitude (i : Fin g) : Path (T.dugFront frontBase) (T.dugFront frontBase) :=
  ((T.dugApproach i false).trans (T.dugParallel i)).trans (T.dugApproach i true).symm

/-- The meridian, in the dug face. -/
def dugMeridian (i : Fin g) : Path (T.dugFront frontBase) (T.dugFront frontBase) :=
  ((T.dugApproach i true).trans (T.dugCircle i)).trans (T.dugApproach i true).symm

theorem coe_dugApproach (i : Fin g) (e : Bool) (t : I) :
    (T.dugApproach i e t : T.carrier) = T.approach (.inl i) e t := by
  show T.param (facePoint true (frontSeg frontBase (foot i e) t : ℝ × ℝ).1
    (frontSeg frontBase (foot i e) t : ℝ × ℝ).2) = T.param (facePoint true _ _)
  rw [frontSeg_frontBase]
  norm_num [foot, frontPt, ArcIndex.endX, ArcIndex.rightEnd]

theorem coe_dugLongitude (i : Fin g) (t : I) :
    (T.dugLongitude i t : T.carrier) = T.longitude (.inl i) t := by
  simp only [dugLongitude, longitude, Path.trans_apply, Path.symm_apply]
  split_ifs
  · exact T.coe_dugApproach i _ _
  · show T.tube _ (_, ⟨(Circle.exp 0 : ℂ), _⟩) = T.tube _ (_, ⟨(1 : ℂ), _⟩)
    simp
  · exact T.coe_dugApproach i _ _

theorem coe_dugMeridian (i : Fin g) (t : I) :
    (T.dugMeridian i t : T.carrier) = T.meridian (.inl i) t := by
  simp only [dugMeridian, meridian, Path.trans_apply, Path.symm_apply]
  split_ifs
  · exact T.coe_dugApproach i _ _
  · rfl
  · exact T.coe_dugApproach i _ _

variable {T}
variable {n N F : ℕ} {L : C(standardSurface n, standardSurface N)} {ℓ : C(ℝ, ℝ)}
  {idx : Fin n → Fin N} {T : BottomTopTangle n f}

/-- **The images of the based loops pass to juxtaposed tangles**: if `T` lies in `R` as the
summand given by `L`, and `ψ`, `Ψ` are compatible parametrisations of the dug top faces, then what
`ψ` does to the loops of a handle, `Ψ` does to those of the handle it becomes. -/
theorem homotopicWithin_of_summand (h : IsSummandMap L ℓ idx) (R : BottomTopTangle N F)
    (ι : C(T.carrier, R.carrier)) (hι : MapsTo ι (T.dugFace true) (R.dugFace true))
    (hface : ∀ k : frontSquare, ι (T.param (facePoint true k.1.1 k.1.2)) =
      R.param (facePoint true (ℓ k.1.1) k.1.2))
    (htube : ∀ i t (w : Metric.closedBall (0 : ℂ) 2), ‖(w : ℂ)‖ = 1 →
      ι (T.tube (.inl i) (t, w)) = R.tube (.inl (idx i)) (t, w))
    (ψ : C(standardSurface n, T.carrier)) (Ψ : C(standardSurface N, R.carrier))
    (hψ : ∀ q, ψ q ∈ T.dugFace true) (hΨ : ∀ q, Ψ q ∈ R.dugFace true)
    (hL : ∀ q, Ψ (L q) = ι (ψ q))
    (hedge : ∀ q : standardSurface N, (q : Space) 1 = -1 →
      Ψ q = R.param (facePoint true ((q : Space) 0) (-1)))
    (hbase : ψ (surfaceBasepoint n) = T.param (facePoint true 0 (-1))) (i : Fin n)
    (hα : HomotopicWithin (T.dugFace true) (T.basePoint (.inl i) : T.carrier)
      (fun s => ψ (alphaLoop i s)) fun s => T.longitude (.inl i) s)
    (hβ : HomotopicWithin (T.dugFace true) (T.basePoint (.inl i) : T.carrier)
      (fun s => ψ (betaLoop i s)) fun s => T.meridian (.inl i) s) :
    HomotopicWithin (R.dugFace true) (R.basePoint (.inl (idx i)) : R.carrier)
      (fun s => Ψ (alphaLoop (idx i) s)) (fun s => R.longitude (.inl (idx i)) s) ∧
    HomotopicWithin (R.dugFace true) (R.basePoint (.inl (idx i)) : R.carrier)
      (fun s => Ψ (betaLoop (idx i) s)) (fun s => R.meridian (.inl (idx i)) s) := by
  let ψ' : C(standardSurface n, T.dugFace true) := ⟨fun q => ⟨ψ q, hψ q⟩, by fun_prop⟩
  let Ψ' : C(standardSurface N, R.dugFace true) := ⟨fun q => ⟨Ψ q, hΨ q⟩, by fun_prop⟩
  let ι' : C(T.dugFace true, R.dugFace true) :=
    ⟨fun y => ⟨ι y, hι y.2⟩, (ι.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfront : ∀ k, ι' (T.dugFront k) = R.dugFront (h.strip k) := fun k =>
    Subtype.ext (hface k)
  have hN : Ψ' (surfaceBasepoint N) = R.dugFront frontBase :=
    Subtype.ext ((hedge _ (by simp [surfaceBasepoint])).trans
      (by simp [surfaceBasepoint]; rfl))
  have hn : ψ' (surfaceBasepoint n) = T.dugFront frontBase := Subtype.ext hbase
  have hx : Ψ' (L (surfaceBasepoint n)) = ι' (T.dugFront frontBase) :=
    Subtype.ext ((hL _).trans (congrArg (fun y => ι (Subtype.val y)) hn))
  let C : Path (R.dugFront frontBase) (ι' (T.dugFront frontBase)) :=
    ((frontSeg frontBase (h.strip frontBase)).map R.dugFront.continuous).cast rfl (hfront _)
  have hC : ∀ t, Ψ' (h.edge t) = C t := fun t => by
    refine Subtype.ext ?_
    have hk : (frontSeg frontBase (h.strip frontBase) t : ℝ × ℝ).2 = -1 := by
      rw [frontSeg_frontBase]
      show -1 + (t : ℝ) * ((-1 : ℝ) + 1) = -1
      ring
    show Ψ (IsSummandMap.surfaceFront N (frontSeg frontBase (h.strip frontBase) t)) =
      R.param (facePoint true _ (frontSeg frontBase (h.strip frontBase) t : ℝ × ℝ).2)
    rw [hk]
    exact hedge _ hk
  have hpar : ∀ t θ, R.dugTubePoint (idx i) t θ = ι' (T.dugTubePoint i t θ) := fun t θ =>
    Subtype.ext (htube i t _ (Circle.norm_coe _)).symm
  have happ : ∀ e t, ι' (T.dugApproach i e t) =
      R.dugFront (h.strip (frontSeg frontBase (foot i e) t)) := fun e t => hfront _
  have happ' : ∀ e t, R.dugApproach (idx i) e t =
      R.dugFront (frontSeg frontBase (h.strip (foot i e)) t) := fun e t => by
    rw [h.strip_foot]
    rfl
  have key : ∀ (P : Path (surfaceBasepoint n) (surfaceBasepoint n))
      (P' : Path (surfaceBasepoint N) (surfaceBasepoint N))
      (M : Path (T.dugFront frontBase) (T.dugFront frontBase))
      (M' : Path (R.dugFront frontBase) (R.dugFront frontBase)),
      P'.Homotopic ((h.edge.trans (P.map L.continuous)).trans h.edge.symm) →
      HomotopicWithin (T.dugFace true) (T.dugFront frontBase : T.carrier)
        (fun s => ψ (P s)) (fun s => M s) →
      M'.Homotopic ((C.trans (M.map ι'.continuous)).trans C.symm) →
      HomotopicWithin (R.dugFace true) (R.dugFront frontBase : R.carrier)
        (fun s => Ψ (P' s)) (fun s => M' s) := by
    intro P P' M M' hP hT hM
    have hT' : ((P.map ψ'.continuous).cast hn.symm hn.symm).Homotopic M :=
      homotopic_of_homotopicWithin hT
    have hA : (((P.map L.continuous).map Ψ'.continuous).cast hx.symm hx.symm).Homotopic
        (M.map ι'.continuous) := by
      rw [show ((P.map L.continuous).map Ψ'.continuous).cast hx.symm hx.symm =
          ((P.map ψ'.continuous).cast hn.symm hn.symm).map ι'.continuous from
        Path.ext (funext fun s => Subtype.ext (hL (P s)))]
      exact hT'.map ι'
    exact homotopicWithin_of_homotopic (homotopic_transfer Ψ' hx hN hC hP hA hM)
  constructor
  · have hM : (R.dugLongitude (idx i)).Homotopic
        ((C.trans ((T.dugLongitude i).map ι'.continuous)).trans C.symm) := by
      rw [dugLongitude, dugLongitude, Path.map_trans, Path.map_trans, ← Path.map_symm]
      exact homotopic_conjugate R.dugFront h.strip (foot i false) (foot i true) _ _ _ _ _ _ C
        (fun t => hpar t 0) (fun _ => rfl) (happ' false) (happ false) (happ' true) (happ true)
    rw [show (fun s => R.longitude (.inl (idx i)) s : I → R.carrier) =
      fun s => (R.dugLongitude (idx i) s : R.carrier) from
        funext fun s => (R.coe_dugLongitude _ s).symm]
    refine key _ _ _ _ (h.alphaLoop_homotopic i) ?_ hM
    rw [show (fun s => T.dugLongitude i s : I → T.carrier) =
      fun s => (T.longitude (.inl i) s : T.carrier) from funext (T.coe_dugLongitude i)]
    exact hα
  · have hM : (R.dugMeridian (idx i)).Homotopic
        ((C.trans ((T.dugMeridian i).map ι'.continuous)).trans C.symm) := by
      rw [dugMeridian, dugMeridian, Path.map_trans, Path.map_trans, ← Path.map_symm]
      exact homotopic_conjugate R.dugFront h.strip (foot i true) (foot i true) _ _ _ _ _ _ C
        (fun t => hpar 1 _) (fun _ => rfl) (happ' true) (happ true) (happ' true) (happ true)
    rw [show (fun s => R.meridian (.inl (idx i)) s : I → R.carrier) =
      fun s => (R.dugMeridian (idx i) s : R.carrier) from
        funext fun s => (R.coe_dugMeridian _ s).symm]
    refine key _ _ _ _ (h.betaLoop_homotopic i) ?_ hM
    rw [show (fun s => T.dugMeridian i s : I → T.carrier) =
      fun s => (T.meridian (.inl i) s : T.carrier) from funext (T.coe_dugMeridian i)]
    exact hβ

end FiniteTypeFoundations.BottomTopTangle

end

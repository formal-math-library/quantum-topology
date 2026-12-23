import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightData
import Canon.CobordismGeneral.Generation.Proofs.Models.FoldSlope
import Canon.CobordismGeneral.Generation.Proofs.Models.FramingCoordinates
import Canon.CobordismGeneral.Generation.Proofs.Models.ModelSlope
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Axis
import Canon.CobordismGeneral.Generation.Proofs.Star.Part
import Canon.Lemmas.CobordismGeneral.Sites.AxisBilin

/-!
# The charts of straight families

In coordinates adapted to its framings a straight family of upper index `p + 1` is one patch whose
last time is the fold along the coordinate `p` plus a form negative before it and positive after
it.  The data on the axis are those of a fold over the framing, so when the last vector of the
framing is orthogonal to the others this is a chart of the form of a birth, whose axis is the whole
fold over the box.

## Main definitions

* `CobordismGeneral.Generation.StraightData.birthChart`: the chart.

## Main results

* `CobordismGeneral.Generation.StraightData.profile_birthChart`, `foldSet_birthChart`.
* `CobordismGeneral.Generation.StraightData.family_mem_starPart`: the star part.
-/

open CategoryTheory Simplicial Opposite Set Matrix Function Canon Canon.Bordism HigherCat
open CobordismLow CobordismLow.Sites
open CobordismLow.Opens (fieldBord value)
open CobordismGeneral.Sites (IsPatchOf gridOf)
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {j m : ℕ} {k : Fin (j + 2) → ℕ}
  {p : Fin (j + 2)}

namespace StraightData

variable (X : StraightData P k m ((p : ℕ) + 1)) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- Coordinates adapted to the framings over a simplex. -/
def birthCoords : Canon.TopologicalSimplex a.len → Coord (j + 2) →L[ℝ] Coord (j + 2) :=
  (exists_framing_coordinates (X.framing.comp g) X.le_top).choose

/-- They move continuously. -/
theorem continuous_birthCoords : Continuous (X.birthCoords g) :=
  (exists_framing_coordinates (X.framing.comp g) X.le_top).choose_spec.1

/-- They are coordinates. -/
theorem bijective_birthCoords (s : Canon.TopologicalSimplex a.len) :
    Bijective (X.birthCoords g s) :=
  ((exists_framing_coordinates (X.framing.comp g) X.le_top).choose_spec.2 s).1

/-- The first coordinates are the products with the vectors. -/
theorem dotProduct_birthCoords (s : Canon.TopologicalSimplex a.len) (w : Coord (j + 2))
    (c : Fin ((p : ℕ) + 1)) :
    (X.framing (g s)).1 c ⬝ᵥ X.birthCoords g s w = w (Fin.castLE X.le_top c) :=
  ((exists_framing_coordinates (X.framing.comp g) X.le_top).choose_spec.2 s).2.1 w c

/-- The value of the last vector is the coordinate of the axis. -/
theorem dotProduct_birthCoords_last (s : Canon.TopologicalSimplex a.len) (w : Coord (j + 2)) :
    (X.framing (g s)).1 (Fin.last (p : ℕ)) ⬝ᵥ X.birthCoords g s w = w p :=
  X.dotProduct_birthCoords g s w _

/-- The coordinates up to the axis span the span of the vectors. -/
theorem frameProjection_birthCoords {s : Canon.TopologicalSimplex a.len} {w : Coord (j + 2)}
    (hw : ∀ i, p < i → w i = 0) :
    frameProjection (X.framing (g s)).1 (X.birthCoords g s w) = X.birthCoords g s w :=
  ((exists_framing_coordinates (X.framing.comp g) X.le_top).choose_spec.2 s).2.2.2 w
    fun i hi ↦ hw i hi

/-- The coordinates after the axis are orthogonal to the vectors. -/
theorem frameProjection_birthCoords_eq_zero {s : Canon.TopologicalSimplex a.len}
    {w : Coord (j + 2)} (hw : ∀ i, i ≤ p → w i = 0) :
    frameProjection (X.framing (g s)).1 (X.birthCoords g s w) = 0 :=
  ((exists_framing_coordinates (X.framing.comp g) X.le_top).choose_spec.2 s).2.2.1 w
    fun c ↦ hw _ (Nat.lt_succ_iff.1 c.2)

/-- The form across the axis. -/
def birthForm (s : Canon.TopologicalSimplex a.len) : Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ :=
  (modelBilin (p : ℕ) (X.framing (g s)).1).bilinearComp (X.birthCoords g s) (X.birthCoords g s)

/-- The last time in the coordinates. -/
def birthFunc (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) : ℝ :=
  X.profile (q.1 p, g q.2) + X.birthForm g q.2 q.1 q.1

/-- The form in the coordinates. -/
theorem birthForm_apply (s : Canon.TopologicalSimplex a.len) (u v : Coord (j + 2)) :
    X.birthForm g s u v =
      modelBilin (p : ℕ) (X.framing (g s)).1 (X.birthCoords g s u) (X.birthCoords g s v) := by
  simp only [birthForm, ContinuousLinearMap.bilinearComp_apply]

/-- The patch. -/
def birthMap (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) :
    (Fin (j + 1 + 1 + 1) → ℝ) × Coord (j + 2) :=
  (Patches.markPoint 0 (X.birthCoords g q.2 q.1),
    profileTimes (timedRows X.framing) (foldProfile j X.profile)
      (modelForm X.framing ((p : ℕ) + 1 - 1)) (X.birthCoords g q.2 q.1, g q.2))

/-- Its domain. -/
def birthDom : Set (Coord (j + 2) × Canon.TopologicalSimplex a.len) :=
  {q | (X.birthMap g q).2 ∈ X.grid.span (g q.2)}

/-- The last time of the patch is the function. -/
theorem birthMap_last (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) :
    (X.birthMap g q).2 (Fin.last (j + 1)) = X.birthFunc g q := by
  simp only [birthMap, profileTimes_last]
  change X.profile (timedRow (X.framing (g q.2)).1 (X.birthCoords g q.2 q.1) (Fin.last j), g q.2) +
    modelBilin _ (X.framing (g q.2)).1 _ _ = _
  rw [timedRow_apply_row _ _ (i := Fin.last (p : ℕ)) (by simp only [Fin.val_last]; omega),
    dotProduct_birthCoords_last]
  rw [birthFunc, birthForm_apply]
  rfl

/-- The axis pairs to zero with everything. -/
theorem birthForm_single (s : Canon.TopologicalSimplex a.len) (v : Coord (j + 2)) :
    X.birthForm g s (Pi.single p 1) v = 0 ∧ X.birthForm g s v (Pi.single p 1) = 0 := by
  have h : X.birthForm g s (Pi.single p 1) v = 0 := by
    rw [birthForm_apply]
    rw [modelBilin_apply, X.frameProjection_birthCoords g fun i hi ↦ Pi.single_eq_of_ne hi.ne' _,
      sub_self, zero_dotProduct, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    split_ifs with hc
    · rw [dotProduct_birthCoords, Pi.single_eq_of_ne (fun e ↦ hc.ne (congrArg Fin.val e)), zero_mul]
    · rfl
  exact ⟨h, by rw [birthForm_apply, modelBilin_comm, ← birthForm_apply, h]⟩

/-- The last time has a fold along the axis. -/
theorem isAxisFunction_birthFunc (s : Canon.TopologicalSimplex a.len) :
    IsAxisFunction (fun w ↦ X.birthFunc g (w, s)) p := by
  refine Sites.isAxisFunction_axisBilin (g := fun x ↦ X.profile (x, g s)) ?_
    (X.straight.fold.third (g s)) (fun v ↦ (X.birthForm_single g s v).1)
    (fun v ↦ (X.birthForm_single g s v).2) (fun v hv h ↦ ?_) fun v hv h ↦ ?_
  · exact contDiff_iff_contDiffAt.2 fun x ↦
      (X.straight.fold.smooth.1 (x, g s) trivial).of_le (WithTop.coe_le_coe.2 _root_.le_top)
  · rw [birthForm_apply, modelBilin_apply,
      X.frameProjection_birthCoords g fun i hi ↦ h i hi.le, sub_self,
      zero_dotProduct, zero_sub, neg_lt_zero]
    obtain ⟨i, hi⟩ := ne_iff.1 hv
    have hip : i < p := not_le.1 fun hle ↦ hi (h i hle)
    refine Finset.sum_pos' (fun c _ ↦ ?_) ⟨⟨i, Nat.lt_succ_of_lt hip⟩, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact mul_self_nonneg _
      · exact le_rfl
    · rw [if_pos (show ((⟨i, Nat.lt_succ_of_lt hip⟩ : Fin ((p : ℕ) + 1)) : ℕ) < p from hip),
        dotProduct_birthCoords]
      exact mul_self_pos.2 hi
  · rw [birthForm_apply, modelBilin_apply, X.frameProjection_birthCoords_eq_zero g h, sub_zero,
      Finset.sum_eq_zero fun c _ ↦ ?_, sub_zero]
    · exact CriticalData.dotProduct_self_pos
        ((map_ne_zero_iff _ (X.bijective_birthCoords g s).1).2 hv)
    · split_ifs
      · rw [dotProduct_birthCoords, h _ (Nat.lt_succ_iff.1 c.2), zero_mul]
      · rfl

/-- The last time is smooth along the fibres. -/
theorem isSmoothAlongFibres_birthFunc : IsSmoothAlongFibres (X.birthFunc g) univ := by
  have hA : Continuous (X.birthForm g) := by
    refine continuous_clm_apply.2 fun u ↦ continuous_clm_apply.2 fun v ↦ ?_
    have hM := X.continuous_birthCoords g
    exact (((modelForm X.framing (p : ℕ)).continuous.comp g.continuous).clm_apply
      (hM.clm_apply continuous_const)).clm_apply (hM.clm_apply continuous_const)
  have hμ : IsSmoothAlongFibres
      (fun z : ℝ × Canon.TopologicalSimplex a.len ↦ X.profile (z.1, g z.2)) univ :=
    (X.straight.fold.smooth.pullback g.continuous).mono fun _ _ ↦ trivial
  exact (hμ.comp (IsSmoothAlongFibres.of_contDiff (P := Canon.TopologicalSimplex a.len) (U := univ)
      (contDiff_apply ℝ ℝ p)) isOpen_univ isOpen_univ (mapsTo_univ _ _)).add
    (IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (j + 2) × (Coord (j + 2) →L[ℝ] Coord (j + 2) →L[ℝ] ℝ) ↦ z.2 z.1 z.1)
      ((contDiff_snd.clm_apply contDiff_fst).clm_apply contDiff_fst) hA univ)

/-- The derivative of the patch along the fibre. -/
theorem fibreDeriv_birthMap (q : Coord (j + 2) × Canon.TopologicalSimplex a.len) :
    fibreDeriv (X.birthMap g) q =
      ((fderiv ℝ (Patches.markPoint 0) (X.birthCoords g q.2 q.1)).prod
        (profileDeriv (timedRows X.framing) (foldProfile j X.profile)
          (modelForm X.framing ((p : ℕ) + 1 - 1)) (X.birthCoords g q.2 q.1, g q.2))).comp
        (X.birthCoords g q.2) :=
  (HasFDerivAt.comp q.1 (hasFDerivAt_profileParam
    (isSmoothAlongFibres_foldProfile X.straight.fold.smooth) (X.birthCoords g q.2 q.1, g q.2))
      (X.birthCoords g q.2).hasFDerivAt).fderiv

variable [T2Space P]

/-- The patch parametrises the family. -/
theorem isPatchOf_birthMap :
    IsPatchOf (X.family g).family.total univ (X.birthDom g) (X.birthMap g) := by
  set A := profilePatches (timedRows X.framing) (foldProfile j X.profile)
    (modelForm X.framing ((p : ℕ) + 1 - 1)) X.grid (standardFrame (j + 1) P) (some X.colour)
  have hP : IsPatchOf (X.family g).family.total univ {q | (q.1, g q.2) ∈ A.dom ⟨0, Nat.one_pos⟩}
      (fun q ↦ A.param ⟨0, Nat.one_pos⟩ (q.1, g q.2)) :=
    Sites.isPatchOf_labelled X.isProfileModel.isPlaced _ g _ fun l ↦
      Fin.ext (Nat.lt_one_iff.1 l.2)
  have hc : Continuous fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦
      X.birthCoords g q.2 q.1 :=
    ((X.continuous_birthCoords g).comp continuous_snd).clm_apply continuous_fst
  refine hP.comp (ξ := fun q ↦ X.birthCoords g q.2 q.1)
    (hP.isOpen.preimage (hc.prodMk continuous_snd))
    (IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : Coord (j + 2) × (Coord (j + 2) →L[ℝ] Coord (j + 2)) ↦ z.2 z.1)
      (contDiff_snd.clm_apply contDiff_fst) (X.continuous_birthCoords g) _)
    ⟨fun q hq ↦ hq, fun q _ q' _ e ↦ ?_, fun q hq ↦ ?_⟩ fun q _ ↦ ?_
  · obtain ⟨u, s⟩ := q
    obtain ⟨u', s'⟩ := q'
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain rfl : s = s' := e₂
    exact Prod.ext ((X.bijective_birthCoords g s).1 e₁) rfl
  · obtain ⟨w, hw⟩ := (X.bijective_birthCoords g q.2).2 q.1
    refine ⟨(w, q.2), ?_, Prod.ext hw rfl⟩
    change (X.birthCoords g q.2 w, g q.2) ∈ A.dom ⟨0, Nat.one_pos⟩
    rw [hw]
    exact hq
  · rw [show fibreDeriv (fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦
      X.birthCoords g q.2 q.1) q = X.birthCoords g q.2 from (X.birthCoords g q.2).fderiv]
    exact (X.bijective_birthCoords g q.2).1

/-- **The data on the axis**: those of a fold over the framing, timed by the rows. -/
theorem axisJet_birth {q : Coord (j + 2) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ X.birthDom g) (x : (X.family g).family.total)
    (hx : inclPoint (j + 1 + 1 + 1) (X.birthMap g q, q.2) = x.1)
    {M : Fin (j + 1 + 1) → Coord (j + 1 + 1)}
    (hM : ∀ i, inclLinear (j + 2) (j + 1 + 1 + 1) (fibreDeriv (X.birthMap g) q (M i)) =
      (value (X.family g) x).1 i) (c : ℝ) {J : CriticalData (j + 1 + 1)}
    (hJ : J = ofJet (axisJet (fun y ↦ X.birthFunc g (y, q.2)) p (q.1 p)
      ((ContinuousLinearMap.snd ℝ (Fin (j + 1 + 1 + 1) → ℝ) (Coord (j + 1 + 1))).comp
        (fibreDeriv (X.birthMap g) q)) M (value (X.family g) x).2 c)) :
    IsFoldData (X.framing (g q.2)).1 c J ∧ J.IsRegular ∧
      (∀ v, frameProjection (X.framing (g q.2)).1 v = v →
        (∀ b : Fin p, (X.framing (g q.2)).1 b.castSucc ⬝ᵥ v = 0) →
          0 < (X.framing (g q.2)).1 (Fin.last p) ⬝ᵥ v → 0 < J.cubic v) ∧
      ∀ (b : Fin ((p : ℕ) + 1)) u, (p : ℕ) + 1 ≤ j + 1 + b →
        J.slope u (rowDir b) = (X.framing (g q.2)).1 b ⬝ᵥ u := by
  set s := q.2 with hs
  set T := X.birthCoords g s
  set A := profilePatches (timedRows X.framing) (foldProfile j X.profile)
    (modelForm X.framing ((p : ℕ) + 1 - 1)) X.grid (standardFrame (j + 1) P) (some X.colour)
  have hxs : x.1.2 = s := by rw [← hx, inclPoint_eq]
  have hval : value (X.family g) x =
      ((fun l ↦ inclLinear (j + 2) A.coords (A.deriv ⟨0, Nat.one_pos⟩ (T q.1, g s)
        (A.frame ⟨0, Nat.one_pos⟩ (T q.1, g s) l))), framingLabel X.framing (T q.1, g s)) := by
    have h := Sites.value_labelled X.isProfileModel.isPlaced
      (tag := fun _ ↦ framingLabel X.framing)
      (fun _ ↦ (framingLabel X.framing).continuous.continuousOn) g x (i := ⟨0, Nat.one_pos⟩)
      (u := T q.1) (by rw [hxs]; exact hq) (by rw [← hx, inclPoint_eq]; rfl)
    rw [hxs] at h
    exact h
  have hder : A.deriv ⟨0, Nat.one_pos⟩ (T q.1, g s) =
      (fderiv ℝ (Patches.markPoint 0) (T q.1)).prod (profileDeriv (timedRows X.framing)
        (foldProfile j X.profile) (modelForm X.framing ((p : ℕ) + 1 - 1)) (T q.1, g s)) :=
    (hasFDerivAt_profileParam (isSmoothAlongFibres_foldProfile X.straight.fold.smooth)
      (T q.1, g s)).fderiv
  have hT : ∀ u, T (frameMap M u) = u := by
    have hMi : ∀ i, T (M i) = Pi.single i 1 := fun i ↦ by
      refine X.isProfileModel.isPlaced.injective_deriv (i := ⟨0, Nat.one_pos⟩)
        (q := (T q.1, g s)) hq (LeftInverse.injective projLinear_inclLinear ?_)
      have h := hM i
      rw [fibreDeriv_birthMap, hval, hder] at h
      rw [hder]
      exact h
    intro u
    rw [frameMap_apply, map_sum]
    simp only [map_smul, hMi]
    exact (pi_eq_sum_univ' u).symm
  have hπ : ∀ u, frameMap M u p = (X.framing (g s)).1 (Fin.last p) ⬝ᵥ u := fun u ↦ by
    rw [← X.dotProduct_birthCoords_last g s (frameMap M u)]
    exact congrArg _ (hT u)
  have hg₂ : ContDiff ℝ 2 fun x ↦ X.profile (x, g s) := contDiff_iff_contDiffAt.2 fun x ↦
    (X.straight.fold.smooth.1 (x, g s) trivial).of_le (WithTop.coe_le_coe.2 _root_.le_top)
  have hres : axisRestriction (fun y ↦ X.birthFunc g (y, s)) p = fun x ↦ X.profile (x, g s) :=
    Sites.axisRestriction_axisBilin (g := fun x ↦ X.profile (x, g s))
      fun v ↦ (X.birthForm_single g s v).1
  have hA : ∀ u w, X.birthForm g s (frameMap M u) (frameMap M w) =
      modelBilin (p : ℕ) (X.framing (g s)).1 u w := fun u w ↦ by
    rw [birthForm_apply, hT, hT]
  have hhess : ∀ u v, J.hessian u v = c * ((X.framing (g s)).1 (Fin.last p) ⬝ᵥ u) *
      ((X.framing (g s)).1 (Fin.last p) ⬝ᵥ v) + 2 * modelBilin (p : ℕ) (X.framing (g s)).1 u v := by
    intro u v
    rw [hJ]
    refine (axisJet_hessian u v).trans ?_
    have hf : (fun y ↦ X.birthFunc g (y, s)) =
        fun y ↦ (fun x ↦ X.profile (x, g s)) (y p) + X.birthForm g s y y := rfl
    rw [hres, hf, Sites.fderiv_fderiv_axisBilin (g := fun x ↦ X.profile (x, g s)) (p := p) hg₂]
    rw [Pi.single_eq_same, hA, hA, modelBilin_comm _ _ v u, hπ, hπ]
    ring
  refine ⟨⟨(X.framing (g s)).2, hhess, fun b hb ↦ ?_⟩, ?_, fun v _ _ hv ↦ ?_, fun b u hb ↦ ?_⟩
  · rw [hJ]
    change (value (X.family g) x).2 _ = _
    rw [hval]
    exact dif_pos b.2
  · subst hJ
    exact isRegular_ofJet ⟨_, fun u v ↦ ((hhess u v).trans (by
      rw [modelBilin_comm]; ring)).trans (hhess v u).symm⟩
  · rw [hJ]
    refine lt_of_lt_of_eq ?_ (axisJet_cubic v).symm
    rw [hres, hπ]
    exact mul_pos (X.straight.fold.third (g s) _) (pow_pos hv 3)
  · rw [hJ]
    change (fibreDeriv (X.birthMap g) q (frameMap M u)).2 (rowDir b) = _
    rw [fibreDeriv_birthMap]
    change profileDeriv _ _ _ _ (T (frameMap M u)) (rowDir b) = _
    rw [hT, show (rowDir b : Fin (j + 1 + 1)) = Fin.castSucc
      ⟨j + 1 + b - ((p : ℕ) + 1), by have := b.2; omega⟩ from Fin.ext rfl, profileDeriv_castSucc]
    exact timedRow_apply_row _ u (by simp; omega)

variable (horth : ∀ s, ∀ b : Fin p,
  (X.framing (g s)).1 b.castSucc ⬝ᵥ (X.framing (g s)).1 (Fin.last (p : ℕ)) = 0)

include horth in
/-- The chart of the form. -/
theorem isBirthChart_birth : IsBirthChart (n := j + 1) p (fun J : CriticalData (j + 1 + 1) ↦
    J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) (X.family g) univ
    (X.birthDom g) (X.birthMap g) (X.birthFunc g) 0 where
  isPatch := X.isPatchOf_birthMap g
  smooth := X.isSmoothAlongFibres_birthFunc g
  smooth_shift := IsSmoothAlongFibres.of_contDiff (g := fun _ : ℝ ↦ (0 : Coord (j + 2)))
    contDiff_const
  isAxisFunction := X.isAxisFunction_birthFunc g
  shift_axis _ := rfl
  last q _ := X.birthMap_last g q
  row q _ i hi := by
    simp only [birthMap, show (rowDir i : Fin (j + 1 + 1)) = Fin.castSucc
      ⟨j + 1 + i - ((p : ℕ) + 1), by have := i.2; omega⟩ from Fin.ext rfl, profileTimes_castSucc,
      Pi.zero_apply, add_zero]
    exact (timedRow_apply_row _ _ (by simp; omega)).trans (X.dotProduct_birthCoords g q.2 q.1 i)
  data q hq _ x hx M hM c _ := by
    obtain ⟨hF, hreg, hcub, hslope⟩ := X.axisJet_birth g hq x hx hM c rfl
    obtain ⟨hA, hS⟩ := hF.isAllowed_and_isBirthSlope hcub hreg hslope (horth q.2)
    exact ⟨hA, hS.isAxisSlope⟩

omit [T2Space P] in
/-- The axis in the domain is the fold over the box. -/
theorem mem_birthDom_single_iff {s : Canon.TopologicalSimplex a.len} {x : ℝ} :
    (Pi.single p x, s) ∈ X.birthDom g ↔
      x ∈ spanFold (lastTwoGrid X.grid) X.profile (g s) := by
  have hlast : (X.birthMap g (Pi.single p x, s)).2 (Fin.last (j + 1)) = X.profile (x, g s) := by
    rw [X.birthMap_last, birthFunc, single_eq_smul p x]
    simp [(X.birthForm_single g s _).1]
  have hrow : ∀ r : Fin (j + 1), (X.birthMap g (Pi.single p x, s)).2 r.castSucc =
      if (r : ℕ) = j then x else 0 := fun r ↦ by
    simp only [birthMap, profileTimes_castSucc, timedRows_apply]
    have := r.2
    by_cases hr : (r : ℕ) + ((p : ℕ) + 1) < j + 1
    · rw [timedRow_apply_untimed _ _ hr, if_neg (by omega)]
    · rw [timedRow_apply_row _ _
        (i := ⟨(r : ℕ) + ((p : ℕ) + 1) - (j + 1), by omega⟩) (by simp; omega),
        dotProduct_birthCoords, Pi.single_apply]
      refine if_congr ?_ rfl rfl
      simp only [Fin.ext_iff, Fin.val_castLE]
      omega
  constructor
  · intro h r
    have h' := h (lastDirections j r)
    match r with
    | 0 =>
      change (X.birthMap g (Pi.single p x, s)).2 (Fin.last j).castSucc ∈ _ at h'
      rw [hrow, if_pos (Fin.val_last j)] at h'
      exact h'
    | 1 =>
      change (X.birthMap g (Pi.single p x, s)).2 (Fin.last (j + 1)) ∈ _ at h'
      rw [hlast] at h'
      exact h'
  · intro h r
    cases r using Fin.lastCases with
    | last => rw [hlast]; exact h 1
    | cast c =>
      rw [hrow]
      split_ifs with hc
      · obtain rfl : c = Fin.last j := Fin.ext hc
        exact h 0
      · exact X.straight.centre c.castSucc (by have := c.2; simp; omega) (g s)

omit [T2Space P] in
/-- The values along the axis are the fold. -/
theorem axisProfile_birthFunc :
    axisProfile p (X.birthFunc g) = fun z ↦ X.profile (z.1, g z.2) :=
  funext fun z ↦ congrFun (Sites.axisRestriction_axisBilin (g := fun x ↦ X.profile (x, g z.2))
    fun v ↦ (X.birthForm_single g z.2 v).1) z.1

/-- **The chart of a straight family.** -/
def birthChart : BirthChart p (fun J : CriticalData (j + 1 + 1) ↦
    J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) (X.family g) where
  size := j + 1 + 1 + 1
  dom := X.birthDom g
  map := X.birthMap g
  func := X.birthFunc g
  shift := 0
  form := X.isBirthChart_birth g horth
  star := by
    rw [show (fun s ↦ {x | (x, s) ∈ axisSet (X.birthDom g) (axisLine p)}) =
        fun s ↦ spanFold (lastTwoGrid X.grid) X.profile (g s) from
      funext fun s ↦ Set.ext fun x ↦ X.mem_birthDom_single_iff g, X.axisProfile_birthFunc g]
    exact (X.straight.fold.comap g).isStarFold

/-- The values along the fold of the chart. -/
@[simp]
theorem profile_birthChart :
    (X.birthChart g horth).profile = fun z ↦ X.profile (z.1, g z.2) :=
  X.axisProfile_birthFunc g

/-- The fold of the chart. -/
@[simp]
theorem foldSet_birthChart (s : Canon.TopologicalSimplex a.len) :
    (X.birthChart g horth).foldSet s = spanFold (lastTwoGrid X.grid) X.profile (g s) :=
  Set.ext fun _ ↦ X.mem_birthDom_single_iff g

end StraightData

section Index

variable [T2Space P] {d : Local.Index (j + 2)} {a : SimplexCategory}
  (X : StraightData P (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1))
  (g : C(Canon.TopologicalSimplex a.len, P))

/-- **The star part** holds the families of straight data with orthogonal last vectors. -/
theorem StraightData.family_mem_starPart
    (horth : ∀ s, ∀ b : Fin p,
      (X.framing (g s)).1 b.castSucc ⬝ᵥ (X.framing (g s)).1 (Fin.last p) = 0) :
    X.family g ∈ (starPart p (fun J : CriticalData (j + 1 + 1) ↦
    J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d).obj (op a) :=
  ⟨⟨X.birthChart g horth⟩, X.hasCriticalPointsIn_isBirthSlope g horth⟩

end Index

end CobordismGeneral.Generation

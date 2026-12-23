import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CapPullback
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.LabelFreeFaces
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsTilt
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.StructureTransfer

/-!
# Round discs as labelled minima

A round disc read with the last time reversed is a cap whose first time is tilted: the point `w`
has times `(c · w, w₀ ^ 2 + w₁ ^ 2)`.  With the coordinate vectors as frame and labels zero it is
a surface with minima only, equal to the cap of its plane when the tilt is zero.  Paired with the
frames of the structure it is the disc, read backwards.

## Main definitions

* `CobordismProgram.Oriented.discLabelled`: tilted caps with labels zero.
* `CobordismProgram.Oriented.discAtTop`: the same at the top of the shape of a 2-morphism.

## Main results

* `CobordismProgram.Oriented.mem_total_discLabelled`, `value_discLabelled`: points and values.
* `CobordismProgram.Oriented.mem_minimumSub_discLabelled`: they have minima only.
* `CobordismProgram.Oriented.strNcToUpper_app_eq_discAtTop`: the comparison with round discs.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism
open CobordismLow CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (minimumSub)
open CobordismLow.Sites (dotForm dotForm_apply standardGrid IsExtremumForm IsPatchOf)
open CobordismLow.Opens (value fieldBord)
open CobordismLow.Local (Index unitIndex)
open CobordismGeneral.Values (reflectTimes timeSign reverseStructured)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Oriented

/-- The reflected point of a disc: the point of the cap with the first time tilted. -/
theorem reflectTimes_discPoint (v : StableTuple 2) (c w : Fin 2 → ℝ) :
    reflectTimes (1 : Fin 2) (discPoint v c w) =
      (w 0 • v 0 + w 1 • v 1, ![dotForm c w, dotForm w w]) := by
  refine Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · simp [discPoint, timeSign, dotForm_apply]
  · simp [discPoint, timeSign, dotForm_apply]
    ring

/-- The reflected coordinate vectors of a disc. -/
theorem reflectTimes_discFrame (v : StableTuple 2) (c w : Fin 2 → ℝ) (j : Fin 2) :
    reflectTimes (1 : Fin 2) (discFrame v c w j) = (v j, ![c j, 2 * w j]) := by
  refine Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;> simp [discFrame, timeSign]

/-- The square of the length in coordinates. -/
theorem dotForm_self (w : Fin 2 → ℝ) : dotForm w w = w 0 ^ 2 + w 1 ^ 2 := by
  rw [dotForm_apply]
  ring

/-- A tilt of length at most one moves the disc of radius two by less than two. -/
theorem abs_dotForm_lt_two {c w : Fin 2 → ℝ} (hc : c 0 ^ 2 + c 1 ^ 2 ≤ 1)
    (hw : dotForm w w < 4) : |dotForm c w| < 2 := by
  refine abs_lt_of_sq_lt_sq ?_ zero_le_two
  rw [dotForm_self] at hw
  rw [dotForm_apply]
  nlinarith [sq_nonneg (c 0 * w 1 - c 1 * w 0), sq_nonneg (c 0), sq_nonneg (c 1)]

section Family

variable {l : ℕ} (u : C(Canon.TopologicalSimplex l, StableTuple 2))
  (c : C(Canon.TopologicalSimplex l, Fin 2 → ℝ)) (N : ℕ)

/-- The tilted caps of a family of frames and tilts as a patch. -/
abbrev discPatches : Patches (Canon.TopologicalSimplex l) 2 1 where
  num := 1
  coords := N
  label _ := 0
  dom _ := {q | dotForm q.1 q.1 < 4}
  param _ q := (capCoords u N q, ![dotForm (c q.2) q.1, dotForm q.1 q.1])
  frame _ _ j := Pi.single j 1

/-- The tilted caps are smooth along fibres. -/
theorem isSmoothAlongFibres_discPatches (i : Fin 1) :
    IsSmoothAlongFibres ((discPatches u c N).param i) univ := by
  let g : (Fin 2 → ℝ) × ((Fin 2 → Fin N → ℝ) × (Fin 2 → ℝ)) → (Fin N → ℝ) × (Fin 2 → ℝ) :=
    fun z ↦ (z.1 0 • z.2.1 0 + z.1 1 • z.2.1 1, ![dotForm z.2.2 z.1, dotForm z.1 z.1])
  have hg : ContDiff ℝ ∞ g :=
    ((((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst).smul
      ((contDiff_apply ℝ (Fin N → ℝ) (0 : Fin 2)).comp (contDiff_fst.comp contDiff_snd))).add
      (((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst).smul
        ((contDiff_apply ℝ (Fin N → ℝ) (1 : Fin 2)).comp
          (contDiff_fst.comp contDiff_snd)))).prodMk
      (contDiff_pi.2 (Fin.forall_fin_two.2
        ⟨(dotForm.contDiff.comp (contDiff_snd.comp contDiff_snd)).clm_apply contDiff_fst,
          (dotForm.contDiff.comp contDiff_fst).clm_apply contDiff_fst⟩))
  exact IsSmoothAlongFibres.of_contDiff_param hg
    (φ := fun s ↦ (fun j (r : Fin N) ↦ u s j r, c s)) (by fun_prop) univ

/-- The derivative of a tilted cap: that of the cap and the tilt. -/
theorem deriv_discPatches (i : Fin 1) (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l)
    (v : Fin 2 → ℝ) :
    (discPatches u c N).deriv i q v =
      (capCoords u N (v, q.2), ![dotForm (c q.2) v, 2 * dotForm q.1 v]) := by
  let L : (Fin 2 → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin 2 → ℝ) :=
    (0 : (Fin 2 → ℝ) →L[ℝ] Fin N → ℝ).prod
      (ContinuousLinearMap.pi fun j ↦ if j = 0 then dotForm (c q.2) else 0)
  have h : HasFDerivAt (fun w ↦ (discPatches u c N).param i (w, q.2))
      ((capPatches u N).deriv i q + L) q.1 := by
    refine HasFDerivAt.congr_of_eventuallyEq
      (((isSmoothAlongFibres_capPatches u N i).hasFDerivAt (q := q) trivial).add L.hasFDerivAt)
      (Eventually.of_forall fun w ↦ ?_)
    refine Prod.ext (add_zero _).symm (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
      simp [L, capTimes, Matrix.vecHead, Matrix.vecTail]
  show fibreDeriv ((discPatches u c N).param i) q v = _
  rw [show fibreDeriv ((discPatches u c N).param i) q = _ from h.fderiv, add_apply,
    deriv_capPatches]
  refine Prod.ext (add_zero _) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp [L, Matrix.vecHead, Matrix.vecTail]

variable {u c N} (hu : ∀ s, LinearIndependent ℝ (u s)) (hN : ∀ s j r, N ≤ r → u s j r = 0)
include hN

/-- The point of the patch is the reflected point of the disc. -/
theorem point_discPatches (i : Fin 1) (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l) :
    (discPatches u c N).point i q = reflectTimes 1 (discPoint (u q.2) (c q.2) q.1) := by
  rw [reflectTimes_discPoint]
  refine Prod.ext (funext fun r ↦ ?_) rfl
  by_cases hr : r < N
  · simp [Patches.point, inclLinear, capCoords, hr]
  · simp [Patches.point, inclLinear, hr, hN _ _ r (not_lt.1 hr)]

/-- The pushed coordinate vectors are the reflected frame of the disc. -/
theorem inclLinear_deriv_discPatches (i : Fin 1) (q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l)
    (j : Fin 2) :
    inclLinear 2 N ((discPatches u c N).deriv i q (Pi.single j 1)) =
      reflectTimes 1 (discFrame (u q.2) (c q.2) q.1 j) := by
  rw [deriv_discPatches, reflectTimes_discFrame]
  refine Prod.ext (funext fun r ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · by_cases hr : r < N
    · rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;> simp [inclLinear, capCoords, hr]
    · simp [inclLinear, hr, hN _ _ r (not_lt.1 hr)]
  all_goals rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;> simp [inclLinear, dotForm_apply]

variable (hc : ∀ s, c s 0 ^ 2 + c s 1 ^ 2 ≤ 1)
include hu hc

/-- The tilted caps are placed in the standard grid. -/
theorem isPlaced_discPatches :
    (discPatches u c N).IsPlaced (standardGrid (Canon.TopologicalSimplex l) capSlots) := by
  have hp := isPlaced_capPatches hu hN
  have hspan : ∀ q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l, dotForm q.1 q.1 < 4 →
      ![dotForm (c q.2) q.1, dotForm q.1 q.1] ∈
        (standardGrid (Canon.TopologicalSimplex l) capSlots).span q.2 := fun q hq ↦ by
    have h := abs_lt.1 (abs_dotForm_lt_two (hc q.2) hq)
    have h1 := hp.mem_span (i := (0 : Fin 1)) hq
    simp [MovingGrid.span, Fin.forall_fin_two, standardGrid, Sites.Exchange.boxGrid, mem_Ioo,
      Patches.time, capTimes] at h1 ⊢
    exact ⟨⟨by linarith, by linarith⟩, h1⟩
  refine
    { isOpen := fun i ↦ hp.isOpen i
      smooth := fun i ↦ (isSmoothAlongFibres_discPatches u c N i).mono (subset_univ _)
      continuousOn_frame := fun _ ↦ continuousOn_const
      inj := fun {s i i' w w'} hw hw' e ↦ hp.inj hw hw' (Prod.ext (congrArg Prod.fst e :)
        (funext (Fin.forall_fin_two.2 ⟨rfl, congrFun (congrArg Prod.snd e) 1⟩)))
      injective_deriv := fun {i q} hq v w e ↦ hp.injective_deriv (i := i) hq ?_
      frame_indep := fun {i q} hq ↦ hp.frame_indep (i := i) hq
      mem_span := fun {_ q} hq ↦ hspan q hq
      proper := fun i K hK hKD ↦ ?_
      bounded := fun i ↦ hp.bounded i
      regular := fun {i q} hq r j hj w ↦ ?_ }
  · rw [deriv_discPatches, deriv_discPatches] at e
    rw [deriv_capPatches, deriv_capPatches]
    exact Prod.ext (congrArg Prod.fst e :)
      (funext (Fin.forall_fin_two.2 ⟨rfl, congrFun (congrArg Prod.snd e) 1⟩))
  · let g : (Fin 2 → ℝ) × Canon.TopologicalSimplex l → (Fin 2 → ℝ) × Canon.TopologicalSimplex l :=
      fun z ↦ (![0, z.1 1], z.2)
    have hg : Continuous g := by fun_prop
    have hcap := hp.proper (i : Fin 1) (g '' K) (hK.image hg) (by
      rintro _ ⟨z, hz, rfl⟩
      have := hKD z hz
      simp [MovingGrid.span, Fin.forall_fin_two, standardGrid, Sites.Exchange.boxGrid, mem_Ioo,
        g] at this ⊢
      exact this.2)
    have hf : Continuous fun q : (Fin 2 → ℝ) × Canon.TopologicalSimplex l ↦
        ((![dotForm (c q.2) q.1, dotForm q.1 q.1] : Fin 2 → ℝ), q.2) :=
      (continuous_snd.comp (continuousOn_univ.1
        (isSmoothAlongFibres_discPatches u c N i).continuousOn)).prodMk continuous_snd
    convert hcap.inter_right (hK.isClosed.preimage hf) using 1
    ext q
    exact ⟨fun hq ↦ ⟨⟨hq.1, _, hq.2, rfl⟩, hq.2⟩, fun hq ↦ ⟨hq.1.1, hq.2⟩⟩
  · rcases Fin.exists_fin_two.1 ⟨r, rfl⟩ with rfl | rfl
    · have h := abs_lt.1 (abs_dotForm_lt_two (hc q.2) hq)
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl <;>
        norm_num [Patches.time, standardGrid, Sites.Exchange.boxGrid] at hj <;> linarith
    · obtain ⟨v, hv⟩ := hp.regular (i := i) hq 1 j hj w
      refine ⟨v, fun r' hr' ↦ ?_⟩
      have := hv r' hr'
      obtain rfl : r' = 1 := le_antisymm (Fin.le_last r') hr'
      rw [deriv_capPatches] at this
      rw [deriv_discPatches]
      simpa using this

end Family

section Labelled

variable {a b : SimplexCategory} {u : C(Canon.TopologicalSimplex a.len, StableTuple 2)}
  {c : C(Canon.TopologicalSimplex a.len, Fin 2 → ℝ)} {N : ℕ}
  (hu : ∀ s, LinearIndependent ℝ (u s)) (hN : ∀ s j r, N ≤ r → u s j r = 0)
  (hc : ∀ s, c s 0 ^ 2 + c s 1 ^ 2 ≤ 1)

/-- The tilted caps of a family of frames and tilts over a simplex, with labels zero. -/
def discLabelled :
    StructuredFamily (fieldStructure labelType) 1 (fun _ : Fin 2 ↦ 1) a :=
  (isPlaced_discPatches hu hN hc).labelled (tag := fun _ _ ↦ 0) (fun _ ↦ continuousOn_const)
    (ContinuousMap.id _)

/-- The points of the tilted caps are the reflected points of the discs. -/
theorem mem_total_discLabelled (p : Point 2 a.len) :
    p ∈ (discLabelled hu hN hc).family.total ↔
      ∃ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 ∧
        reflectTimes 1 (discPoint (u p.2) (c p.2) w) = p.1 :=
  ((isPlaced_discPatches hu hN hc).mem_total_family_iff _ p).trans
    ⟨fun ⟨i, w, hw, he⟩ ↦ ⟨w, (dotForm_self w).symm.trans_lt hw,
        (point_discPatches hN i (w, p.2)).symm.trans he⟩,
      fun ⟨w, hw, he⟩ ↦ ⟨(0 : Fin 1), w, (dotForm_self w).trans_lt hw,
        (point_discPatches hN 0 (w, p.2)).trans he⟩⟩

/-- The values of the tilted caps: the reflected frames of the discs, with label zero. -/
theorem value_discLabelled (p : (discLabelled hu hN hc).family.total) {w : Fin 2 → ℝ}
    (hw : w 0 ^ 2 + w 1 ^ 2 < 4) (he : reflectTimes 1 (discPoint (u p.1.2) (c p.1.2) w) = p.1.1) :
    value (discLabelled hu hN hc) p =
      (fun j ↦ reflectTimes 1 (discFrame (u p.1.2) (c p.1.2) w j), 0) :=
  ((isPlaced_discPatches hu hN hc).value_labelled (tag := fun _ _ ↦ 0)
    (fun _ ↦ continuousOn_const) (ContinuousMap.id _) p (i := (0 : Fin 1)) (u := w)
      ((dotForm_self w).trans_lt hw) ((point_discPatches hN 0 (w, p.1.2)).trans he)).trans
    (Prod.ext (funext fun j ↦ inclLinear_deriv_discPatches hN 0 (w, p.1.2) j) rfl)

/-- Tilted caps with the same frames and tilts agree, whatever the numbers of coordinates. -/
theorem discLabelled_congr {u' : C(Canon.TopologicalSimplex a.len, StableTuple 2)}
    {c' : C(Canon.TopologicalSimplex a.len, Fin 2 → ℝ)} {N' : ℕ}
    (hu' : ∀ s, LinearIndependent ℝ (u' s)) (hN' : ∀ s j r, N' ≤ r → u' s j r = 0)
    (hc' : ∀ s, c' s 0 ^ 2 + c' s 1 ^ 2 ≤ 1) (e : ∀ s, u s = u' s) (e' : ∀ s, c s = c' s) :
    discLabelled hu hN hc = discLabelled hu' hN' hc' := by
  obtain rfl : u = u' := ContinuousMap.ext e
  obtain rfl : c = c' := ContinuousMap.ext e'
  refine (isPlaced_discPatches hu hN hc).labelled_congr _ _ (isPlaced_discPatches hu' hN' hc') _ _
    (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl (fun i w s _ ↦ ?_)
    (fun i w s j _ ↦ ?_) fun _ _ _ _ ↦ rfl
  · exact (point_discPatches hN' i (w, s)).trans (point_discPatches hN i (w, s)).symm
  · exact (inclLinear_deriv_discPatches hN' i (w, s) j).trans
      (inclLinear_deriv_discPatches hN i (w, s) j).symm

/-- Without tilt they are the caps. -/
theorem discLabelled_eq_capLabelled (e : ∀ s, c s = 0) :
    discLabelled hu hN hc = capLabelled hu hN := by
  refine (isPlaced_discPatches hu hN hc).labelled_congr _ _ (isPlaced_capPatches hu hN) _ _
    (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl (fun i w s _ ↦ ?_)
    (fun i w s j _ ↦ ?_) fun _ _ _ _ ↦ rfl
  · refine (point_capPatches hN i (w, s)).trans (Eq.trans ?_ (point_discPatches hN i (w, s)).symm)
    rw [reflectTimes_discPoint]
    exact Prod.ext rfl (by simp [capPoint, capTimes, e])
  · refine (inclLinear_deriv_capPatches hN i (w, s) j).trans
      (Eq.trans ?_ (inclLinear_deriv_discPatches hN i (w, s) j).symm)
    rw [reflectTimes_discFrame]
    exact Prod.ext rfl (by simp [capFrame, e])

/-- The tilted caps are natural in the simplex of parameters. -/
theorem discLabelled_comp_map (f : b ⟶ a) :
    discLabelled (u := u.comp (Canon.TopologicalSimplex.map f))
        (c := c.comp (Canon.TopologicalSimplex.map f))
        (fun _ ↦ hu _) (fun _ ↦ hN _) (fun _ ↦ hc _) =
      (discLabelled hu hN hc).reindex some (fun _ ↦ OrderHom.id) f := by
  refine Eq.trans ?_ ((isPlaced_discPatches hu hN hc).labelled_comp_map (tag := fun _ _ ↦ 0)
    (fun _ ↦ continuousOn_const) (ContinuousMap.id _) f)
  refine (isPlaced_discPatches (u := u.comp (Canon.TopologicalSimplex.map f))
      (c := c.comp (Canon.TopologicalSimplex.map f))
      (fun _ ↦ hu _) (fun _ ↦ hN _) (fun _ ↦ hc _)).labelled_congr _ _
    (isPlaced_discPatches hu hN hc) _ _ (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl
    (fun i w s _ ↦ ?_) (fun i w s j _ ↦ ?_) fun _ _ _ _ ↦ rfl
  · exact (point_discPatches hN i (w, _)).trans
      (point_discPatches (u := u.comp (Canon.TopologicalSimplex.map f))
        (c := c.comp (Canon.TopologicalSimplex.map f)) (fun s ↦ hN _) i (w, s)).symm
  · exact (inclLinear_deriv_discPatches hN i (w, _) j).trans
      (inclLinear_deriv_discPatches (u := u.comp (Canon.TopologicalSimplex.map f))
        (c := c.comp (Canon.TopologicalSimplex.map f)) (fun s ↦ hN _) i (w, s) j).symm

/-- **Tilted caps have an extremum form of a minimum.** -/
theorem isExtremumForm_discLabelled :
    IsExtremumForm 1 (discLabelled hu hN hc).family.total univ := by
  have hp := isPlaced_discPatches hu hN hc
  refine ⟨N, {q | dotForm q.1 q.1 < 4}, (discPatches u c N).param 0, fun q ↦ dotForm q.1 q.1,
    hp.isPatchOf_labelled (tag := fun _ _ ↦ 0) (fun _ ↦ continuousOn_const) (ContinuousMap.id _)
      (0 : Fin 1) fun j ↦ Subsingleton.elim (α := Fin 1) _ _, ?_, fun q v hv ↦ ?_, fun q _ ↦ rfl⟩
  · exact (isSmoothAlongFibres_capPatches u N 0).comp_left
      ((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _))
  · show 0 < 1 * fderiv ℝ (fderiv ℝ fun w ↦ dotForm w w) q.1 v v
    have hd : ∀ w : Fin 2 → ℝ, fderiv ℝ (fun w ↦ dotForm w w) w = (dotForm + dotForm.flip) w :=
      fun w ↦ ((dotForm.hasFDerivAt.clm_apply (hasFDerivAt_id w)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp)).fderiv
    rw [funext hd, (dotForm + dotForm.flip).hasFDerivAt.fderiv]
    simpa [← two_mul] using Sites.dotForm_self_pos hv

/-- **Tilted caps have minima only.** -/
theorem hasCriticalPointsIn_discLabelled :
    HasCriticalPointsIn CriticalData.IsMinimum (discLabelled hu hN hc) := by
  intro p ch hch hcrit
  obtain ⟨M, dom, φ, F, hφ, hF, hsign, ht⟩ := isExtremumForm_discLabelled hu hN hc
  obtain ⟨hvv, hdet⟩ := hφ.extremum_criticalData hF hsign ht hch hcrit
  exact (Sites.minimum_data.{0} _ hvv hdet).1.2 ⟨PUnit.unit, trivial⟩

/-- Tilted caps lie among the surfaces with minima only, at the index of the cell. -/
theorem mem_minimumSub_discLabelled :
    minimumSub.Mem (d := Index.mk 1 unitIndex) (l := op a)
      (discLabelled hu hN hc) :=
  hasCriticalPointsIn_discLabelled hu hN hc

end Labelled

section Comparison

open Bundle HigherCat HigherBord
open CobordismProgram.Noncompact (upperSub)

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel turnModObj turnIsModHom
  minimumModObj minimumIsModHom rotMinimumModObj rotMinimumIsModHom

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  {Q : Type} [TopologicalSpace Q] [MulAction SO₂ Q] [ContinuousSMul SO₂ Q]
  (φ : C(Q, OrthonormalFrameB 2 E))
  (hφ : ∀ (g : SO₂) (q : Q), φ (g • q) = Matrix.rotationGroup.inclusion 2 g • φ q)
  {L : SimplexCategoryᵒᵖ} {u : C(Canon.TopologicalSimplex L.unop.len, StableTuple 2)}
  {c : C(Canon.TopologicalSimplex L.unop.len, Fin 2 → ℝ)} {N : ℕ}
  (hu : ∀ s, LinearIndependent ℝ (u s)) (hN : ∀ s j r, N ≤ r → u s j r = 0)
  (hc : ∀ s, c s 0 ^ 2 + c s 1 ^ 2 ≤ 1)

/-- The tilted caps at the index of the top of the shape of a 2-morphism. -/
def discAtTop : (minimumSub.toDiagram.obj cellTop).obj L :=
  (minimumSub.toDiagram.map cellTopIso.inv).app L
    ⟨discLabelled hu hN hc, mem_minimumSub_discLabelled hu hN hc⟩

/-- Without tilt they are the cell of caps at the top. -/
theorem discAtTop_eq_minimumCapCells (x : (frameParams 2).obj L)
    (e : ∀ s, u s = stdFrames x s) (e' : ∀ s, c s = 0) :
    discAtTop hu hN hc = (minimumCapCells.app cellTop).app L (cellTopIso.inv, x) :=
  Subtype.ext (congrArg (fun y ↦ ((fieldBord labelType).map cellTopIso.inv).app L y)
    ((discLabelled_eq_capLabelled hu hN hc e').trans
      (capLabelled_congr hu hN (linearIndependent_stdFrames x) (stdFrames_eq_zero x) e)))

/-- The tilted caps at the top, as a family. -/
abbrev discAtTopFamily : StructuredFamily (fieldStructure labelType)
    (Bridge.toCanonGamma.obj cellTop.1).card (fun i ↦ (cellTop.2.unop i).len) L.unop :=
  (discAtTop hu hN hc).1

/-- The tilted caps at the top are those of the index of the cell, reindexed. -/
theorem discAtTopFamily_eq : discAtTopFamily hu hN hc =
    (discLabelled hu hN hc).reindex (Bridge.toCanonGamma.map cellTopIso.inv.1).toFun
      (fun i ↦ (cellTopIso.inv.2.unop i).toOrderHom) (𝟙 _) :=
  Opens.fieldBord_map_apply (D := labelType) cellTopIso.inv (L := L) (discLabelled hu hN hc)

/-- The intervals of the tilted caps at the top. -/
theorem intervals_discAtTop (i : Fin 2) (j : Fin ((cellTop.2.unop i).len + 1))
    (s : Canon.TopologicalSimplex L.unop.len) :
    ((discAtTopFamily hu hN hc).family.intervals i).lo j s = (if (j : ℕ) = 0 then -4 else 2) ∧
      ((discAtTopFamily hu hN hc).family.intervals i).hi j s = if (j : ℕ) = 0 then -2 else 4 := by
  rw [discAtTopFamily_eq]
  show (if _ = (0 : Fin 2) then (-4 : ℝ) else 2) = _ ∧ (if _ = (0 : Fin 2) then (-2 : ℝ) else 4) = _
  revert j
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    exact Fin.forall_fin_two.2 ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The points of the tilted caps at the top. -/
theorem mem_total_discAtTop (z : Point 2 L.unop.len) :
    z ∈ (discAtTopFamily hu hN hc).family.total ↔
      ∃ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 < 4 ∧
        reflectTimes 1 (discPoint (u z.2) (c z.2) w) = z.1 := by
  refine Iff.trans ?_ (mem_total_discLabelled hu hN hc z)
  constructor
  · intro hz
    rw [discAtTopFamily_eq] at hz
    obtain ⟨β, -, β', -, h⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨β', by simpa [Canon.TopologicalSimplex.map_id] using h⟩
  · intro hz
    rw [discAtTopFamily_eq]
    obtain ⟨β', h⟩ := mem_iUnion.1 hz
    refine mem_iUnion.2
      ⟨(0 : Fin 1), ?_, β', ?_, by simpa [Canon.TopologicalSimplex.map_id] using h⟩
    · intro i
      have hb := (discLabelled hu hN hc).family.isBordismFamily_total.mem_box z hz i
      revert i
      refine Fin.forall_fin_two.2 ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
      · simp [IntervalGrid.reindex, IntervalFamily.reindex, Canon.TopologicalSimplex.map_id]
        exact hb
      · simp [IntervalGrid.reindex, IntervalFamily.reindex, Canon.TopologicalSimplex.map_id]
        exact hb
    · obtain rfl : β' = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl

/-- The values of the tilted caps at the top. -/
theorem value_discAtTop (z : (discAtTopFamily hu hN hc).family.total) {w : Fin 2 → ℝ}
    (hw : w 0 ^ 2 + w 1 ^ 2 < 4)
    (he : reflectTimes 1 (discPoint (u z.1.2) (c z.1.2) w) = z.1.1) :
    value (discAtTopFamily hu hN hc) z =
      (fun j ↦ reflectTimes 1 (discFrame (u z.1.2) (c z.1.2) w j), 0) := by
  have hs : Canon.TopologicalSimplex.map (𝟙 L.unop) z.1.2 = z.1.2 := by
    simp [Canon.TopologicalSimplex.map_id]
  have hz : z.1 ∈ ((discLabelled hu hN hc).reindex (Bridge.toCanonGamma.map cellTopIso.inv.1).toFun
      (fun i ↦ (cellTopIso.inv.2.unop i).toOrderHom) (𝟙 L.unop)).family.total :=
    discAtTopFamily_eq hu hN hc ▸ z.2
  refine (StructuredFamily.value_congr (discAtTopFamily_eq hu hN hc) z.2 hz).trans ?_
  refine (value_discLabelled hu hN hc
    (Opens.basePoint (discLabelled hu hN hc) _ _ _ ⟨z.1, hz⟩) hw ?_).trans ?_
  · show reflectTimes 1 (discPoint (u (Canon.TopologicalSimplex.map _ z.1.2))
      (c (Canon.TopologicalSimplex.map _ z.1.2)) w) = z.1.1
    rw [hs]
    exact he
  · show (fun j ↦ reflectTimes 1 (discFrame (u (Canon.TopologicalSimplex.map _ z.1.2))
      (c (Canon.TopologicalSimplex.map _ z.1.2)) w j), (0 : ℝ × ℝ)) = _
    rw [hs]

omit hu hN hc in
/-- The parts of a family with one label are its points. -/
theorem mem_part_iff_mem_total {k : Fin 2 → ℕ} {l : ℕ} (σ : BordismFamily 2 1 k l) (β : Fin 1)
    (z : Point 2 l) : z ∈ σ.part β ↔ z ∈ σ.total :=
  ⟨fun h ↦ mem_iUnion.2 ⟨β, h⟩, fun h ↦
    let ⟨β', h'⟩ := mem_iUnion.1 h
    Subsingleton.elim β' β ▸ h'⟩

/-- **A round disc read backwards is the tilted cap paired with its frames.** -/
theorem strNcToUpper_app_eq_discAtTop (p : (roundDiscs E : SSet.{0}).obj L)
    (q : (extComplex Q).obj L)
    (hd : ∀ s, IsDiscData p.1.1 (stdToExt s)
      (φ ((show C(ExtSimplex L.unop.len, Q) from q) (stdToExt s))) (u s) (c s)) :
    ((strNcToUpper (Homeomorph.refl (OrthonormalFrameB 2 E)) fun _ _ ↦ rfl).app cellTop).app L
        p.1 =
      ((rotMinimumToClasses φ hφ).app cellTop).app L
        ((PairOrbit.pairing (extComplex SO₂) minimumSub.toDiagram (extComplex Q) cellTop).app L
          (discAtTop hu hN hc, q)) := by
  have hleft : ∀ z : Point 2 L.unop.len,
      (reflectTimes (1 : Fin 2) z.1, stdToExt z.2) ∈ p.1.1.forget.toFamily.total ↔
        z ∈ (discAtTopFamily hu hN hc).family.total := fun z ↦ by
    refine Iff.trans ⟨fun h ↦ ?_, fun ⟨w, hw, he⟩ ↦ ?_⟩ (mem_total_discAtTop hu hN hc z).symm
    · obtain ⟨w, hw, he⟩ := (hd z.2).exists_of_mem_total h
      exact ⟨w, hw, by rw [he, CobordismGeneral.Values.reflectTimes_reflectTimes]⟩
    · rw [← he, CobordismGeneral.Values.reflectTimes_reflectTimes]
      exact (hd z.2).mem_total hw
  have htot : ∀ z : Point 2 L.unop.len,
      z ∈ (reverseStructured (1 : Fin 2) (strToFields (a := L.unop) p.1.1)).family.total ↔
        z ∈ (discAtTopFamily hu hN hc).family.total := fun z ↦
    ((CobordismGeneral.Values.mem_total_reverseFamily (1 : Fin 2)).trans
      ⟨fun h ↦ FramedParamFamily.mem_total_of_mem_pull (g := stdIncl L.unop.len) h,
        fun h ↦ by
          show _ ∈ (p.1.1.forget.toFamily.pull (stdIncl L.unop.len)).total
          rw [ParamFamily.total_pull]
          exact h⟩).trans (hleft z)
  refine Subtype.ext (StructuredFamily.eq_of_value_eq ?_ fun z hz hz' ↦ ?_)
  · refine BordismFamily.ext (funext fun i ↦ ?_) (funext fun β ↦ Set.ext fun z ↦ ?_)
    · refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_)
        (funext fun j ↦ funext fun s ↦ ?_)
      · refine Eq.trans ?_ (intervals_discAtTop hu hN hc i j s).1.symm
        show ((CobordismGeneral.Values.reverseGrid (1 : Fin 2)
          (strToFields (a := L.unop) p.1.1).family.intervals) i).lo j s = _
        revert j
        revert i
        refine Fin.forall_fin_two.2 ⟨fun j ↦ ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
        · rw [CobordismGeneral.Values.reverseGrid_of_ne _ _ zero_ne_one]
          exact (p.2.1 0 j _).1
        · rw [CobordismGeneral.Values.reverseGrid_self]
          refine (congrArg Neg.neg (p.2.1 1 _ _).2).trans ?_
          show -(if (1 : ℕ) = 0 then (-2 : ℝ) else 4) = if (0 : ℕ) = 0 then (-4 : ℝ) else 2
          norm_num
        · rw [CobordismGeneral.Values.reverseGrid_self]
          refine (congrArg Neg.neg (p.2.1 1 _ _).2).trans ?_
          show -(if (0 : ℕ) = 0 then (-2 : ℝ) else 4) = if (1 : ℕ) = 0 then (-4 : ℝ) else 2
          norm_num
      · refine Eq.trans ?_ (intervals_discAtTop hu hN hc i j s).2.symm
        show ((CobordismGeneral.Values.reverseGrid (1 : Fin 2)
          (strToFields (a := L.unop) p.1.1).family.intervals) i).hi j s = _
        revert j
        revert i
        refine Fin.forall_fin_two.2 ⟨fun j ↦ ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
        · rw [CobordismGeneral.Values.reverseGrid_of_ne _ _ zero_ne_one]
          exact (p.2.1 0 j _).2
        · rw [CobordismGeneral.Values.reverseGrid_self]
          refine (congrArg Neg.neg (p.2.1 1 _ _).1).trans ?_
          show -(if (1 : ℕ) = 0 then (-4 : ℝ) else 2) = if (0 : ℕ) = 0 then (-2 : ℝ) else 4
          norm_num
        · rw [CobordismGeneral.Values.reverseGrid_self]
          refine (congrArg Neg.neg (p.2.1 1 _ _).1).trans ?_
          show -(if (0 : ℕ) = 0 then (-4 : ℝ) else 2) = if (1 : ℕ) = 0 then (-2 : ℝ) else 4
          norm_num
    · exact (mem_part_iff_mem_total _ β z).trans
        ((htot z).trans (mem_part_iff_mem_total _ β z).symm)
  · obtain ⟨w, hw, he⟩ := (mem_total_discAtTop hu hN hc z).1 hz'
    have hq : reflectTimes (1 : Fin 2) z.1 = discPoint (u z.2) (c z.2) w := by
      rw [← he, CobordismGeneral.Values.reflectTimes_reflectTimes]
    let β := φ ((show C(ExtSimplex L.unop.len, Q) from q) (stdToExt z.2))
    refine Eq.trans (b := Quotient.mk (structureClassSetoid (n := 2) (OrthonormalFrameB 2 E))
      (β, fun j ↦ reflectTimes 1 (discFrame (u z.2) (c z.2) w j))) ?_ ?_
    · refine congrArg (fun x ↦ BaseChange.classMap
        (ContinuousMap.id (OrthonormalFrameB 2 E)) (fun _ _ ↦ rfl)
        ((structureClassType 2 (OrthonormalFrameB 2 E)).map
          (reflectTimes (1 : Fin 2)).toLinearMap x))
        (classAt_disc (hd z.2) hw (q := ⟨(reflectTimes 1 z.1, stdToExt z.2), (hleft z).2 hz'⟩)
          (Prod.ext hq.symm rfl))
    · exact (congrArg (fun x : (Fin 2 → Ambient 2) × (ℝ × ℝ) ↦
        Quotient.mk (structureClassSetoid (n := 2) (OrthonormalFrameB 2 E)) (β, x.1))
        (value_discAtTop hu hN hc ⟨z, hz'⟩ hw he)).symm

end Comparison

end CobordismProgram.Oriented

end

/-
The linking matrix of a tangle got by surgery from the linking numbers of a presentation.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentationLinking
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryWinding

/-!
# The linking matrix of a tangle got by surgery

A product of powers of the angles under which the components of a surgery presentation are seen,
which does not turn along the parallels of the link, extends to the exterior of the presented
tangle. Its windings along the meridians and longitudes show that `det Lk` times the linking
matrix of the tangle is `det Lk • U - C * adj Lk * Cᵀ`, for the blocks `U`, `C` and `Lk` of the
linking numbers of the presentation.

## Main definitions

* `FiniteTypeFoundations.componentAngle`: half the solid angle of a component, in the circle.

## Main results

* `FiniteTypeFoundations.IsSurgeryOn.det_smul_linkingMatrix`.
-/

open Set Function GaussLinking TangleB
open scoped ContDiff unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f k : ℕ} {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- Two lifts of one path to the circle change by the same amount over an interval. -/
theorem lift_sub_eq_of_le {P P' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b))
    (hP' : ContinuousOn P' (Icc a b))
    (h : ∀ x ∈ Icc a b, Circle.exp (P x) = Circle.exp (P' x)) : P b - P a = P' b - P' a := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (h a (left_mem_Icc.2 hab))
  have : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have key : (fun x : Icc a b => P x) = fun x : Icc a b => P' x + n * (2 * Real.pi) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (continuousOn_iff_continuous_domRestrict.1 hP)
      ((continuousOn_iff_continuous_domRestrict.1 hP').add continuous_const)
      (funext fun x => by
        show Circle.exp (P x) = Circle.exp (P' x + n * (2 * Real.pi))
        rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, h x x.2])
      ⟨a, left_mem_Icc.2 hab⟩ hn
  have hb := congrFun key ⟨b, right_mem_Icc.2 hab⟩
  simp only at hb
  linarith

/-- The interval run once. -/
def unitPath : Path (0 : I) 1 where
  toFun := id
  source' := rfl
  target' := rfl

/-- Half the solid angle under which the closed component `κ` is seen from a point of the cube, as
a point of the circle. -/
def componentAngle (S : FramedTangleB (g + f) k) (κ : Fin (g + f) ⊕ Fin k) (q : Space) : Circle :=
  AddCircle.toCircle (solidAngle 1 (S.toTangleB.closedCurve κ) (cubeCoords S.toTangleB q))

namespace AreTubesOf

variable (hT : AreTubesOf S K J)

include hT

/-- In the coordinates of the box the faces of the cube are the faces of the box. -/
theorem cubeCoords_facePoint (b : ArcIndex g f) (x : ℝ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    (cubeCoords S.toTangleB (facePoint b.isTop x y : Space)).2.1 = y ∧
      (cubeCoords S.toTangleB (facePoint b.isTop x y : Space)).2.2 =
        (S.arc (finSumFinEquiv b) 0).2.2 := by
  have h0 : ‖(0 : ℂ)‖ ≤ 2 := by simp
  rw [← hT.boxArcTube_core b (left_mem_Icc.2 zero_le_one)]
  simp only [boxArcTube, cubeCoords_apply, (hT.2.2.1 b 0 h0).1, endPoint, facePoint_apply_two,
    facePoint_apply_one _ _ hy, and_self]

/-- In front of the ends the face misses the closed components. -/
theorem closedCurve_ne_of_face (κ : Fin (g + f) ⊕ Fin k) (b : ArcIndex g f) {v : ℝ × ℝ × ℝ}
    (hz : v.2.2 = (S.arc (finSumFinEquiv b) 0).2.2) (hy : v.2.1 < 0) (s : ℝ) :
    S.toTangleB.closedCurve κ s ≠ v := by
  intro e
  have hface : v.2.2 = 0 ∨ v.2.2 = S.height := hz ▸ (S.arc_zero_mem (finSumFinEquiv b)).2.2.2
  rcases κ with i | j
  · obtain ⟨b', rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨p, hp, e'⟩ := hT.tent_eq_boxArcTube_zero b' (τ := s) (by
      rw [show S.toTangleB.tent _ s = v from e]
      rcases hface with h | h <;> rw [h] <;> simp [S.height_pos.le])
    rw [show S.toTangleB.tent _ s = v from e] at e'
    have h0 : ‖(0 : ℂ)‖ ≤ 2 := by simp
    have hend := hT.eq_zero_or_eq_one_of_boxArcTube_face b' hp h0 (by
      rw [← e']
      rcases hface with h | h <;> rw [h] <;> simp)
    rw [e', (hT.boxArcTube_end b' hend h0).1] at hy
    simp at hy
  · obtain ⟨-, -, -, -, h1, h2⟩ := S.circle_mem_openBox j s
    rw [show S.toTangleB.circle j s = v from e] at h1 h2
    rcases hface with h | h <;> linarith

/-- A point of the tube of an arc off the core misses the closed components. -/
theorem closedCurve_ne_boxArcTube (κ : Fin (g + f) ⊕ Fin k) (b : ArcIndex g f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ = 1) (s : ℝ) :
    S.toTangleB.closedCurve κ s ≠ boxArcTube S K b (t, w) :=
  hT.closedCurve_ne_cubeCoords κ (hT.arc_mem_cubeExterior b ht (hw.trans_le one_le_two))
    (fun b' p hp e => by
      have := (hT.boxArcTube_inj ht (hw.trans_le one_le_two) hp (by simp)
        (congrArg (cubeCoords S.toTangleB) e)).2.2
      rw [this, norm_zero] at hw
      exact zero_ne_one hw) s

/-- A point of the boundary of the tube of a circle misses the closed components. -/
theorem closedCurve_ne_circleTube (κ : Fin (g + f) ⊕ Fin k) (j : Fin k) (t s : ℝ) :
    S.toTangleB.closedCurve κ s ≠ circleTube S J j (t, 1) :=
  hT.closedCurve_ne_cubeCoords κ (hT.circle_mem_cubeExterior j t norm_one)
    (fun b p hp e => hT.boxArcTube_ne_circleTube (w := 0) hp (by simp) (by simp)
      (congrArg (cubeCoords S.toTangleB) e.symm)) s

/-- The closed components miss the closed parallels. -/
theorem closedCurve_ne_parallelLoop (κ : Fin (g + f) ⊕ Fin k) (b : ArcIndex g f) (t s : ℝ) :
    S.toTangleB.closedCurve κ s ≠ parallelLoop S K b t := by
  rcases hT.parallelLoop_cases b t with ⟨p, hp, h⟩ | ⟨hy, hz⟩
  · rw [h]
    exact hT.closedCurve_ne_boxArcTube κ b (Ioo_subset_Icc_self hp) norm_one s
  · exact hT.closedCurve_ne_of_face κ b hz (by rw [hy]; norm_num) s

/-- **The turn along a longitude.** Along the approach to the initial point, the parallel and the
approach back from the final point the angle of a component turns as along the closed parallel. -/
theorem exists_lift_longitude (κ : Fin (g + f) ⊕ Fin k) (b : ArcIndex g f) :
    ∃ (A : Bool → C(I, ℝ)) (Γ : C(I, ℝ)),
      (∀ (e : Bool) (t : I), Circle.exp (A e t) = componentAngle S κ (facePoint b.isTop
        ((t : ℝ) * b.endX e) (-1 + (t : ℝ) * (11 / 12)) : Space)) ∧
      (∀ t : I, Circle.exp (Γ t) = componentAngle S κ (K b (t, 1))) ∧
      A false 1 - A false 0 + (Γ 1 - Γ 0) - (A true 1 - A true 0) =
        gaussLinking 1 (S.toTangleB.closedCurve κ) (parallelLoop S K b) / 2 := by
  set c := S.toTangleB.closedCurve κ
  set z := (S.arc (finSumFinEquiv b) 0).2.2
  have hc : ContDiff ℝ 1 c := contDiff_infty.1 (S.toTangleB.contDiff_closedCurve κ) 1
  have hcp : Periodic c 1 := S.toTangleB.closedCurve_periodic κ
  have hθ : ∀ {Y : Type} [TopologicalSpace Y] {m : Y → ℝ × ℝ × ℝ}, Continuous m →
      (∀ y s, c s ≠ m y) → Continuous fun y => AddCircle.toCircle (solidAngle 1 c (m y)) :=
    fun hm hne => AddCircle.continuous_toCircle.comp
      ((continuousOn_solidAngle hc hcp).comp_continuous hm fun y => hne y)
  -- the lift on the face
  let F : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (p.1, min p.2 (-(1 / 24)), z)
  have hFne : ∀ p s, c s ≠ F p := fun p s =>
    hT.closedCurve_ne_of_face κ b (v := F p) rfl ((min_le_right p.2 _).trans_lt (by norm_num)) s
  let D : C(ℝ × ℝ, Circle) := ⟨_, hθ (m := F) (by fun_prop) hFne⟩
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (D (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts D
    ((0, 0) : ℝ × ℝ) a₀ ha₀
  let ℓ : C(ℝ × ℝ × ℝ, ℝ) := L.comp ⟨fun v => (v.1, v.2.1), by fun_prop⟩
  have hℓ : ∀ v : ℝ × ℝ × ℝ, v.2.1 ≤ -(1 / 12) → v.2.2 = z →
      Circle.exp (ℓ v) = AddCircle.toCircle (solidAngle 1 c v) := by
    intro v hy hz
    show Circle.exp (L (v.1, v.2.1)) = _
    rw [show Circle.exp (L (v.1, v.2.1)) = D (v.1, v.2.1) from congrFun hL _]
    show AddCircle.toCircle (solidAngle 1 c (v.1, min v.2.1 (-(1 / 24)), z)) = _
    rw [min_eq_left (hy.trans (by norm_num)), ← hz]
  -- the lift on the parallel
  have hA : Continuous fun t : ℝ => boxArcTube S K b (t, 1) :=
    (hT.contDiff_boxArcTube b).continuous.comp (continuous_id.prodMk continuous_const)
  let G : C(ℝ, Circle) := ⟨_, hθ (m := fun t : ℝ => boxArcTube S K b (projIcc 0 1 zero_le_one t, 1))
    (hA.comp (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one' ℝ))))
    fun t s => hT.closedCurve_ne_boxArcTube κ b (Subtype.coe_prop _) norm_one s⟩
  obtain ⟨b₀, hb₀⟩ := Circle.exp_surjective (G 0)
  obtain ⟨Γ, ⟨-, hΓ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G
    (0 : ℝ) b₀ hb₀
  have hΓ' : ∀ t ∈ Icc (0 : ℝ) 1,
      Circle.exp (Γ t) = AddCircle.toCircle (solidAngle 1 c (boxArcTube S K b (t, 1))) := by
    intro t ht
    rw [show Circle.exp (Γ t) = G t from congrFun hΓ t]
    show AddCircle.toCircle (solidAngle 1 c (boxArcTube S K b (projIcc 0 1 zero_le_one t, 1))) = _
    rw [projIcc_of_mem _ ht]
  let A : Bool → C(I, ℝ) := fun e =>
    ⟨fun t => ℓ (cubeCoords S.toTangleB (facePoint b.isTop ((t : ℝ) * b.endX e)
      (-1 + (t : ℝ) * (11 / 12)) : Space)), ℓ.continuous.comp
        ((contDiff_cubeCoords S.toTangleB).continuous.comp (continuous_subtype_val.comp
          ((continuous_facePoint b.isTop).comp (by fun_prop :
            Continuous fun t : I => ((t : ℝ) * b.endX e, -1 + (t : ℝ) * (11 / 12))))))⟩
  have hA0 : A false 0 = A true 0 := by simp [A]
  have hA1 : ∀ e : Bool, A e 1 = ℓ (boxArcTube S K b (if e then 1 else 0, 1)) := by
    intro e
    have h1 : ‖(1 : ℂ)‖ ≤ 2 := by norm_num
    have : K b (if e then 1 else 0, 1) = (endPoint b e 1 : Space) := by
      cases e
      exacts [(hT.2.2.1 b 1 h1).1, (hT.2.2.1 b 1 h1).2]
    simp only [A, ContinuousMap.coe_mk, boxArcTube, this, BottomTopTangle.endPoint_one]
    norm_num
  refine ⟨A, Γ.comp ⟨Subtype.val, continuous_subtype_val⟩, fun e t => ?_,
    fun t => hΓ' t t.2, ?_⟩
  · have hy : -1 + (t : ℝ) * (11 / 12) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    obtain ⟨h1, h2⟩ := hT.cubeCoords_facePoint b ((t : ℝ) * b.endX e) hy
    exact hℓ _ (by rw [h1]; linarith [t.2.2]) h2
  obtain ⟨P, hP, hPv, hPδ⟩ := exists_lift_toCircle_solidAngle hc
    ((hT.contDiff_parallelLoop b).of_le (by norm_num)) hcp
    (fun s t => hT.closedCurve_ne_parallelLoop κ b t s)
  have hβ : ∀ v : ℝ, closeOffset v = 0 →
      parallelLoop S K b v = boxArcTube S K b (closeParam v, 1) := fun v hv => by
    simp [parallelLoop, closeTo, hv]
  have step1 : P (1 / 8) - P (-(1 / 8)) = Γ 1 - Γ 0 := by
    have h := lift_sub_eq_of_le (P' := fun v => Γ (closeParam v))
      (show -(1 / 8 : ℝ) ≤ 1 / 8 by norm_num) hP.continuousOn
      (Γ.continuous.comp contDiff_closeParam.continuous).continuousOn fun v hv => by
        rw [hPv, hΓ' _ (closeParam_mem_Icc v),
          hβ v (closeOffset_eq_zero_of_abs_le (abs_le.2 hv))]
    rwa [closeParam_eighth, closeParam_neg_eighth] at h
  have hend : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ v, closeParam v = e →
      parallelLoop S K b v = boxArcTube S K b (e, 1) := by
    intro e he v hv
    simp only [parallelLoop, closeTo, hv]
    rcases he with rfl | rfl <;> simp [Prod.mk_zero_zero]
  have step2 : P (7 / 8) - P (1 / 8) =
      ℓ (boxArcTube S K b (0, 1)) - ℓ (boxArcTube S K b (1, 1)) := by
    have h := lift_sub_eq_of_le (P' := fun v => ℓ (parallelLoop S K b v))
      (show (1 / 8 : ℝ) ≤ 7 / 8 by norm_num) hP.continuousOn
      (ℓ.continuous.comp (hT.contDiff_parallelLoop b).continuous).continuousOn fun v hv => by
        rw [hPv]
        have h1 : ‖(1 : ℂ)‖ ≤ 2 := by norm_num
        obtain ⟨y0, z0⟩ := hT.boxArcTube_end b (Or.inl rfl) h1
        obtain ⟨y1, z1⟩ := hT.boxArcTube_end b (Or.inr rfl) h1
        rw [← hT.hasPairedEnds.1] at z1
        simp only [Complex.one_re] at y0 y1
        have hface : (parallelLoop S K b v).2.1 = -(1 / 12) ∧
            (parallelLoop S K b v).2.2 = z := by
          rcases closeOffset_or_closeParam_of_mem hv with h | h | h
          · simp only [parallelLoop, closeTo, h, one_smul, add_sub_cancel, Prod.fst_add,
              Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, y0, y1, z0, z1, z]
            constructor <;> ring
          · rw [hend 0 (Or.inl rfl) v h]; exact ⟨y0, z0⟩
          · rw [hend 1 (Or.inr rfl) v h]; exact ⟨y1, z1⟩
        exact (hℓ _ hface.1.le hface.2).symm
    rwa [hend 1 (Or.inr rfl) (1 / 8) closeParam_eighth,
      hend 0 (Or.inl rfl) (7 / 8) (closeParam_eq_zero_of_mem ⟨by norm_num, le_rfl⟩)] at h
  have step3 : P (7 / 8) - P (-(1 / 8)) = P 1 - P 0 := by
    have h := lift_sub_eq_of_le (P := fun v => P (v + 1)) (P' := P)
      (show -(1 / 8 : ℝ) ≤ 0 by norm_num) (hP.comp (continuous_add_const 1)).continuousOn
      hP.continuousOn fun v _ => by rw [hPv, hPv, parallelLoop_periodic b v]
    norm_num at h ⊢
    linarith
  rw [← hPδ]
  have e0 := hA1 false
  have e1 := hA1 true
  simp only [Bool.false_eq_true, if_false, if_true] at e0 e1
  show A false 1 - A false 0 + (Γ 1 - Γ 0) - (A true 1 - A true 0) = _
  linarith

end AreTubesOf

/-- **The linking matrix of a tangle got by surgery.** If the writhes of a diagram of a surgery
presentation are the entries of a matrix with the blocks `U`, `C` and `Lk`, or twice them off the
diagonal, then `det Lk` times the linking matrix of the presented tangle is
`det Lk • U - C * adj Lk * Cᵀ`. -/
theorem IsSurgeryOn.det_smul_linkingMatrix {B : BottomTopTangle g f}
    (hS : IsSurgeryOn S B) {Lk : Matrix (Fin k) (Fin k) ℤ}
    (hLk : IsCircleLinkingMatrix S Lk) {D : QTangleDecomposition (ArcIndex g f ⊕ Fin k)}
    (hD : D.Presents (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k))) S)
    {U : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} {C : Matrix (ArcIndex g f) (Fin k) ℤ}
    (hW : ∀ u v, D.writhe u v =
      (if u = v then 1 else 2) * Matrix.fromBlocks U C C.transpose Lk u v)
    {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (hL : B.IsLinkingMatrix L) :
    Lk.det • L = Lk.det • U - C * Lk.adjugate * C.transpose := by
  classical
  obtain ⟨K, J, hT, h, ν, hinj, hνinj, hcov, hmeet, hpar, harc, htor⟩ := hS
  set E := Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin k)) with hE
  set M := Matrix.fromBlocks U C C.transpose Lk
  set Q := {q : cubeExterior J // h q ∈ B.exterior}
  have hEb : ∀ (u : ArcIndex g f ⊕ Fin k) (b : ArcIndex g f),
      E u = Sum.inl (finSumFinEquiv b) ↔ u = Sum.inl b := fun u b =>
    E.injective.eq_iff' rfl
  -- the angle of a component
  let θ : ArcIndex g f ⊕ Fin k → Space → Circle := fun u q => componentAngle S (E u) q
  have hne : ∀ (κ : Fin (g + f) ⊕ Fin k) (q : Q) (s : ℝ),
      S.toTangleB.closedCurve κ s ≠ cubeCoords S.toTangleB (q.1 : Space) := fun κ q s =>
    hT.closedCurve_ne_cubeCoords κ q.1.2 (fun b p hp e => q.2 (mem_iUnion.2 ⟨b,
      TubeDomain.of ⟨p, hp⟩ 0, by simp [TubeDomain.of],
      (harc q.1 b (TubeDomain.of ⟨p, hp⟩ 0) e).symm⟩)) s
  have hθc : ∀ u, Continuous fun q : Q => θ u q.1 := fun u =>
    AddCircle.continuous_toCircle.comp ((continuousOn_solidAngle
      (contDiff_infty.1 (S.toTangleB.contDiff_closedCurve (E u)) 1)
      (S.toTangleB.closedCurve_periodic (E u))).comp_continuous
        ((contDiff_cubeCoords S.toTangleB).continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)) fun q => hne (E u) q)
  -- the turns
  have hlam : ∀ u j, ∃ P : C(I, ℝ), (∀ t : I, Circle.exp (P t) = θ u (J j (t, 1))) ∧
      P 1 - P 0 = 2 * Real.pi * M u (Sum.inr j) := by
    intro u j
    obtain ⟨P, hP, hPv, hPδ⟩ := exists_lift_toCircle_solidAngle
      (contDiff_infty.1 (S.toTangleB.contDiff_closedCurve (E u)) 1)
      (γ := fun t => circleTube S J j (t, 1))
      (((contDiff_infty.1 (hT.contDiff_circleTube j) 1).comp
        (contDiff_id.prodMk contDiff_const)))
      (S.toTangleB.closedCurve_periodic (E u))
      fun s t => hT.closedCurve_ne_circleTube (E u) j t s
    refine ⟨⟨fun t => P t, by fun_prop⟩, fun t => hPv t, ?_⟩
    show P (1 : ℝ) - P 0 = _
    rw [hPδ, hT.gaussLinking_closedCurve_circleTube hD hLk (E u) j]
    split_ifs with hu
    · obtain rfl : u = Sum.inr j := E.injective (hu.trans rfl)
      simp only [M, Matrix.fromBlocks_apply₂₂]
      ring
    · have hu' : u ≠ Sum.inr j := fun e => hu (by rw [e]; rfl)
      rw [show E.symm (Sum.inr j) = Sum.inr j from rfl, Equiv.symm_apply_apply, hW, if_neg hu']
      push_cast
      ring
  have hmer : ∀ u b, ∃ P : C(I, ℝ),
      (∀ t : I, Circle.exp (P t) =
        θ u (K b (1, (Circle.exp (2 * Real.pi * t) : ℂ)))) ∧
      P 1 - P 0 = if u = Sum.inl b then 2 * Real.pi else 0 := by
    intro u b
    obtain ⟨P, hP, hPv, hPδ⟩ := exists_lift_toCircle_solidAngle
      (contDiff_infty.1 (S.toTangleB.contDiff_closedCurve (E u)) 1)
      (γ := fun t => boxArcTube S K b (1, (Circle.exp (2 * Real.pi * t) : ℂ)))
      ((contDiff_infty.1 (hT.contDiff_boxArcTube b) 1).comp (contDiff_const.prodMk (by
        show ContDiff ℝ 1 fun t : ℝ => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
        exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
          contDiff_const).cexp)))
      (S.toTangleB.closedCurve_periodic (E u))
      fun s t => hT.closedCurve_ne_boxArcTube (E u) b (right_mem_Icc.2 zero_le_one)
        (Circle.norm_coe _) s
    refine ⟨⟨fun t => P t, by fun_prop⟩, fun t => hPv t, ?_⟩
    show P (1 : ℝ) - P 0 = _
    rw [hPδ, hT.gaussLinking_closedCurve_meridian (E u) b]
    simp only [hEb]
    split_ifs <;> ring
  have hlon : ∀ u b, ∃ (A : Bool → C(I, ℝ)) (Γ : C(I, ℝ)),
      (∀ (e : Bool) (t : I), Circle.exp (A e t) = θ u (facePoint b.isTop
        ((t : ℝ) * b.endX e) (-1 + (t : ℝ) * (11 / 12)) : Space)) ∧
      (∀ t : I, Circle.exp (Γ t) = θ u (K b (t, 1))) ∧
      A false 1 - A false 0 + (Γ 1 - Γ 0) - (A true 1 - A true 0) =
        2 * Real.pi * M u (Sum.inl b) := by
    intro u b
    obtain ⟨A, Γ, hA, hΓ, hδ⟩ := hT.exists_lift_longitude (E u) b
    refine ⟨A, Γ, hA, hΓ, hδ.trans ?_⟩
    rw [hT.gaussLinking_closedCurve_parallelLoop hD, Equiv.symm_apply_apply,
      show E.symm (Sum.inl (finSumFinEquiv b)) = Sum.inl b from E.symm_apply_eq.2 rfl, hW]
    simp only [hEb]
    split_ifs <;> push_cast <;> ring
  choose Pl hPl hPlδ using hlam
  choose Pm hPm hPmδ using hmer
  choose A Γ hA hΓ hlonδ using hlon
  ext x b
  -- the map
  set n : ArcIndex g f ⊕ Fin k → ℤ :=
    Sum.elim (fun a => if a = x then Lk.det else 0) (fun i => -(C * Lk.adjugate) x i) with hn
  let φ : C(Q, Circle) := ⟨fun q => ∏ u, θ u q.1 ^ n u,
    continuous_finsetProd _ fun u _ => (hθc u).zpow (n u)⟩
  have hsum : ∀ v, ∑ u, n u * M u v = Lk.det * M (Sum.inl x) v -
      ∑ i, (C * Lk.adjugate) x i * M (Sum.inr i) v := fun v => by
    simp [hn, Fintype.sum_sum_type, sub_eq_add_neg]
  have hφ : ∀ (j : Fin k) (q : Q) (γ : Path q q), (∀ t, ((γ t).1 : Space) = J j (t, 1)) →
      PathTurn φ γ 0 := by
    intro j q γ hγ
    have e : ∑ u, (n u : ℝ) * (Pl u j 1 - Pl u j 0) = 0 := by
      have h0 : ∑ u, n u * M u (Sum.inr j) = 0 := by
        rw [hsum]
        have h1 : (C * Lk.adjugate * Lk) x j = Lk.det * C x j := by
          rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
          rfl
        simp only [M, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, ← h1,
          Matrix.mul_apply, sub_self]
      have h0' : ∑ u, (n u : ℝ) * (M u (Sum.inr j) : ℝ) = 0 := by exact_mod_cast h0
      simp only [hPlδ]
      calc ∑ u, (n u : ℝ) * (2 * Real.pi * (M u (Sum.inr j) : ℝ))
          = 2 * Real.pi * ∑ u, (n u : ℝ) * (M u (Sum.inr j) : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
        _ = 0 := by rw [h0', mul_zero]
    rw [← e]
    refine (PathTurn.prod_zpow Finset.univ n fun u _ =>
      PathTurn.of_lift (f := fun t : I => θ u (J j (t, 1))) (γ := unitPath) (Pl u j)
        (hPl u j)).congr fun t => ?_
    show ∏ u, θ u (γ t).1 ^ n u = _
    rw [hγ]
    rfl
  obtain ⟨Φ, hΦ⟩ :=
    exists_extension_of_turn_eq_zero hT hinj hνinj hcov hmeet harc htor φ hφ
  have hval : ∀ (y : B.exterior) (q : cubeExterior J), h q = y.1 →
      Φ y = ∏ u, θ u q ^ n u := fun y q e => by
    have hq : h q ∈ B.exterior := e ▸ y.2
    rw [show y = ⟨h q, hq⟩ from Subtype.ext e.symm]
    exact hΦ ⟨q, hq⟩
  -- the turns of the pieces of the meridians and longitudes
  have happ : ∀ (a : ArcIndex g f) (e : Bool),
      PathTurn Φ (B.approach a e) (∑ u, (n u : ℝ) * (A u a e 1 - A u a e 0)) := fun a e => by
    refine (PathTurn.prod_zpow Finset.univ n fun u _ => PathTurn.of_lift
      (f := fun t : I => θ u (facePoint a.isTop ((t : ℝ) * a.endX e)
        (-1 + (t : ℝ) * (11 / 12)) : Space)) (γ := unitPath) (A u a e) (hA u a e)).congr
          fun t => ?_
    obtain ⟨h1, h2⟩ := mem_modelSurface_zero.1
      (facePoint a.isTop ((t : ℝ) * a.endX e) (-1 + (t : ℝ) * (11 / 12))).2
    exact hval _ ⟨_, hT.boundary_mem_cubeExterior h1 h2⟩ (hpar _ _ rfl)
  have hpl : ∀ a : ArcIndex g f,
      PathTurn Φ (B.parallel a) (∑ u, (n u : ℝ) * (Γ u a 1 - Γ u a 0)) := fun a => by
    refine (PathTurn.prod_zpow Finset.univ n fun u _ => PathTurn.of_lift
      (f := fun t : I => θ u (K a (t, 1))) (γ := unitPath) (Γ u a) (hΓ u a)).congr fun t => ?_
    exact hval _ ⟨_, hT.arc_mem_cubeExterior a t.2 (by norm_num)⟩
      (harc _ a (TubeDomain.of t 1) rfl)
  have hcirc : ∀ a : ArcIndex g f,
      PathTurn Φ (B.endCircle a) (∑ u, (n u : ℝ) * (Pm u a 1 - Pm u a 0)) := fun a => by
    refine (PathTurn.prod_zpow Finset.univ n fun u _ => PathTurn.of_lift
      (f := fun t : I => θ u (K a (1, (Circle.exp (2 * Real.pi * t) : ℂ)))) (γ := unitPath)
      (Pm u a) (hPm u a)).congr fun t => ?_
    exact hval _ ⟨_, hT.arc_mem_cubeExterior a (right_mem_Icc.2 zero_le_one)
      ((Circle.norm_coe _).trans_le one_le_two)⟩
      (harc _ a (TubeDomain.of 1 (Circle.exp (2 * Real.pi * t))
        (by rw [Circle.norm_coe]; norm_num)) rfl)
  have hwm : ∀ a, circleWinding Φ (B.exteriorClass (B.meridian a)) = n (Sum.inl a) := fun a => by
    refine circleWinding_loopClassInt (?_ : PathTurn Φ (B.meridian a) _)
    have e : (n (Sum.inl a) : ℝ) * (2 * Real.pi) =
        ∑ u, (n u : ℝ) * (A u a true 1 - A u a true 0) +
            ∑ u, (n u : ℝ) * (Pm u a 1 - Pm u a 0) +
          -∑ u, (n u : ℝ) * (A u a true 1 - A u a true 0) := by
      simp only [add_neg_cancel_comm, hPmδ, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    rw [e]
    exact ((happ a true).trans (hcirc a)).trans (happ a true).symm
  have hwl : circleWinding Φ (B.exteriorClass (B.longitude b)) =
      ∑ u, n u * M u (Sum.inl b) := by
    refine circleWinding_loopClassInt (?_ : PathTurn Φ (B.longitude b) _)
    have e : ((∑ u, n u * M u (Sum.inl b) : ℤ) : ℝ) * (2 * Real.pi) =
        ∑ u, (n u : ℝ) * (A u b false 1 - A u b false 0) +
            ∑ u, (n u : ℝ) * (Γ u b 1 - Γ u b 0) +
          -∑ u, (n u : ℝ) * (A u b true 1 - A u b true 0) := by
      rw [← sub_eq_add_neg, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_add, ← mul_sub, hlonδ]
      ring
    rw [e]
    exact ((happ b false).trans (hpl b)).trans (happ b true).symm
  have key := congrArg (circleWinding Φ) (hL b)
  rw [hwl, hsum] at key
  simp only [map_sum, map_zsmul, hwm, smul_eq_mul, hn, Sum.elim_inl, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, M, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₁] at key
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.mul_apply, mul_comm Lk.det (L x b)]
  exact key.symm

end FiniteTypeFoundations

end

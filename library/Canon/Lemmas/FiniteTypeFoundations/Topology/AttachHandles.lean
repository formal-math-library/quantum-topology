/-
Every cobordism is presented by a bottom-top tangle.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.AttachTubes
import Canon.Lemmas.FiniteTypeFoundations.Topology.ExtendedTube

/-!
# Every cobordism is presented by a bottom-top tangle

Solid cylinders are attached along the handles of the bottom surface of a cobordism and along
those of the top surface, the latter taken through the homeomorphism exchanging meridian and
parallel.  This gives a cobordism of squares with a bottom-top tangle in it presenting the given
one.

## Main results

* `FiniteTypeFoundations.Cobordism.exists_presents`.
-/

open Set Topology TopManifold Metric
open scoped unitInterval Real

noncomputable section

namespace FiniteTypeFoundations

variable {n g f : ℕ}

/-- The point of the square under a point of a standard surface. -/
def squareUnder (x : standardSurface n) : standardSurface 0 :=
  squarePoint ((x : Space) 0) ((x : Space) 1)

/-- The point of the square with disc coordinate `w` around a foot of handle `j`, that at the
parameter `0` of the handle or that at `1`. -/
def footSquare (j : Fin n) (l : Bool) (w : ℂ) : standardSurface 0 :=
  squarePoint (handlePoint j ((if l then -1 else 1) * (1 / 4 + w.im / 12)) 0 0 0) (-(w.re / 12))

theorem coe_squareUnder (x : standardSurface n) :
    (squareUnder x : Space) = !₂[(x : Space) 0, (x : Space) 1, 0] := by
  simp [squareUnder, squarePoint, projIcc_of_mem _ (abs_le.1 x.2.1 : (x : Space) 0 ∈ Icc (-1 : ℝ) 1),
    projIcc_of_mem _ (abs_le.1 x.2.2.1 : (x : Space) 1 ∈ Icc (-1 : ℝ) 1)]

theorem apply_two_squarePoint (x : standardSurface 0) : (x : Space) 2 = 0 := by
  rcases x.2.2.2.2 with ⟨h, -⟩ | ⟨k, -⟩
  exacts [h, k.elim0]

theorem squareUnder_injOn : InjOn (squareUnder (n := n)) (flatPart n) := fun x hx y hy h => by
  have h' := (coe_squareUnder x).symm.trans ((congrArg Subtype.val h).trans (coe_squareUnder y))
  obtain ⟨h0, h1, -⟩ := eq_iff_coord.1 h'
  exact Subtype.ext (eq_iff_coord.2 ⟨h0, h1, (hx : (x : Space) 2 = 0).trans
    (hy : (y : Space) 2 = 0).symm⟩)

theorem footSquare_inj {j k : Fin n} {l l' : Bool} {w z : ℂ} (hw : ‖w‖ ≤ 2) (hz : ‖z‖ ≤ 2)
    (h : footSquare j l w = footSquare k l' z) : j = k ∧ l = l' ∧ w = z := by
  have h' := (coe_footFacePoint true j l hw).symm.trans
    ((congrArg (fun x => ((modelTop 0 0 x : modelSurface 0 0) : Space)) h).trans
      (coe_footFacePoint true k l' hz))
  have hi := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hi' := abs_le.1 ((Complex.abs_im_le_norm z).trans hz)
  have h0 := congrArg (handleCoord n k) h'
  simp only [handleCoord_handlePoint, sub_self, add_zero] at h0
  have h1 : -(w.re / 12) = -(z.re / 12) := congrArg (fun q : Space => q 1) h'
  have hjk : j = k := by
    by_contra hne
    have := one_le_abs_index_sub hne
    rw [le_abs] at this
    cases l <;> cases l' <;> simp at h0 <;> rcases this with t | t <;> linarith
  subst hjk
  rw [sub_self, add_zero] at h0
  have hl : l = l' := by
    cases l <;> cases l' <;> simp at h0 <;> first | rfl | linarith
  subst hl
  refine ⟨rfl, rfl, Complex.ext (by linarith) ?_⟩
  cases l <;> simp at h0 <;> linarith

/-- The square is made of the open feet and what is under the flat part of the surface. -/
theorem square_cases (n : ℕ) (z : standardSurface 0) :
    (∃ (j : Fin n) (l : Bool) (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ < 1 ∧ z = footSquare j l w) ∨
      ∃ x ∈ flatPart n, z = squareUnder x := by
  by_cases h : ∀ j : Fin n, (1 / 12 : ℝ) ^ 2 ≤ coreDistSq n j !₂[(z : Space) 0, (z : Space) 1, 0]
  · refine Or.inr ⟨⟨!₂[(z : Space) 0, (z : Space) 1, 0], z.2.1, z.2.2.1, le_rfl, Or.inl ⟨rfl, h⟩⟩,
      rfl, Subtype.ext ?_⟩
    rw [coe_squareUnder]
    exact eq_iff_coord.2 ⟨rfl, rfl, apply_two_squarePoint z⟩
  · push Not at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨l, w, hw, he⟩ := exists_foot_of_coreDistSq_lt j hj
    refine Or.inl ⟨j, l, ⟨w, mem_closedBall_zero_iff.2 hw.le⟩, hw, Subtype.ext ?_⟩
    obtain ⟨e0, e1, -⟩ := eq_iff_coord.1
      ((coe_footFacePoint true j l (hw.le.trans one_le_two)).trans
        (eq_iff_coord.2 ⟨(eq_iff_coord.1 he).1, (eq_iff_coord.1 he).2.1, rfl⟩ :
          handlePoint j ((if l then -1 else 1) * (1 / 4 + w.im / 12)) (-(w.re / 12))
            (faceHeight true) = !₂[(z : Space) 0, (z : Space) 1, faceHeight true]))
    refine eq_iff_coord.2 ⟨?_, ?_, ?_⟩
    · exact e0.symm.trans (coe_modelTop (f := 0) (footSquare j l w)).1
    · exact e1.symm.trans (coe_modelTop (f := 0) (footSquare j l w)).2.1
    · rw [apply_two_squarePoint, apply_two_squarePoint]

/-- **A map of the square** given on the feet and, through the flat part of the surface, outside
them. -/
theorem exists_capMap {X : Type} [TopologicalSpace X] (D : C(standardSurface n, X))
    (hD : Function.Injective D) (u : C(Fin n × Bool × closedBall (0 : ℂ) 1, X))
    (hu : Function.Injective u)
    (hrim : ∀ j l (ζ : Circle), u (j, l, ⟨ζ, mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le⟩) =
      D (handleTube n (j, if l then 1 else 0, ζ)))
    (hout : ∀ p, ‖(p.2.2 : ℂ)‖ < 1 → u p ∉ range D) :
    ∃ F : C(standardSurface 0, X), Function.Injective F ∧
      (∀ j l (w : closedBall (0 : ℂ) 1), F (footSquare j l w) = u (j, l, w)) ∧
      ∀ x ∈ flatPart n, F (squareUnder x) = D x := by
  classical
  let Z : Set (standardSurface 0) :=
    {z | ∀ j : Fin n, (1 / 12 : ℝ) ^ 2 ≤ coreDistSq n j !₂[(z : Space) 0, (z : Space) 1, 0]}
  have hZ : IsClosed Z := by
    show IsClosed {z : standardSurface 0 | ∀ j, _}
    rw [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      ((continuous_coreDistSq j).comp (by fun_prop))
  let lift : Z → standardSurface n := fun z =>
    ⟨!₂[(z.1 : Space) 0, (z.1 : Space) 1, 0], z.1.2.1, z.1.2.2.1, le_rfl, Or.inl ⟨rfl, z.2⟩⟩
  have hlift : ∀ x ∈ flatPart n, ∃ h : squareUnder x ∈ Z, lift ⟨_, h⟩ = x := fun x hx => by
    have e : (!₂[(squareUnder x : Space) 0, (squareUnder x : Space) 1, 0] : Space) = x := by
      rw [coe_squareUnder]
      exact eq_iff_coord.2 ⟨rfl, rfl, (hx : (x : Space) 2 = 0).symm⟩
    refine ⟨fun j => ?_, Subtype.ext e⟩
    show _ ≤ coreDistSq n j _
    rw [e]
    rcases x.2.2.2.2 with ⟨-, hh⟩ | ⟨k, hk⟩
    · exact hh j
    · rcases eq_or_ne j k with rfl | hne
      · exact hk.ge
      · exact (lt_coreDistSq_of_ne hne
          (lt_of_le_of_lt (abs_handleCoord_le_of_coreDistSq_le hk.le) (by norm_num))).le
  have hc : Continuous fun p : Fin n × Bool × closedBall (0 : ℂ) 1 =>
      footSquare p.1 p.2.1 p.2.2 :=
    continuous_prod_of_discrete_left.2 fun j => continuous_prod_of_discrete_left.2 fun l =>
      continuous_squarePoint.comp (f := fun w : closedBall (0 : ℂ) 1 =>
        ((handlePoint j ((if l then -1 else 1) * (1 / 4 + (w : ℂ).im / 12)) 0 0 0 : ℝ),
          -((w : ℂ).re / 12))) (by unfold handlePoint; fun_prop)
  have hle : ∀ p : Fin n × Bool × closedBall (0 : ℂ) 1, ‖(p.2.2 : ℂ)‖ ≤ 2 := fun p =>
    (mem_closedBall_zero_iff.1 p.2.2.2).trans one_le_two
  have hi : Function.Injective fun p : Fin n × Bool × closedBall (0 : ℂ) 1 =>
      footSquare p.1 p.2.1 p.2.2 := fun p q h => by
    obtain ⟨h1, h2, h3⟩ := footSquare_inj (hle p) (hle q) h
    exact Prod.ext h1 (Prod.ext h2 (Subtype.ext h3))
  have hcov : range (fun p : Fin n × Bool × closedBall (0 : ℂ) 1 =>
      footSquare p.1 p.2.1 p.2.2) ∪ Z = univ := eq_univ_of_forall fun z => by
    rcases square_cases n z with ⟨j, l, w, -, rfl⟩ | ⟨x, hx, rfl⟩
    · exact Or.inl ⟨(j, l, w), rfl⟩
    · exact Or.inr (hlift x hx).1
  obtain ⟨F, hFu, hFZ⟩ := exists_map_of_cover hc hi hZ hcov u.continuous
    (v := fun z => if h : z ∈ Z then D (lift ⟨z, h⟩) else D (surfaceBasepoint n))
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (D.continuous.comp (f := lift) (Continuous.subtype_mk (by fun_prop) _)).congr
        fun z => by simp [Set.domRestrict, z.2])
    (fun ⟨j, l, w⟩ hp => by
      rw [dif_pos hp]
      set x := lift ⟨_, hp⟩ with hx
      have hxs : squareUnder x = footSquare j l w := Subtype.ext (by
        rw [coe_squareUnder]
        exact eq_iff_coord.2 ⟨rfl, rfl, (apply_two_squarePoint _).symm⟩)
      have hw : ‖(w : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 w.2)
        (BottomTopTangle.one_le_norm_of_footFacePoint (top := true) (top' := true) x rfl
          (hle (j, l, w)) (congrArg (modelTop 0 0) hxs))
      let ζ : Circle := ⟨(w : ℂ), by simpa [Submonoid.unitSphere] using hw⟩
      have hf : handleTube n (j, if l then 1 else 0, ζ) ∈ flatPart n :=
        (handleTube_mem_flatPart_iff _ _ _).2 (by cases l <;> simp)
      rw [show x = handleTube n (j, if l then 1 else 0, ζ) from squareUnder_injOn rfl hf (by
        rw [hxs]
        exact (modelTop_injective (BottomTopTangle.faceUnder_handleTube true j l ζ)).symm)]
      exact hrim j l ζ)
  have hFD : ∀ x ∈ flatPart n, F (squareUnder x) = D x := fun x hx => by
    obtain ⟨h, e⟩ := hlift x hx
    rw [hFZ _ h, dif_pos h, e]
  refine ⟨F, fun z z' h => ?_, fun j l w => hFu (j, l, w), hFD⟩
  rcases square_cases n z with ⟨j, l, w, hw, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases square_cases n z' with ⟨k, m, v, hv, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [hFu (j, l, w), hFu (k, m, v)] at h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj (hu h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    rfl
  · rw [hFu (j, l, w), hFD y hy] at h
    exact absurd ⟨y, h.symm⟩ (hout _ hw)
  · rw [hFD x hx, hFu (k, m, v)] at h
    exact absurd ⟨x, h⟩ (hout (k, m, v) hv)
  · rw [hFD x hx, hFD y hy] at h
    rw [hD h]

/-- The parameter along the extended tube of a point of the collar. -/
def collarParam (s t : I) : Icc (-1 : ℝ) 2 :=
  ⟨(t : ℝ) + (s : ℝ) * (2 * (t : ℝ) - 1),
    ⟨by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2], by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩

/-- The depth of a point of the collar. -/
def collarDepth (s t : I) : I :=
  s * (t * σ t)

theorem coe_collarDepth (s t : I) :
    (collarDepth s t : ℝ) = (s : ℝ) * ((t : ℝ) * (1 - (t : ℝ))) :=
  rfl

theorem collarDepth_eq_zero_iff {s t : I} : collarDepth s t = 0 ↔ s = 0 ∨ t = 0 ∨ t = 1 := by
  simp only [Subtype.ext_iff, coe_collarDepth, Icc.coe_zero, Icc.coe_one, mul_eq_zero, sub_eq_zero]
  exact or_congr Iff.rfl (or_congr Iff.rfl eq_comm)

/-- At depth zero the parameter along the tube is the nearest one in the unit interval. -/
theorem projIcc_collarParam {s t : I} (h : collarDepth s t = 0) :
    projIcc (0 : ℝ) 1 zero_le_one (collarParam s t : ℝ) = t := by
  rcases collarDepth_eq_zero_iff.1 h with rfl | rfl | rfl
  · simp [collarParam, projIcc_of_mem zero_le_one t.2]
  · exact projIcc_of_le_left _ (by simp [collarParam, s.2.1])
  · exact projIcc_of_right_le _ (by simp [collarParam, s.2.1])

/-- The parameter and the depth determine the point of the collar. -/
theorem collar_injective {s t s' t' : I} (hu : collarParam s t = collarParam s' t')
    (hh : collarDepth s t = collarDepth s' t') : s = s' ∧ t = t' := by
  have e : (t : ℝ) + (s : ℝ) * (2 * (t : ℝ) - 1) = (t' : ℝ) + (s' : ℝ) * (2 * (t' : ℝ) - 1) :=
    congrArg (fun u : Icc (-1 : ℝ) 2 => (u : ℝ)) hu
  have e' : (s : ℝ) * ((t : ℝ) * (1 - (t : ℝ))) = (s' : ℝ) * ((t' : ℝ) * (1 - (t' : ℝ))) :=
    congrArg (fun u : I => (u : ℝ)) hh
  have ht : (t : ℝ) = t' := by
    by_cases h0 : collarDepth s t = 0
    · rw [← projIcc_collarParam h0, hu, projIcc_collarParam (hh ▸ h0)]
    · have h0' : collarDepth s' t' ≠ 0 := hh ▸ h0
      rw [collarDepth_eq_zero_iff, not_or, not_or] at h0
      rw [ne_eq, collarDepth_eq_zero_iff, not_or, not_or] at h0'
      simp only [Subtype.ext_iff, Icc.coe_zero, Icc.coe_one] at h0 h0'
      have hs : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 (Ne.symm h0.1)
      have hA : 0 < (t : ℝ) * (1 - t) := mul_pos (lt_of_le_of_ne t.2.1 (Ne.symm h0.2.1))
        (sub_pos.2 (lt_of_le_of_ne t.2.2 h0.2.2))
      have hB : 0 < (t' : ℝ) * (1 - t') := mul_pos (lt_of_le_of_ne t'.2.1 (Ne.symm h0'.2.1))
        (sub_pos.2 (lt_of_le_of_ne t'.2.2 h0'.2.2))
      have key : ((t' : ℝ) - t) * ((t : ℝ) * (1 - t) * ((t' : ℝ) * (1 - t')) +
          (s : ℝ) * ((t : ℝ) * (1 - t)) * ((t : ℝ) * t' + (1 - t) * (1 - t'))) = 0 := by
        linear_combination (-((t : ℝ) * (1 - t) * ((t' : ℝ) * (1 - t')))) * e +
          (2 * (t' : ℝ) - 1) * ((t : ℝ) * (1 - t)) * e'
      rcases mul_eq_zero.1 key with h | h
      · linarith
      · exact absurd h (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hA hB) (mul_nonneg
          (mul_pos hs hA).le (add_nonneg (mul_nonneg t.2.1 t'.2.1)
            (mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 t'.2.2))))))
  refine ⟨Subtype.ext ?_, Subtype.ext ht⟩
  rw [ht] at e e'
  by_cases z : (t' : ℝ) * (1 - t') = 0
  · rcases mul_eq_zero.1 z with w | w
    · rw [w] at e; linarith
    · rw [show (t' : ℝ) = 1 by linarith] at e; linarith
  · exact mul_right_cancel₀ z e'

/-- The parameter of an extended tube read in the other direction. -/
def reverseParam (u : Icc (-1 : ℝ) 2) : Icc (-1 : ℝ) 2 :=
  ⟨1 - u, by linarith [u.2.2], by linarith [u.2.1]⟩

/-- The extended annuli along which cylinders are attached: those of the bottom handles and,
backwards and taken through `H`, those of the top handles. -/
def handleAnnulus (H : standardSurface g ≃ₜ standardSurface g) :
    C(ArcIndex g f × Icc (-1 : ℝ) 2 × Circle, modelSurface g f) where
  toFun p := p.1.elim
    (fun j => modelTop g f (H.symm (extendedTube g (j, reverseParam p.2.1, p.2.2))))
    (fun j => modelBottom g f (extendedTube f (j, p.2.1, p.2.2)))
  continuous_toFun := continuous_prod_of_discrete_left.2 fun a => by
    rcases a with j | j
    · exact (modelTop g f).continuous.comp (H.symm.continuous.comp
        ((extendedTube g).continuous.comp (by unfold reverseParam; fun_prop)))
    · exact (modelBottom g f).continuous.comp ((extendedTube f).continuous.comp (by fun_prop))

variable (H : standardSurface g ≃ₜ standardSurface g)

theorem handleAnnulus_injective : Function.Injective (handleAnnulus (f := f) H) := by
  rintro ⟨a | a, u, ζ⟩ ⟨b | b, v, η⟩ h
  · obtain ⟨rfl, h'⟩ :=
      Prod.mk.inj (extendedTube_injective g (H.symm.injective (modelTop_injective h)))
    obtain ⟨hu, rfl⟩ := Prod.mk.inj h'
    have : (1 : ℝ) - u = 1 - v := congrArg Subtype.val hu
    rw [show u = v from Subtype.ext (by linarith)]
  · exact absurd h (modelTop_ne_modelBottom _ _)
  · exact absurd h.symm (modelTop_ne_modelBottom _ _)
  · obtain ⟨rfl, h'⟩ := Prod.mk.inj (extendedTube_injective f (modelBottom_injective h))
    rw [h']

theorem handleAnnulus_inl (i : Fin g) (t : I) (ζ : Circle) :
    handleAnnulus (f := f) H (.inl i, collarParam 0 (σ t), ζ) =
      modelTop g f (H.symm (handleTube g (i, t, ζ))) := by
  have hu : (reverseParam (collarParam 0 (σ t)) : ℝ) = t := by
    simp [reverseParam, collarParam]
  refine congrArg (fun x => modelTop g f (H.symm x)) ?_
  show extendedTube g (i, reverseParam (collarParam 0 (σ t)), ζ) = _
  rw [extendedTube_of_mem i _ (hu ▸ t.2)]
  exact congrArg (fun u => handleTube g (i, u, ζ)) (Subtype.ext hu)

theorem handleAnnulus_inr (i : Fin f) (t : I) (ζ : Circle) :
    handleAnnulus (g := g) H (.inr i, collarParam 0 t, ζ) =
      modelBottom g f (handleTube f (i, t, ζ)) := by
  have hu : (collarParam 0 t : ℝ) = t := by simp [collarParam]
  refine congrArg (modelBottom g f) ?_
  show extendedTube f (i, collarParam 0 t, ζ) = _
  rw [extendedTube_of_mem i _ (hu ▸ t.2)]
  exact congrArg (fun u => handleTube f (i, u, ζ)) (Subtype.ext hu)

theorem symm_eq_zero_or_one {t : I} (h : t = 0 ∨ t = 1) : σ t = 0 ∨ σ t = 1 := by
  rcases h with rfl | rfl <;> simp

/-- Only the ends of an annulus are flat or on the sides. -/
theorem eq_zero_or_one_of_handleAnnulus
    (hH : ∀ x ∈ flatPart g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x)
    {a : ArcIndex g f} {ζ : Circle} {t : I}
    (h : (∃ y, handleAnnulus H (a, collarParam 0 t, ζ) = modelSide g f y) ∨
      (∃ x ∈ flatPart g, handleAnnulus H (a, collarParam 0 t, ζ) = modelTop g f (H.symm x)) ∨
      ∃ x ∈ flatPart f, handleAnnulus H (a, collarParam 0 t, ζ) = modelBottom g f x) :
    t = 0 ∨ t = 1 := by
  rcases a with i | i
  · suffices hf : handleTube g (i, σ t, ζ) ∈ flatPart g by
      simpa using symm_eq_zero_or_one ((handleTube_mem_flatPart_iff i _ ζ).1 hf)
    have e := handleAnnulus_inl (f := f) H i (σ t) ζ
    rw [unitInterval.symm_symm] at e
    rw [e] at h
    rcases h with ⟨y, hy⟩ | ⟨x, hx, hy⟩ | ⟨x, -, hy⟩
    · obtain ⟨e0, e1, -⟩ := modelTop_eq_modelSide_iff.1 hy
      have hm : max |(H.symm (handleTube g (i, σ t, ζ)) : Space) 0|
          |(H.symm (handleTube g (i, σ t, ζ)) : Space) 1| = 1 := by rw [e0, e1]; exact y.2.1
      have hfl := apply_two_eq_zero_of_rim (Subtype.coe_prop _) hm
      have hxx := hH _ hfl hm
      rw [H.apply_symm_apply] at hxx
      rwa [← hxx] at hfl
    · rw [H.symm.injective (modelTop_injective hy)]; exact hx
    · exact absurd hy (modelTop_ne_modelBottom _ _)
  · suffices hf : handleTube f (i, t, ζ) ∈ flatPart f from
      (handleTube_mem_flatPart_iff i t ζ).1 hf
    rw [handleAnnulus_inr] at h
    rcases h with ⟨y, hy⟩ | ⟨x, -, hy⟩ | ⟨x, hx, hy⟩
    · obtain ⟨e0, e1, -⟩ := modelBottom_eq_modelSide_iff.1 hy
      exact apply_two_eq_zero_of_rim (Subtype.coe_prop _) (by rw [e0, e1]; exact y.2.1)
    · exact absurd hy.symm (modelTop_ne_modelBottom _ _)
    · rw [modelBottom_injective hy]; exact hx

namespace Cobordism

variable (M : Cobordism g f)

/-- The cylinders `τ` are attached along the handles to the image of `j`. -/
structure IsAttached (H : standardSurface g ≃ₜ standardSurface g) {X : Type} [TopologicalSpace X]
    (j : C(M.carrier, X)) (τ : ArcIndex g f → C(TubeDomain, X)) : Prop where
  isEmbedding : IsEmbedding j
  isEmbedding_tube : IsEmbedding fun p : ArcIndex g f × TubeDomain => τ p.1 p.2
  range_eq : range j = (⋃ a, τ a '' {p | ‖(p.2 : ℂ)‖ < 1})ᶜ
  ring : ∀ a ζ s t, collarDepth s t = 0 →
    τ a (shellPoint ((ζ, s), t)) = j (M.param (handleAnnulus H (a, collarParam s t, ζ)))
  mem_boundary_iff : ∀ q, j (M.param q) ∈ boundary 3 X ↔
    ∀ a ζ t, q = handleAnnulus H (a, collarParam 0 t, ζ) → t = 0 ∨ t = 1
  subset_boundary : ∀ y, j y ∈ boundary 3 X → y ∈ range M.param
  tube_mem_boundary_iff : ∀ a p, τ a p ∈ boundary 3 X ↔ p.1 = 0 ∨ p.1 = 1

/-- The cylinders can be attached. -/
theorem exists_isAttached : ∃ (X : Type) (_ : TopologicalSpace X) (j : C(M.carrier, X))
    (τ : ArcIndex g f → C(TubeDomain, X)), IsTopologicalManifold 3 X ∧ CompactSpace X ∧
      ConnectedSpace X ∧ Nonempty (TopManifold.Orientation 3 X) ∧ M.IsAttached H j τ := by
  have := M.compactSpace
  have := M.connectedSpace
  have hMt := M.isTopologicalManifold
  obtain ⟨k, hk, hk0, hkb, -⟩ := exists_boundaryCollar (n := 3) hMt
  have hbd : ∀ q, M.param q ∈ boundary 3 M.carrier := fun q =>
    M.range_param.subset (mem_range_self q)
  have hu : Continuous fun p : ArcIndex g f × (Circle × I) × I => collarParam p.2.1.2 p.2.2 :=
    Continuous.subtype_mk (by fun_prop) _
  have hh : Continuous fun p : ArcIndex g f × (Circle × I) × I => collarDepth p.2.1.2 p.2.2 := by
    refine continuous_induced_rng.2 ?_
    show Continuous fun p : ArcIndex g f × (Circle × I) × I =>
      (collarDepth p.2.1.2 p.2.2 : ℝ)
    simp only [coe_collarDepth]
    fun_prop
  let Φ : C(ArcIndex g f × (Circle × I) × I, M.carrier) :=
    ⟨fun p => k (⟨M.param (handleAnnulus H (p.1, collarParam p.2.1.2 p.2.2, p.2.1.1)), hbd _⟩,
      collarDepth p.2.1.2 p.2.2),
    k.continuous.comp ((Continuous.subtype_mk (M.param.continuous.comp
      ((handleAnnulus H).continuous.comp (continuous_fst.prodMk (hu.prodMk (by fun_prop))))) _).prodMk
      hh)⟩
  have hΦ0 : ∀ a ζ t s, collarDepth s t = 0 →
      Φ (a, (ζ, s), t) = M.param (handleAnnulus H (a, collarParam s t, ζ)) := fun a ζ t s h => by
    show k (_, collarDepth s t) = _
    rw [h, hk0]
  have hΦi : Function.Injective Φ := by
    rintro ⟨a, ⟨ζ, s⟩, t⟩ ⟨b, ⟨η, s'⟩, t'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hk.injective h)
    obtain ⟨rfl, h'⟩ := Prod.mk.inj
      (handleAnnulus_injective H (M.isEmbedding_param.injective (congrArg Subtype.val h1)))
    obtain ⟨hu, rfl⟩ := Prod.mk.inj h'
    obtain ⟨rfl, rfl⟩ := collar_injective hu h2
    rfl
  obtain ⟨X, _, j, τ, hX, hc, hn, ho, hj, hτ, hrange, hjτ, hjbd, hτbd⟩ :=
    exists_attachTubes hMt M.orientation Φ hΦi fun a q => by
      rw [← collarDepth_eq_zero_iff]
      refine ⟨fun h => hkb _ _ h, fun h => ?_⟩
      show k (_, collarDepth q.1.2 q.2) ∈ _
      rw [h, hk0]
      exact hbd _
  refine ⟨X, _, j, τ, hX, hc, hn, ho, hj, hτ, hrange,
    fun a ζ s t h => by rw [hjτ, hΦ0 a ζ t s h], fun q => ?_, fun y hy => ?_, hτbd⟩
  · rw [hjbd, and_iff_right (hbd q)]
    refine forall_congr' fun a => forall_congr' fun ζ => forall_congr' fun t => ?_
    rw [hΦ0 a ζ t 0 (collarDepth_eq_zero_iff.2 (Or.inl rfl)), M.isEmbedding_param.injective.eq_iff]
  · exact M.range_param.symm.subset ((hjbd y).1 hy).1

variable {M} {H} {X : Type} [TopologicalSpace X] {j : C(M.carrier, X)}
  {τ : ArcIndex g f → C(TubeDomain, X)}

theorem IsAttached.tube_top (h : M.IsAttached H j τ) (i : Fin g) (t : I) (ζ : Circle) :
    τ (.inl i) (BottomTopTangle.sideParam (σ t) ζ) = j (M.top (H.symm (handleTube g (i, t, ζ)))) := by
  rw [show BottomTopTangle.sideParam (σ t) ζ = shellPoint ((ζ, 0), σ t) from
    Prod.ext rfl (Subtype.ext (by simp [shellPoint, BottomTopTangle.sideParam, TubeDomain.of])),
    h.ring _ _ _ _ (collarDepth_eq_zero_iff.2 (Or.inl rfl)), handleAnnulus_inl]
  rfl

theorem IsAttached.tube_bottom (h : M.IsAttached H j τ) (i : Fin f) (t : I) (ζ : Circle) :
    τ (.inr i) (BottomTopTangle.sideParam t ζ) = j (M.bottom (handleTube f (i, t, ζ))) := by
  rw [show BottomTopTangle.sideParam t ζ = shellPoint ((ζ, 0), t) from
    Prod.ext rfl (Subtype.ext (by simp [shellPoint, BottomTopTangle.sideParam, TubeDomain.of])),
    h.ring _ _ _ _ (collarDepth_eq_zero_iff.2 (Or.inl rfl)), handleAnnulus_inr]
  rfl

theorem IsAttached.notMem_range (h : M.IsAttached H j τ) {a : ArcIndex g f} {p : TubeDomain}
    (hp : ‖(p.2 : ℂ)‖ < 1) : τ a p ∉ range j := fun hm => by
  rw [h.range_eq] at hm
  exact hm (mem_iUnion.2 ⟨a, p, hp, rfl⟩)

/-- A foot's disc as one of radius two. -/
def wideDisc (w : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 2 :=
  ⟨w, closedBall_subset_closedBall one_le_two w.2⟩

/-- The top and bottom squares of the new cobordism. -/
theorem IsAttached.exists_faces (h : M.IsAttached H j τ) :
    ∃ Ft Fb : C(standardSurface 0, X), Function.Injective Ft ∧ Function.Injective Fb ∧
      (∀ i l (w : closedBall (0 : ℂ) 1),
        Ft (footSquare i l w) = τ (.inl i) (if l then 0 else 1, wideDisc w)) ∧
      (∀ i l (w : closedBall (0 : ℂ) 1),
        Fb (footSquare i l w) = τ (.inr i) (if l then 1 else 0, wideDisc w)) ∧
      (∀ x ∈ flatPart g, Ft (squareUnder x) = j (M.top (H.symm x))) ∧
      ∀ x ∈ flatPart f, Fb (squareUnder x) = j (M.bottom x) := by
  let ut : C(Fin g × Bool × closedBall (0 : ℂ) 1, X) :=
    ⟨fun p => τ (.inl p.1) (if p.2.1 then 0 else 1, wideDisc p.2.2),
      continuous_prod_of_discrete_left.2 fun i => continuous_prod_of_discrete_left.2 fun l =>
        (τ (.inl i)).continuous.comp (f := fun w : closedBall (0 : ℂ) 1 =>
          ((if l then 0 else 1 : I), wideDisc w))
          (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))⟩
  let ub : C(Fin f × Bool × closedBall (0 : ℂ) 1, X) :=
    ⟨fun p => τ (.inr p.1) (if p.2.1 then 1 else 0, wideDisc p.2.2),
      continuous_prod_of_discrete_left.2 fun i => continuous_prod_of_discrete_left.2 fun l =>
        (τ (.inr i)).continuous.comp (f := fun w : closedBall (0 : ℂ) 1 =>
          ((if l then 1 else 0 : I), wideDisc w))
          (continuous_const.prodMk (continuous_subtype_val.subtype_mk _))⟩
  have hp := M.isEmbedding_param.injective
  obtain ⟨Ft, hFti, hFtu, hFtD⟩ := exists_capMap ((j.comp M.top).comp ⟨H.symm, H.symm.continuous⟩)
    ((h.isEmbedding.injective.comp (hp.comp modelTop_injective)).comp H.symm.injective) ut
    (fun ⟨i, l, w⟩ ⟨i', l', w'⟩ e => by
      have e' := h.isEmbedding_tube.injective (a₁ := (.inl i, _, wideDisc w))
        (a₂ := (.inl i', _, wideDisc w')) e
      simp only [Prod.mk.injEq, Sum.inl.injEq, wideDisc, Subtype.mk.injEq] at e'
      obtain ⟨rfl, hl, hw⟩ := e'
      obtain rfl : w = w' := Subtype.ext hw
      cases l <;> cases l' <;> simp_all)
    (fun i l ζ => by
      show τ _ _ = j (M.top (H.symm _))
      rw [← h.tube_top]
      cases l <;> simp [wideDisc, BottomTopTangle.sideParam, TubeDomain.of])
    (fun p hp' ⟨x, hx⟩ => h.notMem_range (p := (_, wideDisc p.2.2)) hp' ⟨_, hx⟩)
  obtain ⟨Fb, hFbi, hFbu, hFbD⟩ := exists_capMap (j.comp M.bottom)
    (h.isEmbedding.injective.comp (hp.comp modelBottom_injective)) ub
    (fun ⟨i, l, w⟩ ⟨i', l', w'⟩ e => by
      have e' := h.isEmbedding_tube.injective (a₁ := (.inr i, _, wideDisc w))
        (a₂ := (.inr i', _, wideDisc w')) e
      simp only [Prod.mk.injEq, Sum.inr.injEq, wideDisc, Subtype.mk.injEq] at e'
      obtain ⟨rfl, hl, hw⟩ := e'
      obtain rfl : w = w' := Subtype.ext hw
      cases l <;> cases l' <;> simp_all)
    (fun i l ζ => by
      show τ _ _ = j (M.bottom _)
      rw [← h.tube_bottom]
      cases l <;> simp [wideDisc, BottomTopTangle.sideParam, TubeDomain.of])
    (fun p hp' ⟨x, hx⟩ => h.notMem_range (p := (_, wideDisc p.2.2)) hp' ⟨_, hx⟩)
  exact ⟨Ft, Fb, hFti, hFbi, hFtu, hFbu, hFtD, hFbD⟩

theorem IsAttached.exists_param (h : M.IsAttached H j τ)
    (hH : ∀ x ∈ flatPart g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x) :
    ∃ m : C(modelSurface 0 0, X), Function.Injective m ∧ range m = manifoldBoundary 3 X ∧
      (∀ a (e : Bool) (w : closedBall (0 : ℂ) 2),
        τ a (if e then 1 else 0, w) = m (endPoint a e w)) ∧
      (∀ p, m (modelSide 0 0 p) = j (M.side p)) ∧
      (∀ x ∈ flatPart g, m (faceUnder true x) = j (M.top (H.symm x))) ∧
      ∀ x ∈ flatPart f, m (faceUnder false x) = j (M.bottom x) := by
  obtain ⟨Ft, Fb, hFti, hFbi, hFtu, hFbu, hFtD, hFbD⟩ := h.exists_faces
  have hp := M.isEmbedding_param.injective
  have hji := h.isEmbedding.injective
  have hsq : ∀ {d : ℕ} (x : standardSurface 0) (x' : standardSurface d),
      (x : Space) 0 = (x' : Space) 0 → (x : Space) 1 = (x' : Space) 1 → x = squareUnder x' :=
    fun x x' h0 h1 => Subtype.ext (by
      rw [coe_squareUnder]; exact eq_iff_coord.2 ⟨h0, h1, apply_two_squarePoint x⟩)
  have hHrim : ∀ (x : standardSurface g) (y : sideFaces), modelTop g f x = modelSide g f y →
      H x = x := fun x y e => by
    obtain ⟨e0, e1, -⟩ := modelTop_eq_modelSide_iff.1 e
    have hm : max |(x : Space) 0| |(x : Space) 1| = 1 := by rw [e0, e1]; exact y.2.1
    exact hH x (apply_two_eq_zero_of_rim x.2 hm) hm
  obtain ⟨m, hmt, hms, hmb⟩ := exists_map_modelSurface Ft (j.comp M.side) Fb
    (fun x y e0 e1 e2 => by
      let x' : standardSurface g := ⟨_, rim_mem_standardSurface y.2.1⟩
      have hts : modelTop g f x' = modelSide g f y := modelTop_eq_modelSide_iff.2 ⟨rfl, rfl, e2⟩
      rw [hsq x x' e0 e1, hFtD x' rfl]
      show j (M.param (modelTop g f (H.symm x'))) = j (M.param (modelSide g f y))
      rw [show H.symm x' = x' from H.injective (by rw [H.apply_symm_apply, hHrim x' y hts]), hts])
    (fun x y e0 e1 e2 => by
      let x' : standardSurface f := ⟨_, rim_mem_standardSurface y.2.1⟩
      rw [hsq x x' e0 e1, hFbD x' rfl]
      exact congrArg (fun q => j (M.param q)) (modelBottom_eq_modelSide_iff.2 ⟨rfl, rfl, e2⟩))
  have hts : ∀ x y, Ft x = j (M.side y) → modelTop 0 0 x = modelSide 0 0 y := fun x y e => by
    rcases square_cases g x with ⟨i, l, w, hw, rfl⟩ | ⟨x', hx', rfl⟩
    · rw [hFtu] at e
      exact absurd ⟨_, e.symm⟩ (h.notMem_range (p := (_, wideDisc w)) hw)
    · rw [hFtD x' hx'] at e
      have e' : modelTop g f (H.symm x') = modelSide g f y := hp (hji e)
      have hxx := hHrim _ y e'
      rw [H.apply_symm_apply] at hxx
      rw [← hxx] at e'
      obtain ⟨e0, e1, e2⟩ := modelTop_eq_modelSide_iff.1 e'
      exact modelTop_eq_modelSide_iff.2 ⟨by rw [coe_squareUnder]; exact e0,
        by rw [coe_squareUnder]; exact e1, e2⟩
  have hbs : ∀ x y, Fb x = j (M.side y) → modelBottom 0 0 x = modelSide 0 0 y := fun x y e => by
    rcases square_cases f x with ⟨i, l, w, hw, rfl⟩ | ⟨x', hx', rfl⟩
    · rw [hFbu] at e
      exact absurd ⟨_, e.symm⟩ (h.notMem_range (p := (_, wideDisc w)) hw)
    · rw [hFbD x' hx'] at e
      obtain ⟨e0, e1, e2⟩ := modelBottom_eq_modelSide_iff.1
        (hp (hji e) : modelBottom g f x' = modelSide g f y)
      exact modelBottom_eq_modelSide_iff.2 ⟨by rw [coe_squareUnder]; exact e0,
        by rw [coe_squareUnder]; exact e1, e2⟩
  have htbne : ∀ x y, Ft x ≠ Fb y := fun x y e => by
    rcases square_cases g x with ⟨i, l, w, hw, rfl⟩ | ⟨x', hx', rfl⟩ <;>
      rcases square_cases f y with ⟨i', l', w', hw', rfl⟩ | ⟨y', hy', rfl⟩
    · rw [hFtu, hFbu] at e
      exact Sum.inl_ne_inr (Prod.mk.inj (h.isEmbedding_tube.injective (a₁ := (Sum.inl i, _))
        (a₂ := (Sum.inr i', _)) e)).1
    · rw [hFtu, hFbD y' hy'] at e
      exact h.notMem_range (p := (_, wideDisc w)) hw ⟨_, e.symm⟩
    · rw [hFtD x' hx', hFbu] at e
      exact h.notMem_range (p := (_, wideDisc w')) hw' ⟨_, e⟩
    · rw [hFtD x' hx', hFbD y' hy'] at e
      exact modelTop_ne_modelBottom _ _ (hp (hji e))
  have hmi : Function.Injective m := fun p q e => by
    rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases modelSurface_cases' q with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
        simp only [hmt, hms, hmb, ContinuousMap.comp_apply] at e
    · rw [hFti e]
    · exact hts x y e
    · exact absurd e (htbne _ _)
    · exact (hts y x e.symm).symm
    · rw [modelSide_injective (hp (hji e))]
    · exact (hbs y x e.symm).symm
    · exact absurd e.symm (htbne _ _)
    · exact hbs x y e
    · rw [hFbi e]
  have hout : ∀ q, ((∃ y, q = modelSide g f y) ∨
      (∃ x ∈ flatPart g, q = modelTop g f (H.symm x)) ∨ (∃ x ∈ flatPart f, q = modelBottom g f x)) →
      j (M.param q) ∈ boundary 3 X := fun q hq => by
    refine (h.mem_boundary_iff q).2 fun a ζ t e =>
      eq_zero_or_one_of_handleAnnulus H hH (a := a) (ζ := ζ) ?_
    rwa [← e]
  have hmrange : range m = manifoldBoundary 3 X := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨p, rfl⟩
      rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨x, rfl⟩
      · rw [hmt]
        rcases square_cases g x with ⟨i, l, w, -, rfl⟩ | ⟨x', hx', rfl⟩
        · rw [hFtu]; exact (h.tube_mem_boundary_iff _ _).2 (by cases l <;> simp)
        · rw [hFtD x' hx']; exact hout _ (Or.inr (Or.inl ⟨x', hx', rfl⟩))
      · rw [hms]; exact hout _ (Or.inl ⟨y, rfl⟩)
      · rw [hmb]
        rcases square_cases f x with ⟨i, l, w, -, rfl⟩ | ⟨x', hx', rfl⟩
        · rw [hFbu]; exact (h.tube_mem_boundary_iff _ _).2 (by cases l <;> simp)
        · rw [hFbD x' hx']; exact hout _ (Or.inr (Or.inr ⟨x', hx', rfl⟩))
    · by_cases hzj : z ∈ range j
      · obtain ⟨y, rfl⟩ := hzj
        obtain ⟨q, rfl⟩ := h.subset_boundary y hz
        have hq := (h.mem_boundary_iff q).1 hz
        rcases modelSurface_cases' q with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
        · have hx : H x ∈ flatPart g := by
            rcases (range_handleTube_union_flatPart g).symm.subset (mem_univ (H x)) with
              ⟨⟨i, t, ζ⟩, he⟩ | hx
            · rw [← he, handleTube_mem_flatPart_iff]
              simpa using symm_eq_zero_or_one (hq (.inl i) ζ (σ t) (by
                rw [handleAnnulus_inl, he, H.symm_apply_apply]))
            · exact hx
          refine ⟨modelTop 0 0 (squareUnder (H x)), ?_⟩
          rw [hmt, hFtD _ hx, H.symm_apply_apply]
          rfl
        · exact ⟨modelSide 0 0 x, hms x⟩
        · have hx : x ∈ flatPart f := by
            rcases (range_handleTube_union_flatPart f).symm.subset (mem_univ x) with
              ⟨⟨i, t, ζ⟩, rfl⟩ | hx
            · exact (handleTube_mem_flatPart_iff i t ζ).2
                (hq (.inr i) ζ t (by rw [handleAnnulus_inr]))
            · exact hx
          exact ⟨modelBottom 0 0 (squareUnder x), (hmb _).trans (hFbD x hx)⟩
      · rw [h.range_eq] at hzj
        obtain ⟨a, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 (not_not.1 hzj)
        let w₁ : closedBall (0 : ℂ) 1 :=
          ⟨w, mem_closedBall_zero_iff.2 (show ‖(w : ℂ)‖ < 1 from hw).le⟩
        rcases a with i | i <;> rcases (h.tube_mem_boundary_iff _ _).1 hz with e | e <;>
          obtain rfl : t = _ := e
        · exact ⟨modelTop 0 0 (footSquare i true w), (hmt _).trans (hFtu i true w₁)⟩
        · exact ⟨modelTop 0 0 (footSquare i false w), (hmt _).trans (hFtu i false w₁)⟩
        · exact ⟨modelBottom 0 0 (footSquare i false w), (hmb _).trans (hFbu i false w₁)⟩
        · exact ⟨modelBottom 0 0 (footSquare i true w), (hmb _).trans (hFbu i true w₁)⟩
  have hflatT : ∀ x ∈ flatPart g, m (faceUnder true x) = j (M.top (H.symm x)) := fun x hx =>
    (hmt _).trans (hFtD x hx)
  have hflatB : ∀ x ∈ flatPart f, m (faceUnder false x) = j (M.bottom x) := fun x hx =>
    (hmb _).trans (hFbD x hx)
  refine ⟨m, hmi, hmrange, fun a e w => ?_, hms, hflatT, hflatB⟩
  by_cases hw : ‖(w : ℂ)‖ ≤ 1
  · let w₁ : closedBall (0 : ℂ) 1 := ⟨w, mem_closedBall_zero_iff.2 hw⟩
    rcases a with i | i
    · rw [endPoint_inl]
      refine (Eq.trans ?_ (hmt (footSquare i (!e) w)).symm :)
      rw [show (w : ℂ) = (w₁ : ℂ) from rfl, hFtu]
      cases e <;> rfl
    · rw [endPoint_inr]
      refine (Eq.trans ?_ (hmb (footSquare i e w)).symm :)
      rw [show (w : ℂ) = (w₁ : ℂ) from rfl, hFbu]
      rfl
  · obtain ⟨⟨⟨ζ, s⟩, t⟩, hq⟩ :=
      exists_shellPoint_eq (p := ((if e then 1 else 0 : I), w)) (not_le.1 hw).le
    have ht : t = if e then 1 else 0 := congrArg Prod.fst hq
    have hwz : (1 + (s : ℝ)) • (ζ : ℂ) = w := congrArg (fun p : TubeDomain => (p.2 : ℂ)) hq
    rw [← hq, h.ring a ζ s t (collarDepth_eq_zero_iff.2 (Or.inr (by rw [ht]; cases e <;> simp))),
      ← hwz]
    rcases a with i | i
    · obtain ⟨hfl, hfu⟩ := extendedTube_end i (!e) (reverseParam (collarParam s t)) s
        (by subst ht; cases e <;> norm_num [reverseParam, collarParam]) ζ
      rw [endPoint_inl, ← hfu true, hflatT _ hfl]
      rfl
    · obtain ⟨hfl, hfu⟩ := extendedTube_end i e (collarParam s t) s
        (by subst ht; cases e <;> norm_num [collarParam]) ζ
      rw [endPoint_inr, ← hfu false, hflatB _ hfl]
      rfl

/-- **Every cobordism is presented by a bottom-top tangle.** -/
theorem exists_presents (M : Cobordism g f) : ∃ T : BottomTopTangle g f, T.Presents M := by
  obtain ⟨H, hH, hHbase, hloops⟩ := exists_handleSwap g
  obtain ⟨X, _, j, τ, hX, _, hn, ho, h⟩ := M.exists_isAttached H
  have := hX.t2Space
  obtain ⟨m, hmi, hmr, hend, hms, hflatT, hflatB⟩ := h.exists_param hH
  have hm : IsEmbedding m := (m.continuous.isClosedEmbedding hmi).isEmbedding
  obtain ⟨o, hop⟩ := exists_preservesBoundaryOrientation hX hm hmr ho
  let T : BottomTopTangle g f :=
    { carrier := X
      isTopologicalManifold := hX
      compactSpace := inferInstance
      connectedSpace := hn
      orientation := o
      param := m
      isEmbedding_param := hm
      range_param := hmr
      preservesBoundaryOrientation := hop
      tube := τ
      isEmbedding_tube := h.isEmbedding_tube
      tube_zero := fun a w => hend a false w
      tube_one := fun a w => hend a true w
      tube_notMem := fun a t w h0 h1 h' => ((h.tube_mem_boundary_iff a _).1 h').elim h0 h1 }
  exact ⟨T, T.presents_of_faceMaps M j h.isEmbedding h.range_eq (fun p => (hms p).symm) hHbase
    hloops (fun x hx => (hflatT x hx).symm) (fun i t ζ => (h.tube_top i t ζ).symm)
    (fun x hx => (hflatB x hx).symm) fun i t ζ => (h.tube_bottom i t ζ).symm⟩

end Cobordism

end FiniteTypeFoundations

end

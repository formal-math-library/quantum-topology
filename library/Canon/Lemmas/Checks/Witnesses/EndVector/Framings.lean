/-
Tangles with a framing that has a prescribed vector at the end points, and the bijection between
those with two different horizontal vectors given by a rotation about the end points.
-/
import Canon.Lemmas.Checks.Witnesses.EndVector.SpaceTurn
import Canon.Lemmas.Tangle.FramedMapImage
import Canon.Lemmas.Tangle.FramedXShear

/-!
# Framed tangles with a prescribed vector at the end points

A framed tangle of this library carries the vector `(0, -1, 0)` at its end points. Other authors
prescribe the vector `(1, 0, 0)` there. Turning space about the end points by a quarter turn
carries the tangles framed in the second way bijectively to the tangles framed in the first way,
and families to families, so that the classes up to isotopy are the same.

## Main definitions and results

* `EndFramed e a c`: the tangles with a framing that has the vector `e` at the end points.
* `EndFramed.IsReparam`, `EndFramed.IsSmoothFamily`, `EndFramed.IsIsotopic`: changes of
  parametrisation, smooth families and isotopy in one box for them.
* `EndFramed.turned`: the image under the rotation of space about the end points;
  `turnedEquiv` is the bijection between the framed tangles for two end vectors.
* `EndFramed.isIsotopic_turned_iff`: it respects isotopy in both directions.
-/

open Set TangleB
open scoped ContDiff

namespace Checks.EndVector

variable {a c : ℕ} {e e' : ℝ × ℝ × ℝ}

/-! ### Tangles and the rotation about their end points -/

/-- The map of space that turns small balls about the end points of a tangle by an angle. -/
noncomputable def aboutEnds (T : TangleB a c) (θ : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  spaceTurn T.width T.endPoint θ

/-- Turning about the end points carries a tangle to a tangle in the same box with the same end
points. -/
theorem isCarriedBy_aboutEnds (T : TangleB a c) (θ : ℝ) : T.IsCarriedBy (aboutEnds T θ) where
  contDiff := contDiff_spaceTurn_apply T.endPoint_injective T.endPoint_mem_endLines θ
  injOn x _ y _ hxy := by
    have h := congrArg (aboutEnds T (-θ)) hxy
    simp only [aboutEnds] at h
    rwa [spaceTurn_spaceTurn T.endPoint_injective, spaceTurn_spaceTurn T.endPoint_injective,
      neg_add_cancel, spaceTurn_zero, spaceTurn_zero] at h
  fderiv_ne_zero q hq h0 := by
    have h1 := fderiv_spaceTurn_neg T.endPoint_injective T.endPoint_mem_endLines (-θ) θ q.1 q.2
    have h2 : fderiv ℝ (spaceTurn T.width T.endPoint θ) q.1 q.2 = 0 := h0
    rw [h2, map_zero, neg_add_cancel, fderiv_spaceTurn_zero] at h1
    rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
    · exact (smul_ne_zero hk.ne' (T.arc_deriv_ne_zero i t ht)) h1.symm
    · exact (smul_ne_zero hk.ne' (T.circle_deriv_ne_zero j t)) h1.symm
  mem_openBox _ _ hx := spaceTurn_mem_openBox T.endPoint_injective T.endPoint_mem_endLines θ hx
  arc_zero i := spaceTurn_end T.endPoint_injective θ (i, false)
  arc_one i := spaceTurn_end T.endPoint_injective θ (i, true)

/-- The image of a tangle under the rotation about its end points has the same end points. -/
theorem endPoint_image_aboutEnds (T : TangleB a c) (θ : ℝ) (b : Fin a × Bool) :
    (isCarriedBy_aboutEnds T θ).image.endPoint b = T.endPoint b :=
  spaceTurn_end T.endPoint_injective θ b

/-- The rotation about the end points of the image is the rotation about the end points of the
tangle. -/
theorem aboutEnds_image (T : TangleB a c) (θ φ : ℝ) :
    aboutEnds (isCarriedBy_aboutEnds T θ).image φ = aboutEnds T φ :=
  congrArg (fun p => spaceTurn T.width p φ) (funext (endPoint_image_aboutEnds T θ))

/-- Two parametrisations of one tangle have the same rotation about the end points. -/
theorem aboutEnds_eq_of_isReparam {T T' : TangleB a c} (h : T.IsReparam T') (θ : ℝ) :
    aboutEnds T' θ = aboutEnds T θ := by
  obtain ⟨σ, hσ⟩ := h.exists_perm_endPoint
  funext x
  have h1 := spaceTurn_comp_equiv T.width T'.endPoint (σ.prodCongr (Equiv.refl Bool)) θ x
  have h2 : (fun k => T'.endPoint (σ.prodCongr (Equiv.refl Bool) k)) = T.endPoint :=
    funext fun k => hσ k
  rw [h2] at h1
  unfold aboutEnds
  rw [h1, h.width_eq]

/-! ### Framed tangles with a prescribed end vector -/

/-- A tangle together with a framing that has the vector `e` at the end points. -/
structure EndFramed (e : ℝ × ℝ × ℝ) (a c : ℕ) where
  /-- The tangle. -/
  tangle : TangleB a c
  /-- The framing vectors along the arcs. -/
  arcFrame : Fin a → ℝ → ℝ × ℝ × ℝ
  /-- The framing vectors along the closed components. -/
  circleFrame : Fin c → ℝ → ℝ × ℝ × ℝ
  isFraming : tangle.IsFraming e arcFrame circleFrame

namespace EndFramed

/-- Two framed tangles with the same tangle and the same framing vectors are equal. -/
theorem ext_of {X Y : EndFramed e a c} (h : X.tangle = Y.tangle)
    (hA : ∀ i t, X.arcFrame i t = Y.arcFrame i t)
    (hC : ∀ j t, X.circleFrame j t = Y.circleFrame j t) : X = Y := by
  obtain ⟨T, ν, μ, _⟩ := X
  obtain ⟨T', ν', μ', _⟩ := Y
  have h1 : ν = ν' := funext fun i => funext fun t => hA i t
  have h2 : μ = μ' := funext fun j => funext fun t => hC j t
  simp only at h
  subst h h1 h2
  rfl

/-- Two framed tangles are the same oriented tangle with the same framing in two
parametrisations. -/
def IsReparam (X Y : EndFramed e a c) : Prop :=
  ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) (φ : Fin a → ℝ → ℝ) (ψ : Fin c → ℝ → ℝ),
    X.tangle.IsReparamVia Y.tangle σ τ φ ψ ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Y.arcFrame (σ i) t = X.arcFrame i (φ i t)) ∧
    ∀ j t, Y.circleFrame (τ j) t = X.circleFrame j (ψ j t)

/-- The underlying tangles of two parametrisations are two parametrisations of one tangle. -/
theorem IsReparam.tangle {X Y : EndFramed e a c} (h : X.IsReparam Y) :
    X.tangle.IsReparam Y.tangle := by
  obtain ⟨σ, τ, φ, ψ, h, -⟩ := h
  exact ⟨σ, τ, φ, ψ, h⟩

/-- A smooth one-parameter family of framed tangles with the vector `e` at the end points. -/
def IsSmoothFamily (F : ℝ → EndFramed e a c) : Prop :=
  TangleB.IsSmoothFamily (fun s => (F s).tangle) ∧
  (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arcFrame i p.2) ∧
  ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circleFrame j p.2

/-- Two framed tangles are isotopic in their box: up to changes of parametrisation, they are
joined by a smooth family of framed tangles with the vector `e` at the end points, which may
slide along the two end lines. -/
def IsIsotopic (X Y : EndFramed e a c) : Prop :=
  ∃ F : ℝ → EndFramed e a c, IsSmoothFamily F ∧ X.IsReparam (F 0) ∧ (F 1).IsReparam Y

/-- The image of a framed tangle under the rotation of space by the angle `θ` about its end
points; the vector at the end points is turned by `θ`. -/
noncomputable def turned (X : EndFramed e a c) (θ : ℝ) (h : Curve.turn θ e = e') :
    EndFramed e' a c where
  tangle := (isCarriedBy_aboutEnds X.tangle θ).image
  arcFrame i t := fderiv ℝ (aboutEnds X.tangle θ) (X.tangle.arc i t) (X.arcFrame i t)
  circleFrame j t := fderiv ℝ (aboutEnds X.tangle θ) (X.tangle.circle j t) (X.circleFrame j t)
  isFraming := by
    have hinj := X.tangle.endPoint_injective
    have hmem := X.tangle.endPoint_mem_endLines
    have hback : ∀ x u v : ℝ × ℝ × ℝ, ∀ r : ℝ, fderiv ℝ (aboutEnds X.tangle θ) x u =
        r • fderiv ℝ (aboutEnds X.tangle θ) x v → u = r • v := by
      intro x u v r huv
      have h1 := fderiv_spaceTurn_neg hinj hmem (-θ) θ x u
      have h2 := fderiv_spaceTurn_neg hinj hmem (-θ) θ x v
      have huv' : fderiv ℝ (spaceTurn X.tangle.width X.tangle.endPoint θ) x u =
        r • fderiv ℝ (spaceTurn X.tangle.width X.tangle.endPoint θ) x v := huv
      rw [neg_add_cancel, fderiv_spaceTurn_zero] at h1 h2
      rw [← h1, huv', map_smul, h2]
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := X.isFraming
    refine ⟨fun i t ht r => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun j t r => ?_,
      fun j t => ?_, fun j => ?_⟩
    · rw [IsCarriedBy.deriv_image_arc]
      exact fun h0 => f1 i t ht r (hback _ _ _ _ h0)
    · beta_reduce
      rw [f2 i]
      exact (fderiv_spaceTurn_end hinj θ (i, false) e).trans h
    · beta_reduce
      rw [f3 i]
      exact (fderiv_spaceTurn_end hinj θ (i, true) e).trans h
    · exact contDiff_fderiv_spaceTurn (E := ℝ) (P := fun _ => X.tangle.endPoint)
        (θ := fun _ => θ) (fun _ => contDiff_const) (fun _ => hinj) (fun _ => hmem)
        contDiff_const (X.tangle.arc_contDiff i) (f4 i)
    · rw [IsCarriedBy.deriv_image_circle]
      exact fun h0 => f5 j t r (hback _ _ _ _ h0)
    · show fderiv ℝ (aboutEnds X.tangle θ) (X.tangle.circle j (t + 1)) (X.circleFrame j (t + 1)) =
        fderiv ℝ (aboutEnds X.tangle θ) (X.tangle.circle j t) (X.circleFrame j t)
      rw [X.tangle.circle_periodic j t, f6 j t]
    · exact contDiff_fderiv_spaceTurn (E := ℝ) (P := fun _ => X.tangle.endPoint)
        (θ := fun _ => θ) (fun _ => contDiff_const) (fun _ => hinj) (fun _ => hmem)
        contDiff_const (X.tangle.circle_contDiff j) (f7 j)

/-- Turning back by the same angle gives the framed tangle back. -/
theorem turned_turned_neg (X : EndFramed e a c) {θ φ : ℝ} (hφ : φ + θ = 0)
    (h : Curve.turn θ e = e') (h' : Curve.turn φ e' = e) :
    (X.turned θ h).turned φ h' = X := by
  have hinj := X.tangle.endPoint_injective
  have hmem := X.tangle.endPoint_mem_endLines
  have hR : aboutEnds (X.turned θ h).tangle φ = aboutEnds X.tangle φ := aboutEnds_image _ _ _
  have hpt : ∀ x, aboutEnds X.tangle φ (aboutEnds X.tangle θ x) = x := fun x => by
    have := spaceTurn_spaceTurn (w := X.tangle.width) hinj φ θ x
    rw [hφ, spaceTurn_zero] at this
    exact this
  have hvec : ∀ x v, fderiv ℝ (aboutEnds X.tangle φ) (aboutEnds X.tangle θ x)
      (fderiv ℝ (aboutEnds X.tangle θ) x v) = v := fun x v => by
    have := fderiv_spaceTurn_neg hinj hmem φ θ x v
    rw [hφ, fderiv_spaceTurn_zero] at this
    exact this
  refine ext_of (TangleB.ext_of rfl rfl (fun i t => ?_) fun j t => ?_) (fun i t => ?_)
    fun j t => ?_
  · show aboutEnds (X.turned θ h).tangle φ (aboutEnds X.tangle θ (X.tangle.arc i t)) = _
    rw [hR, hpt]
  · show aboutEnds (X.turned θ h).tangle φ (aboutEnds X.tangle θ (X.tangle.circle j t)) = _
    rw [hR, hpt]
  · show fderiv ℝ (aboutEnds (X.turned θ h).tangle φ) (aboutEnds X.tangle θ (X.tangle.arc i t))
      (fderiv ℝ (aboutEnds X.tangle θ) (X.tangle.arc i t) (X.arcFrame i t)) = _
    rw [hR, hvec]
  · show fderiv ℝ (aboutEnds (X.turned θ h).tangle φ)
      (aboutEnds X.tangle θ (X.tangle.circle j t))
      (fderiv ℝ (aboutEnds X.tangle θ) (X.tangle.circle j t) (X.circleFrame j t)) = _
    rw [hR, hvec]

/-- Turning respects changes of parametrisation. -/
theorem IsReparam.turned {X Y : EndFramed e a c} (hXY : X.IsReparam Y) (θ : ℝ)
    (h : Curve.turn θ e = e') : (X.turned θ h).IsReparam (Y.turned θ h) := by
  obtain ⟨σ, τ, φ, ψ, hr, hA, hC⟩ := hXY
  have hR : aboutEnds Y.tangle θ = aboutEnds X.tangle θ :=
    aboutEnds_eq_of_isReparam ⟨σ, τ, φ, ψ, hr⟩ θ
  obtain ⟨hw, hh, harc, hcirc⟩ := hr
  refine ⟨σ, τ, φ, ψ, ⟨hw, hh, fun i => ?_, fun j => ?_⟩, fun i t ht => ?_, fun j t => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := harc i
    refine ⟨h1, h2, h3, fun t ht => ?_⟩
    show aboutEnds Y.tangle θ (Y.tangle.arc (σ i) t) = aboutEnds X.tangle θ (X.tangle.arc i (φ i t))
    rw [hR, h4 t ht]
  · obtain ⟨h1, h2, h3⟩ := hcirc j
    refine ⟨h1, h2, fun t => ?_⟩
    show aboutEnds Y.tangle θ (Y.tangle.circle (τ j) t) =
      aboutEnds X.tangle θ (X.tangle.circle j (ψ j t))
    rw [hR, h3 t]
  · show fderiv ℝ (aboutEnds Y.tangle θ) (Y.tangle.arc (σ i) t) (Y.arcFrame (σ i) t) =
      fderiv ℝ (aboutEnds X.tangle θ) (X.tangle.arc i (φ i t)) (X.arcFrame i (φ i t))
    rw [hR, (harc i).2.2.2 t ht, hA i t ht]
  · show fderiv ℝ (aboutEnds Y.tangle θ) (Y.tangle.circle (τ j) t) (Y.circleFrame (τ j) t) =
      fderiv ℝ (aboutEnds X.tangle θ) (X.tangle.circle j (ψ j t)) (X.circleFrame j (ψ j t))
    rw [hR, (hcirc j).2.2 t, hC j t]

/-- Turning carries smooth families to smooth families. -/
theorem IsSmoothFamily.turned {F : ℝ → EndFramed e a c} (hF : IsSmoothFamily F) (θ : ℝ)
    (h : Curve.turn θ e = e') : IsSmoothFamily fun s => (F s).turned θ h := by
  obtain ⟨hT, hA, hC⟩ := hF
  have hw : ∀ s, (F s).tangle.width = (F 0).tangle.width := hT.1
  have hh : ∀ s, (F s).tangle.height = (F 0).tangle.height := hT.2.1
  have hP : ∀ b : Fin a × Bool, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).tangle.endPoint b :=
    fun b => (hT.2.2.1 b.1).comp (contDiff_fst.prodMk contDiff_const)
  have hi : ∀ p : ℝ × ℝ, Function.Injective (F p.1).tangle.endPoint :=
    fun p => (F p.1).tangle.endPoint_injective
  have hm : ∀ (p : ℝ × ℝ) (b : Fin a × Bool),
      (F p.1).tangle.endPoint b ∈ endLines (F 0).tangle.width (F 0).tangle.height := by
    intro p b
    rw [← hw p.1, ← hh p.1]
    exact (F p.1).tangle.endPoint_mem_endLines b
  have hR : ∀ s, aboutEnds (F s).tangle θ =
      spaceTurn (F 0).tangle.width (F s).tangle.endPoint θ := fun s => by
    rw [aboutEnds, hw s]
  refine ⟨⟨hw, hh, fun i => ?_, fun j => ?_⟩, fun i => ?_, fun j => ?_⟩
  · have e1 : (fun p : ℝ × ℝ => ((F p.1).turned θ h).tangle.arc i p.2) = fun p : ℝ × ℝ =>
        spaceTurn (F 0).tangle.width (F p.1).tangle.endPoint θ ((F p.1).tangle.arc i p.2) :=
      funext fun p => congrFun (hR p.1) _
    rw [e1]
    exact contDiff_spaceTurn (E := ℝ × ℝ) (P := fun p => (F p.1).tangle.endPoint)
      (θ := fun _ => θ) hP hi hm contDiff_const (hT.2.2.1 i)
  · have e1 : (fun p : ℝ × ℝ => ((F p.1).turned θ h).tangle.circle j p.2) = fun p : ℝ × ℝ =>
        spaceTurn (F 0).tangle.width (F p.1).tangle.endPoint θ ((F p.1).tangle.circle j p.2) :=
      funext fun p => congrFun (hR p.1) _
    rw [e1]
    exact contDiff_spaceTurn (E := ℝ × ℝ) (P := fun p => (F p.1).tangle.endPoint)
      (θ := fun _ => θ) hP hi hm contDiff_const (hT.2.2.2 j)
  · have e1 : (fun p : ℝ × ℝ => ((F p.1).turned θ h).arcFrame i p.2) = fun p : ℝ × ℝ =>
        fderiv ℝ (spaceTurn (F 0).tangle.width (F p.1).tangle.endPoint θ)
          ((F p.1).tangle.arc i p.2) ((F p.1).arcFrame i p.2) :=
      funext fun p => by
        show fderiv ℝ (aboutEnds (F p.1).tangle θ) _ _ = _
        rw [hR]
    rw [e1]
    exact contDiff_fderiv_spaceTurn (E := ℝ × ℝ) (P := fun p => (F p.1).tangle.endPoint)
      (θ := fun _ => θ) hP hi hm contDiff_const (hT.2.2.1 i) (hA i)
  · have e1 : (fun p : ℝ × ℝ => ((F p.1).turned θ h).circleFrame j p.2) = fun p : ℝ × ℝ =>
        fderiv ℝ (spaceTurn (F 0).tangle.width (F p.1).tangle.endPoint θ)
          ((F p.1).tangle.circle j p.2) ((F p.1).circleFrame j p.2) :=
      funext fun p => by
        show fderiv ℝ (aboutEnds (F p.1).tangle θ) _ _ = _
        rw [hR]
    rw [e1]
    exact contDiff_fderiv_spaceTurn (E := ℝ × ℝ) (P := fun p => (F p.1).tangle.endPoint)
      (θ := fun _ => θ) hP hi hm contDiff_const (hT.2.2.2 j) (hC j)

/-- Turning carries isotopic framed tangles to isotopic framed tangles. -/
theorem IsIsotopic.turned {X Y : EndFramed e a c} (hXY : X.IsIsotopic Y) (θ : ℝ)
    (h : Curve.turn θ e = e') : (X.turned θ h).IsIsotopic (Y.turned θ h) := by
  obtain ⟨F, hF, h0, h1⟩ := hXY
  exact ⟨_, hF.turned θ h, h0.turned θ h, h1.turned θ h⟩

end EndFramed

/-- **The framed tangles for two end vectors correspond to each other.** If the rotation by `θ`
carries the vector `e` to the vector `e'`, the rotation of space about the end points carries the
tangles framed with `e` at the end points bijectively to those framed with `e'`. -/
noncomputable def turnedEquiv (a c : ℕ) (θ : ℝ) (h : Curve.turn θ e = e') :
    EndFramed e a c ≃ EndFramed e' a c where
  toFun X := X.turned θ h
  invFun Y := Y.turned (-θ) (by rw [← h, Curve.turn_turn, neg_add_cancel, Curve.turn_zero])
  left_inv X := X.turned_turned_neg (neg_add_cancel θ) _ _
  right_inv Y := Y.turned_turned_neg (add_neg_cancel θ) _ _

/-- **Isotopy is the same for two end vectors.** -/
theorem EndFramed.isIsotopic_turned_iff {X Y : EndFramed e a c} (θ : ℝ)
    (h : Curve.turn θ e = e') : (X.turned θ h).IsIsotopic (Y.turned θ h) ↔ X.IsIsotopic Y := by
  have h' : Curve.turn (-θ) e' = e := by
    rw [← h, Curve.turn_turn, neg_add_cancel, Curve.turn_zero]
  refine ⟨fun hXY => ?_, fun hXY => hXY.turned θ h⟩
  have := hXY.turned (-θ) h'
  rwa [X.turned_turned_neg (neg_add_cancel θ), Y.turned_turned_neg (neg_add_cancel θ)] at this

end Checks.EndVector

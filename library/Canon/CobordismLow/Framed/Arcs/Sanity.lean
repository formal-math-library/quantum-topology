import Canon.CobordismLow.Framed.Arcs
import Canon.CobordismLow.Framed.Examples
import Canon.Lemmas.CobordismLow.Arcs
import Canon.Lemmas.CobordismLow.Companions.Cells

/-!
# Tests for the companions of isomorphisms of framed points

A companion starts at the source, ends at the target, joins each point to its image and carries
the constant framing. On the positive point it moves the origin to another position, on two equally
framed points the swap and the identity have different companions, and companions respect
identities, composites and inverses up to isomorphism.
-/

noncomputable section

namespace CobordismLow.ArcsSanity

open CategoryTheory FramedSurface FramedBordism FramedPoints Set

variable {X Y Z : FramedPoints}

/-- The standard basis of the plane, which is linearly independent. -/
theorem basis_independent : LinearIndependent ℝ ![((1 : ℝ), (0 : ℝ)), (0, 1)] :=
  LinearIndependent.pair_iff.2 fun s t h ↦ by simpa using Prod.ext_iff.1 h

/-- A position other than the origin. -/
def away : Ambient := lp.single 2 0 1

/-- The position away from the origin is not the origin. -/
theorem away_ne_zero : away ≠ 0 := fun h ↦ by
  simpa [away, lp.coeFn_single] using congrArg (fun v : Ambient ↦ v 0) h

/-- The positive point moved away from the origin. -/
def moved : FramedPoints := FramedPoints.singleton away ![(1, 0), (0, 1)] basis_independent

/-- The isomorphism of the positive point onto the moved one. -/
def move : positive.Bijection moved where
  toEquiv :=
    { toFun := fun _ ↦ ⟨away, by simp [moved, FramedPoints.singleton]⟩
      invFun := fun _ ↦ ⟨0, by simp [positive, FramedPoints.singleton]⟩
      left_inv := fun u ↦
        Subtype.ext (Eq.symm (by simpa [positive, FramedPoints.singleton] using u.2))
      right_inv := fun u ↦
        Subtype.ext (Eq.symm (by simpa [moved, FramedPoints.singleton] using u.2)) }
  frame_toEquiv u := by
    have hu : (u : Ambient) = 0 := by simpa [positive, FramedPoints.singleton] using u.2
    simp only [moved, positive, FramedPoints.singleton, hu]
    exact (if_pos rfl).trans (if_pos trivial).symm

open scoped Classical in
/-- Two equally framed points. -/
def pair : FramedPoints where
  carrier := {0, away}
  frame u := if u ∈ ({0, away} : Finset Ambient) then ![(1, 0), (0, 1)] else 0
  linearIndependent u hu := by
    rw [if_pos hu]
    exact basis_independent
  frame_eq_zero u hu := if_neg hu

open scoped Classical in
/-- The exchange of the two points. -/
def swap : pair.Bijection pair where
  toEquiv := Equiv.swap ⟨0, by simp [pair]⟩ ⟨away, by simp [pair]⟩
  frame_toEquiv u := (if_pos (Subtype.prop _)).trans (if_pos u.2).symm

/-- The exchange takes the origin to the other point. -/
theorem swap_zero : swap.toFun 0 = away := by
  rw [Bijection.toFun_of_mem _ (show (0 : Ambient) ∈ pair.carrier by simp [pair])]
  simp [swap]

/-- A companion consists of the points on its arcs. -/
theorem mem_arcs_iff (e : X.Bijection Y) (q : SurfaceSpace) :
    q ∈ (arcs e).toSurface.carrier ↔
      ∃ u ∈ X.carrier, arcsPos e.toFun (q.2.1, u) = q.2.2 := by
  rw [← Relabelling.pos_arcs e]
  refine ⟨fun hq ↦ ⟨_, (Relabelling.arcs e).isFramedMap_inv.mapsTo hq,
    (Relabelling.arcs e).pos_posInv hq⟩, fun ⟨u, hu, h⟩ ↦ ?_⟩
  have := (Relabelling.arcs e).mapsTo (q := (q.1, q.2.1, u)) hu
  simp only at this
  rwa [h] at this

/-- A companion has length one. -/
theorem length_one (e : X.Bijection Y) : (FramedBordism.arcs e).length = 1 :=
  length_arcs e

/-- A companion starts at the points of the source. -/
theorem slice_start (e : X.Bijection Y) {s t : ℝ} (ht : t ≤ 1 / 8) (u : Ambient) :
    (s, t, u) ∈ (FramedBordism.arcs e).toSurface.carrier ↔ u ∈ X.carrier := by
  rw [mem_arcs_iff]
  refine ⟨fun ⟨v, hv, h⟩ ↦ ?_, fun hu ↦ ⟨u, hu, arcsPos_of_le _ ht⟩⟩
  rwa [show u = v from h.symm.trans (arcsPos_of_le _ ht)]

/-- A companion ends at the points of the target. -/
theorem slice_end (e : X.Bijection Y) {s t : ℝ} (ht : 7 / 8 ≤ t) (v : Ambient) :
    (s, t, v) ∈ (FramedBordism.arcs e).toSurface.carrier ↔ v ∈ Y.carrier := by
  rw [mem_arcs_iff]
  refine ⟨fun ⟨u, hu, h⟩ ↦ ?_, fun hv ↦ ⟨e.symm.toFun v, e.symm.mapsTo_toFun hv,
    (arcsPos_of_ge _ ht).trans (e.toFun_symm_toFun hv)⟩⟩
  rw [show v = e.toFun u from h.symm.trans (arcsPos_of_ge _ ht)]
  exact e.mapsTo_toFun hu

/-- A companion joins each point to its image by a continuous path in time. -/
theorem linked (e : X.Bijection Y) {u : Ambient} (hu : u ∈ X.carrier) :
    ∃ γ : ℝ → Ambient, Continuous γ ∧ γ 0 = u ∧ γ 1 = e.toFun u ∧
      ∀ t, ((0 : ℝ), t, γ t) ∈ (FramedBordism.arcs e).toSurface.carrier := by
  refine ⟨fun t ↦ arcsPos e.toFun (t, u), ?_, arcsPos_of_le _ (by norm_num),
    arcsPos_of_ge _ (by norm_num), fun t ↦ (mem_arcs_iff e _).2 ⟨u, hu, rfl⟩⟩
  have := contDiff_arcsSpread.continuous
  have := contDiff_arcsProgress.continuous
  simp only [arcsPos, interpolate]
  fun_prop

/-- Every time slice of a companion has as many points as the source: the arcs never meet. -/
theorem slice_ncard (e : X.Bijection Y) (s t : ℝ) :
    {v | (s, t, v) ∈ (FramedBordism.arcs e).toSurface.carrier}.ncard = X.carrier.card := by
  have h : {v | (s, t, v) ∈ (FramedBordism.arcs e).toSurface.carrier} =
      (fun u ↦ (Relabelling.arcs e).pos (t, u)) '' X.carrier := by
    ext v
    simp [mem_arcs_iff, Relabelling.pos_arcs]
  rw [h, InjOn.ncard_image, ncard_coe_finset]
  intro u hu u' hu' he
  have h1 := (Relabelling.arcs e).posInv_pos (q := ((0 : ℝ), t, u)) hu
  have h2 := (Relabelling.arcs e).posInv_pos (q := ((0 : ℝ), t, u')) hu'
  simp only at h1 h2 he
  rw [← h1, ← h2, he]

/-- The projection to heights and times. -/
def toPlane : SurfaceSpace →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
    ((ContinuousLinearMap.fst ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient)))

/-- In the plane of heights and times, the framing along a companion is that of the source. -/
theorem frame_constant (e : X.Bijection Y) {q : SurfaceSpace}
    (hq : q ∈ (FramedBordism.arcs e).toSurface.carrier) :
    ∃ u ∈ X.carrier, ∀ i, toPlane ((FramedBordism.arcs e).toSurface.frame q i) = X.frame u i := by
  set r := Relabelling.arcs e
  set F := overPlane fun p : SurfaceSpace ↦ r.pos p.2
  set p : SurfaceSpace := overPlane (fun p ↦ r.posInv p.2) q
  have hp : p ∈ X.sheet.carrier := r.isFramedMap_inv.mapsTo hq
  refine ⟨p.2.2, hp, fun i ↦ ?_⟩
  have hv := (X.sheet.isTangentFrame p hp).2.2 i
  have h1 : HasFDerivWithinAt (toPlane ∘ F) (toPlane.comp (fderivWithin ℝ F X.sheet.carrier p))
      X.sheet.carrier p := toPlane.hasFDerivAt.comp_hasFDerivWithinAt p
    (r.isFramedMap.differentiableWithinAt hp).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (toPlane ∘ F) toPlane X.sheet.carrier p :=
    toPlane.hasFDerivAt.hasFDerivWithinAt
  have h3 := (fderivWithin_apply_of_mem_span h1 hv).symm.trans
    (fderivWithin_apply_of_mem_span h2 hv)
  rw [ContinuousLinearMap.comp_apply,
    show fderivWithin ℝ F X.sheet.carrier p (X.sheet.frame p i) = _ from
      r.isFramedMap.fderivWithin_frame (S := (cylinder X 1 zero_le_one).toSurface) hp i] at h3
  rw [r.right_inv hq] at h3
  rw [h3]
  rfl

/-- Along the companion of a moved positive point the framing stays positive and constant. -/
theorem frame_positive {q : SurfaceSpace}
    (hq : q ∈ (FramedBordism.arcs move).toSurface.carrier) :
    toPlane ((FramedBordism.arcs move).toSurface.frame q 0) = (1, 0) ∧
      toPlane ((FramedBordism.arcs move).toSurface.frame q 1) = (0, 1) := by
  obtain ⟨u, hu, h⟩ := frame_constant move hq
  have hu0 : u = 0 := by simpa [positive, FramedPoints.singleton] using hu
  subst hu0
  rw [h, h]
  simp [positive, FramedPoints.singleton]

/-- The companion of a move carries the origin to the other position. -/
theorem move_origin : ((0 : ℝ), (0 : ℝ), (0 : Ambient)) ∈
      (FramedBordism.arcs move).toSurface.carrier ∧
    ((0 : ℝ), (1 : ℝ), away) ∈ (FramedBordism.arcs move).toSurface.carrier ∧
    ((0 : ℝ), (1 : ℝ), (0 : Ambient)) ∉ (FramedBordism.arcs move).toSurface.carrier := by
  rw [slice_start move (by norm_num), slice_end move (by norm_num), slice_end move (by norm_num)]
  simp [positive, moved, FramedPoints.singleton, Ne.symm away_ne_zero]

/-- Halfway the interpolation inside the two copies determines both positions. -/
theorem eq_zero_and_eq_zero {a : ℝ} (ha : 0 < a) (ha' : a < 1) {w w' : Ambient}
    (h : interpolate 1 a w w' = 0) : w = 0 ∧ w' = 0 := by
  have hc : ∀ j, (1 - a) * oddCopy w j + a * evenCopy w' j = 0 := fun j ↦ by
    have := congrArg (fun x : Ambient ↦ x j) h
    simp only [interpolate, sub_self, zero_smul, zero_add, one_smul] at this
    simpa only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] using this
  refine ⟨lp.ext (funext fun k ↦ ?_), lp.ext (funext fun k ↦ ?_)⟩
  · simpa [oddCopy_apply, evenCopy_apply, show (2 * k + 1) % 2 = 1 by omega,
      show (2 * k + 1) / 2 = k by omega, sub_ne_zero.2 ha'.ne'] using hc (2 * k + 1)
  · simpa [oddCopy_apply, evenCopy_apply, show (2 * k + 2) / 2 - 1 = k by omega, ha.ne']
      using hc (2 * k + 2)

/-- Halfway in time each arc stands midway between the copy of its start in the odd coordinates
and the copy of its end in the even ones, where arcs of different points are apart. -/
theorem mid_position (e : X.Bijection Y) {u : Ambient} (hu : u ∈ X.carrier) (s : ℝ) :
    (s, (1 / 2 : ℝ), (1 / 2 : ℝ) • oddCopy u + (1 / 2 : ℝ) • evenCopy (e.toFun u)) ∈
      (FramedBordism.arcs e).toSurface.carrier := by
  refine (mem_arcs_iff e _).2 ⟨u, hu, ?_⟩
  have hs : arcsSpread (1 / 2) = 1 := by
    norm_num [arcsSpread, Real.smoothTransition.one_of_one_le]
  have hp : arcsProgress (1 / 2) = 1 / 2 := by
    have hpos : expNegInvGlue (1 / 2) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
    simp only [arcsProgress, Real.smoothTransition, show (3 : ℝ) * (1 / 2) - 1 = 1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    field_simp
    ring
  simp only [arcsPos, hs, hp, interpolate, sub_self, zero_smul, zero_add, one_smul]
  module

/-- A companion determines its isomorphism. -/
theorem determines {e e' : X.Bijection Y} (h : FramedBordism.arcs e = FramedBordism.arcs e') :
    e = e' := by
  refine Bijection.ext_toFun fun u hu ↦ ?_
  obtain ⟨v, -, hv⟩ := (mem_arcs_iff e'
    ((0 : ℝ), (1 / 2 : ℝ), arcsPos e.toFun (1 / 2, u))).1 (h ▸ (mem_arcs_iff e _).2 ⟨u, hu, rfl⟩)
  have hs : arcsSpread (1 / 2) = 1 := by
    norm_num [arcsSpread, Real.smoothTransition.one_of_one_le]
  simp only [arcsPos, hs] at hv
  rw [← sub_eq_zero, ← interpolate_sub] at hv
  obtain ⟨h1, h2⟩ := eq_zero_and_eq_zero (Real.smoothTransition.pos_of_pos (by norm_num))
    (Real.smoothTransition.lt_one_of_lt_one (by norm_num)) hv
  rw [sub_eq_zero] at h1 h2
  rw [← h2, h1]

/-- The exchange of two points and their identity have different companions. -/
theorem swap_ne_refl :
    FramedBordism.arcs swap ≠ FramedBordism.arcs (Bijection.refl pair) := fun h ↦ by
  have := congrArg (fun e : pair.Bijection pair ↦ e.toFun 0) (determines h)
  simp [swap_zero, Bijection.toFun_refl, away_ne_zero] at this

/-- The companion of an identity is isomorphic to the identity bordism. -/
theorem refl_iso (X : FramedPoints) :
    Nonempty ((𝟙 X : X ⟶ X) ≅
      show X ⟶ X from FramedBordism.arcs (Bijection.refl X)) :=
  ⟨FramedTwoCell.unitCell X⟩

/-- The companion of a composite is isomorphic to the composite of the companions. -/
theorem comp_iso (e : X.Bijection Y) (e' : Y.Bijection Z) :
    Nonempty ((show X ⟶ Y from FramedBordism.arcs e) ≫ (show Y ⟶ Z from FramedBordism.arcs e') ≅
      show X ⟶ Z from FramedBordism.arcs (e.trans e')) :=
  ⟨FramedTwoCell.compCell e e'⟩

/-- The companion of an isomorphism is inverted by the companion of its inverse. -/
theorem inverse_iso (e : X.Bijection Y) :
    Nonempty ((show X ⟶ Y from FramedBordism.arcs e) ≫
      (show Y ⟶ X from FramedBordism.arcs e.symm) ≅
      𝟙 X) :=
  have h : e.trans e.symm = Bijection.refl X :=
    Bijection.ext fun u ↦ Subtype.ext (congrArg Subtype.val (e.toEquiv.symm_apply_apply u))
  ⟨FramedTwoCell.compCell e e.symm ≪≫ eqToIso (congrArg FramedTwoCell.arcsHom h) ≪≫
    (FramedTwoCell.unitCell X).symm⟩

/-- The two squares that witness a companion: the cylinder on the source is carried onto it over
the identity and the isomorphism, and it onto the cylinder on the target over the isomorphism and
the identity. -/
theorem witnesses (e : X.Bijection Y) :
    Nonempty (Relabelling (Bijection.refl X) e (cylinder X 1 zero_le_one)
        (FramedBordism.arcs e)) ∧
      Nonempty (Relabelling e (Bijection.refl Y) (FramedBordism.arcs e)
        (cylinder Y 1 zero_le_one)) :=
  have h₁ : (Bijection.refl X).symm.trans e = e := Bijection.ext fun _ ↦ rfl
  have h₂ : e.symm.trans e = Bijection.refl Y :=
    Bijection.ext fun v ↦ Subtype.ext (congrArg Subtype.val (e.toEquiv.apply_symm_apply v))
  ⟨⟨Relabelling.arcs e⟩,
    ⟨((Relabelling.arcs e).symm.trans (Relabelling.ofPoints e 1 zero_le_one)).cast h₁ h₂⟩⟩

/-- A companion is the only bordism onto which the cylinder is relabelled by its positions. -/
theorem only_one (e : X.Bijection Y) {M : FramedBordism X Y}
    (r : Relabelling (Bijection.refl X) e (cylinder X 1 zero_le_one) M)
    (h : r.pos = (Relabelling.arcs e).pos) : M = FramedBordism.arcs e :=
  r.eq_of_pos_eq _ h

end CobordismLow.ArcsSanity

end

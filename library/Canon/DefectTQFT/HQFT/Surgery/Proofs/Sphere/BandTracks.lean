/-
Tracks of the drawing of a presentation with bands, and what they determine.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandLabels
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.TrackColouring

/-!
# Tracks for the drawing with bands

The tracks of coupons and arcs of a filling, followed by the homotopy to the map seen from the
viewer, give those of the coupons and arcs of a presentation in the sphere.  A band has any track
on its coupon and the track along the coupon on its arc.

## Main definitions

* `ShortProofs.SurgeryHQFT.bandCouponTrack`, `bandArcTrack`: the tracks.
* `ShortProofs.SurgeryHQFT.trackShift`: the element from the viewer to the track of a band.
* `ShortProofs.SurgeryHQFT.trackTie`: from the label at the chosen slot to that element.

## Main results

* `ShortProofs.SurgeryHQFT.trackDegree_band`: the degree of a band.
* `ShortProofs.SurgeryHQFT.trackOut_band`: a band returns with the element one.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid Braid.ClosedBraid FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT
open DefectTQFT.SurgeryHQFT (PathDegree mapDegree)
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

attribute [local instance] contractibleSpace_lowDomain contractibleSpace_laneDomain

/-- **Points beside the middle of an arc of a layout are off its graph.** -/
theorem spaceSphere_beside_notMem {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w)
    (a : L.Arc) {θ : ℝ} (hθ : θ ∈ Ioo (Real.pi / 4) (drawnAngle (L.turns a) 1)) {o : ℂ}
    (ho : o ≠ 0) (ho' : ‖o‖ ≤ 1 / 4) :
    spaceSphere (spacePoint n (drawnPoint w (L.slot a) θ + o) θ) ∈
      (layoutGraph L).supportᶜ := fun hs => by
  have hpi := Real.pi_pos
  have hore := abs_le.1 ((Complex.abs_re_le_norm o).trans ho')
  have hre : (drawnPoint w (L.slot a) θ + o).re ≤ n := by
    rw [Complex.add_re]
    linarith [(Exact.drawnPoint_re_mem w (L.slot a) θ).2, hore.2]
  rcases hs with hs | hs
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, e⟩ := mem_iUnion.1 hs
    have e' : spacePoint n ((L.first c : ℝ) - 3 / 8 + s * ((L.size c : ℝ) - 1 / 4) : ℝ)
        (Real.pi / 4 * (1 - 2 * t)) = spacePoint n (drawnPoint w (L.slot a) θ + o) θ := by
      rw [← spaceSphere_injective e]
      simp [drawnCoupon]
    set φ₀ := Real.pi / 4 * (1 - 2 * t) with hφ₀
    set r := (L.first c : ℝ) - 3 / 8 + s * ((L.size c : ℝ) - 1 / 4) with hr
    have h1 : (1 : ℝ) ≤ L.size c := by exact_mod_cast L.size_pos c
    have h2 : (L.first c : ℝ) + L.size c ≤ n := by exact_mod_cast L.first_add_le c
    have hr1 : r ≤ (L.first c : ℝ) + L.size c - 5 / 8 := by rw [hr]; nlinarith [hs.2]
    have hr0 : (L.first c : ℝ) - 3 / 8 ≤ r := by rw [hr]; nlinarith [hs.1]
    obtain ⟨hp, j, hj⟩ := eq_of_spacePoint_eq hre
      (show (r : ℂ).re < n by rw [Complex.ofReal_re]; linarith) e'.symm
    have hφ1 : |φ₀| ≤ Real.pi / 4 := abs_le.2
      ⟨by rw [hφ₀]; nlinarith [ht.2], by rw [hφ₀]; nlinarith [ht.1]⟩
    obtain ⟨hφl, hφu⟩ := abs_le.1 hφ1
    rw [hj, Exact.drawnPoint_add_int_mul, Exact.drawnPoint_of_abs_le w _ (by linarith)] at hp
    set y := (strandPerm w ^ j) (L.slot a) with hy
    have hyr : (y.val : ℝ) + o.re = r := by simpa using congrArg Complex.re hp
    have hlo : L.first c ≤ y.val := by
      have : (L.first c : ℝ) < y.val + 1 := by linarith [hore.1, hore.2]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have hhi : y.val < L.first c + L.size c := by
      have : (y.val : ℝ) < L.first c + L.size c := by linarith [hore.1, hore.2]
      exact_mod_cast this
    obtain ⟨hθ1, hθ2⟩ := hθ
    rw [(Exact.drawnAngle_near_ends _).2 1 (by norm_num)] at hθ2
    rw [hj] at hθ1 hθ2
    have hj0 : 0 < j := by
      have : (0 : ℝ) < (j : ℝ) * (2 * Real.pi) := by linarith
      exact_mod_cast (pos_iff_pos_of_mul_pos this).2 Real.two_pi_pos
    have hjr : j < (L.turns a : ℤ) := by
      have : (j : ℝ) * (2 * Real.pi) < (L.turns a : ℝ) * (2 * Real.pi) := by linarith
      exact_mod_cast lt_of_mul_lt_mul_right this Real.two_pi_pos.le
    lift j to ℕ using hj0.le
    refine L.slot_between a (show 0 < j by omega) (show j < L.turns a by omega)
      ⟨c, ⟨y.val - L.first c, by omega⟩⟩ ?_
    rw [← zpow_natCast, ← hy]
    refine Fin.ext ?_
    show y.val = L.first c + (y.val - L.first c)
    omega
  · obtain ⟨b, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, -, rfl : z = 0⟩, e⟩ := mem_iUnion.1 hs
    set ψ := drawnAngle (L.turns b) (1 - t)
    have e' : spacePoint n (drawnPoint w (L.slot b) ψ) ψ =
        spacePoint n (drawnPoint w (L.slot a) θ + o) θ := by
      rw [← spaceSphere_injective e]
      simp [drawnArc, ψ]
    obtain ⟨hp, j, hj⟩ := eq_of_spacePoint_eq hre
      (by linarith [(Exact.drawnPoint_re_mem w (L.slot b) ψ).2]) e'.symm
    refine add_ne_drawnPoint w ho (lt_of_le_of_lt ho' (by norm_num)) (L.slot a)
      ((strandPerm w ^ (-j)) (L.slot b)) θ ?_
    rw [hp, hj, ← Exact.drawnPoint_add_int_mul]
    congr 1
    push_cast
    ring

section General

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}
  (f : C(↥Γ.supportᶜ, X)) (A : ∀ a, Path x (f (Γ.arcBase a)))
  (T : ∀ c, Path x (f (Γ.couponBase c)))

/-- The curve up the parallel copy of an arc. -/
def upCurve (a : Γ.Arc) :
    Path (⟨Γ.arc a (1 / 2, 0, 1), Γ.arc_notMem a
      ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩ one_ne_zero⟩ :
        ↥Γ.supportᶜ) (Γ.arcBase a) where
  toFun s := ⟨Γ.arc a (1 / 2, (s : ℝ), 1), Γ.arc_notMem a
    ⟨⟨by norm_num, by norm_num⟩, ⟨s.2.1, s.2.2⟩, by norm_num, by norm_num⟩ one_ne_zero⟩
  continuous_toFun := (continuous_arc_comp a (by fun_prop) fun s =>
    ⟨⟨by norm_num, by norm_num⟩, ⟨s.2.1, s.2.2⟩, by norm_num, by norm_num⟩).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp [RibbonGraph.arcBase])

variable (γ : ∀ z, Path x z) (hγ : γ x = Path.refl x)

include hγ in
/-- The degree of an arc in classes. -/
theorem trackDegree_eq (a : Γ.Arc) :
    trackDegree φ f A a = pathClass φ γ (A a) *
      ((mapDegree φ γ f).deg (armCurve a) * (mapDegree φ γ f).deg (meridianCurve a) *
        ((mapDegree φ γ f).deg (armCurve a))⁻¹) * (pathClass φ γ (A a))⁻¹ := by
  rw [trackDegree, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_trans,
    pathClass_trans, pathClass_symm, pathClass_symm]
  rfl

include hγ in
/-- The element at an input in classes. -/
theorem trackIn_eq (c : Fin Γ.coupons) (i : Fin (Γ.size c)) :
    trackIn φ f A T c i = pathClass φ γ (T c) * (mapDegree φ γ f).deg (inCurve c i) *
      (pathClass φ γ (A ⟨c, i⟩))⁻¹ := by
  rw [trackIn, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm]
  rfl

include hγ in
/-- The element at an output in classes. -/
theorem trackOut_eq (c : Fin Γ.coupons) (j : Fin (Γ.size c)) {a : Γ.Arc}
    (ha : Γ.perm.symm ⟨c, j⟩ = a) :
    trackOut φ f A T c j = pathClass φ γ (T c) *
      ((mapDegree φ γ f).deg (outCurve c j) * (mapDegree φ γ f).deg (upCurve a)) *
      (pathClass φ γ (A a))⁻¹ := by
  subst ha
  rw [trackOut, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_trans,
    pathClass_symm]
  rfl

end General

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)

/-- A point of an old coupon lies over the same point of the coupon of the filling. -/
theorem bandPlace_coupon (c : Fin P.graph.coupons) {q : ℝ × ℝ × ℝ} (hq : q ∈ box)
    (y : ↥(bandGraph Q).supportᶜ)
    (hy : y.1 = (bandGraph Q).coupon (Fin.castAdd Q.components c) q) :
    (bandPlace Q y : P.bare.W) = P.graph.coupon c q := by
  show Q.surgery (sphereBack y.1) = _
  rw [hy, bandGraph_coupon_old, sphereBack_spaceSphere, Q.coupon_eq c q hq]

/-- A point of an old arc lies over the same point of the arc of the filling. -/
theorem bandPlace_arc (a : P.graph.Arc) {q : ℝ × ℝ × ℝ} (hq : q ∈ box)
    (y : ↥(bandGraph Q).supportᶜ) (hy : y.1 = (bandGraph Q).arc (bandArc Q (.inl a)) q) :
    (bandPlace Q y : P.bare.W) = P.graph.arc a q := by
  show Q.surgery (sphereBack y.1) = _
  rw [hy, bandGraph_arc, sphereBack_spaceSphere, Q.arc_eq a q hq]
  rfl

/-- The base of an old coupon lies over that of the coupon. -/
theorem bandPlace_couponBase (c : Fin P.graph.coupons) :
    bandPlace Q ((bandGraph Q).couponBase (Fin.castAdd Q.components c)) = P.graph.couponBase c :=
  Subtype.ext (bandPlace_coupon Q c
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩ _ rfl)

/-- The base of an old arc lies over that of the arc. -/
theorem bandPlace_arcBase (a : P.graph.Arc) :
    bandPlace Q ((bandGraph Q).arcBase (bandArc Q (.inl a))) = P.graph.arcBase a :=
  Subtype.ext (bandPlace_arc Q a
    ⟨⟨by norm_num, by norm_num⟩, ⟨zero_le_one, le_rfl⟩, by norm_num, by norm_num⟩ _ rfl)

/-- The arcs that end at the outputs of the graph with bands. -/
theorem bandGraph_perm_symm (b : P.graph.Arc ⊕ Fin Q.components) :
    (bandGraph Q).perm.symm (bandArc Q b) =
      bandArc Q (Equiv.sumCongr P.graph.perm.symm (Equiv.refl _) b) := by
  rw [Equiv.symm_apply_eq]
  refine Eq.trans ?_ (bandLayout_next Q _).symm
  rcases b with a | c <;> simp

variable (τ : ∀ c : Fin Q.components,
  Path x (bandMap Q ((bandGraph Q).couponBase (Fin.natAdd P.graph.coupons c))))

/-- The tracks of the coupons: those of the filling moved to the viewer, `τ` on the bands. -/
def bandCouponTrack : ∀ c, Path x (bandMap Q ((bandGraph Q).couponBase c)) :=
  Fin.addCases (motive := fun c => Path x (bandMap Q ((bandGraph Q).couponBase c)))
    (fun c => ((P.colouring.couponTrack c).trans (Q.homotopy.evalAt (P.graph.couponBase c))).cast
      rfl (congrArg Q.viewed (bandPlace_couponBase Q c)))
    τ

/-- The tracks of the arcs, one for each arc and band. -/
def bandTrackOf : ∀ b : P.graph.Arc ⊕ Fin Q.components,
    Path x (bandMap Q ((bandGraph Q).arcBase (bandArc Q b)))
  | .inl a => ((P.colouring.arcTrack a).trans (Q.homotopy.evalAt (P.graph.arcBase a))).cast
      rfl (congrArg Q.viewed (bandPlace_arcBase Q a))
  | .inr c => (τ c).trans ((inCurve (Γ := bandGraph Q) _ (bandArc Q (.inr c)).2).map
      (bandMap Q).continuous)

/-- The tracks of the arcs of the graph with bands. -/
def bandArcTrack (a : (bandGraph Q).Arc) : Path x (bandMap Q ((bandGraph Q).arcBase a)) :=
  (bandTrackOf Q τ ((bandArcEquiv Q).symm a)).cast rfl
    (congrArg (fun a => bandMap Q ((bandGraph Q).arcBase a))
      ((bandArcEquiv Q).apply_symm_apply a).symm)

variable (γ : ∀ z, Path x z)

/-- The class of the track of an arc. -/
theorem pathClass_bandArcTrack (b : P.graph.Arc ⊕ Fin Q.components) :
    pathClass φ γ (bandArcTrack Q τ (bandArc Q b)) = pathClass φ γ (bandTrackOf Q τ b) := by
  refine pathClass_eq_of_apply_eq φ γ _ _ fun t => ?_
  have key : ∀ b', b' = b → bandTrackOf Q τ b' t = bandTrackOf Q τ b t := by
    rintro b' rfl; rfl
  exact key _ ((bandArcEquiv Q).symm_apply_apply b)

/-- The class of the track of an old coupon. -/
theorem pathClass_couponTrack_old (c : Fin P.graph.coupons) :
    pathClass φ γ (bandCouponTrack Q τ (Fin.castAdd Q.components c)) =
      pathClass φ γ (P.colouring.couponTrack c) *
        pathClass φ γ (Q.homotopy.evalAt (P.graph.couponBase c)) := by
  rw [← pathClass_trans]
  refine pathClass_eq_of_apply_eq φ γ _ _ fun t => ?_
  simp only [bandCouponTrack, Fin.addCases_left]
  rfl

/-- The class of the track of an old arc. -/
theorem pathClass_arcTrack_old (a : P.graph.Arc) :
    pathClass φ γ (bandArcTrack Q τ (bandArc Q (.inl a))) =
      pathClass φ γ (P.colouring.arcTrack a) *
        pathClass φ γ (Q.homotopy.evalAt (P.graph.arcBase a)) := by
  rw [pathClass_bandArcTrack, ← pathClass_trans]
  exact pathClass_eq_of_apply_eq φ γ _ _ fun _ => rfl

/-- The degree of a path that lies over one of the complement of the graph. -/
theorem deg_bandMap {u v : ↥(bandGraph Q).supportᶜ} (q : Path u v) {u' v' : ↥P.graph.supportᶜ}
    (q' : Path u' v') (h : ∀ t, (bandPlace Q (q t) : P.bare.W) = q' t) :
    (mapDegree φ γ (bandMap Q)).deg q = (pathClass φ γ (Q.homotopy.evalAt u'))⁻¹ *
      (mapDegree φ γ P.map).deg q' * pathClass φ γ (Q.homotopy.evalAt v') := by
  rw [mul_assoc, mapDegree_mul_evalAt φ γ Q.homotopy q', inv_mul_cancel_left]
  exact pathClass_eq_of_apply_eq φ γ (q.map (bandMap Q).continuous)
    (q'.map Q.viewed.continuous) fun t => congrArg Q.viewed (Subtype.ext (h t))

variable (hγ : γ x = Path.refl x)

include hγ in
/-- **Old arcs keep their degrees.** -/
theorem trackDegree_old (a : P.graph.Arc) :
    trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q (.inl a)) =
      P.colouring.degree a := by
  obtain ⟨y, p, l, hp, hl, hφ⟩ := P.colouring.degree_eq a
  rw [trackDegree_eq (bandMap Q) _ γ hγ, pathClass_arcTrack_old,
    deg_bandMap Q γ _ (armCurve a) (fun t => bandPlace_arc Q a
      ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [t.2.2], by linarith [t.2.1]⟩, by norm_num,
        by norm_num⟩ _ rfl),
    deg_bandMap Q γ _ (meridianCurve a) (fun t => bandPlace_arc Q a
      (meridianLoop_mem_box _) _ rfl),
    ← hφ, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_trans,
    pathClass_trans, pathClass_symm, pathClass_symm,
    pathClass_eq_deg_of_liesAlong φ γ hp (armCurve a) fun _ => rfl,
    pathClass_eq_deg_of_liesAlong φ γ hl (meridianCurve a) fun _ => rfl]
  group

include hγ in
/-- **Old inputs keep their elements.** -/
theorem trackIn_old (a : P.graph.Arc) :
    trackIn φ (bandMap Q) (bandArcTrack Q τ) (bandCouponTrack Q τ) (bandArc Q (.inl a)).1
        (bandArc Q (.inl a)).2 = P.colouring.inElem a.1 a.2 := by
  obtain ⟨c, i⟩ := a
  obtain ⟨p, hp, hφ⟩ := P.colouring.inElem_eq c i
  have hsz : bandSize Q (Fin.castAdd Q.components c) = P.graph.size c := Fin.append_left _ _ _
  have hm := P.graph.portPlace_mem ⟨c, i⟩
  have hi : (bandGraph Q).arcBase ⟨(bandArc Q (.inl ⟨c, i⟩)).1, (bandArc Q (.inl ⟨c, i⟩)).2⟩ =
      (bandGraph Q).arcBase (bandArc Q (.inl ⟨c, i⟩)) := rfl
  rw [trackIn_eq (bandMap Q) _ _ γ hγ, show pathClass φ γ (bandCouponTrack Q τ
      (bandArc Q (.inl ⟨c, i⟩)).1) = _ from pathClass_couponTrack_old Q τ γ c,
    show pathClass φ γ (bandArcTrack Q τ
      ⟨(bandArc Q (.inl ⟨c, i⟩)).1, (bandArc Q (.inl ⟨c, i⟩)).2⟩) = _ from
      pathClass_arcTrack_old Q τ γ ⟨c, i⟩,
    deg_bandMap Q γ _ (inCurve c i) (fun t => by
      refine bandPlace_coupon Q c
        ⟨⟨by nlinarith [t.2.1, t.2.2, hm.1], by nlinarith [t.2.1, t.2.2, hm.2]⟩,
          ⟨by linarith [t.2.2], by linarith [t.2.1]⟩, by norm_num, by norm_num⟩ _ ?_
      show (bandGraph Q).coupon (Fin.castAdd Q.components c)
        ((1 - (t : ℝ)) / 2 + (t : ℝ) * portPlace (bandSize Q (Fin.castAdd Q.components c)) i
          (1 / 2), (1 - (t : ℝ)) / 2, 1) = _
      rw [hsz]),
    ← hφ, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_symm,
    pathClass_eq_deg_of_liesAlong φ γ hp (inCurve c i) fun _ => rfl]
  group

include hγ in
/-- **Old outputs keep their elements.** -/
theorem trackOut_old (a : P.graph.Arc) :
    trackOut φ (bandMap Q) (bandArcTrack Q τ) (bandCouponTrack Q τ) (bandArc Q (.inl a)).1
        (bandArc Q (.inl a)).2 = P.colouring.outElem a.1 a.2 := by
  obtain ⟨c, j⟩ := a
  obtain ⟨y, p, q, hp, hq, hφ⟩ := P.colouring.outElem_eq c j
  have hsz : bandSize Q (Fin.castAdd Q.components c) = P.graph.size c := Fin.append_left _ _ _
  have hm := P.graph.portPlace_mem ⟨c, j⟩
  refine (trackOut_eq (bandMap Q) _ _ γ hγ _ _
      (a := bandArc Q (.inl (P.graph.perm.symm ⟨c, j⟩)))
      (bandGraph_perm_symm Q (.inl ⟨c, j⟩))).trans ?_
  show pathClass φ γ (bandCouponTrack Q τ (Fin.castAdd Q.components c)) * _ * _ = _
  rw [pathClass_couponTrack_old Q τ γ c, pathClass_arcTrack_old Q τ γ,
    deg_bandMap Q γ _ (outCurve c j) (fun t => by
      refine bandPlace_coupon Q c
        ⟨⟨by nlinarith [t.2.1, t.2.2, hm.1], by nlinarith [t.2.1, t.2.2, hm.2]⟩,
          ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, by norm_num, by norm_num⟩ _ ?_
      show (bandGraph Q).coupon (Fin.castAdd Q.components c)
        ((1 - (t : ℝ)) / 2 + (t : ℝ) * portPlace (bandSize Q (Fin.castAdd Q.components c)) j
          (1 / 2), (1 + (t : ℝ)) / 2, 1) = _
      rw [hsz]),
    deg_bandMap Q γ _ (upCurve (P.graph.perm.symm ⟨c, j⟩)) (fun t => bandPlace_arc Q _
      ⟨⟨by norm_num, by norm_num⟩, ⟨t.2.1, t.2.2⟩, by norm_num, by norm_num⟩ _ rfl),
    ← hφ, pathClass_of_loop φ γ hγ, pathClass_trans, pathClass_trans, pathClass_trans,
    pathClass_symm,
    pathClass_eq_deg_of_liesAlong φ γ hp (outCurve c j) fun _ => rfl,
    pathClass_eq_deg_of_liesAlong φ γ hq (upCurve (P.graph.perm.symm ⟨c, j⟩)) fun _ => rfl]
  simp only [outMiddle]
  group

/-! ### The bands -/

/-- The point below the chosen slot of a component at the first page. -/
def bandLow (c : Fin Q.components) (θ : ℝ) (hθ : |θ| ≤ Real.pi / 2) : lowDomain Q.slots :=
  lowPt (Q.componentSlot c) θ (1 / 8) hθ ⟨by norm_num, by norm_num⟩

/-- The element from the viewer to the track of a band. -/
def trackShift (c : Fin Q.components) : G :=
  lowPotential Q.word 0 Q.slots (sphereDegree Q γ)
      (bandLow Q c 0 (by rw [abs_zero]; positivity)) *
    (pathClass φ γ (τ c))⁻¹

/-- The element from the label at the chosen slot of a component to the shift of its band. -/
def trackTie (c : Fin Q.components) : G :=
  ((Q.topAt (Q.componentSlot c)).1)⁻¹ * trackShift Q τ γ c

/-- A path over low points below the chosen slot. -/
theorem deg_bandLow_path (c : Fin Q.components) {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2)
    {u v : ↥(bandGraph Q).supportᶜ} (q : Path u v)
    (h : ∀ t : I, (q t : sphereBare.W) = spaceSphere (spacePoint Q.slots
      (((Q.componentSlot c : ℕ) : ℂ) + ((-(1 / 8) : ℝ) : ℂ) * Complex.I) ((t : ℝ) * θ))) :
    (mapDegree φ γ (bandMap Q)).deg q =
      (lowPotential Q.word 0 Q.slots (sphereDegree Q γ)
          (bandLow Q c 0 (by rw [abs_zero]; positivity)))⁻¹ *
        lowPotential Q.word 0 Q.slots (sphereDegree Q γ) (bandLow Q c θ hθ) := by
  have hs : ∀ t : I, |(t : ℝ) * θ| ≤ Real.pi / 2 := fun t => by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) t.2.2) hθ
  let p : Path (bandLow Q c 0 (by rw [abs_zero]; positivity)) (bandLow Q c θ hθ) :=
    ⟨⟨fun t => bandLow Q c ((t : ℝ) * θ) (hs t), by unfold bandLow lowPt; fun_prop⟩,
      by simp [bandLow, lowPt], by simp [bandLow, lowPt]⟩
  refine ((mapDegree φ γ (bandMap Q)).deg_eq_of_apply_eq q
    ((p.map (lowMap Q.word 0 Q.slots).continuous).map (freeBand Q).continuous)
    fun t => Subtype.ext (h t)).trans ?_
  exact deg_comap_eq_potential (sphereDegree Q γ) (lowMap Q.word 0 Q.slots) _ p

/-- A path along the lane of a component. -/
theorem deg_bandLane_path (c : Fin Q.components) {θ θ' : ℝ}
    (hy : (1 / 8 : ℝ) ∈ Icc (1 / 20 : ℝ) (1 / 2)) {u v : ↥(bandGraph Q).supportᶜ} (q : Path u v)
    (f : I → ℝ) (hf : Continuous f)
    (hf₀ : f 0 = θ) (hf₁ : f 1 = θ')
    (h : ∀ t : I, (q t : sphereBare.W) = spaceSphere (spacePoint Q.slots
      (drawnPoint Q.word (Q.componentSlot c) (f t) + ((-(1 / 8) : ℝ) : ℂ) * Complex.I) (f t))) :
    (mapDegree φ γ (bandMap Q)).deg q =
      (lanePotential Q.word 0 Q.slots (sphereDegree Q γ) (Q.componentSlot c)
          (lanePt θ (1 / 8) hy))⁻¹ *
        lanePotential Q.word 0 Q.slots (sphereDegree Q γ) (Q.componentSlot c)
          (lanePt θ' (1 / 8) hy) := by
  let p : Path (lanePt θ (1 / 8) hy) (lanePt θ' (1 / 8) hy) :=
    ⟨⟨fun t => lanePt (f t) (1 / 8) hy, by unfold lanePt; fun_prop⟩,
      by simp [hf₀], by simp [hf₁]⟩
  refine ((mapDegree φ γ (bandMap Q)).deg_eq_of_apply_eq q
    ((p.map (laneMap Q.word 0 Q.slots (Q.componentSlot c)).continuous).map
      (freeBand Q).continuous) fun t => Subtype.ext (h t)).trans ?_
  exact deg_comap_eq_potential (sphereDegree Q γ)
    (laneMap Q.word 0 Q.slots (Q.componentSlot c)) _ p

/-- The class of the track of the arc of a band. -/
theorem pathClass_arcTrack_band (c : Fin Q.components) :
    pathClass φ γ (bandArcTrack Q τ (bandArc Q (.inr c))) = (trackShift Q τ γ c)⁻¹ *
      lowPotential Q.word 0 Q.slots (sphereDegree Q γ) (bandLow Q c (Real.pi / 4)
        (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])) := by
  rw [pathClass_bandArcTrack]
  refine (pathClass_trans φ γ (τ c) ((inCurve (Γ := bandGraph Q) _
    (bandArc Q (.inr c)).2).map (bandMap Q).continuous)).trans ?_
  show pathClass φ γ (τ c) * (mapDegree φ γ (bandMap Q)).deg
    (inCurve (Γ := bandGraph Q) (Fin.natAdd P.graph.coupons c) (bandArc Q (.inr c)).2) = _
  rw [deg_bandLow_path Q γ c (θ := Real.pi / 4)
      (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]) _ fun t => ?_]
  · simp only [trackShift, mul_inv_rev, inv_inv, mul_assoc]
  · show (bandGraph Q).coupon (Fin.natAdd P.graph.coupons c) ((1 - (t : ℝ)) / 2 + (t : ℝ) *
      portPlace (bandSize Q (Fin.natAdd P.graph.coupons c)) (0 : ℕ) (1 / 2),
      (1 - (t : ℝ)) / 2, 1) = _
    rw [show bandSize Q (Fin.natAdd P.graph.coupons c) = 1 from Fin.append_right _ _ _,
      bandGraph_coupon_band]
    refine congrArg spaceSphere ?_
    rw [show portPlace 1 (0 : ℕ) (1 / 2) = 1 / 2 by norm_num [portPlace]]
    simp [drawnCoupon]
    ring_nf

include hγ in
/-- **A band leaves its coupon with the element one.** -/
theorem trackIn_band (c : Fin Q.components) :
    trackIn φ (bandMap Q) (bandArcTrack Q τ) (bandCouponTrack Q τ) (bandArc Q (.inr c)).1
        (bandArc Q (.inr c)).2 = 1 := by
  rw [trackIn_eq (bandMap Q) _ _ γ hγ, show pathClass φ γ (bandArcTrack Q τ
      ⟨(bandArc Q (.inr c)).1, (bandArc Q (.inr c)).2⟩) = _ from pathClass_bandArcTrack Q τ γ (.inr c)]
  refine (congrArg (fun g => _ * g⁻¹) (pathClass_trans φ γ (τ c) ((inCurve (Γ := bandGraph Q) _
    (bandArc Q (.inr c)).2).map (bandMap Q).continuous))).trans ?_
  show pathClass φ γ (bandCouponTrack Q τ (Fin.natAdd P.graph.coupons c)) * _ *
    (_ * pathClass φ γ ((inCurve (Γ := bandGraph Q) _ (bandArc Q (.inr c)).2).map
      (bandMap Q).continuous))⁻¹ = 1
  rw [show bandCouponTrack Q τ (Fin.natAdd P.graph.coupons c) = τ c from Fin.addCases_right _]
  show pathClass φ γ (τ c) * (mapDegree φ γ (bandMap Q)).deg _ *
    (pathClass φ γ (τ c) * (mapDegree φ γ (bandMap Q)).deg _)⁻¹ = 1
  exact mul_inv_cancel _

include hγ in
/-- **A band returns with the element one.** -/
theorem trackOut_band (c : Fin Q.components) :
    trackOut φ (bandMap Q) (bandArcTrack Q τ) (bandCouponTrack Q τ) (bandArc Q (.inr c)).1
        (bandArc Q (.inr c)).2 = 1 := by
  have hq : |-(Real.pi / 4)| ≤ Real.pi / 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith [Real.pi_pos]
  have hq' : |Real.pi / 4| ≤ Real.pi / 2 := by
    rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]
  have hy : (1 / 8 : ℝ) ∈ Icc (1 / 20 : ℝ) (1 / 2) := by norm_num
  set per := period Q c
  refine (trackOut_eq (bandMap Q) _ _ γ hγ _ _ (a := bandArc Q (.inr c))
      (bandGraph_perm_symm Q (.inr c))).trans ?_
  rw [pathClass_arcTrack_band Q τ γ c]
  show pathClass φ γ (bandCouponTrack Q τ (Fin.natAdd P.graph.coupons c)) *
    ((mapDegree φ γ (bandMap Q)).deg (outCurve (Γ := bandGraph Q) (Fin.natAdd P.graph.coupons c)
        (bandArc Q (.inr c)).2) *
      (mapDegree φ γ (bandMap Q)).deg (upCurve (Γ := bandGraph Q) (bandArc Q (.inr c)))) * _ = 1
  have e₁ := deg_bandLow_path Q γ c (θ := -(Real.pi / 4)) hq (outCurve (Γ := bandGraph Q)
    (Fin.natAdd P.graph.coupons c) (bandArc Q (.inr c)).2) fun t => by
      show (bandGraph Q).coupon (Fin.natAdd P.graph.coupons c) ((1 - (t : ℝ)) / 2 + (t : ℝ) *
        portPlace (bandSize Q (Fin.natAdd P.graph.coupons c)) (0 : ℕ) (1 / 2),
        (1 + (t : ℝ)) / 2, 1) = _
      rw [show bandSize Q (Fin.natAdd P.graph.coupons c) = 1 from Fin.append_right _ _ _,
        bandGraph_coupon_band]
      refine congrArg spaceSphere ?_
      rw [show portPlace 1 (0 : ℕ) (1 / 2) = 1 / 2 by norm_num [portPlace]]
      simp [drawnCoupon]
      ring_nf
  have e₂ := deg_bandLane_path Q γ c (θ := -(Real.pi / 4) + (per : ℝ) * (2 * Real.pi))
    (θ' := Real.pi / 4) hy (upCurve (Γ := bandGraph Q) (bandArc Q (.inr c)))
    (fun t => drawnAngle per (1 - (t : ℝ))) ((Exact.contDiff_drawnAngle per).continuous.comp
      (by fun_prop))
    (by
      simp only [Icc.coe_zero, sub_zero]
      rw [(Exact.drawnAngle_near_ends per).2 1 (by norm_num)]
      ring)
    (by
      simp only [Icc.coe_one, sub_self]
      rw [(Exact.drawnAngle_near_ends per).1 0 (by norm_num)]
      ring)
    fun t => by
      show (bandGraph Q).arc (bandArc Q (.inr c)) (1 / 2, (t : ℝ), 1) = _
      rw [bandGraph_arc]
      refine congrArg spaceSphere ?_
      simp [drawnArc, bandTurns, per]
      ring_nf
  rw [show bandCouponTrack Q τ (Fin.natAdd P.graph.coupons c) = τ c from Fin.addCases_right _,
    e₁, e₂]
  have h0 := lowPotential_mul_inv_lanePotential Q.word 0 Q.slots (sphereDegree Q γ)
    (sphereDegree_shift Q γ) (Q.componentSlot c) (Q.componentSlot c) 0 rfl hq' hy
  have h1 := lowPotential_mul_inv_lanePotential Q.word 0 Q.slots (sphereDegree Q γ)
    (sphereDegree_shift Q γ) (Q.componentSlot c) (Q.componentSlot c) per (pow_period Q c) hq hy
  rw [laneJoint_period_eq Q γ hγ c, ← h0] at h1
  simp only [Nat.cast_zero, zero_mul, add_zero] at h1
  simp only [trackShift, bandLow]
  refine (show ∀ p a b e f g : G, b * e⁻¹ = g * f⁻¹ →
      p * (a⁻¹ * b * (e⁻¹ * f)) * ((a * p⁻¹)⁻¹ * g)⁻¹ = 1 from
    fun p a b e f g h => by
      rw [show a⁻¹ * b * (e⁻¹ * f) = a⁻¹ * (b * e⁻¹) * f by group, h]
      group) _ _ _ _ _ _ ?_
  exact h1

include hγ in
/-- **The degree of a band**: that of its component, read along the tie of its track. -/
theorem trackDegree_band (c : Fin Q.components) :
    trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q (.inr c)) =
      (trackTie Q τ γ c)⁻¹ * Q.linkDegree c * trackTie Q τ γ c := by
  have hpi := Real.pi_pos
  have hq' : |Real.pi / 4| ≤ Real.pi / 2 := by
    rw [abs_of_pos (by positivity)]; linarith
  have hy : (1 / 8 : ℝ) ∈ Icc (1 / 20 : ℝ) (1 / 2) := by norm_num
  have hy' : (1 / 8 : ℝ) ∈ Icc (1 / 20 : ℝ) (1 / 4) := by norm_num
  set per := period Q c
  set θm := drawnAngle per (1 / 2)
  set i := Q.componentSlot c
  set L := fun θ => lanePotential Q.word 0 Q.slots (sphereDegree Q γ) i (lanePt θ (1 / 8) hy)
  have hper : (1 : ℝ) ≤ per := by exact_mod_cast period_pos Q c
  have hθm : Real.pi / 2 ≤ θm ∧ θm < drawnAngle per 1 := by
    refine ⟨?_, Exact.strictMono_drawnAngle (period_pos Q c) (by norm_num)⟩
    have := mul_nonneg (mul_nonneg Real.two_pi_pos.le (show (0 : ℝ) ≤ per - 1 by linarith))
      (Real.smoothTransition.nonneg (3 * (1 / 2 : ℝ) - 1))
    simp only [θm, drawnAngle]
    linarith
  set Θ := Icc (Real.pi / 2) θm
  have hmem : ∀ θ ∈ Θ, ∀ s : ℝ, spaceSphere (spacePoint Q.slots
      (drawnPoint Q.word i θ + ((1 / 8 : ℝ) : ℂ) * ringOffset s) θ) ∈
        (bandGraph Q).supportᶜ := fun θ hθ s => by
    have hn : ‖((1 / 8 : ℝ) : ℂ) * ringOffset s‖ = 1 / 8 := by
      rw [norm_mul, Complex.norm_real, norm_ringOffset, mul_one]; norm_num
    have h := spaceSphere_beside_notMem (bandLayout Q) (bandArc Q (.inr c)) (θ := θ) ?_
      (o := ((1 / 8 : ℝ) : ℂ) * ringOffset s)
      (fun e => by rw [e, norm_zero] at hn; norm_num at hn) (by rw [hn]; norm_num)
    · rw [bandLayout_slot] at h
      exact h
    · rw [bandLayout_turns]
      exact ⟨by linarith [hθ.1], lt_of_le_of_lt hθ.2 hθm.2⟩
  have : ContractibleSpace Θ := (convex_Icc _ _).contractibleSpace ⟨θm, hθm.1, le_rfl⟩
  let f : C(Θ, ↥(bandGraph Q).supportᶜ) := (freeBand Q).comp
    ((laneMap Q.word 0 Q.slots i).comp ⟨fun v => lanePt v.1 (1 / 8) hy, by
      unfold lanePt; fun_prop⟩)
  let F : C(Θ × I, ↥(bandGraph Q).supportᶜ) := ⟨fun v => ⟨_, hmem v.1.1 v.1.2 (v.2 : ℝ)⟩,
    Continuous.subtype_mk (contMDiff_spaceSphere.continuous.comp
      (((contDiff_cyl ((contDiff_pagePos Q.slots).comp contDiff_fst)
        contDiff_snd).continuous.comp (f := fun v : Θ × I => (drawnPoint Q.word i v.1.1 +
          ((1 / 8 : ℝ) : ℂ) * ringOffset (v.2 : ℝ), v.1.1)) (by
        have := (Exact.contDiff_drawnPoint Q.word i).continuous
        unfold ringOffset
        fun_prop)))) _⟩
  let ℓ : ∀ v : Θ, Path (f v) (f v) := fun v =>
    ⟨⟨fun s => F (v, s), by fun_prop⟩,
      Subtype.ext (congrArg (fun p => spaceSphere (spacePoint Q.slots p v.1))
        (by simp [laneMap, lanePt, ringOffset])),
      Subtype.ext (congrArg (fun p => spaceSphere (spacePoint Q.slots p v.1))
        (by simp [laneMap, lanePt, ringOffset, Real.sin_two_pi, Real.cos_two_pi]))⟩
  let v₀ : Θ := ⟨Real.pi / 2, le_rfl, hθm.1⟩
  let v₁ : Θ := ⟨θm, hθm.1, le_rfl⟩
  have hpot : ∀ v : Θ, potential (mapDegree φ γ (bandMap Q)) f v₀ v =
      (L v₀.1)⁻¹ * L v.1 := fun v =>
    deg_eq_potential (sphereDegree Q γ) (laneMap Q.word 0 Q.slots i) _
      ((((PathConnectedSpace.somePath v₀ v).map (f := fun v : Θ => lanePt v.1 (1 / 8) hy)
        (by unfold lanePt; fun_prop))).map (laneMap Q.word 0 Q.slots i).continuous)
      ((PathConnectedSpace.somePath v₀ v).map (f := fun v : Θ => lanePt v.1 (1 / 8) hy)
        (by unfold lanePt; fun_prop)) fun _ => rfl
  have key := conj_potential_eq (mapDegree φ γ (bandMap Q)) f v₀ F ℓ (fun v t => rfl) v₀ v₁
  rw [hpot, hpot, inv_mul_cancel, one_mul, inv_one, mul_one] at key
  have hclear : ∀ θ ∈ ({Real.pi / 2} : Set ℝ), IsClearAt Q.word 0 Q.slots i θ := fun θ hθ =>
    isClearAt_of_cos_nonpos Q i (by rw [mem_singleton_iff.1 hθ, Real.cos_pi_div_two])
  have hR := ringValue_eq Q.word 0 Q.slots (sphereDegree Q γ)
    (convex_singleton (Real.pi / 2)) hclear (θ := Real.pi / 2) (θ' := Real.pi / 2)
    (y := 1 / 20) (y' := 1 / 8) rfl rfl ⟨le_rfl, by norm_num⟩ hy'
  have hR0 := ringValue_slot Q γ hγ i
  have hzero : Real.pi / 2 + ((0 : ℕ) : ℝ) * (2 * Real.pi) = Real.pi / 2 := by simp
  have hcast : ∀ (θ θ' : ℝ) (h : IsClearAt Q.word 0 Q.slots i θ)
      (h' : IsClearAt Q.word 0 Q.slots i θ') (_ : θ = θ'),
      ringValue Q.word 0 Q.slots (sphereDegree Q γ) h (y := 1 / 20) ⟨le_rfl, by norm_num⟩ =
        ringValue Q.word 0 Q.slots (sphereDegree Q γ) h' (y := 1 / 20) ⟨le_rfl, by norm_num⟩ := by
    rintro θ _ h h' rfl; rfl
  rw [hcast _ _ _ (hclear _ rfl) hzero, hR] at hR0
  have hℓ : (sphereDegree Q γ).deg (ringPath Q.word 0 Q.slots (hclear _ rfl) hy') =
      (mapDegree φ γ (bandMap Q)).deg (ℓ v₀) :=
    (mapDegree φ γ (bandMap Q)).deg_eq_of_apply_eq _ _ fun _ => rfl
  rw [ringValue, hℓ] at hR0
  change L (Real.pi / 2) * _ * (L (Real.pi / 2))⁻¹ = _ at hR0
  have hlab : (Q.topAt i).2 = Sum.inr c := by
    obtain ⟨t, ht⟩ := Q.componentSlot_label c
    rw [List.getElem?_eq_getElem (by rw [Q.length_eq]; exact Fin.isLt _)] at ht
    exact congrArg Prod.snd (Option.some_injective _ ht)
  rw [strandDegree, hlab, Sum.elim_inr, key] at hR0
  have hj := lowPotential_mul_inv_lanePotential Q.word 0 Q.slots (sphereDegree Q γ)
    (sphereDegree_shift Q γ) i i 0 rfl hq' hy
  simp only [Nat.cast_zero, zero_mul, add_zero] at hj
  rw [trackDegree_eq (bandMap Q) _ γ hγ, pathClass_arcTrack_band Q τ γ c,
    deg_bandLane_path Q γ c (θ := Real.pi / 4) (θ' := θm) hy
      (armCurve (Γ := bandGraph Q) (bandArc Q (.inr c)))
      (fun t => drawnAngle per ((t : ℝ) / 2)) ((Exact.contDiff_drawnAngle per).continuous.comp
        (by fun_prop))
      (by simp [(Exact.drawnAngle_near_ends per).1 0 (by norm_num)]) (by simp [θm]) (fun t => ?_),
    show (mapDegree φ γ (bandMap Q)).deg (meridianCurve (Γ := bandGraph Q) (bandArc Q (.inr c))) =
      (mapDegree φ γ (bandMap Q)).deg (ℓ v₁) from
      (mapDegree φ γ (bandMap Q)).deg_eq_of_apply_eq _ _ fun t => Subtype.ext (by
        show (bandGraph Q).arc (bandArc Q (.inr c)) (meridianLoop (t : ℝ)) = _
        rw [bandGraph_arc]
        refine congrArg spaceSphere ?_
        simp [drawnArc, meridianLoop, ringOffset, bandTurns, v₁, θm, per, i]
        ring_nf)]
  · simp only [trackTie, bandLow]
    change lowPotential _ _ _ _ _ * (L (Real.pi / 4))⁻¹ = _ at hj
    set J := laneJoint Q.word 0 Q.slots (sphereDegree Q γ) i 0
    refine (show ∀ s b a m M t d : G, a * (L (Real.pi / 2) * ((L (Real.pi / 2))⁻¹ * m * M *
        ((L (Real.pi / 2))⁻¹ * m)⁻¹) * (L (Real.pi / 2))⁻¹) * a⁻¹ = t * d * t⁻¹ →
        a = b * (L (Real.pi / 4))⁻¹ →
        s⁻¹ * b * ((L (Real.pi / 4))⁻¹ * m * M * ((L (Real.pi / 4))⁻¹ * m)⁻¹) * (s⁻¹ * b)⁻¹ =
          (t⁻¹ * s)⁻¹ * d * (t⁻¹ * s) from fun s b a m M t d h ha => ?_)
      _ _ _ _ _ _ _ ?_ hj.symm
    · subst ha
      calc _ = s⁻¹ * (t * d * t⁻¹) * s := by rw [← h]; group
        _ = _ := by group
    · rw [hR0]
      group
      rfl
  · show (bandGraph Q).arc (bandArc Q (.inr c)) (1 / 2, 1 - (t : ℝ) / 2, 1) = _
    rw [bandGraph_arc]
    refine congrArg spaceSphere ?_
    simp [drawnArc, bandTurns, per]
    ring_nf

end ShortProofs.SurgeryHQFT

end

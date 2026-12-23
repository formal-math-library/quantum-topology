import Canon.CobordismLow.Framed.TwoCell
import Canon.CobordismLow.Framed.TwoBordism.Sanity
import Canon.Lemmas.CobordismLow.CircleTwistComposite
import Canon.Lemmas.CobordismLow.DiskFraming
import Canon.Lemmas.CobordismLow.Padding
import Canon.Models.CobordismLow.FramedCap
import Canon.Models.CobordismLow.FramedTorus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.CategoryTheory.Iso

/-!
# Tests of 2-cells and their vertical composition

On the framed circle, the classes of the cells that turn the frame `n` times are pairwise
different, compose by adding `n` and are invertible, while a cell that turns forth and back is the
identity although it is not the cylinder, and the torus has no inverse. A disk carries at most one
cell, for which isotopies of framings are needed besides diffeomorphisms. Bordisms of different
lengths have morphisms between them.
-/

noncomputable section

open CategoryTheory Set
open scoped ContDiff Real

namespace CobordismLow.TwoCellSanity

open TwistedCylinder

/-- The class of the cell of the circle that turns `n` times. -/
def twistCell (n : ℤ) : circle ⟶ circle :=
  FramedTwoCell.mk (fullTwist n)

/-- No turn is the identity. -/
theorem twistCell_zero : twistCell 0 = 𝟙 circle :=
  congrArg FramedTwoCell.mk fullTwist_zero

/-- Turns add under vertical composition. -/
theorem twistCell_comp (m n : ℤ) : twistCell m ≫ twistCell n = twistCell (m + n) := by
  obtain ⟨U, hU, hU'⟩ := exists_isVertComp_fullTwist m n
  exact (FramedTwoCell.vcomp_mk hU).trans (FramedTwoCell.mk_eq_mk_iff.2 hU')

/-- A turn is not the identity, although its surface is the cylinder. -/
theorem twistCell_one_ne_id : twistCell 1 ≠ 𝟙 circle :=
  fun h ↦ not_isEquivalent_fullTwist one_ne_zero (FramedTwoCell.mk_eq_mk_iff.1 h)

/-- Some class of cells of the circle is not that of the cylinder. -/
theorem mk_twist_ne_mk_id :
    FramedTwoCell.mk (fullTwist 1) ≠ FramedTwoCell.mk (FramedTwoBordism.id circle) :=
  twistCell_one_ne_id

/-- The category of bordisms from the empty manifold to itself has a nontrivial endomorphism. -/
theorem exists_hom_ne_id : ∃ f : circle ⟶ circle, f ≠ 𝟙 circle :=
  ⟨twistCell 1, twistCell_one_ne_id⟩

/-- The category has morphisms without inverse: the torus over the empty bordism. -/
theorem exists_hom_not_isIso :
    ∃ f : FramedBordism.id FramedPoints.empty ⟶ FramedBordism.id FramedPoints.empty,
      ¬ IsIso f :=
  ⟨FramedTwoCell.mk FramedTorus.cell, fun h ↦
    let ⟨g, hg, _⟩ := h.out
    FramedTorus.vcomp_ne_id g hg⟩

/-- The upper factor of a composite counts: the cylinder followed by a turn is the turn. -/
theorem vcomp_id_twist :
    (FramedTwoCell.mk (FramedTwoBordism.id circle)).vcomp (FramedTwoCell.mk (fullTwist 1)) =
      FramedTwoCell.mk (fullTwist 1) :=
  Category.id_comp (twistCell 1)

/-- The class of a composite does not depend on the chosen representatives or composite. -/
theorem vcomp_independent {X Y : FramedPoints} {M N P : FramedBordism X Y}
    {S S' : FramedTwoBordism M N} {T T' : FramedTwoBordism N P} {U : FramedTwoBordism M P}
    (hS : S.IsEquivalent S') (hT : T.IsEquivalent T') (hU : S'.IsVertComp T' U) :
    (FramedTwoCell.mk S).vcomp (FramedTwoCell.mk T) = FramedTwoCell.mk U := by
  rw [FramedTwoCell.mk_eq_mk_iff.2 hS, FramedTwoCell.mk_eq_mk_iff.2 hT,
    FramedTwoCell.vcomp_mk hU]

/-- One turn and two turns compose to three. -/
theorem vcomp_twist :
    (FramedTwoCell.mk (fullTwist 1)).vcomp (FramedTwoCell.mk (fullTwist 2)) =
      FramedTwoCell.mk (fullTwist 3) :=
  (twistCell_comp 1 2).trans (congrArg twistCell (by norm_num))

/-- Cells with different numbers of turns are different, so there are infinitely many. -/
theorem twistCell_injective : Function.Injective twistCell := fun m n h ↦ by
  have h' : twistCell (m + -n) = 𝟙 circle := by
    rw [← twistCell_comp, h, twistCell_comp, add_neg_cancel, twistCell_zero]
  by_contra hmn
  exact not_isEquivalent_fullTwist (show m + -n ≠ 0 by omega) (FramedTwoCell.mk_eq_mk_iff.1 h')

/-- A turn followed by another is neither the identity nor one of the two factors. -/
theorem twistCell_one_comp_one : twistCell 1 ≫ twistCell 1 ≠ 𝟙 circle ∧
    twistCell 1 ≫ twistCell 1 ≠ twistCell 1 := by
  rw [twistCell_comp, ← twistCell_zero]
  exact ⟨fun h ↦ absurd (twistCell_injective h) (by norm_num),
    fun h ↦ absurd (twistCell_injective h) (by norm_num)⟩

/-- Turning back inverts a turn. -/
theorem isIso_twistCell (n : ℤ) : IsIso (twistCell n) :=
  ⟨twistCell (-n), by rw [twistCell_comp, add_neg_cancel, twistCell_zero],
    by rw [twistCell_comp, neg_add_cancel, twistCell_zero]⟩

/-- A cell whose frame turns forth and back differs from the cylinder and has its class. -/
theorem exists_ne_id_mk_eq : ∃ S : FramedTwoBordism circle circle,
    S ≠ FramedTwoBordism.id circle ∧ FramedTwoCell.mk S = 𝟙 circle := by
  set θ : ℝ → ℝ := fun s ↦
    π * (Real.smoothTransition s - Real.smoothTransition (s - 2))
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul (Real.smoothTransition.contDiff.sub
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  have hlow : ∀ s < (0 : ℝ), θ s = 0 := fun s hs ↦ by
    simp [θ, Real.smoothTransition.zero_of_nonpos hs.le,
      Real.smoothTransition.zero_of_nonpos (show s - 2 ≤ 0 by linarith)]
  have hhigh : ∀ s, (3 : ℝ) < s → θ s = (0 : ℤ) * (2 * π) := fun s hs ↦ by
    simp [θ, Real.smoothTransition.one_of_one_le (show 1 ≤ s by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ s - 2 by linarith)]
  refine ⟨twist θ hθ hlow hhigh, fun h ↦ ?_, ?_⟩
  · have h' : (turned θ hθ).frame (line 1) 0 = straight.frame (line 1) 0 :=
      congrArg (fun S : FramedTwoBordism circle circle ↦ S.toSurface.frame (line 1) 0) h
    have h'' := congrArg (tangentCoord (line 1)) h'
    simp only [straight, turned, indicator_of_mem (line_mem 1),
      tangentCoord_turnedFrame_zero (line_mem 1)] at h''
    norm_num [θ, line, Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num),
      Complex.exp_pi_mul_I] at h''
  · exact FramedTwoCell.mk_eq_mk_iff.2 (fullTwist_zero ▸
      isEquivalent_twist hθ (contDiff_turns 0) hlow hhigh
        (fun _ h ↦ turns_of_le_zero (n := 0) h.le) fun _ h ↦ turns_of_one_le (n := 0) h.le)

/-- Morphisms join bordisms of different lengths: the sheet of length one has one to the identity,
whose length is zero. -/
theorem nonempty_hom_of_lengths (X : FramedPoints) :
    Nonempty (FramedBordism.cylinder X 1 zero_le_one ⟶ FramedBordism.id X) :=
  ⟨FramedTwoCell.mk (FramedTwoBordism.shape _ _ rfl)⟩

section Disk

open FramedSurface Fixtures Topology Real

/-- There is at most one 2-cell on a disk: two 2-bordisms between bordisms from the positive point
to itself whose surface is the plane over the point have one class, whatever their framings. This
needs the isotopies of framings and the simple connectedness of the disk. -/
theorem mk_eq_mk_of_disk {M N : FramedBordism FramedPoints.positive FramedPoints.positive}
    (S T : FramedTwoBordism M N)
    (hS : S.toSurface.carrier = FramedPoints.positive.sheet.carrier)
    (hT : T.toSurface.carrier = FramedPoints.positive.sheet.carrier) :
    FramedTwoCell.mk S = FramedTwoCell.mk T := by
  have hc : S.toSurface.carrier = T.toSurface.carrier := hS.trans hT.symm
  set e : ℝ × ℝ → SurfaceSpace := fun x ↦ (x.1, (x.2, 0))
  have he : Continuous e := by fun_prop
  have hmem : ∀ x, e x ∈ S.toSurface.carrier := fun x ↦ by
    rw [hS]; exact TwoBordismSanity.mem_positiveSheet.2 rfl
  have hproj : ∀ q ∈ S.toSurface.carrier, e (heightTime q) = q := fun q hq ↦ by
    rw [hS] at hq
    exact Prod.ext rfl (Prod.ext rfl (TwoBordismSanity.mem_positiveSheet.1 hq).symm)
  obtain ⟨a₁, ha₁⟩ := S.exists_bottom
  obtain ⟨a₂, ha₂⟩ := T.exists_bottom
  obtain ⟨b₁, hb₁⟩ := S.exists_top
  obtain ⟨b₂, hb₂⟩ := T.exists_top
  obtain ⟨d₁, -, hd₁⟩ := S.exists_left
  obtain ⟨d₂, -, hd₂⟩ := T.exists_left
  obtain ⟨R₁, hR₁⟩ := S.exists_right
  obtain ⟨R₂, hR₂⟩ := T.exists_right
  set a := min a₁ a₂ - 1 with ha
  set b := max (max b₁ b₂) a + 1 with hb
  set c := min d₁ d₂ - 1 with hcdef
  set R := max (max R₁ R₂) c + 1 with hR
  have hab : a < b := by linarith [le_max_right (max b₁ b₂) a]
  have hout : ∀ x : ℝ × ℝ, x ∉ Icc a b ×ˢ Icc c R →
      S.toSurface.frame (e x) = T.toSurface.frame (e x) := fun x hx ↦ by
    rw [mem_prod, mem_Icc, mem_Icc, not_and_or, not_and_or, not_and_or] at hx
    rcases hx with (h | h) | (h | h) <;> rw [not_le] at h
    · exact ((ha₁ (e x) (show x.1 < a₁ by linarith [min_le_left a₁ a₂])).2).trans
        ((ha₂ (e x) (show x.1 < a₂ by linarith [min_le_right a₁ a₂])).2).symm
    · exact ((hb₁ (e x) (show b₁ < x.1 by
        linarith [le_max_left (max b₁ b₂) a, le_max_left b₁ b₂])).2).trans
        ((hb₂ (e x) (show b₂ < x.1 by
          linarith [le_max_left (max b₁ b₂) a, le_max_right b₁ b₂])).2).symm
    · exact ((hd₁ (e x) (show x.2 < d₁ by linarith [min_le_left d₁ d₂])).2).trans
        ((hd₂ (e x) (show x.2 < d₂ by linarith [min_le_right d₁ d₂])).2).symm
    · exact ((hR₁ (e x) (show R₁ < x.2 by
        linarith [le_max_left (max R₁ R₂) c, le_max_left R₁ R₂])).2).trans
        ((hR₂ (e x) (show R₂ < x.2 by
          linarith [le_max_left (max R₁ R₂) c, le_max_right R₁ R₂])).2).symm
  exact FramedTwoCell.mk_eq_mk_iff.2
    (isEquivalent_of_globalChart hc he continuous_heightTime.continuousOn hmem hproj hab hout)

/-- There is at most one 2-cell on the disk that bounds the circle with one turn: two births of
this circle with the same points have one class, whatever their framings. -/
theorem mk_eq_mk_of_birth (S : FramedTwoBordism (FramedBordism.id FramedPoints.empty) FramedCap.rim)
    (hS : S.toSurface.carrier = FramedCap.diskSet) :
    FramedTwoCell.mk S = FramedTwoCell.mk FramedCap.cell := by
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨b', hb'⟩ := FramedCap.cell.exists_top
  set R := |max b b'| + 1 with hR
  let e : ℝ × ℝ → SurfaceSpace := fun x ↦ FramedCap.param ![x.1, x.2]
  have hv : Continuous fun x : ℝ × ℝ ↦ ![x.1, x.2] :=
    continuous_pi fun i ↦ by fin_cases i <;> simp <;> fun_prop
  refine FramedTwoCell.mk_eq_mk_iff.2 (isEquivalent_of_globalChart hS (e := e)
    (x' := fun q ↦ (FramedCap.coord q 0, FramedCap.coord q 1))
    (FramedCap.contDiff_param.continuous.comp hv)
    (((continuous_apply 0).comp FramedCap.contDiff_coord.continuous).prodMk
      ((continuous_apply 1).comp FramedCap.contDiff_coord.continuous)).continuousOn
    (fun x ↦ hS ▸ mem_range_self _) (fun q hq ↦ ?_) (show -R < R by
      linarith [abs_nonneg (max b b')]) (c := -R) (R := R) fun x hx ↦ ?_)
  · obtain ⟨x, rfl⟩ := hS ▸ hq
    show FramedCap.param _ = _
    rw [FramedCap.coord_param]
    exact congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
  · have hR0 : (1 : ℝ) ≤ R := by linarith [abs_nonneg (max b b')]
    have hbig : R ≤ (e x).1 := by
      show R ≤ x.1 ^ 2 + x.2 ^ 2
      rw [mem_prod, mem_Icc, mem_Icc] at hx
      by_contra hlt
      have h1 : |x.1| ≤ R := by nlinarith [sq_abs x.1, sq_nonneg x.2, abs_nonneg x.1]
      have h2 : |x.2| ≤ R := by nlinarith [sq_abs x.2, sq_nonneg x.1, abs_nonneg x.2]
      exact hx ⟨abs_le.1 h1, abs_le.1 h2⟩
    have hb₁ : b < (e x).1 := by linarith [le_abs_self (max b b'), le_max_left b b']
    have hb₂ : b' < (e x).1 := by linarith [le_abs_self (max b b'), le_max_right b b']
    exact ((hb (e x) hb₁).2).trans ((hb' (e x) hb₂).2).symm

/-- The isotopy of framings cannot be left out: on a plane, the framing turned in a square and the
straight one have one class, but no diffeomorphism fixed outside a compact part carries one
exactly to the other, as the image of a vertical line would be too short. -/
theorem exists_mk_eq_no_exact :
    ∃ (X Y : FramedPoints) (M N : FramedBordism X Y) (S T : FramedTwoBordism M N),
      FramedTwoCell.mk S = FramedTwoCell.mk T ∧
      ¬ ∃ K, IsCompact K ∧ ∃ f g, S.toSurface.IsFramedDiffeo K T.toSurface f g ∧
        ∀ p ∈ T.toSurface.carrier, S.toSurface.pushFrame f g p = T.toSurface.frame p := by
  refine ⟨_, _, _, _, TwoBordismSanity.loopCell π,
    FramedTwoBordism.id (TwoBordismSanity.bandBordism 0),
    FramedTwoCell.mk_eq_mk_iff.2 (TwoBordismSanity.loopCell_isEquivalent π), ?_⟩
  rintro ⟨K, hK, f, g, ⟨⟨hm, -, ⟨hinv, -⟩⟩, ⟨hf, -⟩, ⟨hfix, -⟩, -⟩, hpush⟩
  set S := (TwoBordismSanity.loopCell π).toSurface with hSdef
  set θ : ℝ → ℝ := fun t ↦ loopAngle π (2, t) with hθ
  set γ : ℝ → SurfaceSpace := fun t ↦ (2, (t, 0)) with hγdef
  have hSe : S = turnedPlane _ (contDiff_loopAngle π) :=
    TwoBordismSanity.loopCell_toSurface π
  have hmem : ∀ t, γ t ∈ S.carrier := fun t ↦ by rw [hSe]; exact mem_turnedPlane.2 rfl
  have hder : ∀ t, HasDerivAt (fun t ↦ (f (γ t)).2.1) (cos (θ t)) t := fun t ↦ by
    have hd : HasFDerivWithinAt f (fderivWithin ℝ f S.carrier (γ t)) S.carrier (γ t) :=
      ((hf _ (hmem t)).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hγ : HasDerivAt γ ((0 : ℝ), ((1 : ℝ), (0 : Ambient))) t :=
      (hasDerivAt_const t (2 : ℝ)).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))
    have hcomp := hd.comp_hasDerivAt t hγ (.of_forall hmem)
    set L := fderivWithin ℝ f S.carrier (γ t) with hL
    have hF : ∀ i, L (S.frame (γ t) i) =
        (FramedTwoBordism.id (TwoBordismSanity.bandBordism 0)).toSurface.frame (f (γ t)) i :=
      fun i ↦ by
        have := congrFun (hpush _ (hm (hmem t))) i
        rwa [pushFrame, hinv (hmem t)] at this
    have h0 : (f (γ t)).2.2 = 0 := by
      have := hm (hmem t)
      rw [TwoBordismSanity.id_toSurface, TwoBordismSanity.bandBordism_toSurface] at this
      exact mem_turnedPlane.1 this
    have hv : ((0 : ℝ), ((1 : ℝ), (0 : Ambient))) =
        sin (θ t) • S.frame (γ t) 0 + cos (θ t) • S.frame (γ t) 1 := by
      rw [hSe, frame_turnedPlane_zero rfl, frame_turnedPlane_one rfl]
      simp [θ, γ]
      constructor
      · ring
      · linear_combination -(sin_sq_add_cos_sq (loopAngle π (2, t)))
    rw [hv, map_add, map_smul, map_smul, hF, hF, TwoBordismSanity.id_toSurface,
      TwoBordismSanity.bandBordism_toSurface, frame_turnedPlane_zero h0,
      frame_turnedPlane_one h0] at hcomp
    have := ((ContinuousLinearMap.fst ℝ ℝ Ambient).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))).hasFDerivAt.comp_hasDerivAt t hcomp
    exact this.congr_deriv (by simp)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set R := max r 3 + 1 with hR
  have hout : ∀ t, R ≤ |t| → (f (γ t)).2.1 = t := fun t ht ↦ by
    rw [hfix (γ t) (hmem t) fun h ↦ ?_]
    have := hr h
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff] at this
    simp [γ, heightTime] at this
    linarith [le_max_left r 3]
  set G : ℝ → ℝ := fun t ↦ t - (f (γ t)).2.1 with hG
  have hGd : ∀ t, HasDerivAt G (1 - cos (θ t)) t := fun t ↦ (hasDerivAt_id t).sub (hder t)
  have hmono : Monotone G := monotone_of_hasDerivAt_nonneg hGd fun t ↦ by
    have := cos_le_one (θ t); simp only [Pi.zero_apply]; linarith
  have hR0 : (3 : ℝ) < R := by linarith [le_max_right r 3]
  have hzero : ∀ t ∈ Icc (-R) R, G t = 0 := fun t ht ↦ by
    refine le_antisymm ?_ ?_
    · refine (hmono ht.2).trans_eq ?_
      simp [G, hout R (le_abs_self R)]
    · refine (Eq.le ?_).trans (hmono ht.1)
      simp [G, hout (-R) (by rw [abs_neg]; exact le_abs_self R)]
  have h2 : HasDerivAt G 0 2 := (hasDerivAt_const (2 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) hzero)
  have := h2.unique (hGd 2)
  norm_num [θ, loopAngle, bump_two] at this

end Disk

end CobordismLow.TwoCellSanity

end

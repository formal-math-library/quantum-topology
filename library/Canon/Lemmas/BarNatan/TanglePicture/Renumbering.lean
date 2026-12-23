/-
Records of one tangle diagram draw isotopic pictures.
-/
import Canon.Lemmas.BarNatan.ArcPicture.CollaredIsotopy
import Canon.Lemmas.BarNatan.ArcPicture.Turned
import Canon.Lemmas.BarNatan.TanglePicture.Drawing

/-!
# Records of one tangle diagram draw isotopic pictures

Two records of one tangle diagram differ by the numbering of the crossings, of the darts, of the
closed curves and of the regions.  Two drawings of the diagram then differ by a homeomorphism of
the disc that is a similarity on the small discs around the crossings.

## Main results

* `BarNatan.TangleDiagram.Drawing.isotopic_of_iso`
-/

open Set Metric Filter Topology Jordan
open scoped Real

noncomputable section

namespace BarNatan

theorem coe_quarter (r : Fin 4) : (quarter r : ℂ) = (-Complex.I) ^ (r : ℕ) := by
  have h : (Circle.exp (-(π / 2)) : ℂ) = -Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  rw [← h, ← Circle.coe_pow, ← Circle.exp_nsmul, quarter, nsmul_eq_mul]
  congr 2
  ring

/-- A quarter turn exchanges the two diagonals. -/
theorem quarter_mul_re_eq_iff (r : Fin 4) (b : Bool) (w : ℂ) :
    ((quarter r * w : ℂ).re = if b then -(quarter r * w : ℂ).im else (quarter r * w : ℂ).im) ↔
      w.re = if (b != decide (r = 1 ∨ r = 3)) then -w.im else w.im := by
  rw [coe_quarter]
  fin_cases r <;> cases b <;> simp [pow_succ] <;> grind

namespace TangleDiagram.Drawing

variable {k : ℕ} {T T' : TangleDiagram k} {P : T.Drawing} {P' : T'.Drawing}

/-- Two drawings of one tangle diagram, with its parts numbered in two ways, are isotopic.  The
isotopy turns the discs around the crossings and carries the closed curves to those with the
corresponding numbers, which have the corresponding regions inside them. -/
theorem exists_isIsotopic {L : Fin T.arcs.loops → Set ℂ} {R : Fin T.regions → Set ℂ}
    (h : P.IsNumbering T.outside L R) {L' : Fin T'.arcs.loops → Set ℂ} {R' : Fin T'.regions → Set ℂ}
    (h' : P'.IsNumbering T'.outside L' R') {e : T.Crossing ≃ T'.Crossing} {r : T.Crossing → Fin 4}
    {eL : Fin T.arcs.loops ≃ Fin T'.arcs.loops} {eR : Fin T.regions ≃ Fin T'.regions}
    (hpair : ∀ x, T'.arcs.pair (relabel e r x) = relabel e r (T.arcs.pair x))
    (hover : ∀ c, T'.oddOver (e c) = (T.oddOver c != decide (r c = 1 ∨ r c = 3)))
    (hregion : ∀ x, T'.region (relabel e r x) = eR (T.region x))
    (hbase : T'.base none = eR (T.base none)) (hsides : ∀ l, T'.sides (eL l) = (T.sides l).map eR) :
    ∃ g, P.picture.IsIsotopic P'.picture g ∧
      (∀ c w, ‖w‖ ≤ 1 → g (P.coord c (quarter (r c) * w)) = P'.coord (e c) w) ∧
        (∀ l, g '' L l = L' (eL l)) ∧
          ∀ l n, R' (eR n) ⊆ inside (L' (eL l)) ↔ R n ⊆ inside (L l) := by
  have h1 := ArcPicture.isNumbering_turned P.isCollared e r h (d' := T'.outside) eL eR hpair hregion
    hbase hsides
  obtain ⟨g, δ, hδ, hg, hgc, hga, hgL⟩ :=
    h1.exists_homeomorph h' (ArcPicture.isCollared_turned P.isCollared e r) P'.isCollared
  have hcoord : ∀ c w, ‖w‖ ≤ 1 → g (P.coord c (quarter (r c) * w)) = P'.coord (e c) w :=
    fun c w hw => by
      rw [← ArcPicture.coord_turned P.isCollared e r]
      exact hgc _ _ (by linarith)
  have hnorm : ∀ (c : T.Crossing) (w : ℂ), ‖quarter (r c) * w‖ = ‖w‖ := fun c w => by
    rw [norm_mul, Circle.norm_coe, one_mul]
  have hstrand : ∀ c b, g '' P.strand c b =
      P'.strand (e c) (b != decide (r c = 1 ∨ r c = 3)) := fun c b => by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨w, rfl⟩ : ∃ w', quarter (r c) * w' = w :=
        ⟨(quarter (r c))⁻¹ * w, mul_inv_cancel_left₀ (Circle.coe_ne_zero _) w⟩
      have h1 : ‖w‖ ≤ 1 := (hnorm c w).symm.trans_le hw.1
      exact ⟨w, ⟨h1, (quarter_mul_re_eq_iff _ _ _).1 hw.2⟩, (hcoord c w h1).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨_, ⟨(hnorm c w).trans_le hw.1, (quarter_mul_re_eq_iff _ _ _).2 hw.2⟩, rfl⟩,
        hcoord c w hw.1⟩
  have hdisc : ∀ z, 1 ≤ ‖z‖ → g z = z := fun z hz => hg z (by linarith)
  have hover' : g '' P.picture.overpasses = P'.picture.overpasses := by
    change g '' (⋃ c, P.strand c (T.oddOver c)) = ⋃ c, P'.strand c (T'.oddOver c)
    rw [image_iUnion, ← e.surjective.iUnion_comp]
    exact iUnion_congr fun c => by rw [hstrand, hover]
  refine ⟨g, ⟨Jordan.isotopicB_of_forall_one_le_norm (S := fun _ => .refl ℂ) continuous_snd rfl
    (fun _ _ => rfl) hdisc, ?_, hdisc 1 (by simp), ?_, ?_, fun p _ => .of_forall fun z => ?_⟩,
    hcoord, fun l => (congrArg (g '' L ·) (eL.symm_apply_apply l)).symm.trans (hgL (eL l)),
    fun l n => (h1.subset_inside_iff h' (eL l) (eR n)).symm.trans (iff_of_eq (congrArg₂
      (fun X J => R X ⊆ inside (L J)) (eR.symm_apply_apply n) (eL.symm_apply_apply l)))⟩
  · rw [← compl_inj_iff, ← image_compl_eq g.bijective]
    refine (image_congr fun z hz => hdisc z ?_).trans (image_id' _)
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
    exact hz.le
  · change g '' (⋃₀ P.arcs ∪ ⋃ c, ⋃ b, P.strand c b) = ⋃₀ P'.arcs ∪ ⋃ c, ⋃ b, P'.strand c b
    rw [image_union, image_iUnion, ← e.surjective.iUnion_comp]
    refine congrArg₂ _ hga (iUnion_congr fun c => ?_)
    rw [image_iUnion]
    simp only [hstrand]
    refine Function.Surjective.iUnion_comp (fun b => ⟨b != decide (r c = 1 ∨ r c = 3), ?_⟩) _
    simp
  · change g '' range P.centre = range P'.centre
    rw [← range_comp, ← e.surjective.range_comp]
    refine congrArg range (funext fun c => ?_)
    have := hcoord c 0 (by simp)
    simpa [HoledDisc.coord] using this
  · rw [← hover', g.injective.mem_set_image]

/-- The pictures that two records of one tangle diagram draw are isotopic. -/
theorem isotopic_of_iso (P : T.Drawing) (P' : T'.Drawing) (h : T.Iso T') :
    P.picture.Isotopic P'.picture := by
  obtain ⟨e, r, eL, eR, hpair, hover, hregion, hbase, hsides⟩ := h
  obtain ⟨d, hd, hdP⟩ := P.exists_isRecord
  obtain ⟨d', hd', hdP'⟩ := P'.exists_isRecord
  obtain ⟨L, R, h⟩ := hdP.of_iso (PlanarArcDiagram.mk_eq_mk_iff.1 hd)
  obtain ⟨L', R', h'⟩ := hdP'.of_iso (PlanarArcDiagram.mk_eq_mk_iff.1 hd')
  obtain ⟨g, hg, -⟩ := exists_isIsotopic h h' hpair hover hregion hbase hsides
  exact ⟨g, hg⟩

end TangleDiagram.Drawing

end BarNatan

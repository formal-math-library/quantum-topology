/-
The saddle at one crossing of a picture of crossings.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Fill

/-!
# The saddle at one crossing

Two smoothings of a picture of crossings that differ at one crossing are joined by a saddle.  If the
other crossings are smoothed so that no closed curve arises, then the saddle depends only on how the
curves join the points of the outer circle and the darts of the crossing.

## Main results

* `BarNatan.ArcPicture.exists_move_stateCob_eq`: the saddles of two pictures.
* `BarNatan.ArcPicture.traceIso_hom_comp_stateCob`: the saddles between smoothings without circles.
-/

open Set Metric CategoryTheory

noncomputable section

namespace BarNatan

namespace DiskCob3

/-- A level of the saddle: the zero set of `Re z² - c β(z)` in the disc. -/
def saddleLevel (c : ℝ) : Set ℂ := {w | ‖w‖ ≤ 1 ∧ crossingFun c w = 0}

theorem quarter_mul_mem_saddleLevel (r : Fin 4) (c : ℝ) (w : ℂ) :
    quarter r * w ∈ saddleLevel c ↔ w ∈ saddleLevel ((-1) ^ (r : ℕ) * c) := by
  change ‖quarter r * w‖ ≤ 1 ∧ crossingFun _ _ = 0 ↔ ‖w‖ ≤ 1 ∧ crossingFun _ _ = 0
  rw [crossingFun_quarter_mul, norm_mul, Circle.norm_coe, one_mul,
    mul_eq_zero_iff_left (pow_ne_zero _ (by norm_num))]

theorem crossingLevel_bne' (r : Fin 4) (b : Bool) :
    crossingLevel true (b != decide (r = 1 ∨ r = 3)) = (-1) ^ (r : ℕ) * crossingLevel true b := by
  rw [← crossingLevel_bne]
  exact if_congr (by generalize decide (r = 1 ∨ r = 3) = d; decide +revert) rfl rfl

end DiskCob3

namespace ArcPicture

open DiskCob3

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {k : ℕ}
  {P : ArcPicture ι (fun _ => 4) k} {P' : ArcPicture ι' (fun _ => 4) k} (hP : P.IsCollared)
  (hP' : P'.IsCollared)

theorem state_update_curve (t : ι → Bool) (i : ι) (b : Bool) :
    (state hP (Function.update t i b)).curve =
      P.actCurve (Function.update (fun j => (crossing true (t j)).curve) i
        (saddleLevel (crossingLevel true b))) :=
  congrArg P.actCurve (Function.comp_update (fun b => (crossing true b).curve) t i b)

theorem exists_stateCob_update_eq (t : ι → Bool) (i : ι) (b b' : Bool) :
    ∃ (C : Set (ℂ × ℝ)) (hC : IsCobordism (state hP (Function.update t i b))
      (state hP (Function.update t i b')) C),
      stateCob hP (Function.update t i b) (Function.update t i b') = homMk C hC ∧
      ∀ z s, (z, s) ∈ C ↔ s ∈ Icc (0 : ℝ) 1 ∧
        z ∈ P.actCurve (Function.update (fun j => (crossing true (t j)).curve) i
          (saddleLevel (ramp (crossingLevel true b') (crossingLevel true b) s))) := by
  refine ⟨_, isCobordism_actSurface hP fun c => isCobordism_crossing _ _ _, placeMap_homMk hP _,
    fun z s => ?_⟩
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · rw [mem_actSurface hs, and_iff_right hs]
    refine iff_of_eq (congrArg (z ∈ P.actCurve ·) (funext fun j => ?_))
    ext w
    have hs' : (w, s) ∈ CylinderCobordism.solidCylinder ↔ ‖w‖ ≤ 1 := by
      rw [EmbeddedCob3.mem_solidCylinder]
      exact and_iff_left hs
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, mem_ofPred_eq, hs']
      rfl
    · simp only [Function.update_of_ne hj, mem_ofPred_eq, hs', ramp_self]
      rfl
  · exact iff_of_false (fun h => hs (actSurface_subset (fun i _ h => h.1) h).2) fun h => hs h.1

variable {c : PlanarArcCode ι (fun _ => 4) k} {c' : PlanarArcCode ι' (fun _ => 4) k}
  (h : P.IsRecord c) (h' : P'.IsRecord c') (hl : c.toArcDiagram.loops = 0)
  (hl' : c'.toArcDiagram.loops = 0) {i : ι} {t : ι → Bool} {i' : ι'} {t' : ι' → Bool} {m m' : ℕ}
  (ho : ∀ x, ArcDiagram.isFreeEnd (ArcDiagram.fillOthers t i)
    ((c.toArcDiagram.fillStep (ArcDiagram.fillOthers t i))^[m] x) = true)
  (ho' : ∀ x, ArcDiagram.isFreeEnd (ArcDiagram.fillOthers t' i')
    ((c'.toArcDiagram.fillStep (ArcDiagram.fillOthers t' i'))^[m'] x) = true) (r : Fin 4)
  (hr : ∀ u, c'.toArcDiagram.fillEnds t' i' m' (Sum.map id (· + r) u) =
    Sum.map id (· + r) (c.toArcDiagram.fillEnds t i m u))
  (hi : ∃ p, (c.toArcDiagram.fillEnds t i m (Sum.inr p)).isLeft)

include h h' hl hl' ho ho' hr hi

/-- **The saddle at one crossing of a picture is told by the ends of the curves** through the other
crossings, which are smoothed so that no closed curve arises.  If the curves of two pictures join
the same points, up to `r` quarter turns of the crossing, then one homeomorphism of the disc carries
the smoothings and the saddles of the first picture to those of the second one. -/
theorem exists_move_stateCob_eq :
    ∃ (g : ℂ ≃ₜ ℂ) (hg : ∀ b : Bool, DiskCob3.Carries g (state hP (Function.update t i b))
      (state hP' (Function.update t' i' (b != decide (r = 1 ∨ r = 3))))), ∀ b b' : Bool,
      move (hg b) (hg b') (stateCob hP (Function.update t i b) (Function.update t i b')) =
        stateCob hP' (Function.update t' i' (b != decide (r = 1 ∨ r = 3)))
          (Function.update t' i' (b' != decide (r = 1 ∨ r = 3))) := by
  obtain ⟨g, hg, hgS⟩ := exists_image_actCurve_eq hP hP' h h' hl hl' ho ho' r hr hi
  have key (c : ℝ) := hgS (saddleLevel c) (saddleLevel ((-1) ^ (r : ℕ) * c))
    (fun w hw => mem_closedBall_zero_iff.2 hw.1)
    (fun w hw hw' => by
      rw [mem_rays_circlePoints_four, ← crossingFun_of_lt hw]
      exact and_iff_right hw')
    (quarter_mul_mem_saddleLevel r c)
  have hc (b : Bool) : DiskCob3.Carries g (state hP (Function.update t i b))
      (state hP' (Function.update t' i' (b != decide (r = 1 ∨ r = 3)))) :=
    ⟨hg, by rw [state_update_curve, state_update_curve, key, crossingLevel_bne']⟩
  refine ⟨g, hc, fun b b' => ?_⟩
  obtain ⟨C, hC, e, hm⟩ := exists_stateCob_update_eq hP t i b b'
  obtain ⟨C', hC', e', hm'⟩ := exists_stateCob_update_eq hP' t' i' (b != decide (r = 1 ∨ r = 3))
    (b' != decide (r = 1 ∨ r = 3))
  rw [e, e', hg.isTrack_prod.move_homMk]
  refine homMk_congr ?_ _ _
  ext ⟨z, s⟩
  rw [hm', crossingLevel_bne', crossingLevel_bne', ramp_mul, ← key,
    Homeomorph.image_eq_preimage_symm, Homeomorph.image_eq_preimage_symm]
  exact hm _ s

/-- The saddles of two pictures between smoothings without circles commute with the traces of all
homeomorphisms that carry the smoothings to each other. -/
theorem traceIso_hom_comp_stateCob {s : ι → Bool} {s' : ι' → Bool} (hs : ∀ j, j ≠ i → s j = t j)
    (hs' : ∀ j, j ≠ i' → s' j = t' j) (ht : t' i' = (t i != decide (r = 1 ∨ r = 3)))
    (hst : s' i' = (s i != decide (r = 1 ∨ r = 3))) (hT : (state hP t).IsCircleFree)
    (hS : (state hP s).IsCircleFree) {g g' : ℂ ≃ₜ ℂ}
    (hg : DiskCob3.Carries g (state hP t) (state hP' t'))
    (hg' : DiskCob3.Carries g' (state hP s) (state hP' s')) :
    (traceIso hg).hom ≫ stateCob hP' t' s' = stateCob hP t s ≫ (traceIso hg').hom := by
  obtain ⟨γ, hγ, hm⟩ := exists_move_stateCob_eq hP hP' h h' hl hl' ho ho' r hr hi
  have key : ∀ a b a' b', Function.update t i (t i) = a → Function.update t i (s i) = b →
      Function.update t' i' (t i != decide (r = 1 ∨ r = 3)) = a' →
      Function.update t' i' (s i != decide (r = 1 ∨ r = 3)) = b' →
      ∃ (h₁ : DiskCob3.Carries γ (state hP a) (state hP' a'))
        (h₂ : DiskCob3.Carries γ (state hP b) (state hP' b')),
        move h₁ h₂ (stateCob hP a b) = stateCob hP' a' b' := by
    rintro _ _ _ _ rfl rfl rfl rfl
    exact ⟨hγ _, hγ _, hm _ _⟩
  obtain ⟨h₁, h₂, h₃⟩ := key t s t' s' (Function.update_eq_self i t)
    (Function.update_eq_iff.2 ⟨rfl, fun j hj => (hs j hj).symm⟩)
    (ht ▸ Function.update_eq_self i' t')
    (Function.update_eq_iff.2 ⟨hst.symm, fun j hj => (hs' j hj).symm⟩)
  rw [hT.trace_hom_eq hg h₁, hS.trace_hom_eq hg' h₂, ← h₃, traceIso_hom_comp_move]

end ArcPicture

end BarNatan

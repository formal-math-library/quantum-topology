/-
The drawing of a frame: crossings, free curves, potentials and dart rays.
-/
import Canon.Lemmas.BarNatan.FrameRecord
import Canon.Lemmas.BarNatan.RegionCocycle
import Canon.Lemmas.Diagram.Raw.Drawing.RegionAgree

/-!
# The drawing of a frame

In the drawing of a frame the points that are not simple are those of the darts and the curves
without darts are the free ones, which with the pieces cover the drawing.  Every one-cycle on
the darts and every function on the free curves are the differences of a function on the regions.
The points and rays of the darts and the ranges and strands of the frame are those of the drawing.

## Main results

* `Knot.Frame.exists_sameParam_of_not_isSimple`, `Knot.Frame.exists_free`,
  `Knot.Frame.exists_partSet`;
* `Knot.Frame.exists_potential`;
* `Knot.Frame.planeToComplex_dartPoint`, `Knot.Frame.planeToComplex_dartDir`,
  `Knot.Frame.image_strand`.
-/

open Set Diagram Diagram.RawPD Diagram.RawPD.ComplexDrawing

noncomputable section

namespace Knot.Frame

open BarNatan

variable {X : OrientedTangleDiagram []} (F : Frame X.toCode)

/-- The crossings of the diagram are the points of the drawing that are not simple. -/
theorem mem_crossings_iff {i : Fin F.n} {t : ℝ} :
    F.diagram i t ∈ F.diagram.crossings ↔ ¬ F.complexDrawing.IsSimple i t := by
  constructor
  · rintro ⟨i', j', s, s', h1, h2, hne⟩ hs
    refine hne ((hs i' s ?_).trans (hs j' s' ?_).symm) <;>
      rw [F.complexDrawing_curve, F.complexDrawing_curve] <;>
      exact congrArg _ ‹_›
  · intro hs
    unfold IsSimple at hs
    push Not at hs
    obtain ⟨j, s, he, hne⟩ := hs
    rw [F.complexDrawing_curve, F.complexDrawing_curve] at he
    exact planeToComplex_injective he ▸ F.diagram.mem_crossings (planeToComplex_injective he) hne

/-- A point that is not simple is that of a dart. -/
theorem exists_sameParam_of_not_isSimple {i : Fin F.n} {t : ℝ}
    (h : ¬ F.complexDrawing.IsSimple i t) : ∃ d, SameParam (F.complexDrawing.comp d) i
      (F.complexDrawing.par d) t := by
  obtain ⟨c, -, hc⟩ := F.isMarking.toRaw.2.2.2.2.1.surjOn (F.mem_crossings_iff.2 h)
  have he : F.complexDrawing.curve i t =
      F.complexDrawing.curve (F.complexDrawing.comp (c, 0)) (F.complexDrawing.par (c, 0)) := by
    rw [F.complexDrawing_curve, F.complexDrawing_curve, F.complexDrawing_comp,
      F.complexDrawing_par]
    exact congrArg _ hc.symm
  rcases F.complexDrawing.sameParam_of_curve_eq _ _ _ he with hs | hs
  exacts [⟨_, hs.symm⟩, ⟨_, hs.symm⟩]

/-- A curve without darts is free. -/
theorem exists_free (i : Fin F.n) (h : ∀ d, F.complexDrawing.comp d ≠ i) :
    ∃ j, F.partData.free j = i :=
  ⟨F.loop.symm ⟨i, fun θ hθ => by
      obtain ⟨d, hd⟩ := F.exists_sameParam_of_not_isSimple (F.mem_crossings_iff.1 hθ)
      exact h d hd.1⟩, congrArg Subtype.val (F.loop.apply_symm_apply _)⟩

/-- The parts cover the drawing. -/
theorem exists_partSet {x : ℂ} (hx : x ∈ F.complexDrawing.support) :
    ∃ p, x ∈ F.partData.partSet p := by
  obtain ⟨i, t, rfl⟩ := hx
  exact F.partData.curve_mem_partSet
    (fun i => or_iff_not_imp_left.2 fun hno => F.exists_free i fun d hd => hno ⟨d, hd⟩) i t

/-- **The differences across the arcs and free curves**: every one-cycle on the darts and every
function on the free curves come from a function on the regions. -/
theorem exists_potential (z : X.toCode.1.toRaw.Dart → ZMod 2)
    (hedge : ∀ d, z (X.toCode.1.toRaw.edge d) = z d)
    (hsum : ∀ c, ∑ p : ZMod 4, z (c, p) = 0) (m : Fin X.arcs.loops → ZMod 2) :
    ∃ f : (_ ⊕ Fin X.arcs.loops → (X.toCode.1.toRaw.Dart → ℤ) → ℤ) → ZMod 2,
      (∀ d, f (F.partData.sideValue d) + f (F.partData.sideValue (X.toCode.1.toRaw.edge d))
        = z d) ∧
      ∀ j, f (F.partData.innerValue j) + f (F.partData.outerValue j) = m j := by
  classical
  obtain ⟨hd, hface, -, hconn, hcount⟩ := (X.ofFrame F).isRegions
  have hedge' : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0,
      OrientedTangleDiagram.dartOf (X.arcs.pair x) =
        X.toCode.1.toRaw.edge (OrientedTangleDiagram.dartOf x) := fun x => by
    show _ = OrientedTangleDiagram.dartOf
      (X.arcs.pair
        (Sum.inr ⟨(OrientedTangleDiagram.dartOf x).1, (OrientedTangleDiagram.dartOf x).2⟩))
    rw [OrientedTangleDiagram.inr_dartOf]
  have hz : (fun x => z (OrientedTangleDiagram.dartOf x)) ∈ CombinatorialMapB.oneCycles (ZMod 2)
      (ArcDiagram.rotPerm (Fin X.numCrossings) (fun _ => 4) 0) X.arcs.pairPerm := by
    refine CombinatorialMapB.mem_oneCycles X.arcs.pair_pair X.arcs.pair_ne (fun x => ?_)
      fun u hu => ?_
    · show z (OrientedTangleDiagram.dartOf (X.arcs.pair x)) = -_
      exact (congrArg z (hedge' x)).trans ((hedge _).trans (CharTwo.neg_eq _).symm)
    · rw [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add,
        Fintype.sum_sigma]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hc : ∀ p : Fin 4, u (Sum.inr ⟨c, p⟩) = u (Sum.inr ⟨c, (0 : Fin 4)⟩) := by
        have hstep : ∀ p : Fin 4, u (Sum.inr ⟨c, p + 1⟩) = u (Sum.inr ⟨c, p⟩) := fun p => by
          refine Eq.trans ?_ (hu (Sum.inr ⟨c, p⟩))
          exact congrArg (fun q : Fin 4 => u (Sum.inr ⟨c, q⟩)) (finRotate_apply p).symm
        intro p
        fin_cases p
        exacts [rfl, hstep 0, (hstep 1).trans (hstep 0),
          (hstep 2).trans ((hstep 1).trans (hstep 0))]
      rw [Finset.sum_congr rfl fun p _ => by rw [hc p], ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (hsum c)
  obtain ⟨g, hg⟩ := ArcDiagram.exists_regionCoboundary_eq hd ((X.ofFrame F).base none) hface hconn
    hcount hz m
  refine ⟨fun v => if hv : v ∈ F.partData.values then g (X.frameRegion F hv) else 0,
    fun d => ?_, fun j => ?_⟩
  · simp only [F.partData.sideValue_mem, dif_pos]
    exact congrFun (congrArg Prod.fst hg) (Sum.inr ⟨d.1, d.2⟩)
  · simp only [F.partData.innerValue_mem, F.partData.outerValue_mem, dif_pos]
    exact congrFun (congrArg Prod.snd hg) j

/-- The point of a dart. -/
theorem planeToComplex_dartPoint (d : X.toCode.1.Dart) :
    planeToComplex (F.dartPoint d) = F.complexDrawing.point d := by
  show _ = F.complexDrawing.curve (F.complexDrawing.comp d) (F.complexDrawing.par d)
  rw [F.complexDrawing_curve, F.complexDrawing_comp, F.complexDrawing_par]
  rfl

/-- The velocity of the drawing is that of the diagram. -/
theorem complexDrawing_velocity (i : Fin F.n) (t : ℝ) :
    F.complexDrawing.velocity i t = planeToComplex (deriv (F.diagram i) t) := by
  have hdiff := (F.diagram.contDiff i).differentiable (by simp) t
  have h1 := planeToComplex.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  exact (F.complexDrawing.hasDerivAt i t).unique
    (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => F.complexDrawing_curve i u))

/-- The direction of a dart. -/
theorem planeToComplex_dartDir (d : X.toCode.1.Dart) :
    planeToComplex (F.dartDir d) = F.complexDrawing.dir d := by
  show _ = (X.toCode.2.toRaw.sgn d : ℂ) *
    F.complexDrawing.velocity (F.complexDrawing.comp d) (F.complexDrawing.par d)
  rw [F.complexDrawing_comp, F.complexDrawing_par, F.complexDrawing_velocity]
  show _ = ((X.toCode.2.toRaw.sgn d : ℝ) : ℂ) * _
  unfold dartDir Orientation.sgn
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1 h2
  · exact absurd h2 h1
  · simp

/-- The strand along a dart is the image of the arc that starts there. -/
theorem image_strand (d : X.toCode.1.Dart) : planeToComplex '' F.strand d =
    (fun θ => F.complexDrawing.curve (F.complexDrawing.comp d)
      (F.complexDrawing.par d + X.toCode.2.toRaw.sgn d * θ)) '' Icc 0 (F.complexDrawing.len d) := by
  have hpar : ∀ θ : ℝ, (F.par d + if X.toCode.2.out d = true then θ else -θ) =
      F.complexDrawing.par d + X.toCode.2.toRaw.sgn d * θ := fun θ => by
    rw [F.complexDrawing_par]
    show _ = _ + (if X.toCode.2.out d = true then (1 : ℝ) else -1) * θ
    split_ifs <;> simp
  have hcurve : ∀ θ : ℝ,
      planeToComplex (F.diagram (F.comp d) (F.par d + if X.toCode.2.out d = true then θ else -θ)) =
        F.complexDrawing.curve (F.complexDrawing.comp d)
          (F.complexDrawing.par d + X.toCode.2.toRaw.sgn d * θ) := fun θ => by
    rw [F.complexDrawing_curve, F.complexDrawing_comp, hpar θ]
  ext y
  constructor
  · rintro ⟨x, ⟨θ, hθ, rfl, hfree⟩, rfl⟩
    refine ⟨θ, ⟨hθ, ?_⟩, (hcurve θ).symm⟩
    by_contra hc
    refine hfree (F.complexDrawing.len d) ⟨F.complexDrawing.len_pos d, not_le.1 hc⟩ ?_
    rw [F.mem_crossings_iff, hpar, ← F.complexDrawing_comp]
    intro hs
    have h1 := F.complexDrawing.sameParam_arc d (F.complexDrawing.len d)
    rw [sub_self, mul_zero, add_zero] at h1
    exact F.complexDrawing.not_isSimple_par _ (hs.of_sameParam h1.symm)
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨_, ⟨θ, hθ.1, rfl, fun θ' hθ' hm => ?_⟩, hcurve θ⟩
    rw [F.mem_crossings_iff, hpar, ← F.complexDrawing_comp] at hm
    exact hm (F.complexDrawing.isSimple_arc d ⟨hθ'.1, lt_of_lt_of_le hθ'.2 hθ.2⟩)

end Knot.Frame

end

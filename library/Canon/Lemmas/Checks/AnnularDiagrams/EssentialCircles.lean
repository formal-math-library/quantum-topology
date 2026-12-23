/-
The essential circles of an annular code are those that bound no disc in the annulus.
-/
import Canon.Lemmas.Checks.AnnularDiagrams.ArcTurns
import Canon.Lemmas.Checks.AnnularDiagrams.MeetingSigns
import Canon.Lemmas.Diagram.AnnularRay

/-!
# Essential circles bound no disc

A circle of a state of a diagram on the annulus is trivial if it bounds a disc in the annulus.  Here
the diagram is a plane diagram that avoids the origin, its code is read off with a ray, and a circle
of a state is a closed curve near the arcs through which it runs.

## Main definitions and results

* `Checks.AnnularDiagrams.circleCurve`: the closed curve along the arcs of a circle of a state.
* `Checks.AnnularDiagrams.exists_isEssential_iff_not_boundsDisc`: the essential circles of the code
  are those that bound no disc in the annulus.
-/

open Set Diagram ComplexCurve

noncomputable section

namespace Checks.AnnularDiagrams

variable {k : ℕ}

/-- Bounding a disc does not depend on whether the points of the plane are written as vectors or as
complex numbers. -/
theorem boundsDisc_planeToComplex_iff (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    BoundsDisc (fun t => planeToComplex (γ t)) T ↔ BoundsDisc γ T := by
  set f : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => !₂[z.re, z.im] with hf
  have hinv : ∀ p, f (planeToComplex p) = p := fun p => by
    ext i
    fin_cases i <;> simp [hf, planeToComplex_re, planeToComplex_im]
  have hinv' : ∀ z, planeToComplex (f z) = z := fun z =>
    Complex.ext (by simp [hf, planeToComplex_re]) (by simp [hf, planeToComplex_im])
  have hc : Continuous f := by fun_prop
  constructor
  · rintro ⟨F, hF, h0, hγ⟩
    exact ⟨fun z => f (F z), hc.comp_continuousOn hF, fun z hz h => h0 z hz
      ((hinv' (F z)).symm.trans ((congrArg planeToComplex h).trans (map_zero _))), fun t =>
        (congrArg f (hγ t)).trans (hinv _)⟩
  · rintro ⟨F, hF, h0, hγ⟩
    exact ⟨fun z => planeToComplex (F z), planeToComplex.continuous.comp_continuousOn hF,
      fun z hz h => h0 z hz (planeToComplex_injective (h.trans (map_zero _).symm)), fun t =>
        congrArg planeToComplex (hγ t)⟩

section Curves

variable {D : PD} (o : D.Orientation) (P : PlaneDiagram k) (comp : D.Dart → Fin k)
  (par : D.Dart → ℝ)

/-- The length, in the parameter, of the arc that leaves its crossing at a dart: the next crossing
is met after it. -/
def arcLength (d : D.Dart) : ℝ :=
  sInf {θ | 0 < θ ∧ P (comp d) (par d + o.sgn d * θ) ∈ P.crossings}

/-- The closed curve along the circle of the state `s` that leaves its crossing at the dart `d`: in
every unit of time it runs along one arc of the diagram to the next crossing, where it turns into
the arc with which the smoothing joins it. -/
def circleCurve (s : D.State) (d : D.Dart) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let e := ((D.smoothPerm s * D.edgePerm) ^ ⌊t⌋) d
  P (comp e) (par e + o.sgn e * (Int.fract t * arcLength o P comp par e))

variable {o P} {W : D.toRaw.ComplexDrawing o.toRaw k}

/-- An arc ends at a crossing. -/
theorem mem_crossings_len (hm : D.IsMarking o P W.comp W.par)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t)) (d : D.Dart) :
    P (W.comp d) (W.par d + o.sgn d * W.len d) ∈ P.crossings := by
  have h := W.arcPoint_len d
  simp only [RawPD.ComplexDrawing.arcPoint, RawPD.ComplexDrawing.point, hW] at h
  exact planeToComplex_injective h ▸ hm.mem_crossings _

/-- The length of an arc is its length in the drawing that belongs to a marking. -/
theorem arcLength_eq_len (hm : D.IsMarking o P W.comp W.par)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t)) (d : D.Dart) :
    arcLength o P W.comp W.par d = W.len d := by
  refine IsLeast.csInf_eq ⟨⟨W.len_pos d, mem_crossings_len hm hW d⟩, fun θ hθ => ?_⟩
  by_contra hlt
  obtain ⟨i, j, s, t, h1, h2, h3⟩ := hθ.2
  have h := W.isSimple_arc d ⟨hθ.1, not_le.1 hlt⟩
  refine h3 ((h i s ?_).trans (h j t ?_).symm)
  · rw [hW, hW, h1]
    rfl
  · rw [hW, hW, h2]
    rfl

/-- The closed curve along a circle is the closed curve along its arcs in the drawing. -/
theorem planeToComplex_circleCurve (hm : D.IsMarking o P W.comp W.par)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t)) (s : D.State) (d : D.Dart) :
    (fun t => planeToComplex (circleCurve o P W.comp W.par s d t)) =
      chainCurve W (D.smoothPerm s * D.edgePerm) d := by
  funext t
  simp only [circleCurve, arcLength_eq_len hm hW, chainCurve, RawPD.ComplexDrawing.arcPoint, hW]
  rfl

end Curves

variable {A : AnnularPD} {o : A.toPD.Orientation} {P : PlaneDiagram k}

/-- A code that is read off a diagram with a ray: the drawing, and the meetings with the ray. -/
theorem exists_isRay (h : A.Presents o P) :
    ∃ (W : A.toPD.toRaw.ComplexDrawing o.toRaw k) (loop : Fin A.toPD.loops → Fin k) (u : ℂ)
      (r : Fin A.gamma.length → ℝ), (∀ i t, W.curve i t = planeToComplex (P i t)) ∧
      A.toPD.IsMarking o P W.comp W.par ∧ StrictMono r ∧
      (Function.Injective loop ∧ ∀ l t, P (loop l) t ∉ P.crossings) ∧ IsRay W u r A.gamma.get ∧
      (∀ m l b, A.gamma.get m = .inr (l, b) → ∃ t, W.curve (loop l) t = r m * u ∧
        (if b = true then 1 else -1) * cross (W.velocity (loop l) t) u < 0) ∧
      ∀ l t, ∀ ρ : ℝ, 0 < ρ → W.curve (loop l) t = ρ * u →
        ∃ m b, r m = ρ ∧ A.gamma.get m = .inr (l, b) := by
  obtain ⟨h0, comp, par, loop, hm, hloop, α, hitComp, hitPar, hmono, hray, hall, htrans, hmeet⟩ := h
  obtain ⟨W, hcurve, hvel, hWc, hWp⟩ :=
    (PD.IsMarking.toRaw hm : A.toPD.toRaw.IsMarking o.toRaw P comp par).exists_complexDrawing
  subst hWc hWp
  set u : ℂ := Real.cos α + Real.sin α * Complex.I with hu
  set r : Fin A.gamma.length → ℝ := fun m => ‖P (hitComp m) (hitPar m)‖ with hr
  have hrpos : ∀ m, 0 < r m ∧ P (hitComp m) (hitPar m) = AnnularPD.rayPoint α (r m) := fun m => by
    obtain ⟨ρ, hρ, h⟩ := hray m
    have e : r m = ρ := by rw [hr]; simp only; rw [h, norm_rayPoint α hρ.le]
    exact ⟨e ▸ hρ, e ▸ h⟩
  have hpt : ∀ m, W.curve (hitComp m) (hitPar m) = (r m : ℂ) * u := fun m => by
    rw [hcurve, (hrpos m).2, planeToComplex_rayPoint]
  have hcross : ∀ m, cross (W.velocity (hitComp m) (hitPar m)) u =
      planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m)) / r m := by
    intro m
    rw [← cross_planeToComplex, ← hvel, ← hcurve, hpt]
    have hne : (r m : ℝ) ≠ 0 := (hrpos m).1.ne'
    simp only [cross, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  -- a point on the ray is a meeting
  have hhit : ∀ i t, ∀ ρ : ℝ, 0 < ρ → W.curve i t = ρ * u →
      ∃ m, r m = ρ ∧ SameParam i (hitComp m) t (hitPar m) := by
    intro i t ρ hρ h
    rw [hcurve, hu, ← planeToComplex_rayPoint] at h
    have h' := planeToComplex_injective h
    obtain ⟨m, hm'⟩ := hall i t ⟨ρ, hρ, h'⟩
    refine ⟨m, ?_, hm'⟩
    rw [hr]
    simp only
    rw [← P.apply_eq_of_sameParam hm', h', norm_rayPoint α hρ.le]
  have hmeeting : ∀ m d, A.gamma.get m = .inl d → ∃ θ ∈ Ioo 0 (W.len d),
      W.arcPoint d θ = r m * u ∧
        0 < cross (o.sgn d * W.velocity (W.comp d) (W.par d + o.sgn d * θ)) u := by
    intro m d hd
    obtain ⟨hout, -, θ, hθ0, hθs, hθfree⟩ := hd ▸ hmeet m
    set d' := if 0 < planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m)) then d
      else A.toPD.edge d with hd'
    have hsgn : o.sgn d' = 1 := o.sgn_of_out hout
    have hθ : θ ∈ Ioo 0 (W.len d') := by
      refine ⟨hθ0, lt_of_not_ge fun hle => hθfree (W.len d') ⟨W.len_pos d', hle⟩ ?_⟩
      have he := mem_crossings_len hm hcurve d'
      rwa [hsgn, one_mul] at he
    obtain ⟨θ', hθ', hs, hpos⟩ : ∃ θ' ∈ Ioo 0 (W.len d),
        SameParam (hitComp m) (W.comp d) (hitPar m) (W.par d + o.sgn d * θ') ∧
          0 < o.sgn d * cross (W.velocity (hitComp m) (hitPar m)) u := by
      rw [hcross]
      rcases lt_or_gt_of_ne (htrans m) with hneg | hpos
      · have hde : A.toPD.edge d' = d := by rw [hd', if_neg hneg.not_gt, A.toPD.edge_edge]
        have h1 := W.sameParam_arc d' θ
        have h2 : W.len (A.toPD.edge d') = W.len d' := W.len_edge d'
        have h3 : o.sgn (A.toPD.edge d') = -o.sgn d' := o.toRaw.sgn_edge d'
        change SameParam _ (W.comp (A.toPD.edge d')) (W.par d' + o.sgn d' * θ)
          (W.par (A.toPD.edge d') + o.sgn (A.toPD.edge d') * (W.len d' - θ)) at h1
        rw [hde] at h1 h2 h3
        rw [hsgn, one_mul] at h1
        refine ⟨W.len d' - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, hθs.trans h1, ?_⟩
        rw [h3, hsgn, neg_one_mul, neg_pos]
        exact div_neg_of_neg_of_pos hneg (hrpos m).1
      · have hde : d' = d := by rw [hd', if_pos hpos]
        rw [← hde, hsgn, one_mul]
        exact ⟨θ, hθ, by rwa [one_mul], div_pos hpos (hrpos m).1⟩
    refine ⟨θ', hθ', (W.curve_eq_of_sameParam hs).symm.trans (hpt m), ?_⟩
    rwa [← W.velocity_eq_of_sameParam hs, cross_real_mul_left]
  refine ⟨W, loop, u, r, hcurve, hm, hmono, hloop, ⟨?_, fun m => (hrpos m).1, hmono.injective,
    hmeeting, fun d θ hθ ρ hρ he => ?_⟩, fun m l b hlb => ?_, fun l t ρ hρ he => ?_⟩
  · rw [hu, Complex.ofReal_cos, Complex.ofReal_sin]
    exact Complex.norm_cos_add_sin_mul_I α
  · obtain ⟨m, hm', hs⟩ := hhit _ _ ρ hρ he
    rcases hside : A.gamma.get m with e | ⟨l, b⟩
    · obtain ⟨θ', hθ', hp, -⟩ := hmeeting m e hside
      rw [hm', ← he] at hp
      rcases RawPD.ComplexDrawing.eq_or_eq_edge hθ' hθ hp.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hθ', m, hm', .inl hside⟩
      · refine ⟨?_, m, hm', .inr ?_⟩
        · have h := W.len_edge e
          exact ⟨by linarith [hθ'.2], by linarith [hθ'.1]⟩
        · rw [hside]
          exact congrArg Sum.inl (A.toPD.edge_edge e).symm
    · have hl : loop l = hitComp m := (hside ▸ hmeet m).1
      have hc : W.comp d = loop l := hs.1.trans hl.symm
      exact absurd (hm.mem_crossings d) (hc ▸ hloop.2 l _)
  · have hmm := hmeet m
    rw [hlb] at hmm
    obtain ⟨hl, hb⟩ := hmm
    refine ⟨hitPar m, by rw [hl, hpt], ?_⟩
    rw [hl, hcross]
    cases b
    · have := div_pos (hb.1 rfl) (hrpos m).1
      simpa using this
    · have := div_neg_of_neg_of_pos (lt_of_le_of_ne (not_lt.1 fun h => by simpa using hb.2 h)
        (htrans m)) (hrpos m).1
      simpa using this
  · obtain ⟨m, hm', hs⟩ := hhit _ _ ρ hρ he
    rcases hside : A.gamma.get m with e | ⟨l', b⟩
    · obtain ⟨θ, hθ, hp, -⟩ := hmeeting m e hside
      have hc := (W.isSimple_arc e hθ (loop l) t (by rw [he, ← hm', ← hp]; rfl)).1
      exact absurd (hm.mem_crossings e) (hc ▸ hloop.2 l _)
    · have hl : loop l' = hitComp m := (hside ▸ hmeet m).1
      obtain rfl : l' = l := hloop.1 (hl.trans hs.1.symm)
      exact ⟨m, b, hm', hside⟩

section Meetings

variable {W : A.toPD.toRaw.ComplexDrawing o.toRaw k} {u : ℂ} {r : Fin A.gamma.length → ℝ}
  {loop : Fin A.toPD.loops → Fin k}

/-- A drawing of a diagram that avoids the origin avoids the origin. -/
theorem zero_notMem_support (hP : ∀ i t, P i t ≠ 0)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t)) : (0 : ℂ) ∉ W.support := by
  rintro ⟨i, t, ht⟩
  rw [hW] at ht
  exact hP i t (planeToComplex_injective (ht.trans (map_zero _).symm))

/-- The arcs of a circle of a state fit together at the crossings. -/
theorem point_smoothPerm (s : A.toPD.State) (e : A.toPD.Dart) :
    W.point ((A.toPD.smoothPerm s * A.toPD.edgePerm) e) = W.point (A.toPD.edge e) :=
  (W.point_eq (A.toPD.smooth s (A.toPD.edge e)).1 _).trans
    ((congrArg (fun c => W.point (c, 0)) (A.toPD.smooth_fst s (A.toPD.edge e))).trans
      (W.point_eq _ _).symm)

/-- The closed curve along a circle is continuous. -/
theorem continuous_circleCurve (hm : A.toPD.IsMarking o P W.comp W.par)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t)) (s : A.toPD.State) (d : A.toPD.Dart) :
    Continuous fun t => planeToComplex (circleCurve o P W.comp W.par s d t) := by
  rw [planeToComplex_circleCurve hm hW]
  exact continuous_chainCurve (W := W) (point_smoothPerm s) d

/-- The closed curve along a circle is closed. -/
theorem periodic_circleCurve (hm : A.toPD.IsMarking o P W.comp W.par)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t)) (s : A.toPD.State) (d : A.toPD.Dart) :
    Function.Periodic (fun t => planeToComplex (circleCurve o P W.comp W.par s d t))
      (Function.minimalPeriod (A.toPD.smoothPerm s * A.toPD.edgePerm) d) := by
  rw [planeToComplex_circleCurve hm hW]
  exact periodic_chainCurve (W := W) (A.toPD.smoothPerm s * A.toPD.edgePerm) d

/-- The circle through a dart is essential exactly if the closed curve along it bounds no disc. -/
theorem isEssential_dartCircle_iff (hP : ∀ i t, P i t ≠ 0)
    (hm : A.toPD.IsMarking o P W.comp W.par) (hW : ∀ i t, W.curve i t = planeToComplex (P i t))
    (hray : IsRay W u r A.gamma.get) (s : A.toPD.State) (d : A.toPD.Dart) :
    A.IsEssential s (A.toPD.dartCircle s d) ↔
      ¬ BoundsDisc (fun t => planeToComplex (circleCurve o P W.comp W.par s d t))
        (Function.minimalPeriod (A.toPD.smoothPerm s * A.toPD.edgePerm) d) := by
  have h1 := hray.boundsDisc_chainCurve_iff (zero_notMem_support hP hW) (point_smoothPerm s) d
    (sgn := dartSign A s d) (fun e => rfl) fun p => rfl
  rw [iff_not_comm, ← sum_dartSign_eq_zero_iff, planeToComplex_circleCurve hm hW]
  exact h1

/-- A circle without crossings is essential exactly if it bounds no disc. -/
theorem isEssential_loopCircle_iff (hP : ∀ i t, P i t ≠ 0)
    (hW : ∀ i t, W.curve i t = planeToComplex (P i t)) (hloop : ∀ l t, P (loop l) t ∉ P.crossings)
    (hray : IsRay W u r A.gamma.get)
    (hfree : ∀ m l b, A.gamma.get m = .inr (l, b) → ∃ t, W.curve (loop l) t = r m * u ∧
      (if b = true then 1 else -1) * cross (W.velocity (loop l) t) u < 0)
    (hexh : ∀ l t, ∀ ρ : ℝ, 0 < ρ → W.curve (loop l) t = ρ * u →
      ∃ m b, r m = ρ ∧ A.gamma.get m = .inr (l, b)) (s : A.toPD.State) (l : Fin A.toPD.loops) :
    A.IsEssential s (A.toPD.loopCircle s l) ↔ ¬ BoundsDisc (P (loop l)) (2 * Real.pi) := by
  rw [← boundsDisc_planeToComplex_iff, ← funext (hW (loop l)), iff_not_comm,
    ← sum_loopSign_eq_zero_iff]
  refine boundsDisc_curve_iff hray.norm_eq hray.pos hray.injective (zero_notMem_support hP hW)
    (fun t i x hx => ?_) (fun m hm' => ?_) fun t ρ hρ he => ?_
  · rw [hW, hW] at hx
    by_contra hne
    exact hloop l t ⟨i, loop l, x, t, planeToComplex_injective hx, rfl, hne⟩
  · rcases hg : A.gamma.get m with e | ⟨l', b⟩
    · exact absurd (by rw [hg]; rfl) hm'
    · have hl : l' = l := by
        by_contra hne
        exact hm' (by rw [hg]; exact if_neg hne)
      subst hl
      obtain ⟨t, ht, hv⟩ := hfree m l' b hg
      have hs : loopSign A l' (.inr (l', b)) = if b = true then 1 else -1 := if_pos rfl
      rw [hs]
      refine ⟨by cases b <;> simp, t, ht, ?_⟩
      cases b <;> simpa using hv
  · obtain ⟨m, b, hm', hg⟩ := hexh l t ρ hρ he
    refine ⟨m, hm', ?_⟩
    rw [hg]
    cases b <;> simp [loopSign]

end Meetings

/-- **A circle of a state is essential exactly if it bounds no disc in the annulus.**  The code of
an annular diagram is marked on the diagram.  The circle of a state through the dart `d` is a closed
curve `δ` that runs near to the arcs of the circle, so that the segments between them miss the
puncture; a circle without crossings is a component of the diagram. -/
theorem exists_isEssential_iff_not_boundsDisc (h : A.Presents o P) :
    ∃ (comp : A.toPD.Dart → Fin k) (par : A.toPD.Dart → ℝ) (loop : Fin A.toPD.loops → Fin k),
      A.toPD.IsMarking o P comp par ∧
      (Function.Injective loop ∧ ∀ l t, P (loop l) t ∉ P.crossings) ∧
      (∀ (s : A.toPD.State) (d : A.toPD.Dart) (δ : ℝ → EuclideanSpace ℝ (Fin 2)), Continuous δ →
        Function.Periodic δ (Function.minimalPeriod (A.toPD.smoothPerm s * A.toPD.edgePerm) d) →
        (∀ t, 0 ∉ segment ℝ (circleCurve o P comp par s d t) (δ t)) →
        (A.IsEssential s (A.toPD.dartCircle s d) ↔
          ¬ BoundsDisc δ (Function.minimalPeriod (A.toPD.smoothPerm s * A.toPD.edgePerm) d))) ∧
      ∀ s l, A.IsEssential s (A.toPD.loopCircle s l) ↔ ¬ BoundsDisc (P (loop l)) (2 * Real.pi) := by
  obtain ⟨W, loop, u, r, hW, hm, -, hloop, hray, hfree, hexh⟩ := exists_isRay h
  refine ⟨W.comp, W.par, loop, hm, hloop, fun s d δ hδ hδp hseg => ?_,
    isEssential_loopCircle_iff h.1 hW hloop.2 hray hfree hexh⟩
  have hN : (0 : ℝ) < Function.minimalPeriod (A.toPD.smoothPerm s * A.toPD.edgePerm) d := by
    exact_mod_cast Function.minimalPeriod_pos_of_mem_periodicPts
      ((A.toPD.smoothPerm s * A.toPD.edgePerm).injective.mem_periodicPts d)
  rw [isEssential_dartCircle_iff h.1 hm hW hray, not_iff_not, ← boundsDisc_planeToComplex_iff]
  refine boundsDisc_iff_of_segment hN (continuous_circleCurve hm hW s d)
    (planeToComplex.continuous.comp hδ) (periodic_circleCurve hm hW s d)
      (fun t => congrArg planeToComplex (hδp t)) fun t => ?_
  rintro ⟨a, b, ha, hb, hab, hz⟩
  refine hseg t ⟨a, b, ha, hb, hab, planeToComplex_injective ?_⟩
  rw [map_add, map_smul, map_smul, map_zero]
  exact hz

end Checks.AnnularDiagrams

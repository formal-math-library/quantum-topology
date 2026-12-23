import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.ContractSweep
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.PairModel
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StandardSweep
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Straightened

/-!
# The slot and the parameters of two critical points are a weak equivalence

Families with two critical points in each member are squeezed, straightened and have their frames
deformed to those of pair data.  These pair data go on to the standard cubics over the long boxes
at their slots, so the models are inverse to reading slot and parameters up to homotopy.

## Main results

* `CobordismLow.Sites.PairData.isWeakEquivalence_pairReading`: from pair data homotopic to the
  families.
* `CobordismLow.Sites.IsSqueezing.isWeakEquivalence_valueDirection`, `isWeakEquivalence_valueSigns`:
  the two signs, from a squeeze.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (unitIndex vertexMap boundary part)
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismLow.Sites

variable {d : Local.Index 2} {ε : ℝ}

/-- The slot and colour of straight data with two critical points in each member. -/
theorem BirthData.slot_spec {L : SimplexCategoryᵒᵖ} {P : Type} [TopologicalSpace P] [T2Space P]
    (X : BirthData P (fun i ↦ (d.2.unop i).len) (Bridge.toCanonGamma.obj d.1).card ε)
    {p q : C(P, ℝ)} (h : IsStraightFold X.grid X.profile p q)
    (h2 : HasTwoCriticalPoints X.profile p q) (g : C(Canon.TopologicalSimplex L.unop.len, P))
    (z : (pairPart ε d : SSet.{0}).obj L) (e : z.1 = X.family g) :
    let t : Local.Sub.OffPart (part (boundary 1 unitIndex)) d :=
      (slotMap isSiteMarking_pairPart).app L z
    offLabel t = X.colour ∧ ∀ s,
      (∀ j, vertexMap t.1 0 j = (1 : Fin 2) ↔ q (g s) ≤ X.grid.lo 0 j (g s)) ∧
      ∀ j, vertexMap t.1 1 j = (1 : Fin 2) ↔
        X.profile (h.lowerCritical h2 (g s), g s) < X.grid.lo 1 j (g s) := by
  intro t
  obtain ⟨z, hz⟩ := z
  subst e
  set C := X.chart (a := L.unop) g
  have hx : ∀ s, h.lowerCritical h2 (g s) ∈ C.foldSet s := fun s ↦
    (X.chart_foldSet g s).2 (h.lowerCritical_mem_span h2 (g s))
  have key := fun s ↦
    pairSlot_spec ⟨_, hz⟩ C (hx s) (h.critical_spec h2 (g s)).2.2.2.1.le
  refine ⟨?_, fun s ↦ ⟨fun j ↦ ((key s).2.1 j).trans ?_, fun j ↦ (key s).2.2 j⟩⟩
  · obtain ⟨i, u, hi, -, -⟩ := ((foldPatches X.grid X.profile ε X.frame
      (some X.colour)).mem_piece_iff g (fun i ↦ _ = offLabel t) _).1
        (key (stdSimplex.vertex 0)).1
    exact hi.symm.trans (List.mem_singleton.1 (List.get_mem [X.colour] i) :)
  · show h.lowerCritical h2 (g s) < X.grid.lo 0 j (g s) ↔ _
    obtain ⟨hp, hc, hq, -, -⟩ := h.critical_spec h2 (g s)
    exact ⟨fun hlt ↦ (h.first (g s) j).resolve_left fun hle ↦
        (hlt.trans (X.grid.lo_lt_hi 0 j (g s))).not_ge (hle.trans hp.le),
      fun hle ↦ (hc.trans hq).trans_le hle⟩

namespace PairData

variable {R : Type} [TopologicalSpace R] [T2Space R] (A : PairData R ε) (hε : ε = 1 ∨ ε = -1)
  (hA : ∀ r, 0 < orientation ε (A.frame r)) {ρ : C(PositiveValues ε, R)}
  (hρ : ρ.comp (A.values hA) = ContinuousMap.id R)
  {D : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (pairPart ε d : SSet.{0}).obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len) fun i ↦ (d.2.unop i).len}
  {μ : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (pairPart ε d : SSet.{0}).obj L →
    ℝ × Canon.TopologicalSimplex L.unop.len → ℝ}
  {p q : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (pairPart ε d : SSet.{0}).obj L →
    C(Canon.TopologicalSimplex L.unop.len, ℝ)}
  {b : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (pairPart ε d : SSet.{0}).obj L →
    C(Canon.TopologicalSimplex L.unop.len, R)}
  {o : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (pairPart ε d : SSet.{0}).obj L →
    Fin (Bridge.toCanonGamma.obj d.1).card}
  (h : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (pairPart ε d : SSet.{0}).obj L),
    IsStraightFold (D x) (μ x) (p x) (q x))
  (h2 : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (pairPart ε d : SSet.{0}).obj L),
    HasTwoCriticalPoints (μ x) (p x) (q x))
  (hn : IsNaturalFold D μ p q b o)
  {w : (pairPart ε d : SSet.{0}) ⟶ (pairPart ε d : SSet.{0})}
  (hw : ∀ (L : SimplexCategoryᵒᵖ) (x : (pairPart ε d : SSet.{0}).obj L), (w.app L x).1 =
    (BirthData.ofPair A hε (h x) (o x) (b x)).family (a := L.unop) (ContinuousMap.id _))
  (hid : Canon.IsHomotopic (𝟙 (pairPart ε d : SSet.{0})) w)

include hρ hn h2 hw hid in
/-- **Slot and parameters are a weak equivalence** when the families are homotopic to those of
natural straight pair data with two critical points. -/
theorem isWeakEquivalence_pairReading :
    Canon.IsWeakEquivalence (pairReading ρ (d := d)) := by
  let K : SSet.{0} := (pairPart ε d : SSet.{0})
  let X := fun (L : SimplexCategoryᵒᵖ) (x : K.obj L) ↦
    BirthData.ofPair A hε (h x) (o x) (b x)
  have hspec := fun (L : SimplexCategoryᵒᵖ) (x : K.obj L) ↦
    (X L x).slot_spec (h x) (h2 x) (ContinuousMap.id _) (w.app L x) (hw L x)
  let t : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
      Local.Sub.OffPart (part (boundary 1 unitIndex)) d := fun L x ↦
    (slotMap isSiteMarking_pairPart).app L (w.app L x)
  -- the parameters of the pair data are read off the families
  have key : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L) (z : K.obj L),
      z.1 = (X L x).family (a := L.unop) (ContinuousMap.id _) →
      (singReading (PositiveValues ε)).read (pairValues.app L z) = (A.values hA).comp (b x) := by
    rintro L x ⟨z, hz⟩ rfl
    have hfr := fun s ↦ (X L x).chart_frame (a := L.unop) (ContinuousMap.id _)
      (((X L x).chart (a := L.unop) (ContinuousMap.id _)).centre_mem s)
    have hpos : ((X L x).chart (a := L.unop) (ContinuousMap.id _)).IsPositive := fun s ↦ by
      rw [(hfr s).1]
      exact hA _
    rw [read_pairValues ⟨_, hz⟩ _ hpos]
    refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
    simp only [BirthChart.centreValues, PairData.values, ContinuousMap.coe_mk,
      ContinuousMap.comp_apply, (hfr s).1, (hfr s).2]
    rfl
  have hread : ∀ (L : SimplexCategoryᵒᵖ) (x : K.obj L),
      (singReading R).read (((pairReading ρ).app L (w.app L x)).2) = b x := fun L x ↦ by
    show ρ.comp ((singReading (PositiveValues ε)).read (pairValues.app L (w.app L x))) = _
    rw [key L x _ (hw L x), ← ContinuousMap.comp_assoc, hρ, ContinuousMap.id_comp]
  have hend : Canon.IsHomotopic w (w ≫ pairReading ρ ≫ A.pairModel hε hA) := by
    refine isHomotopic_standard A hε D μ p q b o h h2 hn (pairPart ε d)
      (fun X p q hs hs2 n u ↦ X.exists_isPositive_descent (n := n) u hs hs2) w _ hw
      (fun L x r ↦ vertexMap (t x).1 r) (fun L x s ↦ ((hspec L x).2 s).1)
      (fun L x s ↦ ((hspec L x).2 s).2) fun L x ↦ ?_
    refine (A.pairModel_app hε hA (t x) _).trans (BirthData.family_congr _ _ _
      (ContinuousMap.id _) (hspec L x).1 (funext fun r ↦ IntervalFamily.ext rfl rfl)
      (fun _ _ ↦ rfl) fun u s _ ↦ ?_)
    have e := DFunLike.congr_fun (hread L x) s
    exact ⟨(congrArg A.frame e).symm, (congrArg A.label e).symm⟩
  -- reading and the models are inverse up to homotopy
  exact A.isWeakEquivalence_pairReading_of hε hA hρ
    ((hid.postcomp (pairReading ρ ≫ A.pairModel hε hA)).trans (hid.trans hend).symm)

end PairData

/-! ### The two signs -/

namespace IsSqueezing

section One

variable {C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (pairPart 1 d : SSet.{0}).obj L),
    BirthChart 1 (familyOf (pairPart 1 d).ι x)}
  {G : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (pairPart 1 d : SSet.{0}).obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len × I) fun i ↦ (d.2.unop i).len}
  {p q : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (pairPart 1 d : SSet.{0}).obj L →
    C(Canon.TopologicalSimplex L.unop.len, ℝ)}
  (h : IsSqueezing (pairPart 1 d).ι C G p q)
  (hp : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (pairPart 1 d : SSet.{0}).obj L) s,
    p ((pairPart 1 d : SSet.{0}).map f x) s = p x (Canon.TopologicalSimplex.map f.unop s))
  (hq : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (pairPart 1 d : SSet.{0}).obj L) s,
    q ((pairPart 1 d : SSet.{0}).map f x) s = q x (Canon.TopologicalSimplex.map f.unop s))

include h hp hq in
/-- For sign one slot and directions are a weak equivalence. -/
theorem isWeakEquivalence_valueDirection :
    Canon.IsWeakEquivalence (pairReading valueDirection (d := d)) := by
  obtain ⟨hA, hρ⟩ := valueDirection_rotatedFrames
  have hdesc : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (pairPart 1 d : SSet.{0}).obj L),
      (C x).HasDescent := fun L x ↦ (pairChart_spec x).2.congr (C x)
  obtain ⟨v, hv, huv⟩ := h.exists_isHomotopic (S := pairPart 1 d) (u := 𝟙 _)
    (fun L x n z C' g hg ↦
      have ⟨C'', hC''⟩ := C'.exists_isPositive
      ⟨C'', hC'', BirthChart.HasDescent.congr (C := C') (hg.exists_deriv_neg (hdesc x)) C''⟩)
    (Category.id_comp _)
  have h2 := fun (L : SimplexCategoryᵒᵖ) (x : (pairPart 1 d : SSet.{0}).obj L) ↦
    h.hasTwoCriticalPoints_data x (hdesc x)
  have hpos : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (pairPart 1 d : SSet.{0}).obj L) u,
      foldTimes 1 (h.data x).profile u ∈ (h.data x).grid.span u.2 →
        0 < frameDet ((h.data x).frame u) := fun L x u hu ↦ by
    simpa [orientation] using h.orientation_pos x hu
  let Y := frameSweep (fun L x ↦ h.data x) p q (fun L x ↦ h.centre x)
    (fun L x ↦ (h.cut x).straight) (fun L x ↦ h.centre_mem x) hpos
    (fun _ _ f x ↦ h.agrees_data f x) (fun _ _ f x ↦ h.centre_map f x)
  let H := Y.lift (pairPart 1 d) fun L x n w ↦
    ((h.data x).contracted (h.cut x).straight (h.centre x) (h.centre_mem x)
      (hpos x)).exists_isPositive_descent (n := n) w
        ((h.cut x).straight.comap ⟨Prod.fst, continuous_fst⟩) fun s ↦ h2 L x s.1
  refine rotatedFrames.isWeakEquivalence_pairReading (Or.inl rfl) hA hρ
    (fun L x ↦ (h.cut x).straight) (fun L x ↦ h2 L x)
    (b := fun L x ↦ (h.data x).centreDirection (h.centre x) (h.centre_mem x) (hpos x))
    (o := fun L x ↦ (h.data x).colour) ?_ (w := H.finish)
    (fun L x ↦ frameSweep_one (fun L x ↦ h.data x) p q (fun L x ↦ h.centre x)
      (fun L x ↦ (h.cut x).straight) (fun L x ↦ h.centre_mem x) hpos
      (fun _ _ f x ↦ h.agrees_data f x) (fun _ _ f x ↦ h.centre_map f x) L x) ?_
  · refine ⟨fun L L' f x ↦ ((h.agrees_data f x).grid :).symm,
      fun L L' f x X s ↦ ((h.agrees_data f x).profile X s).symm, hp, hq,
      fun L L' f x s ↦ ?_, fun L L' f x ↦ ((h.agrees_data f x).colour :).symm⟩
    exact (h.data x).centreDirection_comap (h.centre x) (h.centre_mem x) (hpos x)
      (h.agrees_data f x) (h.centre_mem _) (hpos _) (h.centre_map f x) s
  · exact huv.trans (H.isHomotopic_finish fun L x ↦ Subtype.ext
      ((frameSweep_zero (fun L x ↦ h.data x) p q (fun L x ↦ h.centre x)
        (fun L x ↦ (h.cut x).straight) (fun L x ↦ h.centre_mem x) hpos
        (fun _ _ f x ↦ h.agrees_data f x) (fun _ _ f x ↦ h.centre_map f x) L x).trans
        ((h.straightened_app x).symm.trans
          (congrArg (fun g : (pairPart 1 d : SSet.{0}) ⟶ _ ↦ g.app L x) hv).symm)))

end One

section NegOne

variable {C : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (pairPart (-1) d : SSet.{0}).obj L),
    BirthChart (-1) (familyOf (pairPart (-1) d).ι x)}
  {G : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (pairPart (-1) d : SSet.{0}).obj L →
    MovingGrid (Canon.TopologicalSimplex L.unop.len × I) fun i ↦ (d.2.unop i).len}
  {p q : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (pairPart (-1) d : SSet.{0}).obj L →
    C(Canon.TopologicalSimplex L.unop.len, ℝ)}
  (h : IsSqueezing (pairPart (-1) d).ι C G p q)
  (hp : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (pairPart (-1) d : SSet.{0}).obj L) s,
    p ((pairPart (-1) d : SSet.{0}).map f x) s = p x (Canon.TopologicalSimplex.map f.unop s))
  (hq : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (pairPart (-1) d : SSet.{0}).obj L) s,
    q ((pairPart (-1) d : SSet.{0}).map f x) s = q x (Canon.TopologicalSimplex.map f.unop s))

include h hp hq in
/-- For sign minus one slot and signs are a weak equivalence. -/
theorem isWeakEquivalence_valueSigns :
    Canon.IsWeakEquivalence (pairReading valueSigns (d := d)) := by
  obtain ⟨hA, hρ⟩ := valueSigns_signFrames
  have hdesc : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (pairPart (-1) d : SSet.{0}).obj L),
      (C x).HasDescent := fun L x ↦ (pairChart_spec x).2.congr (C x)
  obtain ⟨v, hv, huv⟩ := h.exists_isHomotopic (S := pairPart (-1) d) (u := 𝟙 _)
    (fun L x n z C' g hg ↦
      have ⟨C'', hC''⟩ := C'.exists_isPositive
      ⟨C'', hC'', BirthChart.HasDescent.congr (C := C') (hg.exists_deriv_neg (hdesc x)) C''⟩)
    (Category.id_comp _)
  have h2 := fun (L : SimplexCategoryᵒᵖ) (x : (pairPart (-1) d : SSet.{0}).obj L) ↦
    h.hasTwoCriticalPoints_data x (hdesc x)
  have hpos : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (pairPart (-1) d : SSet.{0}).obj L) u,
      foldTimes (-1) (h.data x).profile u ∈ (h.data x).grid.span u.2 →
        0 < (h.data x).frame u 1 1 := fun L x u hu ↦ by
    simpa [orientation] using h.orientation_pos x hu
  let Y := signSweep (fun L x ↦ h.data x) p q (fun L x ↦ (h.cut x).straight) hpos
    (fun _ _ f x ↦ h.agrees_data f x)
  let H := Y.lift (pairPart (-1) d) fun L x n w ↦
    ((h.data x).signed (h.cut x).straight (hpos x)).exists_isPositive_descent (n := n) w
        ((h.cut x).straight.comap ⟨Prod.fst, continuous_fst⟩) fun s ↦ h2 L x s.1
  refine signFrames.isWeakEquivalence_pairReading (Or.inr rfl) hA hρ
    (fun L x ↦ (h.cut x).straight) (fun L x ↦ h2 L x)
    (b := fun L x ↦ (h.data x).centreSigns (h.centre x) (h.centre_mem x))
    (o := fun L x ↦ (h.data x).colour) ?_ (w := H.finish)
    (fun L x ↦ signSweep_one (fun L x ↦ h.data x) p q (fun L x ↦ h.centre x)
      (fun L x ↦ (h.cut x).straight) (fun L x ↦ h.centre_mem x) hpos
      (fun _ _ f x ↦ h.agrees_data f x) L x) ?_
  · refine ⟨fun L L' f x ↦ ((h.agrees_data f x).grid :).symm,
      fun L L' f x X s ↦ ((h.agrees_data f x).profile X s).symm, hp, hq,
      fun L L' f x s ↦ ?_, fun L L' f x ↦ ((h.agrees_data f x).colour :).symm⟩
    exact (h.data x).centreSigns_comap (h.centre x) (h.centre_mem x)
      (h.agrees_data f x) (h.centre_mem _) (h.centre_map f x) s
  · exact huv.trans (H.isHomotopic_finish fun L x ↦ Subtype.ext
      ((signSweep_zero (fun L x ↦ h.data x) p q (fun L x ↦ (h.cut x).straight) hpos
        (fun _ _ f x ↦ h.agrees_data f x) L x).trans
        ((h.straightened_app x).symm.trans
          (congrArg (fun g : (pairPart (-1) d : SSet.{0}) ⟶ _ ↦ g.app L x) hv).symm)))

end NegOne

end IsSqueezing

end CobordismLow.Sites

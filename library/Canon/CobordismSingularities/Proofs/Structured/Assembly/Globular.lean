import Canon.CobordismSingularities.Proofs.Structured.Assembly.SlideStratum
import Canon.CobordismSingularities.Structured.Bord

/-!
# Bordisms with structured singularities are globular

As for framed data: at a level with a single interval in a direction the doubles of all strata may
be cut down to slid boxes, and the identifications of the walls, the collars and their agreement
at corners are local over the times.  So the bordisms of any structured shape are essentially
constant behind an index `0`.

## Main definitions

* `CobordismSingularities.Structured.slide`: a tuple over slid intervals.

## Main results

* `CobordismSingularities.Structured.cut_property`: the parts over smaller boxes of a tuple.
* `CobordismSingularities.Structured.isEssentiallyConstant_freeze_bord`: globularity.
-/

open CategoryTheory Opposite Bundle Simplicial HigherBord

noncomputable section

namespace CobordismSingularities.Structured

open Constancy (slideIntervals)

variable {n k m l l' : ℕ} {X : StructuredShape n k} {K K' : Fin n → ℕ}

/-- The parts of a tuple over a smaller family of boxes form a tuple with the new intervals as
soon as those of its strata form strata. -/
theorem cut_property (p : X.Tuple m K l) (J : ∀ d : Fin n, IntSimplex (K' d) l)
    (hJ : boxFamily J ⊆ boxFamily p.intervals)
    (hstr : ∀ a : Fin (k + 1), IsBundleStratum (k - (a : ℕ)) J
      fun β => p.strata a β ∩ {z | z.1.1.2 ∈ boxFamily J}) :
    X.IsTuple J (fun a β => p.strata a β ∩ {z | z.1.1.2 ∈ boxFamily J})
      fun i a β => p.walls i a β ∩ {w | w.1.1.1.2 ∈ boxFamily J} := by
  refine ⟨hstr, fun a β z hz => p.2.2.1 a β z hz.1, fun i a β => ?_, fun i a β => ?_,
    fun i i' a β => ?_, p.2.isDatumShape⟩
  · have e : X.wallDomain i a (p.strata i.succ β) ∩ {q | q.1.1.2 ∈ boxFamily J} =
        X.wallDomain i a (p.strata i.succ β ∩ {z | z.1.1.2 ∈ boxFamily J}) := by
      ext q
      constructor
      · rintro ⟨⟨zS, hS, zE, hE, hx, rfl⟩, hB⟩
        exact ⟨zS, ⟨hS, hB⟩, zE, hE, hx, rfl⟩
      · rintro ⟨zS, ⟨hS, hB⟩, zE, hE, hx, rfl⟩
        exact ⟨⟨zS, hS, zE, hE, hx, rfl⟩, hB⟩
    exact e ▸ (p.2.2.2.1 i a β).inter _
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 i a β
    refine ⟨ε, hc.mono hJ, fun q hq => hpos q (hJ hq), fun z hz => ?_⟩
    rw [X.coneGraph_inter]
    exact and_congr_left fun _ => hε z hz
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.2.1 i i' a β
    exact ⟨ε, hc.mono hJ, fun q hq => hpos q (hJ hq),
      fun zS hS eS heS y e' q q' r r' b b' hr hr1 hr' hr'1 hv hy hq hq' =>
        ⟨hε zS hS.1 eS heS y e' q q' r r' b b' hr hr1 hr' hr'1 hv hy.1 hq.1 hq', hS.2⟩⟩

/-- A tuple slid towards a selection of intervals. -/
def slide (p : X.Tuple m K l) {i : Fin n} (hi : K i = 0)
    (g : ∀ d : Fin n, Fin (K d + 1) →o Fin (K d + 1)) (hg : ∀ d, d < i → g d = OrderHom.id)
    (w : Fin (l + 1) → ℝ) : X.Tuple m K l :=
  ⟨(slideIntervals w p.intervals g,
    fun a β => p.strata a β ∩ {z | z.1.1.2 ∈ boxFamily (slideIntervals w p.intervals g)},
    fun a b β => p.walls a b β ∩
      {z | z.1.1.1.2 ∈ boxFamily (slideIntervals w p.intervals g)}),
    cut_property p _ (Constancy.boxFamily_slideIntervals_subset w p.intervals g)
      fun a : Fin (k + 1) => Constancy.isBundleStratum_slide (p.2.1 a) hi g hg w⟩

/-- Sliding commutes with restriction of the parameter. -/
theorem slide_spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) {i : Fin n}
    (hi : K i = 0) (g : ∀ d : Fin n, Fin (K d + 1) →o Fin (K d + 1))
    (hg : ∀ d, d < i → g d = OrderHom.id) (w : Fin (l + 1) → ℝ) :
    (slide p hi g hg w).spatial f = slide (p.spatial f) hi g hg (w ∘ f) := by
  have e := Constancy.slideIntervals_spatial f w p.intervals g
  refine StructuredShape.Tuple.ext e (fun a β => ?_) fun a b β => ?_
  · exact congrArg (fun B => GraphInf.map f ⁻¹' p.strata a β ∩ {z | z.1.1.2 ∈ B})
      (congrArg boxFamily e)
  · exact congrArg (fun B => WallGraph.map f ⁻¹' p.walls a b β ∩ {z | z.1.1.1.2 ∈ B})
      (congrArg boxFamily e)

/-- With the weight zero sliding does nothing. -/
theorem slide_zero (p : X.Tuple m K l) {i : Fin n} (hi : K i = 0)
    (g : ∀ d : Fin n, Fin (K d + 1) →o Fin (K d + 1)) (hg : ∀ d, d < i → g d = OrderHom.id)
    {w : Fin (l + 1) → ℝ} (hw : ∀ v, w v = 0) : slide p hi g hg w = p := by
  refine StructuredShape.Tuple.ext (Constancy.slideIntervals_zero hw _ _) (fun a β => ?_)
    fun a b β => ?_
  · show p.strata a β ∩ _ = _
    rw [Constancy.slideIntervals_zero hw]
    exact Set.inter_eq_left.2 (p.subset_box a β)
  · show p.walls a b β ∩ _ = _
    rw [Constancy.slideIntervals_zero hw]
    exact Set.inter_eq_left.2 (p.walls_subset_box a b β)

/-- With the weight one sliding selects. -/
theorem slide_one (p : X.Tuple m K l) {i : Fin n} (hi : K i = 0)
    (g : ∀ d : Fin n, Fin (K d + 1) →o Fin (K d + 1)) (hg : ∀ d, d < i → g d = OrderHom.id)
    {w : Fin (l + 1) → ℝ} (hw : ∀ v, w v = 1) : slide p hi g hg w = p.reindex g := by
  have e := Constancy.slideIntervals_one hw p.intervals g
  exact StructuredShape.Tuple.ext e
    (fun a β => congrArg (fun J => p.strata a β ∩ {z | z.1.1.2 ∈ boxFamily J}) e)
    fun a b β => congrArg (fun J => p.walls a b β ∩ {z | z.1.1.1.2 ∈ boxFamily J}) e

variable (X) in
/-- **Bordisms with structured singularities are globular.** -/
theorem isEssentiallyConstant_freeze_bord (m : HigherCat.SegalGamma) (i : Fin n)
    (κ : Fin n → SimplexCategory) :
    HigherCat.IsEssentiallyConstant ((HigherCat.freezeFunctor i κ).op ⋙ X.bord.obj m) :=
  Constancy.isEssentiallyConstant_freeze_of_homotopic (X.bord.obj m) (fun x j hj g hg =>
    Constancy.mk_eq_id_of_weighted _
      (fun _ p w => slide p hj (fun d => (g d).toOrderHom) (fun d hd => by rw [hg d hd]; rfl) w)
      (fun f p w => slide_spatial f.unop.toOrderHom p hj _ _ w)
      (fun _ p _ hw => slide_zero p hj _ _ hw)
      fun _ p _ hw => slide_one p hj _ _ hw) i κ

end CobordismSingularities.Structured

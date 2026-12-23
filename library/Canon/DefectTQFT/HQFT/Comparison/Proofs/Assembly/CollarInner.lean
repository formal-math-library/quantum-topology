/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.CollarEnds
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.PushMoved
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Glued
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RepsLevel
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.KernelWeight
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.CollarsSum
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CellsShift

/-!
# The collar of a coupon on its factor

On the rim a coupon has its factor, read at the outer end of its collar.  The collar, with the
values on its inner end those of the squeezed book, makes of it the factor of the coupon moved by
its element there.  In a finite set of degrees both factors are weights of morphisms of slits that
the pushes across the collar carry to each other, and each of the two sums of squared dimensions
cancels a vertex of the collar.

## Main results

* `FieldTheoryResults.CutExterior.Layout.colourDeg_collar_eq`: the degrees where a collar meets the book.
* `FurtherProofs.HQFTComparison.exists_collar_innerFactor`: the collar of a coupon.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem
open FieldTheoryResults.RimSystem FieldTheoryResults.PinchCollar
open scoped Classical

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior.Layout

open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (L : Layout w) {G : Type w'} [Group G]
  (ρ : PathDegree (CutBook w L.rects) G)

attribute [local instance] t2Space_openBook t2Space_rectsBook

/-- **An edge that a collar shares with the squeezed book has one degree.** -/
theorem colourDeg_collar_eq (c : Fin L.coupons) {v : ((L.segment c).doublePattern w).Space}
    {p : L.squeezedSet} (hv : v ∈ (L.collarOf c).edgeCentres) (hp : p ∈ L.cutPart.edgeCentres)
    (h : L.collar c v = L.cutIncl p) :
    colourDeg (ρ.comap (L.collar c)) (L.collarOf c) v =
      colourDeg (ρ.comap L.cutIncl) L.cutPart p := by
  obtain ⟨U, e, hU, h₁, h₂, -, -⟩ := L.exists_glued_bookCollarSystem
  obtain ⟨t, a, b, hab, rfl⟩ := (L.collarOf c).mem_edgeCentres.1 hv
  have hmem : toImage L.collar c ((L.collarOf c).edgeCentre t a b) ∈ L.collarPart.edgeCentres :=
    L.collarPart.mem_edgeCentres.2 ⟨FieldTheoryResults.RimSystem.imageIndex L.collarOf ⟨c, t⟩, a, b, hab,
      DFunLike.congr_fun (FieldTheoryResults.RimSystem.imageCell_index L.collarOf L.collar c t) _⟩
  rw [← colourDeg_imageSystem L.collarOf L.collar L.isAlone_collar
      (fun c => ((L.segment c).doublePattern w).isGlued_collarSystem id) hU h₂
      (ρ₂ := ρ.comap L.collarsIncl) (fun _ => rfl) (ρc := fun c => ρ.comap (L.collar c))
      (fun _ {_ _} _ => rfl) c hv,
    ← h₂.colourDeg_eq (ρ := ρ) (ρ₁ := ρ.comap L.collarsIncl) (fun _ => rfl) hU hmem,
    show L.collarsIncl (toImage L.collar c ((L.collarOf c).edgeCentre t a b)) = L.cutIncl p from h,
    h₁.colourDeg_eq (ρ := ρ) (ρ₁ := ρ.comap L.cutIncl) (fun _ => rfl) hU hp]

end FieldTheoryResults.CutExterior.Layout

namespace FieldTheoryResults.RimSystem

open DefectTQFT.SurgeryHQFT StateSum

variable {V : Type} [TopologicalSpace V] {B : Set V} {G : Type w'} [Group G] {k : Type*} [Field k]
  {J I₀ : Type*} (T : TetraSystem V B) (inner : Set V) (ρ : PathDegree V G)
  (gp gn : TetWeights k J I₀) (col : G → Finset J) (st : J → J → J → Finset I₀) (d : J → k) (q : k)

/-- The kernel of a collar takes out a factor of the values it counts. -/
theorem collarKernel_eq_mul (a : k) {f f' : (V → J) → (V → I₀) → k} (κ₀ : V → J) (τ₀ : V → I₀)
    (h : ∀ μ r, (∀ v ∈ T.edgeCentres, v ∉ inner → μ v ∈ col (colourDeg ρ T v)) →
      (∀ v ∈ inner, μ v = κ₀ v) → (∀ v ∈ inner, r v = τ₀ v) → f μ r = a * f' μ r) :
    collarKernel T inner ρ gp gn col st d q f κ₀ τ₀ =
      a * collarKernel T inner ρ gp gn col st d q f' κ₀ τ₀ := by
  rw [← collarKernel_mul]
  refine congrArg (_ * ·) (assignSum_congr fun μ hE hoff => congrArg (_ * ·)
    (assignSum_congr fun r _ hr => ?_))
  rw [h μ r (fun v hv hi => hE v (Finset.mem_filter.2 ⟨hv, hi⟩))
    (fun v hv => hoff v fun hv' => (Finset.mem_filter.1 hv').2 hv)
    fun v hv => hr v fun hv' => (Finset.mem_filter.1 hv').2 hv]

end FieldTheoryResults.RimSystem

namespace FieldTheoryResults.CouponRows

open DefectTQFT.SurgeryHQFT FieldTheoryResults.SurgeryHQFT

variable {G : Type w'} [Group G] {ι : Type} {J : Type*} (hi lo : ι → J)

/-- A moved row of slots, as slits. -/
theorem dualRow_ofFn_moveLabel (g : G) {N : ℕ} (a : Fin N → G × ι) :
    dualRow hi lo ((List.ofFn a).map (moveLabel g)) =
      List.ofFn fun j => ((g * (a j).1)⁻¹, hi (a j).2, lo (a j).2) := by
  rw [dualRow, List.map_ofFn, List.map_ofFn]
  rfl

/-- A row, from the row moved by `g`. -/
theorem dualRow_moveLabel_one (g : G) (l : List (G × ι)) :
    dualRow hi lo (l.map (moveLabel 1)) =
      (dualRow hi lo (l.map (moveLabel g))).map fun t => (t.1 * g, t.2) := by
  simp [dualRow, moveLabel, Function.comp_def, mul_assoc]

omit [Group G] in
/-- The cuts of cells, slot by slot. -/
theorem deg_cut_of_forall₂ {I₀ : Type*} {deg : J → G} {N : ℕ} (a : Fin N → G × J × J)
    (b : Fin N → Cell J I₀)
    (h : List.Forall₂ (fun t y => deg y.cut = t.1) (List.ofFn a) (List.ofFn b)) (j : Fin N) :
    deg (b j).cut = (a j).1 := by
  simpa using h.get (i := j) (by simp) (by simp)

end FieldTheoryResults.CouponRows

namespace FurtherProofs.HQFTComparison

open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior FieldTheoryResults.CouponRows FieldTheoryResults.CouponWeights
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple
open CategoryTheory.PivotalCategoryB (categoryDim)
open _root_.StateSum (scalarTraceForm assignSum)

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing
attribute [local instance] FieldTheoryResults.CutExterior.Layout.t2Space_openBook
  FieldTheoryResults.CutExterior.Layout.t2Space_rectsBook

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)
  [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  {P : Filling (Crossing.structure' hγ.anchor cr) φ}

omit [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] in
include hγ in
/-- The squared dimensions of the labels of one of the degrees add up to that of the category. -/
theorem sum_finLabel_sq {F : Finset G} (h1 : (1 : G) ∈ F) {g : G} (hg : g ∈ F) :
    ∑ z ∈ Finset.univ.filter (fun z : R.FinLabel F => _root_.StateSum.Graded.labelDeg F z = g),
        scalarTraceForm k (_root_.StateSum.Graded.label R.S F z) (𝟙 _) ^ 2 =
      categoryDim k (R.S 1) := by
  refine Eq.trans ?_ (_root_.StateSum.Graded.sum_fibre_label_sq hγ R.S h1)
  convert _root_.StateSum.Graded.sum_fibre_sq
    (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F) hγ
    (_root_.StateSum.Graded.covers_label R.isRepresentative F hg)
    (_root_.StateSum.Graded.covers_label R.isRepresentative F h1) using 2; rfl

variable (Q : SurgeryPresentation P)

/-- The rows on the inner end are the moved rows of the coupon when the cuts have their degrees
and the slits their labels. -/
theorem ofFn_innerRow_eq (κ : Choices hγ R dec P) {F : Finset G}
    (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F) (g : G)
    (c : Fin P.graph.coupons)
    {μ : ((Q.layout.segment c).doublePattern Q.word).Space → R.FinLabel F}
    (e : Bool) (a : Fin (P.graph.size c) → G × P.graph.Arc)
    (hd : ∀ j, _root_.StateSum.Graded.labelDeg F (μ ((Q.layout.segment c).innerSide Q.word
      ((j, .inr true), e) 2)) = (g * (a j).1)⁻¹)
    (hu : ∀ j, μ ((Q.layout.segment c).innerSide Q.word ((j, .inl true), e) 2) =
      upperIn hγ R dec P κ F hF (a j).2)
    (hl : ∀ j, μ ((Q.layout.segment c).innerSide Q.word ((j, .inl false), e) 0) =
      lowerIn hγ R dec P κ F hF (a j).2) :
    dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
        ((List.ofFn a).map (moveLabel g)) =
      List.ofFn ((Q.layout.segment c).innerRow Q.word (_root_.StateSum.Graded.labelDeg F) μ e) := by
  rw [dualRow_ofFn_moveLabel]
  exact congrArg List.ofFn (funext fun j => Prod.ext (hd j).symm (Prod.ext (hu j).symm (hl j).symm))

set_option maxHeartbeats 400000 in
/-- A function with the values of a factor of a coupon at values of the book on the inner end sees
only those at middles of edges and faces. -/
theorem eq_piecewise_of_partFactor (κ : Choices hγ R dec P) (c : Fin P.graph.coupons)
    (f : (((Q.layout.segment c).doublePattern Q.word).Space → R.Label) →
      (((Q.layout.segment c).doublePattern Q.word).Space → ℕ) → k)
    (hf : ∀ χ s, (∀ i i', couponCollar Q c (outerSide Q c i) = couponCollar Q c (outerSide Q c i') →
          χ (outerSide Q c i) = χ (outerSide Q c i')) →
        (∀ i i', couponCollar Q c (outerMiddle Q c i) = couponCollar Q c (outerMiddle Q c i') →
          s (outerMiddle Q c i) = s (outerMiddle Q c i')) →
        ∃ (χ' : P.bare.W → R.Label) (s' : P.bare.W → ℕ),
          (∀ b i m l, χ' (cellSide P.graph c b i m (l.succAbove 0) (l.succAbove 1)) =
            χ (outerSide Q c (b, i, m, l))) ∧
          (∀ b i m, s' (cellMiddle P.graph c b i m) = s (outerMiddle Q c (b, i, m))) ∧
          f χ s = partFactor hγ R dec P κ χ' s' c)
    (a : R.Label) {μ : ((Q.layout.segment c).doublePattern Q.word).Space → R.Label}
    {r : ((Q.layout.segment c).doublePattern Q.word).Space → ℕ}
    {χ : Q.layout.squeezedSet → R.Label} {s : Q.layout.squeezedSet → ℕ}
    (hμ : ∀ d l, μ ((Q.layout.segment c).innerSide Q.word d l) = χ (cutSide hγ Q c d l))
    (hr : ∀ d, r ((Q.layout.segment c).innerMiddle Q.word d) = s (cutMiddle hγ Q c d)) :
    f μ r = f ((Q.layout.collarOf c).edgeCentres.piecewise μ fun _ => a)
      ((Q.layout.collarOf c).faceCentres.piecewise r fun _ => 0) := by
  have hcμ := fun i i' => eq_of_couponCollar_eq hγ Q (μ := μ) (val := χ) hμ
    (outerSide_mem_edgeCentres Q c i) (outerSide_mem_edgeCentres Q c i')
  have hcr := fun i i' => eq_of_couponCollar_eq_middle hγ Q (r := r) (val := s) hr
    (outerMiddle_mem_faceCentres Q c i) (outerMiddle_mem_faceCentres Q c i')
  have hpμ : ∀ i, (Q.layout.collarOf c).edgeCentres.piecewise μ (fun _ => a) (outerSide Q c i) =
      μ (outerSide Q c i) := fun i =>
    Finset.piecewise_eq_of_mem _ _ _ (outerSide_mem_edgeCentres Q c i)
  have hpr : ∀ i, (Q.layout.collarOf c).faceCentres.piecewise r (fun _ => 0) (outerMiddle Q c i) =
      r (outerMiddle Q c i) := fun i =>
    Finset.piecewise_eq_of_mem _ _ _ (outerMiddle_mem_faceCentres Q c i)
  obtain ⟨χ₁, s₁, h₁, h₁', e₁⟩ := hf μ r hcμ hcr
  obtain ⟨χ₂, s₂, h₂, h₂', e₂⟩ := hf ((Q.layout.collarOf c).edgeCentres.piecewise μ fun _ => a)
    ((Q.layout.collarOf c).faceCentres.piecewise r fun _ => 0)
    (fun i i' he => by rw [hpμ, hpμ]; exact hcμ i i' he)
    (fun i i' he => by rw [hpr, hpr]; exact hcr i i' he)
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  exact partFactor_congr hγ R dec P κ c (fun b j m l => by rw [h₁, h₂, hpμ])
    fun b j m => by rw [h₁', h₂', hpr]

section Kernel

variable {κ : Choices hγ R dec P} {F : Finset G}
  (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)
  {c : Fin P.graph.coupons} {M : ℕ}
  (hN : ∀ a b e : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F e) ≤ M + 1)
  (ρc : PathDegree ((Q.layout.segment c).doublePattern Q.word).Space G)
  {μ₀ : ((Q.layout.segment c).doublePattern Q.word).Space → R.FinLabel F}
  {r₀ : ((Q.layout.segment c).doublePattern Q.word).Space → Fin (M + 1)}


set_option maxHeartbeats 400000 in
/-- **The collar on a function with the values of a factor**, in the finite model: the conditions
of the arcs times the collar on the factor at its outer end. -/
theorem collarKernel_eq_slitConds_mul (hcol : ∀ v ∈ (Q.layout.collarOf c).edgeCentres,
      colourDeg ρc (Q.layout.collarOf c) v ∈ F)
    (hin : ∀ j, (P.colouring.inElem c j)⁻¹ ∈ F)
    (f : (((Q.layout.segment c).doublePattern Q.word).Space → R.Label) →
      (((Q.layout.segment c).doublePattern Q.word).Space → ℕ) → k)
    (hf : ∀ χ s, (∀ i i', couponCollar Q c (outerSide Q c i) = couponCollar Q c (outerSide Q c i') →
        χ (outerSide Q c i) = χ (outerSide Q c i')) →
      (∀ i i', couponCollar Q c (outerMiddle Q c i) = couponCollar Q c (outerMiddle Q c i') →
        s (outerMiddle Q c i) = s (outerMiddle Q c i')) →
      ∃ (χ' : P.bare.W → R.Label) (s' : P.bare.W → ℕ),
        (∀ b i m l, χ' (cellSide P.graph c b i m (l.succAbove 0) (l.succAbove 1)) =
          χ (outerSide Q c (b, i, m, l))) ∧
        (∀ b i m, s' (cellMiddle P.graph c b i m) = s (outerMiddle Q c (b, i, m))) ∧
        f χ s = partFactor hγ R dec P κ χ' s' c)
    {χ : Q.layout.squeezedSet → R.Label} {s : Q.layout.squeezedSet → ℕ}
    {κ₀ : ((Q.layout.segment c).doublePattern Q.word).Space → R.Label}
    {τ₀ : ((Q.layout.segment c).doublePattern Q.word).Space → ℕ}
    (hκ : ∀ d l, κ₀ ((Q.layout.segment c).innerSide Q.word d l) = χ (cutSide hγ Q c d l))
    (hτ₀ : ∀ d, τ₀ ((Q.layout.segment c).innerMiddle Q.word d) = s (cutMiddle hγ Q c d))
    (hμ₀ : ∀ d l, R.incl F (μ₀ ((Q.layout.segment c).innerSide Q.word d l)) =
      χ (cutSide hγ Q c d l))
    (hr₀ : ∀ d, (r₀ ((Q.layout.segment c).innerMiddle Q.word d) : ℕ) = s (cutMiddle hγ Q c d)) :
    collarKernel (Q.layout.collarOf c) (Q.layout.collarInner c) ρc R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight (categoryDim k (R.S 1)) f κ₀ τ₀ =
      slitConds hγ R dec Q κ χ c *
        collarKernel (Q.layout.collarOf c) (Q.layout.collarInner c) ρc (R.model hN).gp
          (R.model hN).gn
          (fun a => Finset.univ.filter fun j => _root_.StateSum.Graded.labelDeg F j = a)
          (fun a b e => Finset.univ.filter fun i : Fin (M + 1) =>
            (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F e))
          (fun j => scalarTraceForm k (_root_.StateSum.Graded.label R.S F j) (𝟙 _))
          (categoryDim k (R.S 1))
          (outerFactor hγ R dec Q κ hF c) μ₀ r₀ := by
  let seg := Q.layout.segment c
  let T := Q.layout.collarOf c
  let j₀ : R.FinLabel F := lowerIn hγ R dec P κ F hF ⟨c, 0, P.graph.size_pos c⟩
  -- what `f` makes of values with those of the book on the inner end is at the middles alone
  let f' := fun (μ : (seg.doublePattern Q.word).Space → R.Label)
    (r : (seg.doublePattern Q.word).Space → ℕ) =>
    f (T.edgeCentres.piecewise μ fun _ => R.incl F j₀) (T.faceCentres.piecewise r fun _ => 0)
  have hf' : ∀ μ r, (∀ d l, μ (seg.innerSide Q.word d l) = χ (cutSide hγ Q c d l)) →
      (∀ d, r (seg.innerMiddle Q.word d) = s (cutMiddle hγ Q c d)) → f μ r = f' μ r :=
    fun μ r hμ hr => eq_piecewise_of_partFactor hγ R dec Q κ c f hf (R.incl F j₀) hμ hr
  refine ((collarKernel_eq_mul T (Q.layout.collarInner c) ρc R.gp R.gn R.labelsOfDegree _ R.weight
    (categoryDim k (R.S 1)) 1 (f' := f') κ₀ τ₀ fun μ r _ hμ hr =>
      (hf' μ r (fun d l => (hμ _ rfl).trans (hκ d l))
        fun d => (hr _ rfl).trans (hτ₀ d)).trans (one_mul _).symm).trans (one_mul _)).trans ?_
  have hcongr : ∀ ⦃μ μ' : (seg.doublePattern Q.word).Space → R.Label⦄
      ⦃r r' : (seg.doublePattern Q.word).Space → ℕ⦄, EqOn μ μ' ↑T.edgeCentres →
      EqOn r r' ↑T.faceCentres → f' μ r = f' μ' r' := fun μ μ' r r' hμ hr =>
    congrArg₂ f (funext fun v => piecewise_apply_congr _ _ fun h => hμ h)
      (funext fun v => piecewise_apply_congr _ _ fun h => hr h)
  refine (collarKernel_congr T _ ρc R.gp R.gn R.labelsOfDegree _ R.weight _ hcongr
    (κ' := fun v => R.incl F (μ₀ v))
    (fun v hv hi => ?_) (τ' := fun v => (r₀ v : ℕ)) fun v hv hi => ?_).trans
    ((collarKernel_reps_eq_model R hN T _ ρc hcol _ f' μ₀ r₀).trans
      (collarKernel_eq_mul T _ ρc _ _ _ _ _ _ _ μ₀ r₀ fun μ r _ hμ hr => ?_))
  · rcases (seg.mem_edgeCentres_iff Q.word v).1 hv with ⟨y, rfl⟩ | ⟨d, l, rfl⟩
    · exact absurd hi (seg.edgePoint_height_ne_zero Q.word y)
    · exact (hκ d l).trans (hμ₀ d l).symm
  · rcases (seg.mem_faceCentres_iff Q.word v).1 hv with ⟨y, rfl⟩ | ⟨d, rfl⟩
    · exact absurd hi (seg.facePoint_height_ne_zero Q.word y)
    · exact (hτ₀ d).trans (hr₀ d).symm
  · have hμ' : ∀ d l, R.incl F (μ (seg.innerSide Q.word d l)) = χ (cutSide hγ Q c d l) :=
      fun d l => by rw [hμ _ rfl, hμ₀]
    have hr' : ∀ d, (r (seg.innerMiddle Q.word d) : ℕ) = s (cutMiddle hγ Q c d) := fun d => by
      rw [hr _ rfl, hr₀]
    exact (hf' (fun v => R.incl F (μ v)) (fun v => (r v : ℕ)) hμ' hr').symm.trans
      (eq_slotsFactor_of_partFactor hγ R dec Q κ hF c hμ' hr' hin f hf)

variable (hshift : colourDeg ρc (Q.layout.collarOf c)
    ((Q.layout.segment c).edgePoint Q.word (.inl false)) = Q.shift c)
  (hdeg : ∀ d l, _root_.StateSum.Graded.labelDeg F
      (μ₀ ((Q.layout.segment c).innerSide Q.word d l)) =
    colourDeg ρc (Q.layout.collarOf c) ((Q.layout.segment c).innerSide Q.word d l))

include hshift hdeg in
/-- **With a cut of another degree** the collar on the factor at the outer end and the factor at
the inner end both vanish. -/
theorem collarKernel_outerFactor_of_cut (hcut : ¬ ((∀ j, _root_.StateSum.Graded.labelDeg F
          (μ₀ ((Q.layout.segment c).innerSide Q.word ((j, .inr true), false) 2)) =
        (Q.shift c * P.colouring.outElem c j)⁻¹) ∧
      ∀ j, _root_.StateSum.Graded.labelDeg F
          (μ₀ ((Q.layout.segment c).innerSide Q.word ((j, .inr true), true) 2)) =
        (Q.shift c * P.colouring.inElem c j)⁻¹)) :
    collarKernel (Q.layout.collarOf c) (Q.layout.collarInner c) ρc (R.model hN).gp (R.model hN).gn
        (fun a => Finset.univ.filter fun j => _root_.StateSum.Graded.labelDeg F j = a)
        (fun a b e => Finset.univ.filter fun i : Fin (M + 1) =>
          (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F e))
        (fun j => scalarTraceForm k (_root_.StateSum.Graded.label R.S F j) (𝟙 _))
        (categoryDim k (R.S 1))
        (outerFactor hγ R dec Q κ hF c) μ₀ r₀ =
      slotsFactor R.isRepresentative (fun j => R.finTraceDual j)
        (fun a b e (i : Fin (M + 1)) => R.B (R.incl F a) (R.incl F b) (R.incl F e) i)
        (fun a b e (i : Fin (M + 1)) => R.B' (R.incl F a) (R.incl F b) (R.incl F e) i)
        (deg := _root_.StateSum.Graded.labelDeg F)
        (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
        (movedMate hγ R dec P κ F hF (Q.shift c) c)
        ((Q.layout.segment c).innerFirst Q.word μ₀)
        (μ₀ ((Q.layout.segment c).innerGap Q.word false (Fin.last (Q.layout.segment c).size)))
        (List.ofFn ((Q.layout.segment c).innerCells Q.word μ₀ r₀ false))
        (List.ofFn ((Q.layout.segment c).innerCells Q.word μ₀ r₀ true)) := by
  let seg := Q.layout.segment c
  let T := Q.layout.collarOf c
  let deg : R.FinLabel F → G := _root_.StateSum.Graded.labelDeg F
  let g := Q.shift c
  refine Eq.trans ?_ (slotsFactor_eq_zero_of_cut _ _ _ (movedMate hγ R dec P κ F hF g c) _ _ _ _
    ?_).symm
  · refine (collarKernel_eq_mul T _ ρc _ _ _ _ _ _ 0 (f' := outerFactor hγ R dec Q κ hF c) μ₀ r₀
      fun μ r hμE hμ _ => ?_).trans (zero_mul _)
    rw [zero_mul]
    refine slotsFactor_eq_zero_of_cut _ _ _ _ _ _ _ _ ?_
    have hout : ∀ e j, deg (μ (seg.edgePoint Q.word (.inr (.inl ((j, true, e), false))))) =
        deg (μ₀ (seg.innerSide Q.word ((j, .inr true), e) 2)) * g := fun e j => by
      show _root_.StateSum.Graded.labelDeg F (μ _) = _root_.StateSum.Graded.labelDeg F (μ₀ _) * g
      rw [(Finset.mem_filter.1 (hμE _ ((seg.mem_edgeCentres_iff Q.word _).2 (.inl ⟨_, rfl⟩))
        (seg.edgePoint_height_ne_zero Q.word _))).2,
        (seg.colourDeg_edgePoint Q.word ρc (j, true, e)).1, hdeg]
      exact congrArg (_ * ·) hshift
    have hmove : ∀ {a b : G}, a * g = b⁻¹ → a = (g * b)⁻¹ := fun h => by
      rw [mul_inv_rev, ← h, mul_inv_cancel_right]
    by_contra hno
    obtain ⟨h₁, h₂⟩ := not_or.1 hno
    rw [not_not, Colouring.outputs, dualRow_ofFn_moveLabel, Layer.list] at h₁
    rw [not_not, Colouring.inputs, dualRow_ofFn_moveLabel, Layer.list] at h₂
    refine hcut ⟨fun j => hmove ?_, fun j => hmove ?_⟩
    · rw [← hout]
      exact (deg_cut_of_forall₂ _ _ h₁ j).trans (congrArg (·⁻¹) (one_mul _))
    · rw [← hout]
      exact (deg_cut_of_forall₂ _ _ h₂ j).trans (congrArg (·⁻¹) (one_mul _))
  · by_contra hno
    obtain ⟨h₁, h₂⟩ := not_or.1 hno
    rw [not_not, Colouring.outputs, dualRow_ofFn_moveLabel] at h₁
    rw [not_not, Colouring.inputs, dualRow_ofFn_moveLabel] at h₂
    exact hcut ⟨deg_cut_of_forall₂ _ _ h₁, deg_cut_of_forall₂ _ _ h₂⟩

set_option maxHeartbeats 400000 in
include hshift hdeg in
/-- **The collar on the factor at its outer end** is the factor at the inner end, with enough
degrees, when the cuts and slits there are those of the coupon. -/
theorem collarKernel_outerFactor (hc : categoryDim k (R.S 1) ≠ 0) {D : Finset G}
    (h1 : (1 : G) ∈ D) (hDF : ∀ {a b d : G}, a ∈ D → b ∈ D → d ∈ D → a * b * d ∈ F)
    (hinv : ∀ g ∈ F, g⁻¹ ∈ F)
    (hD : ∀ v ∈ (Q.layout.collarOf c).edgeCentres, colourDeg ρc (Q.layout.collarOf c) v ∈ D)
    (hσ : ∀ d, r₀ ((Q.layout.segment c).innerMiddle Q.word d) ∈
      Finset.univ.filter fun i : Fin (M + 1) => (i : ℕ) < R.rank
        (R.incl F (μ₀ ((Q.layout.segment c).innerSide Q.word d 0)))
        (R.incl F (μ₀ ((Q.layout.segment c).innerSide Q.word d 1)))
        (R.incl F (μ₀ ((Q.layout.segment c).innerSide Q.word d 2))))
    (hslit : ∀ j,
      (μ₀ ((Q.layout.segment c).innerSide Q.word ((j, .inl true), false) 2) =
          upperIn hγ R dec P κ F hF (P.graph.perm.symm ⟨c, j⟩) ∧
        μ₀ ((Q.layout.segment c).innerSide Q.word ((j, .inl false), false) 0) =
          lowerIn hγ R dec P κ F hF (P.graph.perm.symm ⟨c, j⟩)) ∧
      μ₀ ((Q.layout.segment c).innerSide Q.word ((j, .inl true), true) 2) =
          upperIn hγ R dec P κ F hF ⟨c, j⟩ ∧
        μ₀ ((Q.layout.segment c).innerSide Q.word ((j, .inl false), true) 0) =
          lowerIn hγ R dec P κ F hF ⟨c, j⟩)
    (hcut : (∀ j, _root_.StateSum.Graded.labelDeg F
          (μ₀ ((Q.layout.segment c).innerSide Q.word ((j, .inr true), false) 2)) =
        (Q.shift c * P.colouring.outElem c j)⁻¹) ∧
      ∀ j, _root_.StateSum.Graded.labelDeg F
          (μ₀ ((Q.layout.segment c).innerSide Q.word ((j, .inr true), true) 2)) =
        (Q.shift c * P.colouring.inElem c j)⁻¹) :
    collarKernel (Q.layout.collarOf c) (Q.layout.collarInner c) ρc (R.model hN).gp (R.model hN).gn
        (fun a => Finset.univ.filter fun j => _root_.StateSum.Graded.labelDeg F j = a)
        (fun a b e => Finset.univ.filter fun i : Fin (M + 1) =>
          (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F e))
        (fun j => scalarTraceForm k (_root_.StateSum.Graded.label R.S F j) (𝟙 _))
        (categoryDim k (R.S 1))
        (outerFactor hγ R dec Q κ hF c) μ₀ r₀ =
      slotsFactor R.isRepresentative (fun j => R.finTraceDual j)
        (fun a b e (i : Fin (M + 1)) => R.B (R.incl F a) (R.incl F b) (R.incl F e) i)
        (fun a b e (i : Fin (M + 1)) => R.B' (R.incl F a) (R.incl F b) (R.incl F e) i)
        (deg := _root_.StateSum.Graded.labelDeg F)
        (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F).mem
        (movedMate hγ R dec P κ F hF (Q.shift c) c)
        ((Q.layout.segment c).innerFirst Q.word μ₀)
        (μ₀ ((Q.layout.segment c).innerGap Q.word false (Fin.last (Q.layout.segment c).size)))
        (List.ofFn ((Q.layout.segment c).innerCells Q.word μ₀ r₀ false))
        (List.ofFn ((Q.layout.segment c).innerCells Q.word μ₀ r₀ true)) := by
  let seg := Q.layout.segment c
  let T := Q.layout.collarOf c
  let deg : R.FinLabel F → G := _root_.StateSum.Graded.labelDeg F
  let st : R.FinLabel F → R.FinLabel F → R.FinLabel F → Finset (Fin (M + 1)) := fun a b e =>
    Finset.univ.filter fun i : Fin (M + 1) =>
      (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F e)
  let g := Q.shift c
  have hL := _root_.StateSum.Graded.isLabelFamily_label R.isRepresentative F
  have hdim := fun j => _root_.StateSum.Graded.tr_id_ne_zero hL hγ j
  have hD₁ : ∀ {a : G}, a ∈ D → a ∈ F := fun ha => by simpa using hDF ha h1 h1
  have hD₂ : ∀ {a b : G}, a ∈ D → b ∈ D → a * b ∈ F := fun ha hb => by simpa using hDF ha hb h1
  have hcov : ∀ {a : G}, a ∈ F → _root_.StateSum.Graded.Covers γ deg
      (_root_.StateSum.Graded.label R.S F) a :=
    fun ha => _root_.StateSum.Graded.covers_label R.isRepresentative F ha
  have hside : ∀ d l, seg.innerSide Q.word d l ∈ T.edgeCentres := fun d l =>
    (seg.mem_edgeCentres_iff Q.word _).2 (.inr ⟨d, l, rfl⟩)
  have hts : dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
      ((P.colouring.outputs c).map (moveLabel g)) = List.ofFn (seg.innerRow Q.word deg μ₀ false) :=
    ofFn_innerRow_eq hγ R dec Q κ hF g c false (fun j => (P.colouring.outElem c j, _)) hcut.1
      (fun j => (hslit j).1.1) fun j => (hslit j).1.2
  have hus : dualRow (upperIn hγ R dec P κ F hF) (lowerIn hγ R dec P κ F hF)
      ((P.colouring.inputs c).map (moveLabel g)) = List.ofFn (seg.innerRow Q.word deg μ₀ true) :=
    ofFn_innerRow_eq hγ R dec Q κ hF g c true (fun j => (P.colouring.inElem c j, _)) hcut.2
      (fun j => (hslit j).2.1) fun j => (hslit j).2.2
  let h := colourDeg ρc T (seg.edgePoint Q.word (.inl true))
  have hg : g ∈ D := by
    rw [show g = colourDeg ρc T (seg.edgePoint Q.word (.inl false)) from (hshift).symm]
    exact hD _ ((seg.mem_edgeCentres_iff Q.word _).2 (.inl ⟨_, rfl⟩))
  have hh : h ∈ D := hD _ ((seg.mem_edgeCentres_iff Q.word _).2 (.inl ⟨_, rfl⟩))
  have hstB := R.isStateBases_model hN
  have hsd : ∀ d l, deg (μ₀ (seg.innerSide Q.word d l)) ∈ D := fun d l =>
    (congrArg (· ∈ D) (hdeg d l)).mpr (hD _ (hside d l))
  have hgap : ∀ e i, deg (μ₀ (seg.innerGap Q.word e i)) ∈ D := fun e i => by
    cases i using Fin.cases <;> exact hsd _ _
  have hstates : ∀ e, IsStateCells deg st (μ₀ (seg.innerGap Q.word false (Fin.last seg.size)))
      (List.ofFn (seg.innerRow Q.word deg μ₀ e)) (seg.innerFirst Q.word μ₀)
      (List.ofFn (seg.innerCells Q.word μ₀ r₀ e)) := fun e => by
    refine (isStateCells_ofFn deg st _ _ _ _).2 ⟨fun j => ?_, ?_⟩
    · rw [seg.leftSide_innerCells]
      exact isStateCell_innerCells Q.word seg μ₀ r₀ (deg := deg) hσ e j
    · rw [seg.leftSide_innerCells, seg.innerGap_last Q.word e false]
  have hcovered : ∀ {a b : G}, a ∈ D → b ∈ D → ∀ e,
      IsCellsCovered (_root_.StateSum.Graded.label R.S F) γ deg
        ((List.ofFn (seg.innerRow Q.word deg μ₀ e)).map fun t => (t.1 * b, t.2))
        (a * deg (μ₀ (seg.innerGap Q.word false (Fin.last seg.size))) * b) := fun ha hb e =>
    (isCellsCovered_moved hL.mem hstB (p := fun j => deg j ∈ D)
      (fun j hj => ⟨by simpa using hcov (hDF ha hj h1), by simpa using hcov (hDF hj hb h1),
        hcov (hDF ha hj hb)⟩) _ _ _ _ (hstates e) (hgap true 0) fun y hy => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
          exact ⟨hsd _ _, hsd _ _, hsd _ _, hsd _ _, hsd _ _⟩).1
  have key := sum_collar_slotsFactor R.isRepresentative (fun j => R.finTraceDual j) hL.mem
    (fun _ _ a b => _root_.StateSum.scalarTraceForm_comp_comm k a b)
    (fun y y' h => Reps.finLabel_separates hγ y y' h) hL
    (fun a b c => R.isDualPair_cutoff (hN a b c)) (fun j => hcov (hinv _ j.1.2)) hstB
    (FieldTheoryResults.CouponRows.B_eq_zero_of_notMem R) hdim Q.word seg ρc
    (g := g) (h := h) (hshift) rfl
    (sum_finLabel_sq hγ R (hD₁ h1) (hD₁ hg)) (sum_finLabel_sq hγ R (hD₁ h1) (hD₁ hh))
    (fun a b => by
      simp only [_root_.StateSum.scalarTraceForm_id k hγ.unit_end,
        PivotalCategoryB.scalarDim_tensor k hγ.unit_end])
    hdeg hσ hts hus (dualRow_moveLabel_one _ _ _ _) (dualRow_moveLabel_one _ _ _ _)
    (movedMate hγ R dec P κ F hF g c)
    (couponMate hγ R dec P κ F hF c)
    (fun z hz e e' Y => pushCuts_movedMate hγ R dec P κ F hF g z hz c e e' Y)
    (hcov (hD₂ (hgap true 0) hg))
    (mul_assoc h _ g ▸ hcov (hDF hh (hgap true 0) hg))
    (hcov (hD₂ (hgap false _) hg))
    (mul_assoc h _ g ▸ hcov (hDF hh (hgap false _) hg))
    (fun t ht => by
      rw [hus] at ht
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ht
      exact ⟨hcov (hD₁ (hsd _ _)), hcov (hinv _ (hD₁ (hsd _ _)))⟩)
    (by rw [hus]; simpa [Function.comp_def] using hcovered h1 h1 true)
    (by rw [dualRow_moveLabel_one _ _ (Q.shift c), hts]; simpa using hcovered h1 hg false)
    (by rw [dualRow_moveLabel_one _ _ (Q.shift c), hus]; simpa using hcovered h1 hg true)
    (by rw [dualRow_moveLabel_one _ _ (Q.shift c), hts, ← mul_assoc]; exact hcovered hh hg false)
    (by rw [dualRow_moveLabel_one _ _ (Q.shift c), hus, ← mul_assoc]; exact hcovered hh hg true)
    (categoryDim k (R.S 1)) (outerFactor hγ R dec Q κ hF c) (fun μ r _ _ _ => rfl)
  refine Eq.trans key ?_
  field_simp
  rfl

end Kernel

set_option maxHeartbeats 800000 in
/-- **What the collar of a coupon makes of its factor on the rim** is its factor on the squeezed
book, in every large enough finite set of degrees closed under inverses, when the edge at the
bottom of the collar has the degree of the element of the coupon. -/
theorem exists_collar_innerFactor (hc : categoryDim k (R.S 1) ≠ 0)
    (ρ : PathDegree (OpenBook.CutBook Q.word Q.layout.rects) G)
    (hshift : ∀ c, colourDeg (ρ.comap (couponCollar Q c)) (Q.layout.collarOf c)
      ((Q.layout.segment c).edgePoint Q.word (.inl false)) = Q.shift c) :
    ∃ F₀ : Finset G, ∀ F, F₀ ⊆ F → (∀ g ∈ F, g⁻¹ ∈ F) → ∀ (κ : Choices hγ R dec P)
      (hF : ∀ a, (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)
      (c : Fin P.graph.coupons)
      (f : (((Q.layout.segment c).doublePattern Q.word).Space → R.Label) →
        (((Q.layout.segment c).doublePattern Q.word).Space → ℕ) → k),
      (∀ χ s, (∀ i i', couponCollar Q c (outerSide Q c i) = couponCollar Q c (outerSide Q c i') →
          χ (outerSide Q c i) = χ (outerSide Q c i')) →
        (∀ i i', couponCollar Q c (outerMiddle Q c i) = couponCollar Q c (outerMiddle Q c i') →
          s (outerMiddle Q c i) = s (outerMiddle Q c i')) →
        ∃ (χ' : P.bare.W → R.Label) (s' : P.bare.W → ℕ),
          (∀ b i m l, χ' (cellSide P.graph c b i m (l.succAbove 0) (l.succAbove 1)) =
            χ (outerSide Q c (b, i, m, l))) ∧
          (∀ b i m, s' (cellMiddle P.graph c b i m) = s (outerMiddle Q c (b, i, m))) ∧
          f χ s = partFactor hγ R dec P κ χ' s' c) →
      ∀ χ s, (∀ p ∈ Q.layout.cutPart.edgeCentres,
          χ p ∈ R.labelsOfDegree (colourDeg (ρ.comap Q.layout.cutIncl) Q.layout.cutPart p)) →
        (∀ p ∈ Q.layout.cutPart.faceCentres, s p ∈ stateSet Q.layout.cutPart
          (fun a b e => Finset.range (R.rank a b e)) χ p) →
        ∀ (κ₀ : ((Q.layout.segment c).doublePattern Q.word).Space → R.Label)
          (τ₀ : ((Q.layout.segment c).doublePattern Q.word).Space → ℕ),
          (∀ p ∈ Q.layout.cutPart.edgeCentres, ∀ v ∈ (Q.layout.collarOf c).edgeCentres,
            Q.layout.collar c v = Q.layout.cutIncl p → κ₀ v = χ p) →
          (∀ p ∈ Q.layout.cutPart.faceCentres, ∀ v ∈ (Q.layout.collarOf c).faceCentres,
            Q.layout.collar c v = Q.layout.cutIncl p → τ₀ v = s p) →
          (categoryDim k (R.S 1))⁻¹ ^ 2 *
            assignSum (fun p => R.labelsOfDegree
                (colourDeg (ρ.comap (couponCollar Q c)) (Q.layout.collarOf c) p))
              ((Q.layout.collarOf c).edgeCentres.filter fun v => v ∉ Q.layout.collarInner c) κ₀
              (fun μ => (∏ p ∈ (Q.layout.collarOf c).edgeCentres.filter
                  fun v => v ∉ Q.layout.collarInner c, R.weight (μ p)) *
                assignSum (stateSet (Q.layout.collarOf c)
                    (fun a b e => Finset.range (R.rank a b e)) μ)
                  ((Q.layout.collarOf c).faceCentres.filter fun v => v ∉ Q.layout.collarInner c)
                  τ₀ fun r => f μ r * ∏ t, cellWeight (Q.layout.collarOf c) R.gp R.gn t μ r) =
            innerFactor hγ R dec Q κ F hF χ s c := by
  let D : Finset G := insert 1 (Finset.univ.biUnion fun c : Fin P.graph.coupons =>
    (Q.layout.collarOf c).edgeCentres.image
      (colourDeg (ρ.comap (couponCollar Q c)) (Q.layout.collarOf c)))
  refine ⟨((D ×ˢ D ×ˢ D).image fun p => p.1 * p.2.1 * p.2.2) ∪
    Finset.univ.image (fun a : P.graph.Arc => (P.colouring.inElem a.1 a.2)⁻¹),
    fun F hF₀ hinv κ hF c f hf χ s hχ hs κ₀ τ₀ hκ₀ hτ₀ => ?_⟩
  let seg := Q.layout.segment c
  let T := Q.layout.collarOf c
  let ρc := ρ.comap (couponCollar Q c)
  let deg : R.FinLabel F → G := _root_.StateSum.Graded.labelDeg F
  have hDF : ∀ {a b d : G}, a ∈ D → b ∈ D → d ∈ D → a * b * d ∈ F := fun ha hb hd =>
    hF₀ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(_, _, _), Finset.mem_product.2
      ⟨ha, Finset.mem_product.2 ⟨hb, hd⟩⟩, rfl⟩))
  have h1 : (1 : G) ∈ D := Finset.mem_insert_self _ _
  have hD₁ : ∀ {a : G}, a ∈ D → a ∈ F := fun ha => by simpa using hDF ha h1 h1
  have hD : ∀ v ∈ T.edgeCentres, colourDeg ρc T v ∈ D := fun v hv => Finset.mem_insert_of_mem
    (Finset.mem_biUnion.2 ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ hv⟩)
  have hside : ∀ d l, seg.innerSide Q.word d l ∈ T.edgeCentres := fun d l =>
    (seg.mem_edgeCentres_iff Q.word _).2 (.inr ⟨d, l, rfl⟩)
  have hmid : ∀ d, seg.innerMiddle Q.word d ∈ T.faceCentres := fun d =>
    (seg.mem_faceCentres_iff Q.word _).2 (.inr ⟨d, rfl⟩)
  have hcutMid : ∀ d, cutMiddle hγ Q c d ∈ Q.layout.cutPart.faceCentres := fun d =>
    Q.layout.cutPart.mem_faceCentres.2 ⟨_, _, rfl⟩
  -- the values on the inner end, in the finite family
  let j₀ : R.FinLabel F := lowerIn hγ R dec P κ F hF ⟨c, 0, P.graph.size_pos c⟩
  let κ' : (seg.doublePattern Q.word).Space → R.FinLabel F := fun v => finLabel R F j₀ (κ₀ v)
  obtain ⟨M, hM⟩ := R.exists_rank_le F
  have hN : ∀ a b e : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F e) ≤ M + 1 :=
    fun a b e => (hM a b e).trans M.le_succ
  let τ' : (seg.doublePattern Q.word).Space → Fin (M + 1) := fun v =>
    ⟨min (τ₀ v) M, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hκ : ∀ d l, κ₀ (seg.innerSide Q.word d l) = χ (cutSide hγ Q c d l) := fun d l =>
    hκ₀ _ (Q.layout.cutPart.sideCentre_mem _ l) _ (hside d l) (Q.layout.collar_innerSide c d l)
  have hκdeg : ∀ d l, (κ₀ (seg.innerSide Q.word d l)).1 =
      colourDeg ρc T (seg.innerSide Q.word d l) := fun d l =>
    (congrArg Sigma.fst (hκ d l)).trans
      ((R.mem_labelsOfDegree.1 (hχ _ (Q.layout.cutPart.sideCentre_mem _ l))).trans
        (Q.layout.colourDeg_collar_eq ρ c (hside d l) (Q.layout.cutPart.sideCentre_mem _ l)
          (Q.layout.collar_innerSide c d l)).symm)
  have hincl : ∀ d l, R.incl F (κ' (seg.innerSide Q.word d l)) = κ₀ (seg.innerSide Q.word d l) :=
    fun d l => by
    have h : (κ₀ (seg.innerSide Q.word d l)).1 ∈ F := hκdeg d l ▸ hD₁ (hD _ (hside d l))
    simp only [κ', finLabel, dif_pos h]
    rfl
  have hκ' : ∀ d l, R.incl F (κ' (seg.innerSide Q.word d l)) = χ (cutSide hγ Q c d l) :=
    fun d l => (hincl d l).trans (hκ d l)
  have hdeg : ∀ d l, deg (κ' (seg.innerSide Q.word d l)) =
      colourDeg ρc T (seg.innerSide Q.word d l) := fun d l =>
    (congrArg Sigma.fst (hincl d l)).trans (hκdeg d l)
  have hrank : ∀ d, s (cutMiddle hγ Q c d) < R.rank (R.incl F (κ' (seg.innerSide Q.word d 0)))
      (R.incl F (κ' (seg.innerSide Q.word d 1))) (R.incl F (κ' (seg.innerSide Q.word d 2))) :=
    fun d => by
    rw [hκ', hκ', hκ']
    exact Finset.mem_range.1 ((Finset.ext_iff.1 (stateSet_faceCentre Q.layout.cutPart
      (fun a b e => Finset.range (R.rank a b e)) χ _ _) _).1 (hs _ (hcutMid d)))
  have hτ : ∀ d, (τ' (seg.innerMiddle Q.word d) : ℕ) = s (cutMiddle hγ Q c d) := fun d => by
    show min _ M = _
    rw [hτ₀ _ (hcutMid d) _ (hmid d) (Q.layout.collar_innerMiddle c d)]
    exact min_eq_left ((hrank d).le.trans (hM _ _ _))
  have hσ : ∀ d, τ' (seg.innerMiddle Q.word d) ∈ Finset.univ.filter
      fun i : Fin (M + 1) => (i : ℕ) < R.rank (R.incl F (κ' (seg.innerSide Q.word d 0)))
        (R.incl F (κ' (seg.innerSide Q.word d 1))) (R.incl F (κ' (seg.innerSide Q.word d 2))) :=
    fun d => by simpa [hτ] using hrank d
  have hin : ∀ j, (P.colouring.inElem c j)⁻¹ ∈ F := fun j => hF₀ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨⟨c, j⟩, Finset.mem_univ _, rfl⟩))
  have hτ₀' : ∀ d, τ₀ (seg.innerMiddle Q.word d) = s (cutMiddle hγ Q c d) := fun d =>
    hτ₀ _ (hcutMid d) _ (hmid d) (Q.layout.collar_innerMiddle c d)
  rw [innerFactor_eq_slotsFactor hγ R dec Q κ hF c hκ' hτ]
  refine Eq.trans ?_ ((collarKernel_eq_slitConds_mul hγ R dec Q hF hN ρc
    (fun v hv => hD₁ (hD v hv)) hin f hf hκ hτ₀' hκ' hτ).trans ?_)
  · rw [collarKernel, Q.layout.card_vertexPoints_filter_collarInner c]
  by_cases hP : slitConds hγ R dec Q κ χ c = 0
  · rw [hP, zero_mul, zero_mul]
  refine congrArg₂ (· * ·) rfl ?_
  -- the labels of the slits
  obtain ⟨hP₁, hP₂⟩ := mul_ne_zero_iff.1 hP
  have hlab : ∀ {l : R.Label} {d i}, (h : l.1 ∈ F) → χ (cutSide hγ Q c d i) = l →
      κ' (seg.innerSide Q.word d i) = ⟨⟨l.1, h⟩, l.2⟩ := fun h e =>
    R.incl_injective F ((hκ' _ _).trans e)
  have hslit : ∀ j,
      (κ' (seg.innerSide Q.word ((j, .inl true), false) 2) =
          upperIn hγ R dec P κ F hF (P.graph.perm.symm ⟨c, j⟩) ∧
        κ' (seg.innerSide Q.word ((j, .inl false), false) 0) =
          lowerIn hγ R dec P κ F hF (P.graph.perm.symm ⟨c, j⟩)) ∧
      κ' (seg.innerSide Q.word ((j, .inl true), true) 2) = upperIn hγ R dec P κ F hF ⟨c, j⟩ ∧
        κ' (seg.innerSide Q.word ((j, .inl false), true) 0) =
          lowerIn hγ R dec P κ F hF ⟨c, j⟩ := fun j => by
    have e₁ := Finset.prod_ne_zero_iff.1 hP₁ j (Finset.mem_univ _)
    have e₂ := Finset.prod_ne_zero_iff.1 hP₂ j (Finset.mem_univ _)
    simp only [ne_eq, ite_eq_right_iff, not_forall] at e₁ e₂
    obtain ⟨⟨a₁, b₁⟩, -⟩ := e₁
    obtain ⟨⟨a₂, b₂⟩, -⟩ := e₂
    exact ⟨⟨hlab (hF _).1 a₁, hlab (hF _).2 b₁⟩, hlab (hF _).1 a₂, hlab (hF _).2 b₂⟩
  by_cases hcut : (∀ j, deg (κ' (seg.innerSide Q.word ((j, .inr true), false) 2)) =
      (Q.shift c * P.colouring.outElem c j)⁻¹) ∧
    ∀ j, deg (κ' (seg.innerSide Q.word ((j, .inr true), true) 2)) =
      (Q.shift c * P.colouring.inElem c j)⁻¹
  · exact collarKernel_outerFactor hγ R dec Q hF hN ρc (hshift c) hdeg hc h1 hDF hinv hD hσ hslit
      hcut
  · exact collarKernel_outerFactor_of_cut hγ R dec Q hF hN ρc (hshift c) hdeg hcut

end FurtherProofs.HQFTComparison

end

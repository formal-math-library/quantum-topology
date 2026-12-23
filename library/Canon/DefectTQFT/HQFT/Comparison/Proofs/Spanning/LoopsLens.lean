/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Middles
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Realisation
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Natural
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LensSum
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RimDouble
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RimSigns

/-!
# The lens at the rim of a graph with one coupon

The double of the standard segment lies over the incoming end of an exterior of a graph with one
coupon.  So an exterior system of the rim has one with the collar of the double pushed in, with
degree one at the sides to the private vertices, and a rim functional of the values of the new
system is the kernel of the collar on those of the old.

## Main definitions

* `FurtherProofs.HQFTComparison.doublePole`: the bottom and the top of the double of a segment.

## Main results

* `FurtherProofs.HQFTComparison.ExteriorSystem.exists_lens_rim`: the new system and its sum.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat HQFT HQFT.StateSum
open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior HQFTExterior
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open FieldTheoryResults.PinchCollar (Segment)
open scoped Manifold Classical

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

section Sides

variable {G : Type w'} [Group G] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {s : Segment n} {M : Type} [TopologicalSpace M] {B : Set M}
  {E : TetraSystem M B} {f : C(s.DoublePoint, M)} {σ : PathDegree M G}
  {ρ : PathDegree (s.doublePattern w).Space G}

/-- The bottom, `false`, or the top of the double. -/
def doublePole (s : Segment n) (w : List (Fin (n - 1) × Bool)) (v : Bool) : s.DoublePoint :=
  s.doubleTri w (s.halfCell (⟨0, s.size_pos⟩, false, true))
    (stdSimplex.vertex (bif v then 2 else 0))

/-- Over the bottom and the top the collar of the double has thickness one. -/
theorem moved_doublePole (v : Bool) : (s.doublePattern w).moved (doublePole s w v) = 1 := by
  show (s.doublePattern w).weight false _ + (s.doublePattern w).weight true _ = 1
  rw [doublePole, s.weight_doubleTri, s.weight_doubleTri]
  cases v <;> simp [Segment.cellCorner]

/-- **The side to a private vertex** stays over the bottom or over the top, and its degree is that
of the way from the inner end at the bottom, and to it at the top. -/
theorem exists_colourDeg_privateEdge (ρ : PathDegree (s.doublePattern w).Space G) (v : Bool) :
    ∃ (a b : (s.doublePattern w).Space) (p : Path a b),
      colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl v)) = ρ.deg p ∧
      (∀ t, (p t).1.1 = doublePole s w v) ∧ a.1.2 = (bif v then 1 else 0) ∧
        b.1.2 = bif v then 0 else 1 := by
  have hab : (bif v then 2 else 0 : Fin 4) < bif v then 3 else 1 := by cases v <;> decide
  refine ⟨_, _, _, colourDeg_edgeCentre _ _ ((s.doublePattern w).isGlued_collarSystem id) hab,
    fun u => ?_, ?_, ?_⟩
  · show (((s.doublePattern w).collarSystem id).cell _ (TetraSystem.edgeCurve _ _ u)).1.1 = _
    rw [s.cell_halfCorner, TetraSystem.map_edgeCurve]
    have hself : ∀ i : Fin 3, TetraSystem.edgeCurve i i u = stdSimplex.vertex i := fun i => by
      show stdSimplex.map ![i, i] _ = _
      rw [show (![i, i] : Fin 2 → Fin 3) = (fun _ : Fin 1 => i) ∘ fun _ => 0 from
        funext fun l => by fin_cases l <;> rfl, ← stdSimplex.map_comp_apply,
        Subsingleton.elim (stdSimplex.map _ _) (stdSimplex.vertex (0 : Fin 1)),
        stdSimplex.map_vertex]
    cases v <;> exact congrArg (s.doubleTri w _) (hself _)
  all_goals
    rw [s.cell_halfCorner]
    cases v <;> simp

/-- **The sides to the private vertices have degree one** if the degrees are those of a map of the
double. -/
theorem colourDeg_privateEdge
    (hρ : ∀ {a b}, a ∈ (s.doublePattern w).ends → b ∈ (s.doublePattern w).ends →
      ∀ p : Path a b, ρ.deg p =
        σ.deg (p.map (f.continuous.comp (continuous_fst.comp continuous_subtype_val))))
    (v : Bool) :
    colourDeg ρ ((s.doublePattern w).collarSystem id) (s.edgePoint w (.inl v)) = 1 := by
  obtain ⟨a, b, p, h, hp, ha, hb⟩ := exists_colourDeg_privateEdge ρ v
  have h₀ : a.1.1 = _ := (congrArg (fun z => z.1.1) p.source).symm.trans (hp 0)
  have h₁ : b.1.1 = _ := (congrArg (fun z => z.1.1) p.target).symm.trans (hp 1)
  rw [h, hρ]
  · exact PathDegree.deg_eq_one_of_const _ _ fun u => congrArg f ((hp u).trans h₀.symm)
  all_goals
    refine (s.doublePattern w).mem_ends_iff.2 ?_
    simp only [h₀, h₁, moved_doublePole, ha, hb]
    cases v <;> simp

/-- The middle of a side of a face. -/
theorem map_barycenter_side (l : Fin 3) :
    stdSimplex.map l.succAbove (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) =
      TetraSystem.edgeMiddle (l.succAbove 0) (l.succAbove 1) := by
  refine congrArg (fun g => stdSimplex.map g _) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The ends of a side of a face are in order. -/
theorem succAbove_side_lt (i : Fin 4) (l : Fin 3) :
    i.succAbove (l.succAbove 0) < i.succAbove (l.succAbove 1) :=
  Fin.strictMono_succAbove i (Fin.strictMono_succAbove l Fin.zero_lt_one)

/-- The middle of a side of a face on the double. -/
theorem edgeCentre_innerSide {d : s.Cell × Bool} {a : Fin E.card × Fin 4}
    (ha : ∀ q, FieldTheoryResults.Orbifold.faceMapping E a q = f (s.doubleTri w d q)) (l : Fin 3) :
    E.edgeCentre a.1 (a.2.succAbove (l.succAbove 0)) (a.2.succAbove (l.succAbove 1)) =
      f (s.innerSide w d l).1.1 := by
  show E.cell a.1 (TetraSystem.edgeMiddle _ _) = _
  rw [← TetraSystem.map_edgeMiddle, ← map_barycenter_side]
  exact ha _

/-- **A side on the inner end has the degree that it has under the double.** -/
theorem colourDeg_innerSide
    (hρ : ∀ {a b}, a ∈ range (s.doublePattern w).inner → b ∈ range (s.doublePattern w).inner →
      ∀ p : Path a b, ρ.deg p =
        σ.deg (p.map (f.continuous.comp (continuous_fst.comp continuous_subtype_val))))
    (hE : E.IsGlued) {d : s.Cell × Bool} {a : Fin E.card × Fin 4}
    (ha : ∀ q, FieldTheoryResults.Orbifold.faceMapping E a q = f (s.doubleTri w d q)) (l : Fin 3) :
    colourDeg ρ ((s.doublePattern w).collarSystem id) (s.innerSide w d l) =
      colourDeg σ E
        (E.edgeCentre a.1 (a.2.succAbove (l.succAbove 0)) (a.2.succAbove (l.succAbove 1))) := by
  let φ₀ : Fin ((s.doublePattern w).collarSystem id).card × Fin 4 :=
    (s.doublePattern w).innerFace id (s.doubleIndex d)
  have hc : ∀ q,
      ((s.doublePattern w).collarSystem id).cell φ₀.1 (stdSimplex.map φ₀.2.succAbove q) =
      (s.doublePattern w).inner (s.doubleTri w d q) := fun q => by
    rw [← s.doublePattern_tri w d]
    exact (s.doublePattern w).cell_innerFace id (s.doubleIndex d) q
  have hpt : ((s.doublePattern w).collarSystem id).edgeCentre φ₀.1
      (φ₀.2.succAbove (l.succAbove 0))
      (φ₀.2.succAbove (l.succAbove 1)) = s.innerSide w d l := by
    show ((s.doublePattern w).collarSystem id).cell φ₀.1 (TetraSystem.edgeMiddle _ _) = _
    rw [← TetraSystem.map_edgeMiddle, hc, ← map_barycenter_side]
    rfl
  rw [← hpt, colourDeg_edgeCentre _ _ ((s.doublePattern w).isGlued_collarSystem id)
      (succAbove_side_lt φ₀.2 l),
    colourDeg_edgeCentre _ _ hE (succAbove_side_lt a.2 l), hρ ?_ ?_]
  · refine PathDegree.deg_eq_of_apply_eq _ _ _ fun u => ?_
    show f (((s.doublePattern w).collarSystem id).cell φ₀.1 (TetraSystem.edgeCurve _ _ u)).1.1 =
      E.cell a.1 (TetraSystem.edgeCurve _ _ u)
    rw [← TetraSystem.map_edgeCurve φ₀.2.succAbove, hc,
      ← TetraSystem.map_edgeCurve a.2.succAbove]
    exact (ha _).symm
  all_goals rw [← stdSimplex.map_vertex, hc]; exact mem_range_self _

/-- **The states of a face on the double** are those of its sides. -/
theorem stateSet_innerMiddle {J I₀ : Type*} (st : J → J → J → Finset I₀) (μ : M → J)
    {d : s.Cell × Bool} {a : Fin E.card × Fin 4}
    (ha : ∀ q, FieldTheoryResults.Orbifold.faceMapping E a q = f (s.doubleTri w d q)) :
    stateSet E st μ (E.faceCentre a.1 a.2) =
      st (μ (f (s.innerSide w d 0).1.1)) (μ (f (s.innerSide w d 1).1.1))
        (μ (f (s.innerSide w d 2).1.1)) := by
  rw [stateSet_faceCentre, ← edgeCentre_innerSide ha 0, ← edgeCentre_innerSide ha 1,
    ← edgeCentre_innerSide ha 2]
  rfl

end Sides

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A}
  {P : Filling (Crossing.structure' hγ.anchor cr) φ}

/-- **The double lies on the rim with the signs of the exterior system.** -/
theorem ExteriorSystem.exists_free_doubleTri (E : ExteriorSystem (graphRim hγ R dec P))
    (c : Fin P.graph.coupons)
    (d : (wholeSegment (P.graph.size_pos c)).Cell × Bool) :
    ∃ a, E.system.mate a = none ∧
      (∀ q, E.exterior.place (FieldTheoryResults.Orbifold.faceMapping E.system a q) =
        (rimDouble P.graph c
          ((wholeSegment (P.graph.size_pos c)).doubleTri [] d q) : P.bare.W)) ∧
      E.system.outgoing a = (wholeSegment (P.graph.size_pos c)).cellPositive d := by
  obtain ⟨⟨k, κ⟩, e⟩ := d
  obtain ⟨m, rfl⟩ := cellKind.surjective κ
  obtain ⟨i, hi⟩ := exists_graphRim_face_eq hγ R dec P ⟨c, !e, k, m⟩
  obtain ⟨q', hq'⟩ : ∃ f : stdSimplex ℝ (Fin 3) → E.exterior.cob.W, ∀ q,
      E.exterior.place (f q) = (rimDouble P.graph c
        ((wholeSegment (P.graph.size_pos c)).doubleTri [] ((k, cellKind m), e) q) : P.bare.W) :=
    ⟨fun q => E.exterior.cob.incl₀ (E.exterior.endHomeomorph.symm (rimDouble P.graph c
        ((wholeSegment (P.graph.size_pos c)).doubleTri [] ((k, cellKind m), e) q))),
      fun q => congrArg Subtype.val (E.exterior.endHomeomorph.apply_symm_apply _)⟩
  have hsheet : ∀ q, E.exterior.place (q' q) = rimSheet P.graph c (!e)
      (stdFace (P.graph.size_pos c) (cellTriangle k m) q) :=
    fun q => (hq' q).trans (rimDouble_doubleTri P.graph c k m e q)
  obtain ⟨a, ha, haf⟩ : q' ∈ FieldTheoryResults.Orbifold.freeFaces E.system :=
    E.freeFaces_eq.ge (Or.inl ⟨i, fun q => (hsheet q).trans (DFunLike.congr_fun hi q).symm⟩)
  refine ⟨a, ha, fun q => (congrArg _ (congrFun haf q)).trans (hq' q), ?_⟩
  rw [E.outgoing_rimFace c (!e) k m ha fun q => (congrArg _ (congrFun haf q)).trans (hsheet q)]
  fin_cases m <;> cases e <;> rfl

/-- **The free faces are on the double or on the mark.** -/
theorem ExteriorSystem.free_face_cases (E : ExteriorSystem (graphRim hγ R dec P))
    (c : Fin P.graph.coupons) [Subsingleton (Fin P.graph.coupons)]
    {a : Fin E.system.card × Fin 4} (ha : E.system.mate a = none) :
    (∀ q, FieldTheoryResults.Orbifold.faceMapping E.system a q ∈ range E.exterior.cob.incl₁) ∨
      ∃ d, ∀ q, E.exterior.place (FieldTheoryResults.Orbifold.faceMapping E.system a q) =
        (rimDouble P.graph c
          ((wholeSegment (P.graph.size_pos c)).doubleTri [] d q) : P.bare.W) := by
  rcases E.freeFaces_eq.le ⟨a, ha, rfl⟩ with ⟨i, hi⟩ | ⟨t, ht⟩
  · obtain ⟨⟨c', b, k, m⟩, hi'⟩ := (Fintype.equivFin (RimIndex P.graph)).surjective i
    obtain rfl := Subsingleton.elim c' c
    refine Or.inr ⟨(cellPlace (P.graph.size_pos c') k m, !b), fun q => ?_⟩
    rw [hi q, rimDouble_doubleTri, Bool.not_not, ← hi']
    exact DFunLike.congr_fun (congrArg (rimFace P.graph) (Equiv.symm_apply_apply _ _)) q
  · exact Or.inl fun q => ⟨t.toSingular q, congrFun ht q⟩

/-- The values at the rim read on the double. -/
theorem eqOn_extend_rim {β : Type*} (E : ExteriorSystem (graphRim hγ R dec P))
    (c : Fin P.graph.coupons) [Subsingleton (Fin P.graph.coupons)]
    {f : (wholeSegment (P.graph.size_pos c)).DoublePoint → E.exterior.cob.W}
    (hat : ∀ y, E.exterior.place (f y) = rimDouble P.graph c y)
    {g' : (wholeSegment (P.graph.size_pos c)).DoublePoint → E.exterior.cob.W}
    (hg : ∀ y, f y = g' y) (χ : E.exterior.cob.W → β) (e : P.bare.W → β) :
    EqOn (extend E.exterior.place χ e)
      (extend (fun y => (rimDouble P.graph c y : P.bare.W)) (fun y => χ (g' y)) e)
      (frontier (graphBody P.graph)) := fun y hy => by
  obtain ⟨z, hz⟩ := surjective_rimDouble P.graph c ⟨y, hy⟩
  obtain rfl : (rimDouble P.graph c z : P.bare.W) = y := congrArg Subtype.val hz
  have hplace : Injective E.exterior.place := E.exterior.isClosedEmbedding.injective
  have hfac : FactorsThrough (fun y => χ (g' y))
      fun y => (rimDouble P.graph c y : P.bare.W) := fun z z' h => congrArg χ (hplace (by
    rw [← hg, ← hg, hat, hat]
    exact h))
  rw [hfac.extend_apply, ← hat, hplace.extend_apply, hg]

/-- **An exterior system with the collar of the double at the rim**: new paths and system, with
degree one at the sides to the private vertices and the degrees of the old at the inner end, and
the sums of rim functionals. -/
theorem ExteriorSystem.exists_lens_rim (E : ExteriorSystem (graphRim hγ R dec P))
    (c : Fin P.graph.coupons) [Subsingleton (Fin P.graph.coupons)] [Nonempty R.Label] :
    let s := FieldTheoryResults.CutExterior.wholeSegment (P.graph.size_pos c)
    let T := (s.doublePattern []).collarSystem id
    let at₀ : s.DoublePoint → P.bare.W := fun y => rimDouble P.graph c y
    ∃ (U : TetraSystem E.exterior.cob.W ((𝓡∂ (2 + 1)).boundary E.exterior.cob.W))
      (η : ∀ p, Path (E.exterior.cob.charMap p) x)
      (ρ : PathDegree (s.doublePattern []).Space G),
      U.IsGlued ∧ U.IsOriented E.exterior.cob.orientation.toOrientation ∧
      FieldTheoryResults.Orbifold.freeFaces U = FieldTheoryResults.Orbifold.freeFaces E.system ∧
      (∀ p, p ∈ range E.exterior.cob.incl₀ ∨ p ∈ range E.exterior.cob.incl₁ →
        (η p).Homotopic (E.path p)) ∧
      (∀ v, colourDeg ρ T (s.edgePoint [] (.inl v)) = 1) ∧
      (∀ d l, ∃ p ∈ E.system.edgeCentres,
        E.exterior.place p = at₀ (s.innerSide [] d l).1.1 ∧
        colourDeg ρ T (s.innerSide [] d l) =
          colourDeg (holonomyDegree φ E.exterior.cob.charMap E.path) E.system p) ∧
      (∀ d, ∃ p ∈ E.system.faceCentres,
        E.exterior.place p = at₀ (s.innerMiddle [] d).1.1 ∧
        ∀ st (χ : P.bare.W → R.Label),
          stateSet E.system st (χ ∘ E.exterior.place) p =
            (st (χ (at₀ (s.innerSide [] d 0).1.1)) (χ (at₀ (s.innerSide [] d 1).1.1))
              (χ (at₀ (s.innerSide [] d 2).1.1)) : Finset ℕ)) ∧
      ∀ Φ : (P.bare.W → R.Label) → (P.bare.W → ℕ) → k,
        IsRimFunctional (frontier (graphBody P.graph)) Φ →
        PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 →
        ∀ m : E.mark.Col φ R,
          systemSumWith (holonomyDegree φ E.exterior.cob.charMap η) U R.gp R.gn R.labelsOfDegree
              (fun a b e => Finset.range (R.rank a b e)) R.weight
              (PivotalCategoryB.categoryDim k (R.S 1)) (fun χ r =>
                Φ (extend E.exterior.place χ fun _ => Classical.arbitrary R.Label)
                    (extend E.exterior.place r fun _ => 0) *
                  E.markIndicator m χ r) =
            systemSumWith (holonomyDegree φ E.exterior.cob.charMap E.path) E.system R.gp R.gn
              R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
              (PivotalCategoryB.categoryDim k (R.S 1)) fun χ r =>
                collarKernel T {z | z.1.2 = 0} ρ R.gp R.gn R.labelsOfDegree
                    (fun a b e => Finset.range (R.rank a b e)) R.weight
                    (PivotalCategoryB.categoryDim k (R.S 1))
                    (fun μ ν => Φ
                      (extend at₀ (fun y => T.edgeCentres.piecewise μ
                          (fun _ => Classical.arbitrary R.Label) ((s.doublePattern []).outer y))
                        fun _ => Classical.arbitrary R.Label)
                      (extend at₀ (fun y => T.faceCentres.piecewise ν
                          (fun _ => Classical.arbitrary ℕ) ((s.doublePattern []).outer y))
                        fun _ => 0))
                    (fun z => extend E.exterior.place χ (fun _ => Classical.arbitrary R.Label)
                      (at₀ z.1.1))
                    (fun z => extend E.exterior.place r (fun _ => 0) (at₀ z.1.1)) *
                  E.markIndicator m χ r := by
  intro s T at₀
  let P' := s.doublePattern []
  let V := cobordismBordism E.exterior.cob
  let eh := E.exterior.endHomeomorph
  let j : Unit → C(s.DoublePoint, (toClosedSurface E.exterior.cob.xBase₀).carrier) := fun _ =>
    (eh.symm : C(frontier (graphBody P.graph), E.exterior.cob.base₀.M)).comp (rimDouble P.graph c)
  let f₀ : C(s.DoublePoint, E.exterior.cob.W) :=
    ⟨fun y => E.exterior.cob.incl₀ (j () y),
      E.exterior.cob.isClosedEmbedding₀.continuous.comp (j ()).continuous⟩
  have hf₀ : ∀ y, f₀ y = V.inEnd (j () y) := fun y =>
    (cobordismBordism_inCollar E.exterior.cob _).symm
  have hat : ∀ y, E.exterior.place (f₀ y) = at₀ y := fun y =>
    congrArg Subtype.val (eh.apply_symm_apply (rimDouble P.graph c y))
  have hplace : Injective E.exterior.place := E.exterior.isClosedEmbedding.injective
  have hout : ∀ m, V.outEnd m = E.exterior.cob.incl₁ m := fun m =>
    cobordismBordism_outCollar E.exterior.cob m
  have : T2Space V.carrier := E.exterior.cob.t2Space
  have : CompactSpace s.DoublePoint := s.compactSpace_doublePoint
  have hlens : IsLensCover (fun _ : Unit => P') j ∅ := by
    refine ⟨isClosed_empty, fun y _ => ?_, fun _ _ h => h.elim, fun _ y _ y' h => ?_⟩
    · obtain ⟨z, hz⟩ := surjective_rimDouble P.graph c (eh y)
      exact ⟨(), z, (congrArg eh.symm hz).trans (eh.symm_apply_apply y)⟩
    · exact (rimDouble_eq_cases P.graph c (eh.symm.injective h)).imp (fun e => by rw [e]) id
  have hrim₀ : ∀ d, ∃ a, E.system.mate a = none ∧
      (∀ q, FieldTheoryResults.Orbifold.faceMapping E.system a q = f₀ (s.doubleTri [] d q)) ∧
      E.system.outgoing a = s.cellPositive d := fun d =>
    let ⟨a, ha, hq, ho⟩ := E.exists_free_doubleTri c d
    ⟨a, ha, fun q => hplace ((hq q).trans (hat _).symm), ho⟩
  obtain ⟨δ, hδ⟩ := hlens.exists_depth
  have hfree : ∀ a, E.system.mate a = none →
      (∀ q, FieldTheoryResults.Orbifold.faceMapping E.system a q ∈ lensRest V δ) ∨
        ∃ (_ : Unit) (i : Fin P'.card), ∀ q, FieldTheoryResults.Orbifold.faceMapping E.system a q =
          V.inEnd (j () (P'.tri i q)) := fun a ha => by
    refine (E.free_face_cases c ha).imp (fun h q => ?_) fun ⟨d, hd⟩ =>
      ⟨(), s.doubleIndex d, ?_⟩
    · obtain ⟨m, hm⟩ := h q
      exact .inr ⟨m, (hout m).trans hm⟩
    · intro q
      rw [← hf₀, s.doublePattern_tri]
      exact hplace ((hd q).trans (hat _).symm)
  have hrim : ∀ (_ : Unit) (i : Fin P'.card), ∃ a, E.system.mate a = none ∧
      (∀ q, FieldTheoryResults.Orbifold.faceMapping E.system a q = V.inEnd (j () (P'.tri i q))) ∧
      E.system.outgoing a = P'.positive i := fun _ i => by
    obtain ⟨d, rfl⟩ := s.doubleIndex.surjective i
    obtain ⟨a, ha, hq, ho⟩ := hrim₀ d
    refine ⟨a, ha, fun q => ?_, ho.trans
      (congrArg s.cellPositive (s.doubleIndex.symm_apply_apply d).symm)⟩
    rw [← hf₀, s.doublePattern_tri]
    exact hq q
  obtain ⟨U, η, hU, hUo, hUf, hηi, hηo, hdeg, hsum⟩ :=
    exists_lens_sum (V := V) (φ := φ) hlens hδ id E.isGlued E.isOriented hfree hrim
      E.exterior.cob.charMap E.path E.path fun _ _ => Path.Homotopic.refl _
  set ρ : PathDegree P'.Space G := (holonomyDegree φ E.exterior.cob.charMap η).comap
    (lensMap V (fun _ : Unit => P') j ())
  have hρ : ∀ {a b : P'.Space}, a ∈ P'.ends → b ∈ P'.ends → ∀ p : Path a b,
      ρ.deg p = (holonomyDegree φ E.exterior.cob.charMap E.path).deg
        (p.map (f₀.continuous.comp (continuous_fst.comp continuous_subtype_val))) :=
    fun ha hb p => (hdeg () (f₀.comp ⟨_, continuous_fst.comp continuous_subtype_val⟩)
      (fun _ => hf₀ _) (fun _ => E.path _) (fun _ _ => Path.Homotopic.refl _)
      (fun _ _ => Path.Homotopic.refl _) ha hb p).trans
        (deg_holonomyDegree_map _ _ _ (fun _ => rfl) _ _ (fun _ => Path.Homotopic.refl _) p)
  refine ⟨U, η, ρ, hU, hUo, hUf, fun p hp => ?_, colourDeg_privateEdge hρ,
    fun d l => ?_, fun d => ?_, fun Φ hΦ hq m => ?_⟩
  · rcases hp with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact cobordismBordism_inCollar E.exterior.cob m ▸ hηi m
    · exact hηo _ fun ⟨z, hz⟩ => V.inCollar_ne_outCollar z _ (hz.trans (hout m).symm)
  · obtain ⟨a, -, ha, -⟩ := hrim₀ d
    exact ⟨_, E.system.mem_edgeCentres.2 ⟨_, _, _, succAbove_side_lt a.2 l, rfl⟩,
      (congrArg _ (edgeCentre_innerSide ha l)).trans (hat _),
      colourDeg_innerSide (fun h h' => hρ (.inl h) (.inl h')) E.isGlued ha l⟩
  · obtain ⟨a, -, ha, -⟩ := hrim₀ d
    refine ⟨E.system.faceCentre a.1 a.2, E.system.mem_faceCentres.2 ⟨_, _, rfl⟩,
      (congrArg _ (ha _)).trans (hat _), fun st χ => (stateSet_innerMiddle st _ ha).trans ?_⟩
    simp only [Function.comp_apply, hat]
  -- the sum
  let Φ₁ : (V.carrier → R.Label) → (V.carrier → ℕ) → k := fun χ r =>
    E.markIndicator m χ r
  have hΦ₁ : IsRimFunctional (lensRest V δ) Φ₁ := fun χ χ' r r' he hf => by
    have h₁ : ∀ z, χ (E.exterior.cob.incl₁ z) = χ' (E.exterior.cob.incl₁ z) := fun z =>
      hout z ▸ he (.inr (mem_range_self z))
    have h₂ : ∀ z, r (E.exterior.cob.incl₁ z) = r' (E.exterior.cob.incl₁ z) := fun z =>
      hout z ▸ hf (.inr (mem_range_self z))
    simp only [Φ₁, ExteriorSystem.markIndicator, h₁, h₂]
  have key := hsum R.gp R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
    (PivotalCategoryB.categoryDim k (R.S 1)) hq (fun _ l _ => weight_ne_zero R hγ l) Φ₁ hΦ₁
    fun _ μ ν =>
      Φ (extend at₀ μ fun _ => Classical.arbitrary R.Label) (extend at₀ ν fun _ => 0)
  simp only [Fintype.prod_unique] at key
  have hleft : ∀ (χ : E.exterior.cob.W → R.Label) (r : E.exterior.cob.W → ℕ),
      Φ (extend E.exterior.place χ fun _ => Classical.arbitrary R.Label)
          (extend E.exterior.place r fun _ => 0) =
        Φ (extend at₀ (fun y => χ (V.inEnd (j () y))) fun _ => Classical.arbitrary R.Label)
          (extend at₀ (fun y => r (V.inEnd (j () y))) fun _ => 0) := fun χ r =>
    hΦ (eqOn_extend_rim E c hat hf₀ χ _) (eqOn_extend_rim E c hat hf₀ r _)
  simp only [hleft, mul_comm _ (E.markIndicator m _ _)]
  have hχ : ∀ (χ : E.exterior.cob.W → R.Label) (e : P.bare.W → R.Label) y,
      extend E.exterior.place χ e (at₀ y) = χ (V.inEnd (j () y)) := fun χ e y => by
    rw [← hat, hplace.extend_apply, hf₀]
  have hr : ∀ (r : E.exterior.cob.W → ℕ) (e : P.bare.W → ℕ) y,
      extend E.exterior.place r e (at₀ y) = r (V.inEnd (j () y)) := fun r e y => by
    rw [← hat, hplace.extend_apply, hf₀]
  simp only [hχ, hr]
  simp only [Φ₁, PUnit.default_eq_unit] at key
  refine key.trans (congrArg _ (funext fun χ => funext fun r =>
    congrArg (E.markIndicator m χ r * ·) ?_))
  -- the two readings differ by the instances of membership alone
  refine congrArg (fun F => collarKernel T {z | z.1.2 = 0} ρ R.gp R.gn R.labelsOfDegree
    (fun a b e => Finset.range (R.rank a b e)) R.weight (PivotalCategoryB.categoryDim k (R.S 1))
    F _ _) (funext fun μ => funext fun ν => ?_)
  simp only [Finset.piecewise]
  congr!

end FurtherProofs.HQFTComparison

end

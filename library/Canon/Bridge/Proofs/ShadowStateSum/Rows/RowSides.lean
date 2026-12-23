import Canon.Bridge.Proofs.ShadowStateSum.Rows.SideValues
import Canon.Bridge.Proofs.ShadowStateSum.Rows.StepVectors

/-!
# The functionals at the sides of a row

For indices at the pairs, the side of a step towards the core is closed by a dual functional and
that towards the edge by the mirror of the member at the next index, the edge counting as the
next after the last step.  A side of two strands is closed by a maximum.

## Main definitions

* `Canon.ShadowRow.rowFunctional`, `Canon.ShadowRow.blockValue`: the functionals and the numbers
  of the blocks.
* `Canon.ShadowRow.nextIndex`: the index after a step.

## Main results

* `Canon.ShadowRow.isLegMirrorAt_outer`: the side of a step towards the edge.
* `Canon.ShadowRow.isMaximumAt_of_hasBundle`: a side of two strands.
-/

noncomputable section

open CategoryTheory MonoidalCategory Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

open SlicedTangle StateSum
open TensorCat (negLeg multiplicitySpace multiplicityPairing)
open ChainMail (closeRow)

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]
  [TensorCat.IsFusion k C]

omit [MonoidalPreadditive C] [BraidedCategory C] [RibbonCategory C] [TensorCat.IsFusion k C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] [MonoidalCategory C] [RigidCategory C] in
theorem legEnd_flip_flip (a : SimpleClass C × Bool) : (legEnd a).flip.flip = legEnd a := by
  obtain ⟨_, _ | _⟩ := a <;> rfl

section Sides

omit [BraidedCategory C] [RibbonCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C] in
/-- A vector moved twice. -/
theorem recast_recast {ι : Type*} (V : ι → C) {a b c a' b' c' a'' b'' c'' : ι × Bool}
    (f : multiplicitySpace V a b c) (ha : a = a') (hb : b = b') (hc : c = c') :
    (Geometry.SimplicialComplex.recast V
        (Geometry.SimplicialComplex.recast V f : multiplicitySpace V a' b' c') :
        multiplicitySpace V a'' b'' c'') = Geometry.SimplicialComplex.recast V f := by
  subst ha hb hc
  rw [recast_self]

variable {β : Type*} {ends : β → List (TangleEnd C)}
  {φ : ∀ x, endsObject (fun Z : C => Z) (ends x) ⟶ 𝟙_ C} {x : β}
  {p q s p' q' s' : SimpleClass C × Bool}

omit [MonoidalPreadditive C] [IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C]
  [MonoidalLinear k C] in
theorem IsLegMirrorAt.of_eq {l : List (TangleEnd C)} (hl : l = [legEnd p, legEnd q, legEnd s])
    (hx : ends x = dualEnds l) {f : multiplicitySpace colourObj p q s}
    (e : φ x = eqToHom (congrArg (endsObject fun Z : C => Z) hx) ≫
      mirrorFunctional (Coupon := NoCoupon C) (fun Z : C => Z) (noCouponMap _) (legsEquiv k hl f)) :
    IsLegMirrorAt (k := k) ends φ x f := by
  subst hl
  exact ⟨hx, e⟩

omit [MonoidalPreadditive C] [IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C]
  [MonoidalLinear k C] in
/-- A mirror on equal legs. -/
theorem IsLegMirrorAt.recast {f : multiplicitySpace colourObj p q s}
    (h : IsLegMirrorAt (k := k) ends φ x f) (hp : p = p') (hq : q = q') (hs : s = s') :
    IsLegMirrorAt (k := k) ends φ x
      (Geometry.SimplicialComplex.recast colourObj f : multiplicitySpace colourObj p' q' s') := by
  subst hp hq hs
  rwa [recast_self]

/-- A dual functional is the mirror of the dual vector. -/
theorem IsLegDualAt.isLegMirrorAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Module.Basis ι k (multiplicitySpace colourObj p q s)} {i : ι}
    (h : IsLegDualAt ends φ x B i)
    {g : multiplicitySpace colourObj (negLeg s) (negLeg q) (negLeg p)}
    (hg : ∀ j, multiplicityPairing k twistIso colourObj (B j) g = if j = i then 1 else 0) :
    IsLegMirrorAt (k := k) ends φ x g := by
  obtain ⟨h, e⟩ := h
  have hd : [legEnd p, legEnd q, legEnd s] =
      dualEnds [legEnd (negLeg s), legEnd (negLeg q), legEnd (negLeg p)] := by
    simp only [dualEnds, List.map, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append]
    exact (congrArg₂ (· :: ·) (legEnd_flip_flip p) (congrArg₂ (· :: ·) (legEnd_flip_flip q)
      (congrArg (· :: []) (legEnd_flip_flip s)))).symm
  refine ⟨h.trans hd, e.trans ?_⟩
  have key : traceDual (B.map (legsEquiv k (rfl : [legEnd p, legEnd q, legEnd s] = _))) i =
      eqToHom (congrArg (endsObject fun Z : C => Z) hd) ≫
        mirrorFunctional (Coupon := NoCoupon C) (fun Z : C => Z) (noCouponMap _)
          (legsEquiv k (s := [legEnd (negLeg s), legEnd (negLeg q), legEnd (negLeg p)]) rfl g) := by
    refine (eq_pairingDualBasis _ _ _ i _ fun j => ?_).symm
    rw [homTracePairing_apply, traceScalar_apply, catTrace_unit, Module.Basis.map_apply]
    refine Eq.trans ?_ (hg j)
    refine Eq.trans (congrArg (endScalar k (X := 𝟙_ C)) (comp_mirror_comm (legEnd p) (legEnd q)
      (legEnd s) hd _ _)) ?_
    exact endScalar_comp_mirror_legs _ _
  have cast : ∀ {l : List (TangleEnd C)} (hl : l = [legEnd p, legEnd q, legEnd s]),
      traceDual (B.map (legsEquiv k hl)) i =
        eqToHom (congrArg (endsObject fun Z : C => Z) hl) ≫
          traceDual (B.map (legsEquiv k (rfl : [legEnd p, legEnd q, legEnd s] = _))) i := by
    rintro _ rfl
    exact (Category.id_comp _).symm
  rw [cast h, key, eqToHom_trans_assoc]

end Sides

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (hK : IsSpineComplex T) (n : Triangle T → ℤ) {Q : Type} (region : Finset E → Q)
  (hbeside : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
    T.IsOrderedFace ![v, y, b] → region {v, y, a} = region {v, y, b})
  (φ : Q → SimpleClass C) {r : SimpleClass C → k}
  (hθ : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C))
  (htw : ∀ a : SimpleClass C,
    (twistIso : 𝟭 C ≅ 𝟭 C).hom.app a.rep = r a ^ 2 • 𝟙 a.rep)
  (hr : ∀ a, r a ≠ 0)
  (p : ∀ c, JointIndex ε F hK n region φ k c)

open Classical in
/-- The functionals at all sides, for indices at the pairs of three strands or four. -/
def rowFunctional : ∀ x : RowJoint ε F × Bool,
    endsObject (fun Z : C => Z) (sideEnds (colouredEnds ε F hK n region φ) x) ⟶ 𝟙_ C :=
  regionFunctional (rowData ε F hK n).threeEnds (rowData ε F hK n).doublePair
    (fun c => (rowData ε F hK n).dir (.inr c) 1) (fun Δ : Triangle T => region Δ.1)
    (region_doublePair ε F hK n hbeside) φ
    (fun c => traceDual (jointBasis ε F hK n region hbeside φ hθ htw hr c) (p c))
    (fun c => jointBasis ε F hK n region hbeside φ hθ htw hr c (p c))

/-- The number of a block. -/
def blockValue (ξ : RowBlock ε F) : k :=
  endScalar k (X := 𝟙_ C)
    (((rowData ε F hK n).regionBlock (slots_rowData_inr ε F hK n) (dir_rowData_inr ε F hK n)
        (fun Δ : Triangle T => region Δ.1) (fun Y => (φ Y).rep) ξ).eval
          (fun Z => Z) (noCouponMap fun Z : C => Z) ≫
      closeRow (fun Z : C => Z) (sideEnds (colouredEnds ε F hK n region φ))
        (rowFunctional ε F hK n region hbeside φ hθ htw hr p) ((rowData ε F hK n).blockSides ξ))

/-- The number of a block on the word of its shape. -/
theorem exists_blockValue (ξ : RowBlock ε F) :
    ∃ d : SlicedTangle C (NoCoupon C) []
        (((blockShape ε F ξ).fingerList.map (blockSide ε F ξ)).flatMap
          (sideEnds (colouredEnds ε F hK n region φ))),
      d.slices = (blockShape ε F ξ).slices
          (fun j => legEnd (legColour (φ ∘ region) (arcStrand ε F ξ j))) ∧
        blockValue ε F hK n region hbeside φ hθ htw hr p ξ = endScalar k (X := 𝟙_ C)
          (d.eval (fun Z => Z) (noCouponMap fun Z : C => Z) ≫
            closeRow (fun Z : C => Z) (sideEnds (colouredEnds ε F hK n region φ))
              (rowFunctional ε F hK n region hbeside φ hθ htw hr p)
              ((blockShape ε F ξ).fingerList.map (blockSide ε F ξ))) := by
  have key : ∀ L, (rowData ε F hK n).blockSides ξ = L →
      ∃ d : SlicedTangle C (NoCoupon C) [] (L.flatMap (sideEnds (colouredEnds ε F hK n region φ))),
        d.slices = (blockShape ε F ξ).slices
            (fun j => legEnd (legColour (φ ∘ region) (arcStrand ε F ξ j))) ∧
          blockValue ε F hK n region hbeside φ hθ htw hr p ξ = endScalar k (X := 𝟙_ C)
            (d.eval (fun Z => Z) (noCouponMap fun Z : C => Z) ≫
              closeRow (fun Z : C => Z) (sideEnds (colouredEnds ε F hK n region φ))
                (rowFunctional ε F hK n region hbeside φ hθ htw hr p) L) := by
    rintro _ rfl
    exact ⟨_, slices_regionBlock ε F hK n region φ ξ, rfl⟩
  exact key _ (blockSides_rowData ε F hK n ξ)

/-- The states at the edges. -/
def edgeState : EdgeStates k colourObj ε F (φ ∘ region) :=
  fun e => p (.edge e)

/-- The index after a step: the next step's, or that of the edge. -/
def nextIndex (g : Germ T) (j : ℕ) : EdgeIndex ε F k (φ ∘ region) (germEdge F g) :=
  if h : j + 1 < (germSteps ε F g.1.1 g.1.2).length then p (.step g ⟨j + 1, h⟩)
  else edgeState ε F hK n region φ p (germEdge F g)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RibbonCategory C]
  [IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C] in
theorem nextIndex_of_lt {g : Germ T} {j : ℕ}
    (h : j + 1 < (germSteps ε F g.1.1 g.1.2).length) :
    nextIndex ε F hK n region φ p g j = p (.step g ⟨j + 1, h⟩) :=
  dif_pos h

omit [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RibbonCategory C]
  [IsFiniteSemisimpleSpherical k C] [TensorCat.IsFusion k C] in
theorem nextIndex_of_not_lt {g : Germ T} {j : ℕ}
    (h : ¬j + 1 < (germSteps ε F g.1.1 g.1.2).length) :
    nextIndex ε F hK n region φ p g j = edgeState ε F hK n region φ p (germEdge F g) :=
  dif_neg h

open Classical in
/-- The side at the core of a step is closed by a dual functional. -/
theorem isLegDualAt_step (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    IsLegDualAt (sideEnds (colouredEnds ε F hK n region φ))
      (rowFunctional ε F hK n region hbeside φ hθ htw hr p) (.inl (.step g j), true)
      (stepBasis ε F hθ htw hr (φ ∘ region) g j j.2.le) (p (.step g j)) :=
  ⟨colouredEnds_step ε F hK n region hbeside φ g j, rfl⟩

/-- The other side of a step is closed by the mirror of its vector. -/
theorem isLegMirrorAt_step (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    IsLegMirrorAt (k := k) (sideEnds (colouredEnds ε F hK n region φ))
      (rowFunctional ε F hK n region hbeside φ hθ htw hr p) (.inl (.step g j), false)
      (stepBasis ε F hθ htw hr (φ ∘ region) g j j.2.le (p (.step g j))) :=
  IsLegMirrorAt.of_eq (x := ((.inl (.step g j), false) : RowJoint ε F × Bool))
    (φ := rowFunctional ε F hK n region hbeside φ hθ htw hr p)
    (colouredEnds_step ε F hK n region hbeside φ g j) rfl (Category.id_comp _).symm

open Classical in
/-- **The side of a step towards the edge** is closed by the mirror of the member at the next
index. -/
theorem isLegMirrorAt_outer (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    IsLegMirrorAt (k := k) (sideEnds (colouredEnds ε F hK n region φ))
      (rowFunctional ε F hK n region hbeside φ hθ htw hr p)
      (blockSide ε F (.step g j) (outerFinger ε F g j))
      (stepBasis ε F hθ htw hr (φ ∘ region) g (j + 1) j.2
        (nextIndex ε F hK n region φ p g j)) := by
  by_cases h : (j : ℕ) + 1 < (germSteps ε F g.1.1 g.1.2).length
  · have hs : blockSide ε F (.step g j) (outerFinger ε F g j) =
        (.inl (.step g ⟨j + 1, h⟩), false) := by
      by_cases hm : (germSteps ε F g.1.1 g.1.2).get j = .mid <;>
        simp [-List.get_eq_getElem, blockSide, fingerKey, outerFinger, hm, h]
    rw [hs, nextIndex_of_lt ε F hK n region φ p h]
    exact isLegMirrorAt_step ε F hK n region hbeside φ hθ htw hr p g ⟨j + 1, h⟩
  have hl : (j : ℕ) + 1 = (germSteps ε F g.1.1 g.1.2).length := by omega
  have hs : blockSide ε F (.step g j) (outerFinger ε F g j) =
      edgeSide ε F g.1.1 g.1.2 (someSide ε F (.step g j)) := by
    rw [(outerFinger_last ε F g j h).1, blockSide, (outerFinger_last ε F g j h).2.2, Sum.elim_inr]
  rw [hs, nextIndex_of_not_lt ε F hK n region φ p h, stepBasis_apply, germBasis_apply]
  generalize hm : (j : ℕ) + 1 = m at hl ⊢
  subst hl
  obtain ⟨⟨v, x⟩, hg⟩ := g
  dsimp only
  have hlist := stepListing_length ε F ⟨(v, x), hg⟩
  dsimp only at hlist
  by_cases hf : F.isFirst v x
  · rw [edgeSide, dif_pos ⟨hg, hf⟩]
    have hq : stepListing ε F ⟨(v, x), hg⟩ (germSteps ε F v x).length = F.side v x := by
      rw [hlist, edgeOrder, if_pos hf]
      rfl
    have hm : IsLegMirrorAt (k := k) (sideEnds (colouredEnds ε F hK n region φ))
        (rowFunctional ε F hK n region hbeside φ hθ htw hr p)
        (.inl (.edge ⟨(v, x), hg, hf⟩), false)
        (Module.Free.chooseBasis k (germSpace colourObj ε F (φ ∘ region) v x)
          (p (.edge ⟨(v, x), hg, hf⟩))) :=
      IsLegMirrorAt.of_eq
        (x := ((.inl (.edge ⟨(v, x), hg, hf⟩), false) : RowJoint ε F × Bool))
        (φ := rowFunctional ε F hK n region hbeside φ hθ htw hr p)
        (colouredEnds_edge ε F hK n region φ ⟨(v, x), hg, hf⟩) rfl (Category.id_comp _).symm
    have h' := hm.recast (congrArg (germLeg ε (φ ∘ region) v x) (congrFun hq 0).symm)
      (congrArg (germLeg ε (φ ∘ region) v x) (congrFun hq 1).symm)
      (congrArg (germLeg ε (φ ∘ region) v x) (congrFun hq 2).symm)
    convert h' using 1
    rw [germVector, dif_pos ⟨hg, hf⟩, ← recast_relist _ hq.symm, relist_self]
    rfl
  have hg' : T.IsSingularEdge x v := isSingularEdge_swap hg
  have hf' : F.isFirst x v := not_not.1 fun c => hf ((F.isFirst_spec v x hg).2 c)
  rw [edgeSide, dif_neg fun c => hf c.2, dif_pos ⟨hg', hf'⟩]
  let e : FirstEnds F := ⟨(x, v), hg', hf'⟩
  have hfin := fun X Y : C => TensorCat.IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨b', -, hδ⟩ := TensorCat.Shadow.exists_dual_multiplicityPairing colourObj k twistIso
    (Module.Free.chooseBasis k (germSpace colourObj ε F (φ ∘ region) x v))
  have hdual : IsLegDualAt (sideEnds (colouredEnds ε F hK n region φ))
      (rowFunctional ε F hK n region hbeside φ hθ htw hr p) (.inl (.edge e), true)
      (Module.Free.chooseBasis k (germSpace colourObj ε F (φ ∘ region) x v)) (p (.edge e)) :=
    ⟨colouredEnds_edge ε F hK n region φ e, by congr!⟩
  have hmir := hdual.isLegMirrorAt (g := b' (p (.edge e))) ((hδ _ _).2 rfl)
  have hq : ![F.side x v 2, F.side x v 1, F.side x v 0] =
      stepListing ε F ⟨(v, x), hg⟩ (germSteps ε F v x).length := by
    rw [hlist]
    funext i
    rw [Function.comp_apply, side_edgeOrder F ⟨(v, x), hg⟩ hf]
    fin_cases i <;> rfl
  have hleg : ∀ i, negLeg (germLeg ε (φ ∘ region) x v (F.side x v i)) =
      germLeg ε (φ ∘ region) v x (F.side x v i) :=
    fun i => (germLeg_swap ε (φ ∘ region) (F.isOrderedFace_side hg' i)).symm
  have h' := hmir.recast (p' := germLeg ε (φ ∘ region) v x (stepListing ε F ⟨(v, x), hg⟩ (germSteps ε F v x).length 0))
    (q' := germLeg ε (φ ∘ region) v x (stepListing ε F ⟨(v, x), hg⟩ (germSteps ε F v x).length 1))
    (s' := germLeg ε (φ ∘ region) v x (stepListing ε F ⟨(v, x), hg⟩ (germSteps ε F v x).length 2))
    ((hleg 2).trans (congrArg (germLeg ε (φ ∘ region) v x) (congrFun hq 0)))
    ((hleg 1).trans (congrArg (germLeg ε (φ ∘ region) v x) (congrFun hq 1)))
    ((hleg 0).trans (congrArg (germLeg ε (φ ∘ region) v x) (congrFun hq 2)))
  convert h' using 1
  rw [germVector, dif_neg fun c => hf c.2, dif_pos ⟨hg', hf'⟩,
    dualGermVector_eq colourObj k twistIso _ _ (hδ _)]
  have hp : Function.Injective ![F.side x v 2, F.side x v 1, F.side x v 0] := by
    rw [hq]
    exact injective_stepListing ε F ⟨(v, x), hg⟩ le_rfl
  have hrange : Set.range ![F.side x v 2, F.side x v 1, F.side x v 0] =
      Set.range (F.side v x) := by
    rw [hq]
    exact range_stepListing ε F ⟨(v, x), hg⟩ le_rfl
  rw [relist_relist hθ htw hr _ hp (F.side_spec v x hg).1
    (injective_stepListing ε F ⟨(v, x), hg⟩ le_rfl) (fun i => hrange ▸ ⟨i, rfl⟩)
    (fun i => (range_stepListing ε F ⟨(v, x), hg⟩ le_rfl) ▸ ⟨i, rfl⟩),
    ← recast_relist _ hq, relist_self]
  exact recast_recast colourObj _ (hleg 2) (hleg 1) (hleg 0)

/-- **A side of two strands is closed by a maximum.** -/
theorem isMaximumAt_of_hasBundle {x : RowJoint ε F × Bool} {l l' : Triangle T}
    (h : HasBundle ε F x {1, 2} (doubleStrand l l')) :
    IsMaximumAt (fun Z : C => Z) (sideEnds (colouredEnds ε F hK n region φ))
      (rowFunctional ε F hK n region hbeside φ hθ htw hr p) x
      ((φ (region l.1)).rep, true) := by
  have hends : sideEnds (colouredEnds ε F hK n region φ) x =
      [((φ (region l.1)).rep, true), ((φ (region l'.1)).rep, false)] :=
    (sideEnds_regionEnds ε F hK n region φ h).trans (by simp [List.finRange_succ]; exact ⟨rfl, rfl⟩)
  obtain ⟨c | c, b⟩ := x
  · refine absurd h.1 ?_
    have h3 : ∀ a, ¬∀ m : Fin 4, m ∈ threeSlots a ↔ m ∈ ({1, 2} : Finset (Fin 4)) := by decide
    have h3' : ∀ a, ¬∀ m : Fin 4, m.rev ∈ threeSlots a ↔ m ∈ ({1, 2} : Finset (Fin 4)) := by
      decide
    have h4 : ¬∀ m : Fin 4, m ∈ (Finset.univ : Finset (Fin 4)) ↔ m ∈ ({1, 2} : Finset _) := by
      decide
    cases c <;> cases b <;> intro h' <;>
      first | exact h3' _ h' | exact h3 _ h' |
        exact h4 fun m => ⟨fun _ => (h' m).1 (Finset.mem_univ _), fun _ => Finset.mem_univ _⟩
  obtain ⟨a, ha⟩ : ∃ a, IsMaximumAt (fun Z : C => Z) (sideEnds (colouredEnds ε F hK n region φ))
      (rowFunctional ε F hK n region hbeside φ hθ htw hr p) (.inr c, b) a := by
    let X : C := (φ (region ((rowData ε F hK n).doublePair c).1.1)).rep
    let Y : C := (φ (region ((rowData ε F hK n).doublePair c).2.1)).rep
    have hXY : X = Y := congrArg (fun Z => (φ Z).rep) (region_doublePair ε F hK n hbeside c)
    let d : Bool := (rowData ε F hK n).dir (.inr c) 1
    have key : ∀ {Y' : C} (hh : X = Y'), [(X, d), (Y', !d)] = [(X, d), TangleEnd.flip (X, d)] := by
      rintro _ rfl
      rfl
    cases b
    · have e : [(X, d), (Y, !d)] = dualEnds [(X, d), (Y, !d)] := by
        rw [← hXY]
        cases d <;> rfl
      refine ⟨(X, d), e.symm.trans (key hXY), ?_⟩
      have hm := mirrorFunctional_equalPairVector (fun Z : C => Z)
        (G := noCouponMap (fun Z : C => Z)) hXY d e
      have e' : equalPairFunctional (fun Z : C => Z) hXY d =
          eqToHom (congrArg (endsObject fun Z : C => Z) (key hXY)) ≫
            pairFunctional (fun Z : C => Z) (X, d) := rfl
      rw [e'] at hm
      refine Eq.trans (Eq.trans ?_
        (congrArg (eqToHom (congrArg (endsObject fun Z : C => Z) e.symm) ≫ ·) hm)) ?_
      · rw [eqToHom_trans_assoc]
        exact (Category.id_comp _).symm
      · rw [eqToHom_trans_assoc]
        rfl
    · exact ⟨(X, d), key hXY, rfl⟩
  have hal : a = ((φ (region l.1)).rep, true) :=
    (List.cons.inj ((ha.1).symm.trans hends)).1
  exact hal ▸ ha

end Canon.ShadowRow

end

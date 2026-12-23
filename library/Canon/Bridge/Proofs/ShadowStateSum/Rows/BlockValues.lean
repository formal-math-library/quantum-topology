import Canon.Bridge.Proofs.ShadowStateSum.Rows.RowSides

/-!
# The numbers of the blocks of a row

A step is nonzero only when its index is the next one, and is then the roots of the twists to the
half turns of its crossings.  The core of a vertex of valence two is the pairing of its two germs
and a circle is the dimension of its colour.

## Main definitions

* `Canon.ShadowRow.blockWeight`: the roots of the twists to the half turns of a block.

## Main results

* `Canon.ShadowRow.blockValue_step`, `Canon.ShadowRow.blockValue_pairCore`,
  `Canon.ShadowRow.blockValue_sector`, `Canon.ShadowRow.blockValue_disc`: the numbers.
-/

noncomputable section

open CategoryTheory MonoidalCategory Geometry Geometry.SimplicialComplex Canon.GluingSpines

namespace Canon.ShadowRow

open SlicedTangle StateSum
open TensorCat (negLeg multiplicitySpace multiplicityPairing)

universe w v u

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (hK : IsSpineComplex T) (n : Triangle T → ℤ) {Q : Type} (region : Finset E → Q)
  (hbeside : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
    T.IsOrderedFace ![v, y, b] → region {v, y, a} = region {v, y, b})
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  (φ : Q → SimpleClass C)

section Weight

variable (r : SimpleClass C → k)

/-- The roots of the twists to the half turns of a block. -/
def blockWeight (ξ : RowBlock ε F) : k :=
  ∏ j : Fin 10, r ((φ ∘ region) (arcStrand ε F ξ j).1.1) ^ (blockShape ε F ξ).halves j

theorem blockWeight_of_halves {ξ : RowBlock ε F} (h : ∀ j, (blockShape ε F ξ).halves j = 0) :
    blockWeight ε F region φ r ξ = 1 :=
  Finset.prod_eq_one fun j _ => by rw [h j, zpow_zero]

end Weight

variable [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]
  [TensorCat.IsFusion k C] {r : SimpleClass C → k}
  (hθ : TensorCat.IsRibbon (twistIso : 𝟭 C ≅ 𝟭 C))
  (htw : ∀ a : SimpleClass C,
    (twistIso : 𝟭 C ≅ 𝟭 C).hom.app a.rep = r a ^ 2 • 𝟙 a.rep)
  (hr : ∀ a, r a ≠ 0)
  (p : ∀ c, JointIndex ε F hK n region φ k c)

open Classical in
/-- **The number of a step.** -/
theorem blockValue_step (g : Germ T) (j : Fin (germSteps ε F g.1.1 g.1.2).length) :
    blockValue ε F hK n region hbeside φ hθ htw hr p (.step g j) =
      blockWeight ε F region φ r (.step g j) *
        if p (.step g j) = nextIndex ε F hK n region φ p g j then 1 else 0 := by
  obtain ⟨d, hd, hv⟩ := exists_blockValue ε F hK n region hbeside φ hθ htw hr p (.step g j)
  rw [hv]
  have hcol : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
      T.IsOrderedFace ![v, y, b] → (φ ∘ region) {v, y, a} = (φ ∘ region) {v, y, b} :=
    fun v y a b hy ha hb => congrArg φ (hbeside v y a b hy ha hb)
  have hinner : ∀ i, legColour (φ ∘ region) (legStrand ε F g (stateAt ε F g.1.1 g.1.2 j) i) =
      germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j i) :=
    fun i => legColour_legStrand ε F hK hcol g j.2.le i
  have hout := isLegMirrorAt_outer ε F hK n region hbeside φ hθ htw hr p g j
  have hin : IsLegDualAt (sideEnds (colouredEnds ε F hK n region φ))
      (rowFunctional ε F hK n region hbeside φ hθ htw hr p)
      (blockSide ε F (.step g j) (innerFinger ε F g j))
      (stepBasis ε F hθ htw hr (φ ∘ region) g j j.2.le) (p (.step g j)) := by
    have hs : blockSide ε F (.step g j) (innerFinger ε F g j) = (.inl (.step g j), true) := by
      by_cases hm : (germSteps ε F g.1.1 g.1.2).get j = .mid <;>
        simp [-List.get_eq_getElem, blockSide, fingerKey, innerFinger, hm,
          show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide]
    rw [hs]
    exact isLegDualAt_step ε F hK n region hbeside φ hθ htw hr p g j
  have hδ : ∀ {w : multiplicitySpace colourObj
      (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0))
      (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 1))
      (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 2))},
      w = stepBasis ε F hθ htw hr (φ ∘ region) g j j.2.le (nextIndex ε F hK n region φ p g j) →
      (stepBasis ε F hθ htw hr (φ ∘ region) g j j.2.le).repr w (p (.step g j)) =
        (if p (.step g j) = nextIndex ε F hK n region φ p g j then 1 else 0 : k) := by
    rintro w rfl
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  cases hget : (germSteps ε F g.1.1 g.1.2).get j with
  | theta =>
    have hshape : blockShape ε F (.step g j) =
        .theta (innerFlag F g j) (outerFlag ε F g j) := by
      simp [-List.get_eq_getElem, blockShape, hget]
    generalize hL : (blockShape ε F (.step g j)).fingerList.map (blockSide ε F (.step g j)) = L
      at d hd
    have hfin : [blockSide ε F (.step g j) (innerFinger ε F g j),
        blockSide ε F (.step g j) (outerFinger ε F g j)] = L := by
      rw [← hL, hshape]
      simp [-List.get_eq_getElem, RowShape.fingerList, innerFinger, outerFinger, hget]
    subst hfin
    have hd' : d.slices = SlicedTangle.cupsWord
        [legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0)),
          legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 1)),
          legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 2))] := by
      rw [hd, hshape]
      simp [-List.get_eq_getElem, RowShape.slices, arcStrand, hget, hinner]
    have he := stepListing_of_ne_cross ε F g j (by simp [-List.get_eq_getElem, hget])
    have hmir := hout.recast (p' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0))
      (q' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 1))
      (s' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 2))
      (by rw [he]) (by rw [he]) (by rw [he])
    rw [blockWeight_of_halves ε F region φ r (ξ := .step g j)
      (by intro i; rw [hshape]; rfl), one_mul]
    refine (thetaValue_repr _ _ d hd' hin hmir).trans (hδ ?_)
    exact recast_stepBasis ε F hθ htw hr (φ ∘ region) g j.2 j.2.le he _
  | cross high =>
    have hshape : blockShape ε F (.step g j) =
        .cross high (innerFlag F g j) (outerFlag ε F g j) := by
      simp [-List.get_eq_getElem, blockShape, hget]
    generalize hL : (blockShape ε F (.step g j)).fingerList.map (blockSide ε F (.step g j)) = L
      at d hd
    have hfin : [blockSide ε F (.step g j) (innerFinger ε F g j),
        blockSide ε F (.step g j) (outerFinger ε F g j)] = L := by
      rw [← hL, hshape]
      simp [-List.get_eq_getElem, RowShape.fingerList, innerFinger, outerFinger, hget]
    subst hfin
    have he := stepListing_of_cross ε F g j hget
    have hcolour : ∀ i, (φ ∘ region) (legStrand ε F g (stateAt ε F g.1.1 g.1.2 j) i).1.1 =
        (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j i)).1 :=
      fun i => congrArg Prod.fst (hinner i)
    cases high
    · have hd' : d.slices = crossLowSlices
          (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0)))
          (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 1)))
          (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 2))) := by
        rw [hd, hshape]
        simp [-List.get_eq_getElem, RowShape.slices, arcStrand, hget, hinner]
      have hmir := hout.recast (p' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0))
        (q' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 2))
        (s' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 1))
        (by rw [he]; rfl) (by rw [he]; rfl) (by rw [he]; rfl)
      refine (crossLowValue_repr _ _ hr d hd' hin hmir).trans ?_
      rw [hδ (swapLast_stepBasis ε F hθ htw hr (φ ∘ region) g j.2 j.2.le he _)]
      congr 1
      simp only [blockWeight, hshape, RowShape.halves, Fin.prod_univ_succ]
      simp [-List.get_eq_getElem, arcStrand, hget, ← hcolour]
      ring
    · have hd' : d.slices = crossHighSlices
          (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0)))
          (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 1)))
          (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 2))) := by
        rw [hd, hshape]
        simp [-List.get_eq_getElem, RowShape.slices, arcStrand, hget, hinner]
      have hmir := hout.recast (p' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 1))
        (q' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0))
        (s' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 2))
        (by rw [he]; rfl) (by rw [he]; rfl) (by rw [he]; rfl)
      refine (crossHighValue_repr _ _ hr d hd' hin hmir).trans ?_
      rw [hδ (swapFirst_stepBasis ε F hθ htw hr (φ ∘ region) g j.2 j.2.le he _)]
      congr 1
      simp only [blockWeight, hshape, RowShape.halves, Fin.prod_univ_succ]
      simp [-List.get_eq_getElem, arcStrand, hget, ← hcolour]
      ring
  | mid =>
    have hshape : blockShape ε F (.step g j) = .mid := by
      simp [-List.get_eq_getElem, blockShape, hget]
    generalize hL : (blockShape ε F (.step g j)).fingerList.map (blockSide ε F (.step g j)) = L
      at d hd
    have hfin : [blockSide ε F (.step g j) (outerFinger ε F g j), blockSide ε F (.step g j) 1,
        blockSide ε F (.step g j) (innerFinger ε F g j)] = L := by
      rw [← hL, hshape]
      simp [-List.get_eq_getElem, RowShape.fingerList, innerFinger, outerFinger, hget]
    subst hfin
    have he := stepListing_of_ne_cross ε F g j (by simp [-List.get_eq_getElem, hget])
    have hs := hasSector_of_get_mid ε F g j hget
    have h0 : (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0)).2 = true := by
      rw [← he]
      exact decide_eq_true hs.1
    have houter : ∀ i,
        legColour (φ ∘ region) (legStrand ε F g (stateAt ε F g.1.1 g.1.2 (j + 1)) i) =
          germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j i) := fun i => by
      rw [← he]
      exact legColour_legStrand ε F hK hcol g j.2 i
    have hflip : ∀ q, legEnd (legColour (φ ∘ region) (flipStrand (T := T) q)) =
        TangleEnd.flip (legEnd (legColour (φ ∘ region) q)) := fun _ => rfl
    have hdown : ∀ {q : Triangle T × Bool}
        {a : SimpleClass C × Bool}, legColour (φ ∘ region) q = a → a.2 = true →
        legEnd (legColour (φ ∘ region) (q.1, false)) = TangleEnd.flip (legEnd a) := by
      rintro q a rfl h
      simp only [legColour] at h
      simp [legColour, legEnd, TangleEnd.flip, h]
    have hd' : d.slices = thetaMidSlices
        (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 2))).flip
        (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 1))).flip
        (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0))).flip
        (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0))).flip := by
      rw [hd, hshape]
      simp [-List.get_eq_getElem, RowShape.slices, arcStrand, hget, hflip, houter,
        hdown (houter 0) h0, hdown (hinner 0) h0]
    have hmir := hout.recast (p' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0))
      (q' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 1))
      (s' := germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 2))
      (by rw [he]) (by rw [he]) (by rw [he])
    have hnode := isMaximumAt_of_hasBundle ε F hK n region hbeside φ hθ htw hr p
      (hasBundle_sectorNode ε F hK g j hget rfl)
    have hmax : IsMaximumAt (fun Z : C => Z) (sideEnds (colouredEnds ε F hK n region φ))
        (rowFunctional ε F hK n region hbeside φ hθ htw hr p) (blockSide ε F (.step g j) 1)
        (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0))).flip.flip := by
      have e : (legEnd (germLeg ε (φ ∘ region) g.1.1 g.1.2 (stepListing ε F g j 0))).flip.flip =
          ((φ (region (chainTriangle (T := T) ε g.1.1 g.1.2
            (F.side g.1.1 g.1.2 ((stateAt ε F g.1.1 g.1.2 (j + 1)).order 0)) 0).1)).rep, true) := by
        rw [← he] at h0 ⊢
        have hface := F.isOrderedFace_side g.2 ((stateAt ε F g.1.1 g.1.2 (j + 1)).order 0)
        rw [legEnd_flip_flip, chainTriangle, show chainPoint ε g.1.1 g.1.2
            (F.side g.1.1 g.1.2 ((stateAt ε F g.1.1 g.1.2 (j + 1)).order 0)) 0 = g.1.2 from rfl,
          show chainPoint ε g.1.1 g.1.2
            (F.side g.1.1 g.1.2 ((stateAt ε F g.1.1 g.1.2 (j + 1)).order 0)) (0 + 1) =
              F.side g.1.1 g.1.2 ((stateAt ε F g.1.1 g.1.2 (j + 1)).order 0) from rfl,
          val_toTriangle hface]
        exact Prod.ext rfl h0
      rw [e]
      exact hnode
    rw [blockWeight_of_halves ε F region φ r (ξ := .step g j)
      (by intro i; rw [hshape]; rfl), one_mul]
    refine (midValue_repr _ _ d hd' hmir hmax hin).trans (hδ ?_)
    exact recast_stepBasis ε F hθ htw hr (φ ∘ region) g j.2 j.2.le he _

/-- **The number of the core of a vertex of valence two.** -/
theorem blockValue_pairCore (v : PairVertex T) :
    blockValue ε F hK n region hbeside φ hθ htw hr p (.pairCore v) =
      multiplicityPairing k twistIso colourObj
        (germBasis ε F hθ htw hr (φ ∘ region) (v.germ F 0)
          (p (.step (v.germ F 0) ⟨0, germSteps_length_pos ε F _ _⟩)))
        (recast colourObj (germBasis ε F hθ htw hr (φ ∘ region) (v.germ F 1)
          (p (.step (v.germ F 1) ⟨0, germSteps_length_pos ε F _ _⟩)))) := by
  obtain ⟨d, hd, hv⟩ := exists_blockValue ε F hK n region hbeside φ hθ htw hr p (.pairCore v)
  rw [hv]
  have hcol : ∀ v y a b, IsRegularEdge T v y → T.IsOrderedFace ![v, y, a] →
      T.IsOrderedFace ![v, y, b] → (φ ∘ region) {v, y, a} = (φ ∘ region) {v, y, b} :=
    fun v y a b hy ha hb => congrArg φ (hbeside v y a b hy ha hb)
  have hturn : ∀ i, ¬IsTurnedGerm F (v.germ F i).1.1 (v.germ F i).1.2 :=
    fun i => (pairGerm_flags F v _).1
  have hlist : ∀ i, stepListing ε F (v.germ F i) 0 =
      F.side (v.germ F i).1.1 (v.germ F i).1.2 := fun i => by
    classical
    rw [stepListing_zero, if_neg (hturn i)]
    rfl
  let leg := fun i => germLeg ε (φ ∘ region) (v.germ F i).1.1 (v.germ F i).1.2
  have hcore : ∀ i l, legColour (φ ∘ region) (coreLeg ε F (v.germ F i) l) =
      leg i (F.side (v.germ F i).1.1 (v.germ F i).1.2 l) := fun i l => by
    rw [← hlist i]
    exact legColour_legStrand ε F hK hcol _ (Nat.zero_le _) l
  have hopp : ∀ l, leg 1 (F.side (v.germ F 1).1.1 (v.germ F 1).1.2 l.rev) =
      negLeg (leg 0 (F.side (v.germ F 0).1.1 (v.germ F 0).1.2 l)) := fun l => by
    rw [← hcore, ← hcore, coreLeg_eq, coreLeg_eq, if_neg (hturn 1), if_neg (hturn 0), id_eq, id_eq,
      fullLeg_pair ε F hK v l]
    rfl
  have hflip : ∀ q, legEnd (legColour (φ ∘ region) (flipStrand (T := T) q)) =
      TangleEnd.flip (legEnd (legColour (φ ∘ region) q)) := fun _ => rfl
  have hd' : d.slices = SlicedTangle.cupsWord
      [(legEnd (leg 0 (F.side (v.germ F 0).1.1 (v.germ F 0).1.2 2))).flip,
        (legEnd (leg 0 (F.side (v.germ F 0).1.1 (v.germ F 0).1.2 1))).flip,
        (legEnd (leg 0 (F.side (v.germ F 0).1.1 (v.germ F 0).1.2 0))).flip] := by
    rw [hd]
    simp [blockShape, RowShape.slices, arcStrand, hflip, hcore, leg]
  have h0 := (isLegMirrorAt_step ε F hK n region hbeside φ hθ htw hr p (v.germ F 0)
    ⟨0, germSteps_length_pos ε F _ _⟩).recast
      (p' := leg 0 (F.side (v.germ F 0).1.1 (v.germ F 0).1.2 0))
      (q' := leg 0 (F.side (v.germ F 0).1.1 (v.germ F 0).1.2 1))
      (s' := leg 0 (F.side (v.germ F 0).1.1 (v.germ F 0).1.2 2))
      (by rw [hlist 0]) (by rw [hlist 0]) (by rw [hlist 0])
  have h1 := ((isLegMirrorAt_step ε F hK n region hbeside φ hθ htw hr p (v.germ F 1)
    ⟨0, germSteps_length_pos ε F _ _⟩).recast
      (p' := leg 1 (F.side (v.germ F 1).1.1 (v.germ F 1).1.2 0))
      (q' := leg 1 (F.side (v.germ F 1).1.1 (v.germ F 1).1.2 1))
      (s' := leg 1 (F.side (v.germ F 1).1.1 (v.germ F 1).1.2 2))
      (by rw [hlist 1]) (by rw [hlist 1]) (by rw [hlist 1])).recast
      (p' := negLeg (leg 0 (F.side (v.germ F 0).1.1 (v.germ F 0).1.2 2)))
      (q' := negLeg (leg 0 (F.side (v.germ F 0).1.1 (v.germ F 0).1.2 1)))
      (s' := negLeg (leg 0 (F.side (v.germ F 0).1.1 (v.germ F 0).1.2 0)))
      (hopp 2) (hopp 1) (hopp 0)
  refine (thetaValue_pairing _ _ d hd' h0 h1).trans ?_
  have hb : ∀ i, recast colourObj (stepBasis ε F hθ htw hr (φ ∘ region) (v.germ F i) 0
        (Nat.zero_le _) (p (.step (v.germ F i) ⟨0, germSteps_length_pos ε F _ _⟩))) =
      germBasis ε F hθ htw hr (φ ∘ region) (v.germ F i)
        (p (.step (v.germ F i) ⟨0, germSteps_length_pos ε F _ _⟩)) := fun i => by
    rw [stepBasis_apply]
    exact (recast_relist _ (hlist i) _).trans (relist_self _ _ _)
  refine congrArg₂ (multiplicityPairing k twistIso colourObj) (hb 0) ?_
  exact congrArg (recast colourObj) (hb 1)

/-- A block with three sides of two strands, of one colour, is a circle. -/
theorem blockValue_circle {ξ : RowBlock ε F} (hξ : blockShape ε F ξ = .circle)
    {a b c : Triangle T} {a' b' c' : Triangle T}
    (ha : HasBundle ε F (blockSide ε F ξ 0) {1, 2} (doubleStrand a a'))
    (hb : HasBundle ε F (blockSide ε F ξ 1) {1, 2} (doubleStrand b b'))
    (hc : HasBundle ε F (blockSide ε F ξ 2) {1, 2} (doubleStrand c c'))
    {Y : Q} (hY : region a.1 = Y ∧ region b.1 = Y ∧ region c.1 = Y)
    (h0 : arcStrand ε F ξ 0 = (b, false)) (h1 : arcStrand ε F ξ 1 = (c, false))
    (h2 : arcStrand ε F ξ 2 = (a, true)) :
    blockValue ε F hK n region hbeside φ hθ htw hr p ξ = qdim k (φ Y).rep := by
  obtain ⟨d, hd, hv⟩ := exists_blockValue ε F hK n region hbeside φ hθ htw hr p ξ
  rw [hv]
  generalize hL : (blockShape ε F ξ).fingerList.map (blockSide ε F ξ) = L at d hd
  have hfin : [blockSide ε F ξ 0, blockSide ε F ξ 1, blockSide ε F ξ 2] = L := by
    rw [← hL, hξ]
    rfl
  subst hfin
  have hd' : d.slices = circleSlices (TangleEnd.flip (((φ Y).rep, false) : TangleEnd C))
      ((φ Y).rep, false) ((φ Y).rep, false) := by
    rw [hd, hξ]
    simp only [RowShape.slices, h0, h1, h2, legColour, legEnd, Function.comp_apply, hY.1, hY.2.1,
      hY.2.2]
    rfl
  have key : ∀ {x : RowJoint ε F × Bool} {l l' : Triangle T},
      HasBundle ε F x {1, 2} (doubleStrand l l') → region l.1 = Y →
      IsMaximumAt (fun Z : C => Z) (sideEnds (colouredEnds ε F hK n region φ))
        (rowFunctional ε F hK n region hbeside φ hθ htw hr p) x
        (TangleEnd.flip (((φ Y).rep, false) : TangleEnd C)) := fun {x l l'} hx hl => by
    have := isMaximumAt_of_hasBundle ε F hK n region hbeside φ hθ htw hr p hx
    rwa [hl] at this
  refine (congrArg (endScalar k (X := 𝟙_ C)) (closeRow_circle (fun Z : C => Z) _ _ d hd'
    (key ha hY.1) (key hb hY.2.1) (key hc hY.2.2))).trans ?_
  exact endScalar_loop (fun Z : C => Z) _

/-- **The number of a circle of a sector.** -/
theorem blockValue_sector (s : Sector ε F)
    (i : Fin (sectorLength ε s.1.1.1.1 (sectorStart ε F s) - 1)) :
    blockValue ε F hK n region hbeside φ hθ htw hr p (.sector s i) =
      qdim k (φ (region (circleTriangle ε F (.inl ⟨s, i⟩)).1)).rep := by
  obtain ⟨h0, h1, h2⟩ := hasBundle_sector ε F hK s i
  refine blockValue_circle ε F hK n region hbeside φ hθ htw hr p rfl h0 h1 h2 ?_ rfl rfl rfl
  have h := fun m (hm : m ≤ sectorLength ε s.1.1.1.1 (sectorStart ε F s)) =>
    region_sectorTriangle ε hK hbeside s.1.1.2 s.2.1 hm
  exact ⟨rfl, (h (i + 1) (by omega)).trans (h 0 (Nat.zero_le _)).symm,
    (h (i + 2) (by omega)).trans (h 0 (Nat.zero_le _)).symm⟩

/-- **The number of a circle of a cycle.** -/
theorem blockValue_disc (v : DiscVertex T) (i : Fin (discLength ε v.1 - 2)) :
    blockValue ε F hK n region hbeside φ hθ htw hr p (.disc v i) =
      qdim k (φ (region (circleTriangle ε F (.inr ⟨v, i⟩)).1)).rep := by
  obtain ⟨h0, h1, h2⟩ := hasBundle_disc ε F hK v i
  refine blockValue_circle ε F hK n region hbeside φ hθ htw hr p rfl h0 h1 h2 ?_ rfl rfl rfl
  have h := fun m => region_discTriangle ε hK hbeside v m
  exact ⟨rfl, (h (i + 1)).trans (h 0).symm, (h (i + 2)).trans (h 0).symm⟩

end Canon.ShadowRow

end

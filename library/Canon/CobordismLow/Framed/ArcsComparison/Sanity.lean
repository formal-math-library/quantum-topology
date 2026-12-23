import Canon.CobordismLow.Framed.ArcsComparison
import Canon.CobordismLow.Framed.SymmetricMonoidal.Sanity
import Canon.Lemmas.CobordismLow.Companions.StructureBijections
import Canon.Lemmas.CobordismLow.Companions.Tensor
import Canon.Lemmas.CobordismLow.Curves
import Canon.Lemmas.CobordismLow.PlaneLine
import Canon.Lemmas.CobordismLow.Sweep
import Canon.Models.CobordismLow.FramedTorus

/-!
# Tests of the comparison of bordisms of arcs

Identities, arcs and composites of arcs are bordisms of arcs, over one bijection each: the
identity of two positive points is not one over their exchange, and the strand whose framing
makes a turn is none at all. The comparisons are identities on one bordism, compose, invert and
are kept by composition, and they are carried by maps over the plane from the product of the
points with the plane. Promotion respects identities and composition, coherently, and disjoint
union. Bordisms of arcs are not closed under isomorphism: a turn and back is isomorphic to the
identity and is none.
-/

namespace CobordismLow.ArcsComparisonSanity

open CategoryTheory Bicategory FramedSurface FramedPoints FramedTwoCell
open FramedBordism (IsArcsOver Relabelling cylinder)

noncomputable section

variable {X Y Z : FramedPoints} {φ φ' : X.Bijection Y} {ψ : Y.Bijection Z} {A B C : X ⟶ Y}

/-- The identity, of length zero, is made of arcs over the identity. -/
theorem identity_isArcsOver (X : FramedPoints) : IsArcsOver (Bijection.refl X) (𝟙 X : X ⟶ X) :=
  FramedBordism.isArcsOver_id X

/-- The arcs over a bijection, of length one, are made of arcs over it. -/
theorem arcs_isArcsOver (φ : X.Bijection Y) :
    IsArcsOver φ (FramedBordism.arcs φ : X ⟶ Y) :=
  FramedBordism.isArcsOver_arcs φ

/-- Two arcs in a row, of length two, are made of arcs over the composite bijection. -/
theorem arcs_comp_isArcsOver (φ : X.Bijection Y) (ψ : Y.Bijection Z) :
    IsArcsOver (φ.trans ψ) ((FramedBordism.arcs φ : X ⟶ Y) ≫ (FramedBordism.arcs ψ : Y ⟶ Z)) :=
  (FramedBordism.isArcsOver_arcs φ).comp (FramedBordism.isArcsOver_arcs ψ)

/-- A bordism is made of arcs over at most one bijection. -/
theorem bijection_unique (h : IsArcsOver φ A) (h' : IsArcsOver φ' A) : φ = φ' := by
  obtain ⟨L, hL, ⟨a⟩⟩ := h
  obtain ⟨L', hL', ⟨a'⟩⟩ := h'
  obtain rfl : L = L' := a.length_eq.trans a'.length_eq.symm
  exact a.eq_of_cylinder_of_cylinder a'

/-- Two positive points. -/
abbrev twoPoints : FramedPoints :=
  FramedPoints.positive.disjUnion FramedPoints.positive

/-- The first of the two points is one of their points. -/
theorem first_mem_twoPoints : pointTag 0 (0 : Ambient) ∈ twoPoints.carrier :=
  mem_carrier_disjUnion.2 (.inl ⟨0, by simp [FramedPoints.positive, FramedPoints.singleton], rfl⟩)

/-- The exchange of two positive points moves the first of them. -/
theorem exchange_ne_refl : (Bijection.braid FramedPoints.positive FramedPoints.positive :
    twoPoints.Bijection twoPoints) ≠ Bijection.refl twoPoints := fun h ↦ by
  have h' := congrArg (fun e : twoPoints.Bijection twoPoints ↦ e.toFun (pointTag 0 0)) h
  simp only [Bijection.toFun_refl] at h'
  rw [Bijection.toFun_braid (X := FramedPoints.positive) (Y := FramedPoints.positive)
    first_mem_twoPoints, braidPoint, splitPoint_left] at h'
  exact pointTag_ne one_ne_zero 0 0 h'

/-- The framing of a bordism of arcs is that of a point of its source all along, as seen in the
plane of heights and times. -/
theorem exists_frame_eq (h : IsArcsOver φ A) {q : SurfaceSpace}
    (hq : q ∈ (A : FramedBordism X Y).toSurface.carrier) :
    ∃ u ∈ X.carrier, ∀ i, (((A : FramedBordism X Y).toSurface.frame q i).1,
      ((A : FramedBordism X Y).toSurface.frame q i).2.1) = X.frame u i := by
  obtain ⟨L, hL, ⟨a⟩⟩ := h
  have hp := a.isFramedMap_inv.mapsTo hq
  refine ⟨_, hp, fun i ↦ ?_⟩
  have e := a.isFramedMap.fderivWithin_frame hp i
  rw [a.right_inv hq, fderivWithin_overPlane
    ((contDiffOn_of_overPlane a.isFramedMap.contDiffOn _ hp).differentiableWithinAt (by simp))
    (((cylinder X L hL).toSurface.isTangentFrame _ hp).2.2 i)] at e
  rw [← e]
  rfl

/-- A turn followed by the opposite turn, though made of one straight strand, is no bordism of
arcs: halfway through the first its framing points backwards. -/
theorem not_isArcsOver_turn_back :
    ¬ IsArcsOver (Bijection.refl FramedPoints.positive)
      ((Models.twist 1).comp (Models.twist (-1)) : FramedPoints.positive ⟶ FramedPoints.positive) := by
  intro h
  set q : SurfaceSpace := (0, (1 / 2, 0))
  have hle : q.2.1 ≤ (1 : ℝ) := by norm_num [q]
  have hmem : q ∈ ((Models.twist 1).comp (Models.twist (-1))).toSurface.carrier :=
    ((Models.twist 1).agreeOn_comp_of_le _ q hle).1.2 (Models.mem_twistSurface.2 rfl)
  obtain ⟨u, hu, he⟩ := exists_frame_eq h hmem
  obtain rfl : u = 0 := by simpa [FramedPoints.positive, FramedPoints.singleton] using hu
  have e := congrArg Prod.fst (he 0)
  rw [((Models.twist 1).agreeOn_comp_of_le _ q hle).2] at e
  change ((Models.twistSurface 1).frame q 0).1 = _ at e
  rw [Models.twistSurface_frame (rfl : q.2.2 = 0)] at e
  have hs : Real.smoothTransition (3 * (1 / 2 : ℝ) - 1) = 1 / 2 := by
    rw [show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    simp only [Real.smoothTransition]
    have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    norm_num
    field_simp
    norm_num
  have ha : Models.twistAngle 1 (1 / 2) = Real.pi := by
    rw [Models.twistAngle, hs]
    push_cast
    ring
  simp [q, Models.rotatedBasis, FramedPoints.positive, FramedPoints.singleton] at e
  rw [← one_div, ha, Real.cos_pi] at e
  norm_num at e

/-- Comparisons exist only within one bijection: if a bordism of arcs over one bijection is
isomorphic to one over another, by whatever 2-cell, the bijections agree. -/
theorem comparison_bijection (hA : IsArcsOver φ A) (hB : IsArcsOver φ' B) (e : A ≅ B) :
    φ = φ' := by
  refine Bijection.ext_toFun fun u hu ↦ ?_
  refine (FramedBordSanity.eq_of_strand_arcs φ hu (φ'.mapsTo_toFun hu)
    (FramedBordSanity.strand_of_iso
      (arcsComparison (arcs_isArcsOver φ) hA ≪≫ e ≪≫ arcsComparison hB (arcs_isArcsOver φ'))
      hu (φ'.mapsTo_toFun hu) (FramedBordSanity.strand_arcs φ' hu))).symm

/-- The comparison of a bordism with itself is the identity. -/
theorem comparison_self (h h' : IsArcsOver φ A) : arcsComparison h h' = Iso.refl A := by
  obtain ⟨L, hL, ⟨a⟩⟩ := id h
  rw [arcsComparison_eq_sheetCell h h' a a]
  exact sheetCell_self a a

/-- Comparisons compose. -/
theorem comparison_trans (hA : IsArcsOver φ A) (hB : IsArcsOver φ B) (hC : IsArcsOver φ C) :
    arcsComparison hA hB ≪≫ arcsComparison hB hC = arcsComparison hA hC := by
  obtain ⟨L, hL, ⟨a⟩⟩ := id hA
  obtain ⟨K, hK, ⟨b⟩⟩ := id hB
  obtain ⟨H, hH, ⟨c⟩⟩ := id hC
  rw [arcsComparison_eq_sheetCell hA hB a b, arcsComparison_eq_sheetCell hB hC b c,
    arcsComparison_eq_sheetCell hA hC a c, sheetCell_trans a b b c a c]

/-- The comparison the other way round is the inverse. -/
theorem comparison_symm (hA : IsArcsOver φ A) (hB : IsArcsOver φ B) :
    (arcsComparison hA hB).symm = arcsComparison hB hA := by
  refine Iso.ext ?_
  have h := congrArg Iso.hom ((comparison_trans hA hB hA).trans (comparison_self hA hA))
  rw [Iso.trans_hom] at h
  exact (cancel_epi (arcsComparison hA hB).hom).1
    ((arcsComparison hA hB).hom_inv_id.trans h.symm)

/-- Composition with arcs on the right keeps comparisons. -/
theorem comparison_whiskerRight {D : Y ⟶ Z} (hA : IsArcsOver φ A) (hB : IsArcsOver φ B)
    (hD : IsArcsOver ψ D) :
    whiskerRightIso (arcsComparison hA hB) D = arcsComparison (hA.comp hD) (hB.comp hD) := by
  obtain ⟨L, hL, ⟨a⟩⟩ := id hA
  obtain ⟨K, hK, ⟨b⟩⟩ := id hB
  obtain ⟨H, hH, ⟨d⟩⟩ := id hD
  rw [arcsComparison_eq_sheetCell hA hB a b, sheetCell_whiskerRight a b d,
    arcsComparison_eq_sheetCell (hA.comp hD) (hB.comp hD) (a.compSheet d) (b.compSheet d)]

/-- Composition with arcs on the left keeps comparisons. -/
theorem comparison_whiskerLeft {D D' : Y ⟶ Z} (hA : IsArcsOver φ A) (hD : IsArcsOver ψ D)
    (hD' : IsArcsOver ψ D') :
    whiskerLeftIso A (arcsComparison hD hD') = arcsComparison (hA.comp hD) (hA.comp hD') := by
  obtain ⟨L, hL, ⟨a⟩⟩ := id hA
  obtain ⟨K, hK, ⟨d⟩⟩ := id hD
  obtain ⟨K', hK', ⟨d'⟩⟩ := id hD'
  rw [arcsComparison_eq_sheetCell hD hD' d d', whiskerLeft_sheetCell a d d',
    arcsComparison_eq_sheetCell (hA.comp hD) (hA.comp hD') (a.compSheet d) (a.compSheet d')]

/-- Two sheets of one object are compared by the class of their common product. -/
theorem comparison_cylinder (X : FramedPoints) {L L' : ℝ} (hL : 0 ≤ L) (hL' : 0 ≤ L')
    (h : IsArcsOver (Bijection.refl X) (cylinder X L hL : X ⟶ X))
    (h' : IsArcsOver (Bijection.refl X) (cylinder X L' hL' : X ⟶ X)) :
    arcsComparison h h' = shapeIso _ _ (FramedBordism.toSurface_cylinder_eq X hL hL') :=
  (arcsComparison_eq_sheetCell h h' (Relabelling.refl _) (Relabelling.refl _)).trans
    (Iso.ext (transfer_shapeIso (Relabelling.refl (cylinder X L hL))
      (Relabelling.refl (cylinder X L' hL')) (FramedBordism.toSurface_cylinder_eq X hL hL')
      (FramedBordism.toSurface_cylinder_eq X hL hL') fun _ _ ↦ rfl))

/-- The bordisms that are compared are those relabelled from a product, not all that are
isomorphic to one: a turn of the framing and back is isomorphic to the identity, and the identity
compares with itself trivially, but the turn and back is not made of arcs. -/
theorem exists_iso_not_isArcsOver :
    ∃ A : FramedPoints.positive ⟶ FramedPoints.positive,
      Nonempty (A ≅ 𝟙 FramedPoints.positive) ∧
        ¬ IsArcsOver (Bijection.refl FramedPoints.positive) A ∧
        ∀ h : IsArcsOver (Bijection.refl FramedPoints.positive) (𝟙 FramedPoints.positive),
          arcsComparison h h = Iso.refl (𝟙 FramedPoints.positive) :=
  ⟨(Models.twist 1).comp (Models.twist (-1)),
    (FramedBordSanity.twist_comp_twist_neg 1).map Iso.symm, not_isArcsOver_turn_back,
    fun h ↦ comparison_self h h⟩

/-- The arcs over the exchange of two positive points are compared to themselves by the identity,
and the identity of the two points is not made of arcs over the exchange. -/
theorem comparison_exchange :
    (∃ h : IsArcsOver
        (Bijection.braid FramedPoints.positive FramedPoints.positive :
          twoPoints.Bijection twoPoints)
        (FramedBordism.arcs (Bijection.braid FramedPoints.positive FramedPoints.positive) :
          twoPoints ⟶ twoPoints),
      arcsComparison h h = Iso.refl _) ∧
    ¬ IsArcsOver
      (Bijection.braid FramedPoints.positive FramedPoints.positive : twoPoints.Bijection twoPoints)
      (𝟙 twoPoints : twoPoints ⟶ twoPoints) :=
  ⟨⟨arcs_isArcsOver _, comparison_self _ _⟩,
    fun h ↦ exchange_ne_refl (bijection_unique h (identity_isArcsOver _))⟩

/-- The straight strand is compared to itself by the identity; the strand whose framing makes a
turn has the same points and is made of arcs over nothing. -/
theorem comparison_twist :
    (∃ h : IsArcsOver (Bijection.refl FramedPoints.positive)
        (𝟙 FramedPoints.positive : FramedPoints.positive ⟶ FramedPoints.positive),
      arcsComparison h h = Iso.refl _) ∧
    ¬ IsArcsOver (Bijection.refl FramedPoints.positive)
      (Models.twist 1 : FramedPoints.positive ⟶ FramedPoints.positive) := by
  refine ⟨⟨identity_isArcsOver _, comparison_self _ _⟩, fun h ↦ ?_⟩
  set e := arcsComparison (identity_isArcsOver FramedPoints.positive) h
  obtain ⟨S, hS⟩ := FramedTwoCell.exists_rep e.hom
  obtain ⟨T, hT⟩ := FramedTwoCell.exists_rep e.inv
  obtain ⟨U, hU⟩ := FramedTwoBordism.exists_isVertComp S T
  refine FramedTwoBordism.not_isEquivalent_id_of_isVertComp one_ne_zero rfl hU
    (FramedTwoCell.mk_eq_mk_iff.1 ?_)
  rw [← FramedTwoCell.vcomp_mk hU, hS, hT]
  exact e.hom_inv_id

/-- The identity, of length zero, is compared with the arcs over the identity, of length one, by
the class of the product on which both sheets lie; the two are not equal. -/
theorem comparison_id_arcs (X : FramedPoints) :
    ∃ (h : IsArcsOver (Bijection.refl X) (𝟙 X : X ⟶ X))
      (h' : IsArcsOver (Bijection.refl X) (FramedBordism.arcs (Bijection.refl X) : X ⟶ X)),
      arcsComparison h h' = sheetCell (hL := le_rfl)
        (Relabelling.refl (cylinder X 0 le_rfl) : Relabelling _ _ _ (𝟙 X : X ⟶ X))
        (Relabelling.arcs (Bijection.refl X)) ∧
      (𝟙 X : X ⟶ X) ≠ FramedBordism.arcs (Bijection.refl X) :=
  ⟨identity_isArcsOver X, arcs_isArcsOver _, arcsComparison_eq_sheetCell _ _ _ _,
    fun e ↦ zero_ne_one
      ((congrArg FramedBordism.length e).trans (FramedBordism.length_arcs _) : (0 : ℝ) = 1)⟩

/-- Two arcs in a row, of length two, are compared with the arcs over the composite by the class
of the product relabelled onto both. -/
theorem comparison_comp (φ : X.Bijection Y) (ψ : Y.Bijection Z) :
    ∃ (h : IsArcsOver (φ.trans ψ)
        ((FramedBordism.arcs φ : X ⟶ Y) ≫ (FramedBordism.arcs ψ : Y ⟶ Z)))
      (h' : IsArcsOver (φ.trans ψ) (FramedBordism.arcs (φ.trans ψ) : X ⟶ Z)),
      arcsComparison h h' = sheetCell (A := (FramedBordism.arcs φ : X ⟶ Y) ≫ FramedBordism.arcs ψ)
        ((Relabelling.arcs φ).compSheet (Relabelling.arcs ψ)) (Relabelling.arcs (φ.trans ψ)) :=
  ⟨arcs_comp_isArcsOver φ ψ, arcs_isArcsOver _, arcsComparison_eq_sheetCell _ _ _ _⟩

/-- Promotion respects composition by a comparison, and the two ways of comparing three arcs in a
row with the arcs over the composite agree. -/
theorem promotion_comp {W : FramedPoints} (φ : X.Bijection Y) (ψ : Y.Bijection Z)
    (χ : Z.Bijection W) :
    ∃ (e : (FramedBordism.arcs φ : X ⟶ Y) ≫ (FramedBordism.arcs ψ : Y ⟶ Z) ≅
        (FramedBordism.arcs (φ.trans ψ) : X ⟶ Z))
      (h : IsArcsOver ((φ.trans ψ).trans χ)
        ((FramedBordism.arcs (φ.trans ψ) : X ⟶ Z) ≫ (FramedBordism.arcs χ : Z ⟶ W))),
      e = arcsComparison (arcs_comp_isArcsOver φ ψ) (arcs_isArcsOver (φ.trans ψ)) ∧
        whiskerRightIso e (FramedBordism.arcs χ : Z ⟶ W) ≪≫
            arcsComparison h (arcs_isArcsOver ((φ.trans ψ).trans χ)) =
          arcsComparison ((arcs_comp_isArcsOver φ ψ).comp (arcs_isArcsOver χ))
            (arcs_isArcsOver ((φ.trans ψ).trans χ)) := by
  refine ⟨_, arcs_comp_isArcsOver (φ.trans ψ) χ, rfl, ?_⟩
  rw [comparison_whiskerRight (arcs_comp_isArcsOver φ ψ) (arcs_isArcsOver (φ.trans ψ))
    (arcs_isArcsOver χ)]
  exact comparison_trans _ _ _

/-- A disjoint union of comparisons is the comparison of the unions. -/
theorem comparison_disjUnion {X' Y' : FramedPoints} {χ : X'.Bijection Y'} {A' B' : X' ⟶ Y'}
    (hA : IsArcsOver φ A) (hB : IsArcsOver φ B) (hA' : IsArcsOver χ A') (hB' : IsArcsOver χ B') :
    sumIso (arcsComparison hA hB) (arcsComparison hA' hB') =
      arcsComparison (isArcsOver_disjUnion hA hA') (isArcsOver_disjUnion hB hB') := by
  obtain ⟨L, hL, ⟨a⟩⟩ := id hA
  obtain ⟨K, hK, ⟨b⟩⟩ := id hB
  obtain ⟨L', hL', ⟨a'⟩⟩ := id hA'
  obtain ⟨K', hK', ⟨b'⟩⟩ := id hB'
  rw [arcsComparison_eq_sheetCell hA hB a b, arcsComparison_eq_sheetCell hA' hB' a' b',
    sumIso_sheetCell a b a' b',
    arcsComparison_eq_sheetCell (isArcsOver_disjUnion hA hA') (isArcsOver_disjUnion hB hB')
      (a.sumSheet a') (b.sumSheet b')]

/-- Whatever relabellings and transfer are chosen, the comparison is the class of the transfer of
the cylinder on the sheet. -/
theorem comparison_eq_transfer {L K : ℝ} {hL : 0 ≤ L} {hK : 0 ≤ K} (hA : IsArcsOver φ A)
    (hB : IsArcsOver φ B) (a : Relabelling (Bijection.refl X) φ (cylinder X L hL) A)
    (b : Relabelling (Bijection.refl X) φ (cylinder X K hK) B) {T : FramedTwoBordism A B}
    (hT : FramedTwoBordism.IsTransfer a b (FramedTwoBordism.shape (cylinder X L hL)
      (cylinder X K hK) (FramedBordism.toSurface_cylinder_eq X hL hK)) T) :
    (arcsComparison hA hB).hom = FramedTwoCell.mk T := by
  rw [arcsComparison_eq_sheetCell hA hB a b]
  exact transfer_mk hT

/-- A comparison is the class of a 2-bordism onto which the product of the points with the plane
is carried keeping heights, times and framing. -/
theorem exists_rep_planeMap (hA : IsArcsOver φ A) (hB : IsArcsOver φ B) :
    ∃ S : FramedTwoBordism A B, (arcsComparison hA hB).hom = FramedTwoCell.mk S ∧
      Nonempty (PlaneMap X.sheet S.toSurface) := by
  obtain ⟨L, hL, ⟨a⟩⟩ := id hA
  obtain ⟨K, hK, ⟨b⟩⟩ := id hB
  obtain ⟨T, hT⟩ := FramedTwoBordism.exists_isTransfer a b
    (FramedTwoBordism.shape (cylinder X L hL) (cylinder X K hK)
      (FramedBordism.toSurface_cylinder_eq X hL hK))
  refine ⟨T, ?_, hT.choose_spec.elim fun _ _ ↦ ⟨hT.choose⟩⟩
  rw [arcsComparison_eq_sheetCell hA hB a b]
  exact transfer_mk hT

/-- The left unitor at a bordism of arcs is a comparison. -/
theorem comparison_leftUnitor (h : IsArcsOver φ (𝟙 X ≫ A)) (hA : IsArcsOver φ A) :
    arcsComparison h hA = λ_ A := by
  obtain ⟨L, hL, ⟨a⟩⟩ := id h
  obtain ⟨K, hK, ⟨b⟩⟩ := id hA
  rw [arcsComparison_eq_sheetCell h hA a b, Strict.leftUnitor_eqToIso]
  exact Iso.ext (by rw [eqToIso.hom, eqToHom_eq_sheetCell _ a b])

/-- The right unitor at a bordism of arcs is a comparison. -/
theorem comparison_rightUnitor (h : IsArcsOver φ (A ≫ 𝟙 Y)) (hA : IsArcsOver φ A) :
    arcsComparison h hA = ρ_ A := by
  obtain ⟨L, hL, ⟨a⟩⟩ := id h
  obtain ⟨K, hK, ⟨b⟩⟩ := id hA
  rw [arcsComparison_eq_sheetCell h hA a b, Strict.rightUnitor_eqToIso]
  exact Iso.ext (by rw [eqToIso.hom, eqToHom_eq_sheetCell _ a b])

/-- The associator at three bordisms of arcs in a row is a comparison. -/
theorem comparison_associator {W V : FramedPoints} {χ : X.Bijection V} {D : Y ⟶ W} {E : W ⟶ V}
    (h : IsArcsOver χ ((A ≫ D) ≫ E)) (h' : IsArcsOver χ (A ≫ D ≫ E)) :
    arcsComparison h h' = α_ A D E := by
  obtain ⟨L, hL, ⟨a⟩⟩ := id h
  obtain ⟨K, hK, ⟨b⟩⟩ := id h'
  rw [arcsComparison_eq_sheetCell h h' a b, Strict.associator_eqToIso]
  exact Iso.ext (by rw [eqToIso.hom, eqToHom_eq_sheetCell _ a b])

/-- A comparison has no closed components: on the empty identity it is not the framed torus. -/
theorem comparison_ne_torus
    (h : IsArcsOver (Bijection.refl FramedPoints.empty) (𝟙 FramedPoints.empty)) :
    (arcsComparison h h).hom ≠
      FramedTwoCell.mk (FramedTorus.cell : FramedTwoBordism (FramedBordism.id FramedPoints.empty)
        (FramedBordism.id FramedPoints.empty)) := by
  rw [comparison_self h h]
  intro e
  have e' : FramedTwoBordism.IsEquivalent FramedTorus.cell
      (FramedTwoBordism.id (FramedBordism.id FramedPoints.empty)) :=
    FramedTwoCell.mk_eq_mk_iff.1 e.symm
  obtain ⟨K, -, f, g, ⟨hf, -, -⟩, -⟩ := e'
  exact Finset.notMem_empty _ (hf (FramedTorus.mem_torusSet (x := 1) (y := 0) (z := 1) (w := 0)
    (by norm_num) (by norm_num)))

end

end CobordismLow.ArcsComparisonSanity

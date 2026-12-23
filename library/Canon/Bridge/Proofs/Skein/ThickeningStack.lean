/-
The classes of stacked links in the two thickenings of a surface.
-/
import Canon.Bridge.Proofs.Skein.GermMap
import Canon.Bridge.Proofs.Skein.Thickening
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.StackUnion

/-!
# Stacking in the two thickenings

A link of `F × (0, 1)`, given by curves with vector fields, determines an isotopy class of bands in
`F × ℝ`: carry it over by the change of height and thicken it.  This assignment takes stacks to
products and the empty link to one.

## Main results

* `Skein.OtherBridge.thickeningClass`: the class in `F × ℝ` of a link of `F × (0, 1)`.
* `Skein.OtherBridge.thickeningClass_stack`, `Skein.OtherBridge.thickeningClass_emptyLink`: it is
  multiplicative and takes the empty link to one.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The class in `F × ℝ` of a link of the thickening `F × (0, 1)`: the link is carried over by the
change of height and thickened along its framing. -/
def thickeningClass [T2Space F] (K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) :
    LinkClass (I.prod 𝓘(ℝ)) (F × ℝ) :=
  linkClass (K.map contMDiff_fromThickening fromThickening_injective
    injective_mfderiv_fromThickening)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- Bands pushed by a height change are isotopic to the bands. -/
theorem mk_prodMap_id_eq [T2Space F] [IsManifold I ∞ F] {n : ℕ} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ)) b) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hd : ∀ t, 0 < deriv h t) :
    (Quotient.mk _ ⟨_, n, _, hb.prodMap_id hh hd, rfl⟩ : LinkClass (I.prod 𝓘(ℝ)) (F × ℝ)) =
      Quotient.mk _ ⟨_, n, b, hb, rfl⟩ := by
  refine Quotient.sound (FramedLink.bandIsotopic_heightChange (L := ⟨_, n, b, hb, rfl⟩) hh hd
    contDiff_id Height.deriv_id_pos ?_ (by simp)).isotopic
  exact bandSet_comp (Prod.map id h) b

variable [T2Space F] [BoundarylessManifold I F]

omit [FiniteDimensional ℝ E] [T2Space F] in
/-- In a thickening of a surface without boundary every link is interior. -/
theorem isInterior_of_boundaryless
    (K : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) : IsInterior K :=
  fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The class of a stack is the product of the classes. -/
theorem thickeningClass_stack
    (K₁ K₂ : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) :
    thickeningClass (K₁.stack K₂) = thickeningClass K₁ * thickeningClass K₂ := by
  obtain ⟨b₁, hb₁⟩ := exists_isGermOf (isInterior_of_boundaryless K₁)
  obtain ⟨b₂, hb₂⟩ := exists_isGermOf (isInterior_of_boundaryless K₂)
  have hc₁ := hb₁.map contMDiff_fromThickening fromThickening_injective
    (injective_mfderiv_fromThickening (I := I))
  have hc₂ := hb₂.map contMDiff_fromThickening fromThickening_injective
    (injective_mfderiv_fromThickening (I := I))
  set c₁ : Fin K₁.numComponents → ℝ × ℝ → F × ℝ := fun i => fromThickening ∘ b₁ i
  set c₂ : Fin K₂.numComponents → ℝ × ℝ → F × ℝ := fun i => fromThickening ∘ b₂ i
  have hraised := hb₁.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
    (Canon.Skein.injective_mfderiv_raise (I := I))
  have hlowered := hb₂.map Canon.Skein.contMDiff_lower Canon.Skein.lower_injective
    (Canon.Skein.injective_mfderiv_lower (I := I))
  have hdisj : Disjoint (K₁.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
      (Canon.Skein.injective_mfderiv_raise (I := I))).image
      (K₂.map Canon.Skein.contMDiff_lower Canon.Skein.lower_injective
      (Canon.Skein.injective_mfderiv_lower (I := I))).image := by
    rw [Canon.FramedLink.image_map, Canon.FramedLink.image_map]
    exact Canon.Skein.disjoint_range_raise_lower.mono (Set.image_subset_range _ _)
      (Set.image_subset_range _ _)
  set c : Fin (K₁.numComponents + K₂.numComponents) → ℝ × ℝ → F × ℝ :=
    Fin.append (fun i p => Prod.map id halfUp (c₁ i p)) fun i p => Prod.map id halfDown (c₂ i p)
    with hc_def
  have hc : IsGermOf ((K₁.stack K₂).map contMDiff_fromThickening fromThickening_injective
      (injective_mfderiv_fromThickening (I := I))) c := by
    have hfun : c = fun i => fromThickening ∘ Fin.append (fun i => Canon.Skein.raise ∘ b₁ i)
        (fun i => Canon.Skein.lower ∘ b₂ i) i := by
      funext i p
      induction i using Fin.addCases with
      | left i => simp [hc_def, c₁, fromThickening_raise]
      | right i => simp [hc_def, c₂, fromThickening_lower]
    rw [hfun]
    exact (hraised.union hlowered hdisj).map contMDiff_fromThickening fromThickening_injective
      (injective_mfderiv_fromThickening (I := I))
  obtain ⟨ε₁, hε₁, hB₁⟩ := exists_pos_forall_isBandFamily hc₁.1
  obtain ⟨ε₂, hε₂, hB₂⟩ := exists_pos_forall_isBandFamily hc₂.1
  set w := min ε₁ ε₂
  have hw : 0 < w := lt_min hε₁ hε₂
  have hB₁' := hB₁ w hw (min_le_left _ _)
  have hB₂' := hB₂ w hw (min_le_right _ _)
  have hU₁ := hB₁'.prodMap_id contDiff_halfUp deriv_halfUp_pos
  have hU₂ := hB₂'.prodMap_id contDiff_halfDown deriv_halfDown_pos
  have hlt : ∀ s t, halfDown s < halfUp t := fun s t => (halfDown_neg s).trans (halfUp_pos t)
  have hU := hU₁.append hU₂
    (disjoint_bandSet_prodMap_id _ _ fun s t => (hlt t s).ne')
  let L₁ : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ) := ⟨_, _, _, hB₁', rfl⟩
  let L₂ : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ) := ⟨_, _, _, hB₂', rfl⟩
  let L₁' : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ) := ⟨_, _, _, hU₁, rfl⟩
  let L₂' : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ) := ⟨_, _, _, hU₂, rfl⟩
  let U : FramedLink (I.prod 𝓘(ℝ)) (F × ℝ) := ⟨_, _, _, hU, rfl⟩
  have hthin : thinBand w c = Fin.append
      (fun i p => ((thinBand w c₁ i p).1, halfUp (thinBand w c₁ i p).2))
      fun i p => ((thinBand w c₂ i p).1, halfDown (thinBand w c₂ i p).2) := by
    rw [hc_def, thinBand_append]
    rfl
  have e₁ : thickeningClass K₁ = Quotient.mk _ L₁' := by
    rw [thickeningClass, linkClass_eq_germClass hc₁, germClass_eq hc₁.1 hw hB₁' L₁ rfl]
    exact (mk_prodMap_id_eq hB₁' contDiff_halfUp deriv_halfUp_pos).symm
  have e₂ : thickeningClass K₂ = Quotient.mk _ L₂' := by
    rw [thickeningClass, linkClass_eq_germClass hc₂, germClass_eq hc₂.1 hw hB₂' L₂ rfl]
    exact (mk_prodMap_id_eq hB₂' contDiff_halfDown deriv_halfDown_pos).symm
  have e : thickeningClass (K₁.stack K₂) = Quotient.mk _ U := by
    rw [thickeningClass, linkClass_eq_germClass hc]
    exact germClass_eq hc.1 hw (hthin ▸ hU) U (congrArg bandSet hthin.symm)
  rw [e, e₁, e₂, LinkClass.mk_mul_mk]
  refine (Quotient.sound (FramedLink.bandIsotopic_stack_union_of_above ?_
    (FramedLink.coe_stack L₁' L₂') ?_).isotopic).symm
  · rintro p ⟨i, s, t, -, rfl⟩ q ⟨j, s', t', -, rfl⟩ -
    exact hlt _ _
  · exact bandSet_append _ _

/-- The class of the empty link is one. -/
theorem thickeningClass_emptyLink :
    thickeningClass (Canon.FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) =
      1 := by
  obtain ⟨b, hb⟩ := exists_isGermOf
    (isInterior_of_boundaryless (I := I)
      (Canon.FramedLink.emptyLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)))
  have hc := hb.map contMDiff_fromThickening fromThickening_injective
    (injective_mfderiv_fromThickening (I := I))
  obtain ⟨ε, hε, hB⟩ := exists_pos_forall_isBandFamily hc.1
  rw [thickeningClass, linkClass_eq_germClass hc, germClass_eq hc.1 hε (hB ε hε le_rfl) ∅ ?_]
  · rfl
  · ext x
    simp only [FramedLink.coe_empty, mem_empty_iff_false, bandSet, mem_ofPred_eq, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0

end Skein.OtherBridge

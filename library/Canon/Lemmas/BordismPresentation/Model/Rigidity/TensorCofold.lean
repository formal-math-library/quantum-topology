/-
A cofold tensored with an identity is a cofold.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.CalculusProduct
import Canon.Lemmas.BordismPresentation.Model.Fold.Profile
import Canon.Lemmas.BordismPresentation.Model.Fold.Tensor
import Canon.Lemmas.BordismPresentation.Model.Rigidity.MateShape

/-!
# Cofolds tensored with identities

The counit of a surface tensored with the identity of a circle word has the space of a cofold of
the surface next to a slab.  The slab over a cylinder is itself a cofold of the cylinder with its
reflection: the cone from the junction of the two segments which the unit isomorphism puts into
one.  So the tensored counit is a cofold, matched by the matching of the surface and the
reflection.

## Main results

* `BordismPresentation.Rigidity.exists_isCofoldShape_cylinder`: the slab over a cylinder as a
  cofold.
* `BordismPresentation.Rigidity.IsCofoldShape.sum`: the disjoint union of two cofolds.
* `BordismPresentation.Rigidity.exists_isCofoldShape_rightTensorCounit`,
  `exists_isCofoldShape_leftTensorCounit`: the tensored counits.
-/

open scoped Manifold ContDiff unitInterval
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)
open CategoryTheory (CategoryStruct)
open Oriented Oriented.CobBicat
open BordismPresentation.Model
open BordismPresentation.Fold (left right bottomArm lowArm highArm coneWidth coneHeight cone_mem
  cone_eq_iff exists_cone_eq IsProfile endMap injOn_endMap surjective_endMap_square)
open Unoriented.BordismB (stdShift stdReparam)

noncomputable section

namespace BordismPresentation.Rigidity

variable {m : ℕ}

/-- **The slab over a cylinder as a cofold**: of the cylinder with its reflection, the source
being the two copies squeezed into one segment by the unit isomorphism. -/
theorem exists_isCofoldShape_cylinder (Z : ClosedOrientedManifold m) :
    ∃ κ : I × (cylinder Z).carrier → I × (cylinder Z).carrier,
      IsCofoldShape (fun z => cylinderFlip Z z)
        ((cylinderShape (S := cylinder Z) id).relabelSrc (leftUnitDiffeo (cylinder Z) 1 one_pos))
        κ := by
  obtain ⟨φ, hφc, hφm, hφ0, hφ1, hφl, hφu⟩ := exists_segment_map
    continuous_segmentFillIn_injective.1 continuous_segmentSqueezeIn_injective.1
    continuous_segmentFillIn_injective.2 continuous_segmentSqueezeIn_injective.2
    segmentFillIn_zero segmentSqueezeIn_zero.symm segmentSqueezeIn_one
  let ψ : ℝ → ℝ := IccExtend zero_le_one fun w => ((φ w : I) : ℝ)
  have hψe : ∀ w : I, ψ w = φ w := fun w => IccExtend_val _ _ w
  have hψ : IsProfile ψ := by
    refine ⟨(continuous_subtype_val.comp hφc).Icc_extend', fun x hx y hy hxy => ?_,
      (hψe ⟨0, left_mem_Icc.2 zero_le_one⟩).trans (congrArg Subtype.val hφ0),
      (hψe ⟨1, right_mem_Icc.2 zero_le_one⟩).trans (congrArg Subtype.val hφ1)⟩
    rw [show ψ x = φ ⟨x, hx⟩ from hψe ⟨x, hx⟩, show ψ y = φ ⟨y, hy⟩ from hψe ⟨y, hy⟩]
    exact hφm hxy
  have hb : Bijective (endMap IsProfile.id hψ IsProfile.id).square :=
    ⟨fun p q h => by
      have := injOn_endMap IsProfile.id hψ IsProfile.id ⟨p.1.2, p.2.2⟩ ⟨q.1.2, q.2.2⟩
        (congrArg (fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ))) h)
      simp only [Prod.mk.injEq, ← Subtype.ext_iff] at this
      exact Prod.ext this.1 this.2, surjective_endMap_square IsProfile.id hψ IsProfile.id⟩
  let G : I × I ≃ₜ I × I := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ hb) (endMap IsProfile.id hψ IsProfile.id).continuous_square
  have hG : ∀ (p : I × I) (s w : I), (s : ℝ) = p.1 →
      (1 - (p.1 : ℝ)) * ψ p.2 + p.1 * p.2 = w → G p = (s, w) := fun p s w hs hw => by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (1 - (p.2 : ℝ)) * id (p.1 : ℝ) + p.2 * p.1 = s
      rw [hs, id]
      ring
    · show (1 - ((1 - (p.2 : ℝ)) * id (p.1 : ℝ) + p.2 * p.1)) * ψ p.2 +
        ((1 - (p.2 : ℝ)) * id (p.1 : ℝ) + p.2 * p.1) * id (p.2 : ℝ) = w
      rw [← hw]
      simp only [id]
      ring
  -- the cone from the middle of the edge of the source
  let C : I × I → I × I := fun p =>
    (⟨1 - coneHeight p.1 (unitInterval.symm p.2),
      by linarith [(cone_mem p.1 (unitInterval.symm p.2)).2.2],
      by linarith [(cone_mem p.1 (unitInterval.symm p.2)).2.1]⟩,
      ⟨coneWidth p.1 (unitInterval.symm p.2), (cone_mem p.1 (unitInterval.symm p.2)).1⟩)
  have hC : Continuous C := by
    unfold C coneHeight coneWidth BordismPresentation.Fold.coneEdgeHeight
      BordismPresentation.Fold.coneEdgeWidth
    fun_prop
  have hCeq : ∀ p q, C p = C q ↔ p = q ∨ p.2 = 0 ∧ q.2 = 0 := fun p q => by
    have hval : C p = C q ↔
        coneWidth p.1 (unitInterval.symm p.2) = coneWidth q.1 (unitInterval.symm q.2) ∧
          coneHeight p.1 (unitInterval.symm p.2) = coneHeight q.1 (unitInterval.symm q.2) :=
      ⟨fun h => ⟨congrArg (fun z : I × I => (z.2 : ℝ)) h,
        sub_right_inj.1 (congrArg (fun z : I × I => (z.1 : ℝ)) h :)⟩,
        fun ⟨a, b⟩ => Prod.ext (Subtype.ext (congrArg (fun h => 1 - h) b)) (Subtype.ext a)⟩
    rw [hval, cone_eq_iff]
    constructor
    · rintro ⟨h | h, he⟩
      · exact .inl (Prod.ext h (unitInterval.symm_inj.1 he))
      · have hp : p.2 = 0 := Subtype.ext (by simpa using h)
        exact .inr ⟨hp, by rw [← unitInterval.symm_inj.1 he, hp]⟩
    · rintro (rfl | ⟨hp, hq⟩)
      · exact ⟨.inl rfl, rfl⟩
      · exact ⟨.inr (by simp [hp]), by rw [hp, hq]⟩
  have hCs : Surjective C := fun ⟨s, w⟩ => by
    obtain ⟨ρ, t, hw, hh⟩ := exists_cone_eq w (unitInterval.symm s)
    refine ⟨(ρ, unitInterval.symm t), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · simp [C, hh]
    · simp [C, hw]
  let e := cylinderDiffeomorph Z
  let κ : I × (cylinder Z).carrier → I × (cylinder Z).carrier := fun a =>
    ((G.symm (C (a.1, (e a.2).1))).1, e.symm ((G.symm (C (a.1, (e a.2).1))).2, (e a.2).2))
  have hκ : ∀ ρ τ x s w, G (s, w) = C (ρ, τ) → κ (ρ, e.symm (τ, x)) = (s, e.symm (w, x)) :=
    fun ρ τ x s w h => by simp [κ, ← h]
  have hedge : ∀ (ρ : I) (x : Z.carrier) (s w : I),
      (s : ℝ) = 1 - BordismPresentation.Fold.coneEdgeHeight ρ →
      (w : ℝ) = BordismPresentation.Fold.coneEdgeWidth ρ → (s = 1 ∨ w = 0 ∨ w = 1) →
      κ (ρ, e.symm (1, x)) = (s, e.symm (w, x)) := fun ρ x s w hs hw hor => by
    refine hκ ρ 1 x s w ?_
    have hC1 : C (ρ, 1) = (s, w) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
        simp [C, coneHeight, coneWidth, hs, hw]
    rw [hC1]
    refine hG _ _ _ rfl ?_
    rcases hor with rfl | rfl | rfl <;> simp [hψ.map_zero, hψ.map_one]
  refine ⟨κ, ⟨?_, ?_, fun a b => ?_, fun p => ?_, fun p => ?_, fun u x => ?_, fun u x => ?_,
    fun u x => ?_⟩⟩
  · have h : Continuous fun a : I × (cylinder Z).carrier => G.symm (C (a.1, (e a.2).1)) :=
      G.symm.continuous.comp (hC.comp (continuous_fst.prodMk
        (continuous_fst.comp (e.continuous.comp continuous_snd))))
    exact h.fst.prodMk (e.symm.continuous.comp (h.snd.prodMk
      (continuous_snd.comp (e.continuous.comp continuous_snd))))
  · rintro ⟨s, c⟩
    obtain ⟨⟨w, x⟩, rfl⟩ : ∃ p, e.symm p = c := e.symm.surjective c
    obtain ⟨⟨ρ, τ⟩, hp⟩ := hCs (G (s, w))
    exact ⟨(ρ, e.symm (τ, x)), hκ ρ τ x s w hp.symm⟩
  · obtain ⟨⟨ρ, c⟩, ρ', c'⟩ := a, b
    obtain ⟨⟨τ, x⟩, rfl⟩ : ∃ p, e.symm p = c := e.symm.surjective c
    obtain ⟨⟨τ', x'⟩, rfl⟩ : ∃ p, e.symm p = c' := e.symm.surjective c'
    have hin : ∀ y, (cylinder Z).inCollar (halfLineMk 0, y) = e.symm (0, y) := fun y =>
      cylinderInCollar_zero y
    show κ _ = κ _ ↔ _
    constructor
    · intro h
      simp only [κ, Diffeomorph.apply_symm_apply, Prod.mk.injEq,
        EmbeddingLike.apply_eq_iff_eq] at h
      obtain ⟨h₁, h₂, rfl⟩ := h
      rcases (hCeq _ _).1 (G.symm.injective (Prod.ext h₁ h₂)) with h | ⟨h, h'⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact .inl rfl
      · obtain rfl : τ = 0 := h
        obtain rfl : τ' = 0 := h'
        exact .inr ⟨x, (hin x).symm, (hin x).symm⟩
    · rintro (h | ⟨y, h, h'⟩)
      · rw [h]
      · simp only [hin, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h h'
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := h'
        simp only [κ, Diffeomorph.apply_symm_apply, (hCeq (ρ, 0) (ρ', 0)).2 (.inr ⟨rfl, rfl⟩)]
  · obtain ⟨⟨τ, x⟩, rfl⟩ : ∃ v, e.symm v = p := e.symm.surjective p
    show κ _ = (_, leftUnitDiffeo (cylinder Z) 1 one_pos _)
    rw [leftUnitDiffeo_cylinder_glueL]
    refine hκ _ _ _ _ _ ?_
    have hf : (cylinderDiffeomorph Z (cylinderFlip Z (e.symm (τ, x)))).1 = unitInterval.symm τ := by
      refine Subtype.ext ?_
      simp [cylinderFlip, e]
    rw [hf]
    have hC0 : C (left, τ) = (0, lowerHalf (unitInterval.symm τ)) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
        simp [C, coneHeight, coneWidth, BordismPresentation.Fold.coneEdgeHeight,
          BordismPresentation.Fold.coneEdgeWidth, lowerHalf]
      all_goals norm_num
    rw [hC0]
    refine hG _ _ _ rfl ?_
    simp [hψe, hφl]
  · obtain ⟨⟨τ, x⟩, rfl⟩ : ∃ v, e.symm v = p := e.symm.surjective p
    show κ _ = (_, leftUnitDiffeo (cylinder Z) 1 one_pos _)
    rw [leftUnitDiffeo_cylinder_glueR, Diffeomorph.apply_symm_apply]
    refine hκ _ _ _ _ _ ?_
    have hC1 : C (right, τ) = (0, upperHalf τ) := by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
        simp [C, coneHeight, coneWidth, BordismPresentation.Fold.coneEdgeHeight,
          BordismPresentation.Fold.coneEdgeWidth, upperHalf]
      all_goals norm_num
      all_goals ring
    rw [hC1]
    refine hG _ _ _ rfl ?_
    simp [hψe, hφu]
  · show κ (lowArm u, (cylinder Z).outCollar (halfLineMk 0, x)) =
      (u, (cylinder Z).inCollar (halfLineMk 0, x))
    rw [show (cylinder Z).outCollar (halfLineMk 0, x) = e.symm (1, x) from cylinderOutCollar_zero x,
      show (cylinder Z).inCollar (halfLineMk 0, x) = e.symm (0, x) from cylinderInCollar_zero x]
    refine hedge _ _ _ _ ?_ ?_ (.inr (.inl rfl))
    · simp only [BordismPresentation.Fold.coneEdgeHeight, lowArm]
      rw [max_eq_left (by linarith [u.2.2] : 4 * ((u : ℝ) / 4) - 3 ≤ _),
        max_eq_right (by linarith [u.2.2])]
      ring
    · simp only [BordismPresentation.Fold.coneEdgeWidth, lowArm]
      rw [max_eq_left ((min_le_right _ _).trans (by linarith [u.2.2]))]
      simp
  · show κ (bottomArm u, (cylinder Z).outCollar (halfLineMk 0, x)) =
      (right, e.symm (u, x))
    rw [show (cylinder Z).outCollar (halfLineMk 0, x) = e.symm (1, x) from cylinderOutCollar_zero x]
    refine hedge _ _ _ _ ?_ ?_ (.inl rfl)
    · simp only [BordismPresentation.Fold.coneEdgeHeight, bottomArm]
      rw [max_eq_left (max_le (by linarith [u.2.1]) (by linarith [u.2.2]))]
      simp
    · simp only [BordismPresentation.Fold.coneEdgeWidth, bottomArm]
      rw [min_eq_right (by linarith [u.2.2]), max_eq_right (by linarith [u.2.1])]
      ring
  · show κ (highArm u, (cylinder Z).outCollar (halfLineMk 0, x)) =
      (u, (cylinder Z).outCollar (halfLineMk 0, x))
    rw [show (cylinder Z).outCollar (halfLineMk 0, x) = e.symm (1, x) from cylinderOutCollar_zero x]
    refine hedge _ _ _ _ ?_ ?_ (.inr (.inr rfl))
    · simp only [BordismPresentation.Fold.coneEdgeHeight, highArm]
      rw [max_eq_right (by linarith [u.2.2] : 1 - 4 * (1 - (u : ℝ) / 4) ≤ _),
        max_eq_right (by linarith [u.2.2])]
      ring
    · simp only [BordismPresentation.Fold.coneEdgeWidth, highArm]
      rw [min_eq_left (by linarith [u.2.2]), max_eq_right zero_le_one]
      simp

section Sum

variable {M A M' A' : ClosedOrientedManifold m} {R : BordismB A M} {f : BordismB M A}
  {R' : BordismB A' M'} {f' : BordismB M' A'}

/-- The disjoint union of two cofolds is a cofold, with the pieces regrouped. -/
theorem IsCofoldShape.sum {r : f.carrier → R.carrier} {r' : f'.carrier → R'.carrier}
    {Q : CellShape (glue R f) (cylinder A)} {Q' : CellShape (glue R' f') (cylinder A')}
    {q : I × f.carrier → Q.carrier} {q' : I × f'.carrier → Q'.carrier}
    (h : IsCofoldShape r Q q) (h' : IsCofoldShape r' Q' q') :
    IsCofoldShape (R := R.sum R') (f := f.sum f') (Sum.map r r')
      (((Q.sum Q').relabelSrc (sumGlueDiffeo R R' f f')).relabelTgt (cylinderSumIso A A').symm)
      (fun a => Sum.map (fun p => q (a.1, p)) (fun p => q' (a.1, p)) a.2) where
  continuous := by
    refine ((h.continuous.sumMap h'.continuous).comp
      (Homeomorph.prodSumDistrib (X := I) (Y := f.carrier) (Z := f'.carrier)).continuous).congr ?_
    rintro ⟨u, p | p⟩ <;> rfl
  surjective := by
    rintro (z | z)
    · obtain ⟨⟨u, p⟩, rfl⟩ := h.surjective z
      exact ⟨(u, Sum.inl p), rfl⟩
    · obtain ⟨⟨u, p⟩, rfl⟩ := h'.surjective z
      exact ⟨(u, Sum.inr p), rfl⟩
  eq_iff := by
    rintro ⟨u, p | p⟩ ⟨v, p' | p'⟩
    · constructor
      · intro he
        rcases (h.eq_iff (u, p) (v, p')).1 (Sum.inl.inj he) with e | ⟨x, e, e'⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact .inl rfl
        · exact .inr ⟨Sum.inl x, congrArg Sum.inl e, congrArg Sum.inl e'⟩
      · rintro (e | ⟨x | x, e, e'⟩)
        · rw [e]
        · exact congrArg Sum.inl
            ((h.eq_iff _ _).2 (.inr ⟨x, Sum.inl.inj e, Sum.inl.inj e'⟩))
        · exact (Sum.inl_ne_inr e).elim
    · refine iff_of_false (fun he => Sum.inl_ne_inr he) ?_
      rintro (e | ⟨x | x, e, e'⟩)
      exacts [Sum.inl_ne_inr (congrArg Prod.snd e), Sum.inr_ne_inl e', Sum.inl_ne_inr e]
    · refine iff_of_false (fun he => Sum.inr_ne_inl he) ?_
      rintro (e | ⟨x | x, e, e'⟩)
      exacts [Sum.inr_ne_inl (congrArg Prod.snd e), Sum.inr_ne_inl e, Sum.inl_ne_inr e']
    · constructor
      · intro he
        rcases (h'.eq_iff (u, p) (v, p')).1 (Sum.inr.inj he) with e | ⟨x, e, e'⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact .inl rfl
        · exact .inr ⟨Sum.inr x, congrArg Sum.inr e, congrArg Sum.inr e'⟩
      · rintro (e | ⟨x | x, e, e'⟩)
        · rw [e]
        · exact (Sum.inr_ne_inl e).elim
        · exact congrArg Sum.inr
            ((h'.eq_iff _ _).2 (.inr ⟨x, Sum.inr.inj e, Sum.inr.inj e'⟩))
  source_left := by
    rintro (p | p)
    · exact (congrArg Sum.inl (h.source_left p)).trans
        (congrArg (Sum.map Q.src Q'.src) (sumGlueDiffeo_glueL_inl R R' f f' (r p)).symm)
    · exact (congrArg Sum.inr (h'.source_left p)).trans
        (congrArg (Sum.map Q.src Q'.src) (sumGlueDiffeo_glueL_inr R R' f f' (r' p)).symm)
  source_right := by
    rintro (p | p)
    · exact (congrArg Sum.inl (h.source_right p)).trans
        (congrArg (Sum.map Q.src Q'.src) (sumGlueDiffeo_glueR_inl R R' f f' p).symm)
    · exact (congrArg Sum.inr (h'.source_right p)).trans
        (congrArg (Sum.map Q.src Q'.src) (sumGlueDiffeo_glueR_inr R R' f f' p).symm)
  inSide := by
    rintro u (a | a)
    exacts [congrArg Sum.inl (h.inSide u a), congrArg Sum.inr (h'.inSide u a)]
  target := by
    rintro u (a | a)
    exacts [congrArg Sum.inl (h.target u a), congrArg Sum.inr (h'.target u a)]
  outSide := by
    rintro u (a | a)
    exacts [congrArg Sum.inl (h.outSide u a), congrArg Sum.inr (h'.outSide u a)]

end Sum

variable {Y Y' : CobBicat m} {f : Y ⟶ Y'} {g : Y' ⟶ Y}
  {x : CategoryStruct.comp f g ⟶ CategoryStruct.id Y} {r : BordismB.carrier g → BordismB.carrier f}
  {Q : CellShape (glue f g) (cylinder Y.as)} {q : I × BordismB.carrier g → Q.carrier}

/-- A cofold tensored on the right with an identity has the shape of a cofold, matched on the
identity by the reflection of the cylinder. -/
theorem exists_isCofoldShape_rightTensorCounit (hx : HasShape x Q) (hq : IsCofoldShape r Q q)
    (Z : CobBicat m) :
    ∃ (Q' : CellShape (glue (BordismB.sum f (cylinder Z.as)) (BordismB.sum g (cylinder Z.as)))
        (cylinder (Y.as.sum Z.as))) (q' : _),
      HasShape ((BordismBicat m).monoidal.rightTensorCounit x Z) Q' ∧
      IsCofoldShape (Sum.map r fun z => cylinderFlip Z.as z) Q' q' := by
  obtain ⟨κ, hκ⟩ := exists_isCofoldShape_cylinder Z.as
  refine ⟨_, _, ?_, hq.sum hκ⟩
  refine (hx.rightTensorCounit Z).of_homeomorph
    (Homeomorph.refl (Q.carrier ⊕ I × (cylinder Z.as).carrier)) (fun p => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have e : ∀ w, Sum.map Q.src (cylinderShape (S := cylinder Z.as) id).src
      (((CollarDiffeo.refl (glue f g)).sum (leftUnitDiffeo (cylinder Z.as) 1 one_pos)) w) =
      Sum.map Q.src ((cylinderShape (S := cylinder Z.as) id).relabelSrc
        (leftUnitDiffeo (cylinder Z.as) 1 one_pos)).src w := by
    rintro (w | w) <;> rfl
  exact e (sumGlueDiffeo f (cylinder Z.as) g (cylinder Z.as) p)

/-- A cofold tensored on the left with an identity has the shape of a cofold, matched on the
identity by the reflection of the cylinder. -/
theorem exists_isCofoldShape_leftTensorCounit (hx : HasShape x Q) (hq : IsCofoldShape r Q q)
    (Z : CobBicat m) :
    ∃ (Q' : CellShape (glue ((cylinder Z.as).sum f) ((cylinder Z.as).sum g))
        (cylinder (Z.as.sum Y.as))) (q' : _),
      HasShape ((BordismBicat m).monoidal.leftTensorCounit Z x) Q' ∧
      IsCofoldShape (Sum.map (fun z => cylinderFlip Z.as z) r) Q' q' := by
  obtain ⟨κ, hκ⟩ := exists_isCofoldShape_cylinder Z.as
  refine ⟨_, _, ?_, hκ.sum hq⟩
  refine (hx.leftTensorCounit Z).of_homeomorph
    (Homeomorph.refl ((I × (cylinder Z.as).carrier) ⊕ Q.carrier)) (fun p => ?_)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have e : ∀ w, Sum.map (cylinderShape (S := cylinder Z.as) id).src Q.src
      (((leftUnitDiffeo (cylinder Z.as) 1 one_pos).sum (CollarDiffeo.refl (glue f g))) w) =
      Sum.map ((cylinderShape (S := cylinder Z.as) id).relabelSrc
        (leftUnitDiffeo (cylinder Z.as) 1 one_pos)).src Q.src w := by
    rintro (w | w) <;> rfl
  exact e (sumGlueDiffeo (cylinder Z.as) f (cylinder Z.as) g p)

end BordismPresentation.Rigidity

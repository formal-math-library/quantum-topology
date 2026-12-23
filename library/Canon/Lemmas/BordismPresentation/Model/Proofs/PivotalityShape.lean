/-
The opened legs of the bubble are mapping cylinders.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.CalculusStack
import Canon.Lemmas.BordismPresentation.Model.Fold.Reverse
import Canon.Lemmas.BordismPresentation.Model.PivotalityLeg
import Canon.Lemmas.BordismPresentation.Model.PivotalityOpen
import Canon.Lemmas.BordismPresentation.Model.PivotalityPlanar
import Canon.Lemmas.BordismPresentation.Model.PivotalityProduct
import Canon.Lemmas.BordismPresentation.Model.Proofs.CylinderOfHomeomorph

/-!
# The Pivotality relations

A pair of pants with a disc in one leg is an annulus, so the bubble which is opened on that leg is
a product over its source: the fold of the copants and the product of the segment and the disc
form a collar of three edges of a square times the circle, and the cylinder over the other leg
fills the rest of the square.  So the opening half is the class of a mapping cylinder and each
closing half is invertible with its time reversal as inverse.

## Main results

* `BordismPresentation.Model.exists_ofDiffeo_of_opened`: a fold with a cell which fits into such a
  product is a mapping cylinder.
* `BordismPresentation.Model.BuildInput.IsCircleInput.firstLegOpen_ofDiffeo`,
  `secondLegOpen_ofDiffeo`: the opening halves are mapping cylinders.
* `BordismPresentation.Model.BuildInput.IsCircleInput.firstLegClose`, `secondLegClose`: the two
  Pivotality relations of the built data.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)
open BordismPresentation.Fold (IsCofoldMap left right downArm bottomArm upArm)

noncomputable section

namespace BordismPresentation.Model

/-- A point of the cube as a point of `[0, 1]` times the cylinder over the circle. -/
def cubeToCylinder : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Circle →
    Icc (0 : ℝ) 1 × (cylinder circle).carrier :=
  fun z => (z.1, (cylinderDiffeomorph circle).symm z.2)

/-- The cube is the product of the segment and the cylinder. -/
theorem bijective_cubeToCylinder : Bijective cubeToCylinder :=
  Function.Bijective.prodMap bijective_id (cylinderDiffeomorph circle).symm.bijective

/-- The cube maps continuously to the product. -/
theorem continuous_cubeToCylinder : Continuous cubeToCylinder :=
  continuous_fst.prodMk ((cylinderDiffeomorph circle).symm.continuous.comp continuous_snd)

/-- **A fold with a cell which fits into a product.**  The fold of the copants followed by a cell
`b` put into the legs is a mapping cylinder, if the fold and a shape of `b` fill the product of
the segment and the cylinder over the waist as a stacked cell must, with the waist along the
lower edges and the target in the top. -/
theorem exists_ofDiffeo_of_opened {mul : BordismB (circle.sum circle) circle}
    {W : TwoBordism (glue (BordismB.reverse mul) mul) (cylinder circle)}
    {q : Icc (0 : ℝ) 1 × mul.carrier → W.carrier}
    (hq : IsCofoldMap (BuildInput.reversePoint mul) W q)
    {T : BordismB (circle.sum circle) (circle.sum circle)}
    {b : Class (cylinder (circle.sum circle)) T} {Qb : CellShape (cylinder (circle.sum circle)) T}
    (hb : HasShape b Qb) {j : Icc (0 : ℝ) 1 × mul.carrier → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Circle}
    {k : Qb.carrier → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Circle}
    (hj : Continuous j) (hk : Continuous k) (hji : Injective j) (hki : Injective k)
    (hcover : range j ∪ range k = univ)
    (hmeet : ∀ a z, j a = k z → ∃ y, a.2 = mul.inCollar (halfLineMk 0, y))
    (hdown : ∀ u y, j (downArm u, mul.inCollar (halfLineMk 0, y)) = k (Qb.inSide (u, y)))
    (hbottom : ∀ u y, j (bottomArm u, mul.inCollar (halfLineMk 0, y)) =
      k (Qb.src ((cylinderDiffeomorph (circle.sum circle)).symm (u, y))))
    (hup : ∀ u y, j (upArm u, mul.inCollar (halfLineMk 0, y)) = k (Qb.outSide (u, y)))
    (hwaist : ∀ (s : Icc (0 : ℝ) 1) w,
      ((j (s, mul.outCollar (halfLineMk 0, w))).1 : ℝ) = Fold.coneEdgeHeight s ∧
        ((j (s, mul.outCollar (halfLineMk 0, w))).2.1 : ℝ) = Fold.coneEdgeWidth s ∧
        (j (s, mul.outCollar (halfLineMk 0, w))).2.2 = w)
    (hjtop : ∀ s p, s = left ∨ s = right → ((j (s, p)).1 : ℝ) = 1)
    (hktop : ∀ x, ((k (Qb.tgt x)).1 : ℝ) = 1) :
    ∃ p : CollarDiffeo (cylinder circle) (glue (BordismB.reverse mul) (glue T mul)),
      Class.vcomp (classTimeReverse (Class.mk W))
        (Class.hglue (Class.id (BordismB.reverse mul)) (Class.vcomp
          (Class.ofDiffeo (leftUnitDiffeo mul 1 one_pos).symm) (Class.hglue b (Class.id mul)))) =
        Class.ofDiffeo p := by
  let r : mul.carrier ≃ₜ (BordismB.reverse mul).carrier := Homeomorph.refl _
  have hfold := IsCofoldMap.timeReverse (S := mul) (S' := BordismB.reverse mul) r (fun _ => rfl)
    (fun _ => rfl) hq
  let Q : CellShape (cylinder circle) (glue (BordismB.reverse mul) (glue T mul)) :=
    { carrier := Icc (0 : ℝ) 1 × (cylinder circle).carrier
      src := fun p => (⟨0, left_mem_Icc.2 zero_le_one⟩, p)
      tgt := fun _ => (⟨1, right_mem_Icc.2 zero_le_one⟩,
        (cylinderDiffeomorph circle).symm (left, (1 : Circle)))
      inSide := fun c => (c.1, (cylinder circle).inCollar (halfLineMk 0, c.2))
      outSide := fun c => (c.1, (cylinder circle).outCollar (halfLineMk 0, c.2)) }
  have : T2Space Q.carrier :=
    inferInstanceAs (T2Space (Icc (0 : ℝ) 1 × (cylinder circle).carrier))
  have hedge : ∀ (s v u : Icc (0 : ℝ) 1) w, Fold.coneEdgeHeight s = v → Fold.coneEdgeWidth s = u →
      cubeToCylinder (j (s, mul.outCollar (halfLineMk 0, w))) =
        (v, (cylinderDiffeomorph circle).symm (u, w)) := fun s v u w hv hu => by
    obtain ⟨e₁, e₂, e₃⟩ := hwaist s w
    exact congrArg cubeToCylinder (a₂ := (v, u, w))
      (Prod.ext (Subtype.ext (e₁.trans hv)) (Prod.ext (Subtype.ext (e₂.trans hu)) e₃))
  have hinj' : Injective (cubeToCylinder ∘ j) := bijective_cubeToCylinder.1.comp hji
  have hcov : range (cubeToCylinder ∘ j) ∪ range (cubeToCylinder ∘ k) = univ := by
    rw [range_comp, range_comp, ← image_union, hcover, image_univ]
    exact bijective_cubeToCylinder.2.range_eq
  obtain ⟨tgt, htgt, W', hW', h, hs, ht, hi, ho⟩ := hfold.hasShape_stack
    (r := r.symm) (fun _ _ => rfl) (fun _ => rfl) hb Q (cubeToCylinder ∘ j) (cubeToCylinder ∘ k)
    (continuous_cubeToCylinder.comp hj) (continuous_cubeToCylinder.comp hk)
    hinj' (bijective_cubeToCylinder.1.comp hki) hcov
    (fun a z e => hmeet a z (bijective_cubeToCylinder.1 e))
    (fun u y => congrArg cubeToCylinder (hdown u y))
    (fun u y => congrArg cubeToCylinder (hbottom u y))
    (fun u y => congrArg cubeToCylinder (hup u y))
    (fun u x => (hedge _ ⟨0, left_mem_Icc.2 zero_le_one⟩ u x (coneEdge_arms u).2.1.2
      (coneEdge_arms u).2.1.1).symm)
    (fun u x => ((hedge _ u left x (coneEdge_arms u).1.2 (coneEdge_arms u).1.1).trans
      (congrArg (Prod.mk u) ((cylinderDiffeomorph circle).toEquiv.symm_apply_eq.2
        (BordismB.cylinderDiffeomorph_inCollar_zero x).symm))).symm)
    (fun u x => ((hedge _ u right x (coneEdge_arms u).2.2.2 (coneEdge_arms u).2.2.1).trans
      (congrArg (Prod.mk u) ((cylinderDiffeomorph circle).toEquiv.symm_apply_eq.2
        (BordismB.cylinderDiffeomorph_outCollar_zero x).symm))).symm)
  refine (exists_ofDiffeo_of_product (W := W') (fun c => ?_) h hs (fun z => ?_) hi ho).imp
    fun p hp => hW'.symm.trans hp
  · obtain ⟨⟨u, x⟩, rfl⟩ := (cylinderDiffeomorph circle).symm.surjective c
    refine ⟨Sum.inl x, (isPreconnected_range
      ((cylinderDiffeomorph circle).symm.continuous.comp (continuous_id.prodMk
        (continuous_const : Continuous fun _ : Icc (0 : ℝ) 1 => x)))).subset_connectedComponent
        ⟨u, rfl⟩ ⟨left, (cylinderInCollar_zero x).symm⟩⟩
  · let height : Q.carrier → ℝ := fun e : Icc (0 : ℝ) 1 × (cylinder circle).carrier => e.1
    refine (congrArg height (ht z)).trans ?_
    rcases htgt z with ⟨s, p, hsp, e⟩ | ⟨x, e⟩
    exacts [(congrArg height e).trans (hjtop s p hsp), (congrArg height e).trans (hktop x)]

section Pieces

variable {mul : BordismB (circle.sum circle) circle} {ι : mul.carrier → ℂ}
  {disc : BordismB (ClosedOrientedManifold.empty 1) circle} {κ : disc.carrier → ℂ}

/-- The two circles at the legs, the one with the disc first. -/
theorem legEnd_cases (i : Bool) (y : Circle ⊕ Circle) :
    (∃ w, y = legEnd i w) ∨ ∃ w, y = legEnd (!i) w := by
  cases i <;> rcases y with w | w <;> simp [legEnd]

/-- The two legs are different circles. -/
theorem legEnd_ne (i : Bool) (w w' : Circle) : legEnd i w ≠ legEnd (!i) w' := by
  cases i <;> simp [legEnd]

/-- **The product filled by an opened leg**: with `j` for the fold, `kD` for the disc in the leg
`i` and `l` for the cylinder over the other leg. -/
theorem exists_leg_pieces (hm : IsStandardPants mul ι) (hd : IsStandardDisc disc κ) (i : Bool) :
    ∃ (j : Icc (0 : ℝ) 1 × mul.carrier → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Circle)
      (kD : Icc (0 : ℝ) 1 × disc.carrier → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Circle)
      (l : Icc (0 : ℝ) 1 × (cylinder circle).carrier → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Circle),
      Continuous j ∧ Continuous kD ∧ Continuous l ∧ Injective j ∧ Injective kD ∧ Injective l ∧
      range j ∪ (range kD ∪ range l) = univ ∧ (∀ c e, kD c ≠ l e) ∧
      (∀ a c, j a = kD c → ∃ y, a.2 = mul.inCollar (halfLineMk 0, y)) ∧
      (∀ a c, j a = l c → ∃ y, a.2 = mul.inCollar (halfLineMk 0, y)) ∧
      (∀ s w, j (s, mul.inCollar (halfLineMk 0, legEnd i w)) =
        kD (s, disc.outCollar (halfLineMk 0, w))) ∧
      (∀ (s h x : Icc (0 : ℝ) 1) w, Fold.coneEdgeHeight s = h → Fold.coneEdgeWidth s = x →
        j (s, mul.inCollar (halfLineMk 0, legEnd (!i) w)) =
          l (h, (cylinderDiffeomorph circle).symm (x, w))) ∧
      (∀ (s : Icc (0 : ℝ) 1) w,
        ((j (s, mul.outCollar (halfLineMk 0, w))).1 : ℝ) = Fold.coneEdgeHeight s ∧
          ((j (s, mul.outCollar (halfLineMk 0, w))).2.1 : ℝ) = Fold.coneEdgeWidth s ∧
          (j (s, mul.outCollar (halfLineMk 0, w))).2.2 = w) ∧
      (∀ s p, s = left ∨ s = right → ((j (s, p)).1 : ℝ) = 1) ∧
      (∀ s d, s = left ∨ s = right → ((kD (s, d)).1 : ℝ) = 1) ∧
      ∀ c, ((l (right, c)).1 : ℝ) = 1 := by
  obtain ⟨J, K, hJ, hK, hJi, hKi, hcov, hmeet, hout, hin⟩ := exists_capped_leg hm hd i
  obtain ⟨j, k, l, hjc, hkc, hlc, hji, hki, hli, hc, hjk, hjl, hkl, ⟨hjt, hkt, hlt⟩, hw⟩ :=
    exists_opened_pieces hJ hK hJi hKi hcov hmeet hin fun w w' h =>
      legEnd_ne i w w' (congrArg Prod.snd (mul.injective_inCollar h))
  let e : Icc (0 : ℝ) 1 × (cylinder circle).carrier → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Circle :=
    fun c => (c.1, cylinderDiffeomorph circle c.2)
  have hec : Continuous e :=
    continuous_fst.prodMk ((cylinderDiffeomorph circle).continuous.comp continuous_snd)
  have heb : Bijective e :=
    Function.Bijective.prodMap bijective_id (cylinderDiffeomorph circle).bijective
  have hz : ∀ {s : Icc (0 : ℝ) 1}, s = left ∨ s = right → (s : ℝ) = 0 ∨ (s : ℝ) = 1 := by
    rintro s (rfl | rfl) <;> simp
  refine ⟨j, k, l ∘ e, hjc, hkc, hlc.comp hec, hji, hki, hli.comp heb.1,
    by rw [heb.2.range_comp]; exact hc, fun c x => hkl c _, fun a c h => ?_, fun a c h => ?_,
    fun s w => (hjk _ _ _ _).2 ⟨rfl, w, rfl, rfl⟩, fun s h x w hh hx => ?_,
    fun s w => hw s _ w (hout w), fun s p hs => hjt s p (hz hs), fun s d hs => hkt s d (hz hs),
    fun c => ?_⟩
  · obtain ⟨-, w, hp, -⟩ := (hjk a.1 a.2 c.1 c.2).1 h
    exact ⟨_, hp⟩
  · exact ⟨_, ((hjl a.1 a.2 _ _ _).1 h).1⟩
  · refine (hjl _ _ _ _ _).2 ?_ |>.trans (congrArg (fun z => l (h, z))
      ((cylinderDiffeomorph circle).apply_symm_apply (x, w)).symm)
    exact ⟨rfl, hx.symm, hh.symm⟩
  · refine (hlt _).trans ?_
    simp [e]
    norm_num

/-- **An opened leg is a mapping cylinder**: the fold of the copants of standard pants followed
by a cell with the shape of the product of the disc in the leg `i` next to the cylinder over the
other leg. -/
theorem exists_ofDiffeo_of_legShape (hm : IsStandardPants mul ι) (hd : IsStandardDisc disc κ)
    {W : TwoBordism (glue (BordismB.reverse mul) mul) (cylinder circle)}
    {q : Icc (0 : ℝ) 1 × mul.carrier → W.carrier}
    (hq : IsCofoldMap (BuildInput.reversePoint mul) W q)
    {T : BordismB (circle.sum circle) (circle.sum circle)}
    {b : Class (cylinder (circle.sum circle)) T} {Qb : CellShape (cylinder (circle.sum circle)) T}
    (hb : HasShape b Qb) (i : Bool)
    (e : (Icc (0 : ℝ) 1 × disc.carrier) ⊕ (Icc (0 : ℝ) 1 × (cylinder circle).carrier) ≃ₜ
      Qb.carrier)
    (hin : ∀ u w, Qb.inSide (u, legEnd i w) =
        e (.inl (downArm u, disc.outCollar (halfLineMk 0, w))) ∧
      Qb.inSide (u, legEnd (!i) w) = e (.inr (u, (cylinder circle).inCollar (halfLineMk 0, w))))
    (hsrc : ∀ u w, Qb.src ((cylinderDiffeomorph (circle.sum circle)).symm (u, legEnd i w)) =
        e (.inl (bottomArm u, disc.outCollar (halfLineMk 0, w))) ∧
      Qb.src ((cylinderDiffeomorph (circle.sum circle)).symm (u, legEnd (!i) w)) =
        e (.inr (⟨0, left_mem_Icc.2 zero_le_one⟩, (cylinderDiffeomorph circle).symm (u, w))))
    (hout : ∀ u w, Qb.outSide (u, legEnd i w) =
        e (.inl (upArm u, disc.outCollar (halfLineMk 0, w))) ∧
      Qb.outSide (u, legEnd (!i) w) = e (.inr (u, (cylinder circle).outCollar (halfLineMk 0, w))))
    (htgt : ∀ x, (∃ s d, (s = left ∨ s = right) ∧ Qb.tgt x = e (.inl (s, d))) ∨
      ∃ c, Qb.tgt x = e (.inr (right, c))) :
    ∃ p : CollarDiffeo (cylinder circle) (glue (BordismB.reverse mul) (glue T mul)),
      Class.vcomp (classTimeReverse (Class.mk W))
        (Class.hglue (Class.id (BordismB.reverse mul)) (Class.vcomp
          (Class.ofDiffeo (leftUnitDiffeo mul 1 one_pos).symm) (Class.hglue b (Class.id mul)))) =
        Class.ofDiffeo p := by
  obtain ⟨j, kD, l, hjc, hkc, hlc, hji, hki, hli, hcov, hkl, hjk, hjl, hleg, hother, hwaist,
    hjt, hkt, hlt⟩ := exists_leg_pieces hm hd i
  let k : Qb.carrier → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 × Circle := Sum.elim kD l ∘ e.symm
  have hke : ∀ z, k (e z) = Sum.elim kD l z := fun z => congrArg _ (e.symm_apply_apply z)
  refine exists_ofDiffeo_of_opened hq hb (j := j) (k := k) hjc
    ((hkc.sumElim hlc).comp e.symm.continuous) hji ((hki.sumElim hli hkl).comp e.symm.injective)
    ?_ (fun a z h => ?_) (fun u y => ?_) (fun u y => ?_) (fun u y => ?_) hwaist hjt fun x => ?_
  · rw [show range k = range (Sum.elim kD l) from e.symm.surjective.range_comp _, Sum.elim_range]
    exact hcov
  · obtain ⟨z, rfl⟩ := e.surjective z
    rw [hke] at h
    rcases z with z | z
    exacts [hjk a z h, hjl a z h]
  · rcases legEnd_cases i y with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [(hin u w).1, hke]
      exact hleg _ _
    · rw [(hin u w).2, hke]
      exact (hother _ u left w (coneEdge_arms u).1.2 (coneEdge_arms u).1.1).trans
        (congrArg (fun c => l (u, c)) ((cylinderDiffeomorph circle).toEquiv.symm_apply_eq.2
          (BordismB.cylinderDiffeomorph_inCollar_zero (M := circle) w).symm))
  · rcases legEnd_cases i y with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [(hsrc u w).1, hke]
      exact hleg _ _
    · rw [(hsrc u w).2, hke]
      exact hother _ _ u w (coneEdge_arms u).2.1.2 (coneEdge_arms u).2.1.1
  · rcases legEnd_cases i y with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rw [(hout u w).1, hke]
      exact hleg _ _
    · rw [(hout u w).2, hke]
      exact (hother _ u right w (coneEdge_arms u).2.2.2 (coneEdge_arms u).2.2.1).trans
        (congrArg (fun c => l (u, c)) ((cylinderDiffeomorph circle).toEquiv.symm_apply_eq.2
          (BordismB.cylinderDiffeomorph_outCollar_zero (M := circle) w).symm))
  · rcases htgt x with ⟨s, d, hs, h⟩ | ⟨c, h⟩ <;> rw [h, hke]
    exacts [hkt s d hs, hlt c]

/-- The class opened on the first leg is a mapping cylinder. -/
theorem exists_ofDiffeo_of_openLeft (hm : IsStandardPants mul ι) (hd : IsStandardDisc disc κ)
    {W : TwoBordism (glue (BordismB.reverse mul) mul) (cylinder circle)}
    {q : Icc (0 : ℝ) 1 × mul.carrier → W.carrier}
    (hq : IsCofoldMap (BuildInput.reversePoint mul) W q) {T : BordismB circle circle}
    {t : T.carrier → Icc (0 : ℝ) 1 × disc.carrier} (ht : ∀ p, (t p).1 = left ∨ (t p).1 = right)
    {b : Class (cylinder (circle.sum circle)) (T.sum (cylinder circle))}
    (hb : HasShape b (((openShape disc t).sum (cylinderShape id)).relabelSrc
      (cylinderSumIso circle circle).symm)) :
    ∃ p : CollarDiffeo (cylinder circle)
        (glue (BordismB.reverse mul) (glue (T.sum (cylinder circle)) mul)),
      Class.vcomp (classTimeReverse (Class.mk W))
        (Class.hglue (Class.id (BordismB.reverse mul)) (Class.vcomp
          (Class.ofDiffeo (leftUnitDiffeo mul 1 one_pos).symm) (Class.hglue b (Class.id mul)))) =
        Class.ofDiffeo p :=
  exists_ofDiffeo_of_legShape hm hd hq hb false (Homeomorph.refl _) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) fun x => by
      rcases x with x | x
      exacts [.inl ⟨_, _, ht x, rfl⟩, .inr ⟨_, rfl⟩]

/-- The class opened on the second leg is a mapping cylinder. -/
theorem exists_ofDiffeo_of_openRight (hm : IsStandardPants mul ι) (hd : IsStandardDisc disc κ)
    {W : TwoBordism (glue (BordismB.reverse mul) mul) (cylinder circle)}
    {q : Icc (0 : ℝ) 1 × mul.carrier → W.carrier}
    (hq : IsCofoldMap (BuildInput.reversePoint mul) W q) {T : BordismB circle circle}
    {t : T.carrier → Icc (0 : ℝ) 1 × disc.carrier} (ht : ∀ p, (t p).1 = left ∨ (t p).1 = right)
    {b : Class (cylinder (circle.sum circle)) ((cylinder circle).sum T)}
    (hb : HasShape b (((cylinderShape id).sum (openShape disc t)).relabelSrc
      (cylinderSumIso circle circle).symm)) :
    ∃ p : CollarDiffeo (cylinder circle)
        (glue (BordismB.reverse mul) (glue ((cylinder circle).sum T) mul)),
      Class.vcomp (classTimeReverse (Class.mk W))
        (Class.hglue (Class.id (BordismB.reverse mul)) (Class.vcomp
          (Class.ofDiffeo (leftUnitDiffeo mul 1 one_pos).symm) (Class.hglue b (Class.id mul)))) =
        Class.ofDiffeo p :=
  exists_ofDiffeo_of_legShape hm hd hq hb true (Homeomorph.sumComm _ _) (fun _ _ => ⟨rfl, rfl⟩)
    (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => ⟨rfl, rfl⟩) fun x => by
      rcases x with x | x
      exacts [.inr ⟨_, rfl⟩, .inl ⟨_, _, ht x, rfl⟩]

end Pieces

namespace BuildInput.IsCircleInput

open CategoryTheory CategoryTheory.Bicategory

variable {I : BuildInput} (hI : IsCircleInput I)
include hI

/-- The opening half on the first leg is a mapping cylinder. -/
theorem firstLegOpen_ofDiffeo :
    ∃ p, firstLegOpen I.data = Class.ofDiffeo (M := circle) (N := circle) p := by
  obtain ⟨ι, κ, ⟨-, -, W₀, ι₀, hm, hmm, -⟩, ⟨-, -, D₀, κ₀, hd, hdd, -⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hmm
  obtain rfl := eq_of_heq hdd
  obtain ⟨Wε, qε, hε, hqε⟩ := hI.epsilon
  obtain ⟨Wμ, qμ, hμ, hqμ⟩ := hI.mu
  have : IsEmpty (Oriented.CobBicat.as (BordismBicat 1).monoidal.tensorUnit.unit).carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  obtain ⟨t, ht, hμshape⟩ := exists_hasShape_timeReverse_cofold (r := reversePoint I.unit)
    surjective_id hqμ
  have hb := hμshape.openLeft (X := circleObj)
  obtain ⟨p, hp⟩ := exists_ofDiffeo_of_openLeft hm hd hqε ht hb
  refine ⟨p, (firstLegOpen_eq I.data).trans ?_⟩
  refine Eq.trans ?_ hp
  simp only [BuildInput.data, ← hε, ← hμ]
  rfl

/-- The opening half on the second leg is a mapping cylinder. -/
theorem secondLegOpen_ofDiffeo :
    ∃ p, secondLegOpen I.data = Class.ofDiffeo (M := circle) (N := circle) p := by
  obtain ⟨ι, κ, ⟨-, -, W₀, ι₀, hm, hmm, -⟩, ⟨-, -, D₀, κ₀, hd, hdd, -⟩, -⟩ := hI.circleCells
  obtain rfl := eq_of_heq hmm
  obtain rfl := eq_of_heq hdd
  obtain ⟨Wε, qε, hε, hqε⟩ := hI.epsilon
  obtain ⟨Wμ, qμ, hμ, hqμ⟩ := hI.mu
  have : IsEmpty (Oriented.CobBicat.as (BordismBicat 1).monoidal.tensorUnit.unit).carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 1).carrier)
  obtain ⟨t, ht, hμshape⟩ := exists_hasShape_timeReverse_cofold (r := reversePoint I.unit)
    surjective_id hqμ
  have hb := hμshape.openRight (X := circleObj)
  obtain ⟨p, hp⟩ := exists_ofDiffeo_of_openRight hm hd hqε ht hb
  refine ⟨p, (secondLegOpen_eq I.data).trans ?_⟩
  refine Eq.trans ?_ hp
  simp only [BuildInput.data, ← hε, ← hμ]
  rfl

/-- The closing half on the first leg is invertible with its time reversal as inverse. -/
theorem firstLegClose :
    ∃ φ : _ ≅ _, φ.hom = BordismPresentation.Model.firstLegClose I.data ∧
      φ.inv = (cellReversal 1).rev (BordismPresentation.Model.firstLegClose I.data) :=
  I.exists_iso_firstLegClose hI.firstLegOpen_ofDiffeo

/-- The closing half on the second leg is invertible with its time reversal as inverse. -/
theorem secondLegClose :
    ∃ φ : _ ≅ _, φ.hom = BordismPresentation.Model.secondLegClose I.data ∧
      φ.inv = (cellReversal 1).rev (BordismPresentation.Model.secondLegClose I.data) :=
  I.exists_iso_secondLegClose hI.secondLegOpen_ofDiffeo

end BuildInput.IsCircleInput

end BordismPresentation.Model

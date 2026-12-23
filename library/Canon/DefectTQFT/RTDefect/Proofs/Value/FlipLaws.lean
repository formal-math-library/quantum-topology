/-
The laws of the flip.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Flip
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.ModelRelabel
import Canon.DefectTQFT.RTDefect.Proofs.Value.CylinderSum
import Canon.DefectTQFT.RTDefect.Proofs.Value.States
import Canon.Lemmas.DGGPR.Operations.Union

/-!
# The laws of the flip

The flip of no circles is the identity, it does not see the numbering of the circles and it is
multiplicative for disjoint unions.

## Main results

* `FieldTheoryResults.RTDefect.flipMap_eq_eqToHom`: no circles.
* `FieldTheoryResults.RTDefect.flipMap_comp_eqToHom`: renumbered circles.
* `FieldTheoryResults.RTDefect.flipMap_sum`: disjoint unions.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FrobeniusNetwork
open CGP (cylinderPoint)
open RibbonGraphB (unitSquare IsSameCoupon)
open FurtherNotions.RTDefect (cylinderSum cylinderSum_inl cylinderSum_inr cylinderSum_inCollar
  cylinderSum_outCollar preserves_cylinderSum)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}
  (Z : RTTheory k θ D) {S T : BordismB.ExtendedSurface}

omit [Preadditive C] in
/-- The bands of two models which agree on a circle agree there. -/
theorem bandPoint_eq_of_annulus_eq {P P' : CircleModel θ S} {a : Fin P.count} {a' : Fin P'.count}
    (h : P'.annulus a' = P.annulus a) : bandPoint P' a' = bandPoint P a :=
  funext fun p => congrArg (cylinderPoint S.surface p.1) (congrFun h _)

/-- **The flip does not see the numbering of circles.** -/
theorem flipMap_comp_eqToHom {P P' : CircleModel θ S} (σ : Fin P.count ≃ Fin P'.count)
    (hσ : ∀ i, P'.annulus (σ i) = P.annulus i ∧ P'.algebra (σ i) = P.algebra i)
    (hf : P.marked false = P'.marked false) (ht : P.marked true = P'.marked true) :
    flipMap Z P ≫ eqToHom (congrArg Z.obj ht) =
      eqToHom (congrArg Z.obj hf) ≫ flipMap Z P' := by
  obtain ⟨G', hG'⟩ := exists_isFlipGraph P'
  obtain ⟨G, hfig, hmap⟩ := exists_graph_eqToHom Z.map
    (X := BordismB.cylinder S.surface) (X₁ := BordismB.cylinder S.surface) hf ht HEq.rfl G'
  have hstrand : ∀ b : Fin P.count × Bool,
      flipStrand P' (σ b.1, b.2) = flipStrand P b ∧ flipFraming P' (σ b.1, b.2) = flipFraming P b :=
    fun b => ⟨funext fun s => congrFun (bandPoint_eq_of_annulus_eq (hσ b.1).1) _,
      funext fun s => congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) g 0 (1 : ℝ))
        (funext fun r => congrFun (bandPoint_eq_of_annulus_eq (hσ b.1).1) _)⟩
  have hG : IsFlipGraph P G := by
    rw [IsFlipGraph, eq_of_heq hfig, hG']
    refine Prod.ext ?_ ?_
    · show (⋃ b, _) = ⋃ b, _
      rw [← (σ.prodCongr (Equiv.refl Bool)).surjective.iUnion_comp]
      refine iUnion_congr fun b => ?_
      show curveFigure _ (flipStrand P' (σ b.1, b.2)) (flipFraming P' (σ b.1, b.2))
        (P'.algebra (σ b.1)).obj _ = _
      rw [(hstrand b).1, (hstrand b).2, (hσ b.1).2]
    · ext w
      refine σ.surjective.exists.trans (exists_congr fun a => ?_)
      have hsq : flipSquare P' (σ a) = flipSquare P a :=
        funext fun q => congrFun (bandPoint_eq_of_annulus_eq (hσ a).1) _
      rw [hsq, (hσ a).2]
  rw [flipMap_eq _ Z hG, flipMap_eq _ Z hG', hmap 0]
  simp

/-- **The flip of no circles is the identity.** -/
theorem flipMap_eq_eqToHom (P : CircleModel θ S) (hP : P.count = 0)
    (h : P.marked false = P.marked true) : flipMap Z P = eqToHom (congrArg Z.obj h) := by
  obtain ⟨G, hG⟩ := exists_isFlipGraph P
  have : IsEmpty (Fin P.count) := hP ▸ Fin.isEmpty
  have hfig : G.figure = (∅, ∅) := by
    rw [hG]
    refine Prod.ext (iUnion_of_empty _) ?_
    ext w
    simp
  obtain ⟨G₁, hfig₁, hmap⟩ := exists_graph_eqToHom Z.map (X := BordismB.cylinder S.surface)
    (X₁ := BordismB.cylinder S.surface) (a := P.marked false) (b := P.marked false) rfl h
    HEq.rfl G
  have hid : Z.map (S := P.marked false) (T := P.marked false)
      ⟨BordismB.cylinder S.surface, G₁, 0⟩ = 𝟙 _ := by
    refine Z.isGraphTQFT.1.map_id _ _ ⟨cylinderDiffeomorph S.surface,
      CGP.isCylinderMap_relabelIn_cylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
        (Manifold.Orientation.Preserves.id _), ?_, rfl⟩
    rw [eq_of_heq hfig₁, hfig]
    refine Prod.ext (eq_empty_of_forall_notMem ?_).symm rfl
    rintro z ⟨q, hq, -⟩
    obtain ⟨i, -⟩ := hq
    exact isEmptyElim i
  rw [flipMap_eq _ Z hG, ← cancel_mono (eqToHom (congrArg Z.obj h.symm)), eqToHom_trans,
    eqToHom_refl]
  refine Eq.trans ?_ hid
  rw [hmap 0]
  simp

omit [Preadditive C] in
/-- The coupons carried by a map are the coupons of the carried square. -/
theorem isSameCoupon_comp_iff {X Y : Type*} (j : X → Y) (x : unitSquare → X) (w : unitSquare → Y) :
    IsSameCoupon (j ∘ x) w ↔ ∃ w', IsSameCoupon x w' ∧ j ∘ w' = w := by
  constructor
  · rintro ⟨ρ, h, h'⟩
    exact ⟨x ∘ ρ, ⟨ρ, fun _ => rfl, h'⟩, funext fun q => (h q).symm⟩
  · rintro ⟨_, ⟨ρ, h, h'⟩, rfl⟩
    exact ⟨ρ, fun q => congrArg j (h q), h'⟩

/-- A union over the circles of both summands and the two sides. -/
theorem iUnion_sum_count {α : Type*} {m n : ℕ} (F : Fin (m + n) × Bool → Set α) :
    (⋃ b, F b) = (⋃ b : Fin m × Bool, F (Fin.castAdd n b.1, b.2)) ∪
      ⋃ b : Fin n × Bool, F (Fin.natAdd m b.1, b.2) := by
  ext z
  simp only [mem_iUnion, mem_union, Prod.exists]
  refine ⟨fun ⟨a, side, hz⟩ => ?_, ?_⟩
  · induction a using Fin.addCases with
    | left a => exact Or.inl ⟨a, side, hz⟩
    | right a => exact Or.inr ⟨a, side, hz⟩
  · rintro (⟨a, side, hz⟩ | ⟨a, side, hz⟩) <;> exact ⟨_, side, hz⟩

omit [Preadditive C] in
/-- A map of cylinders which carries the bands of a circle carries its part of the flip. -/
theorem map_flip_circle {P : CircleModel θ S} {R : CircleModel θ T} {a : Fin P.count}
    {b : Fin R.count} {J : (BordismB.cylinder S.surface).carrier →
      (BordismB.cylinder T.surface).carrier}
    (hJ : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) J)
    (hband : ∀ p, J (bandPoint P a p) = bandPoint R b p) (side : Bool) :
    pushFigure (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) J (curveFigure (𝓡∂ (2 + 1)) (flipStrand P (a, side))
        (flipFraming P (a, side)) (P.algebra a).obj (Ico 0 1)) =
      curveFigure (𝓡∂ (2 + 1)) (flipStrand R (b, side)) (flipFraming R (b, side))
        (P.algebra a).obj (Ico 0 1) := by
  have hstrand : J ∘ flipStrand P (a, side) = flipStrand R (b, side) :=
    funext fun s => hband _
  have hcont : ∀ s ∈ Ico (0 : ℝ) 1,
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (flipStrand P (a, side)) s := fun s hs => by
    refine ((contMDiffAt_bandPoint P a (flipHeight_mem_Ioo side hs.2)).mdifferentiableAt
      (by simp)).comp s (f := fun u => (flipHeight side u, flipTurn u, (0 : ℝ))) ?_
    exact (((contDiffAt_flipHeight side hs.2.le).differentiableAt (by simp)).prodMk
      (((contDiff_flipTurn.differentiable (by simp)).differentiableAt).prodMk
        (differentiableAt_const _))).mdifferentiableAt
  refine (pushFigure_curveFigure (φ := id) (γ' := flipStrand R (b, side))
    (w' := flipFraming R (b, side)) (fun s _ => hJ _) hcont
    (fun s hs => hstrand ▸ (hJ _).comp s (hcont s hs))
    (fun s _ => ⟨1, one_pos, hasDerivAt_id s⟩)
    (fun s _ => Eventually.of_forall fun u => congrFun hstrand u) fun s _ => ?_).trans
      (by rw [image_id])
  refine ⟨1, one_pos, 0, ?_⟩
  simp only [one_smul, zero_smul, add_zero, id]
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
      (fun r => bandPoint P a (flipHeight side s, flipTurn s, r)) 0 :=
    ((cylinderDiffeomorph S.surface).symm.contMDiff.comp
      ((contMDiff_const (c := Set.projIcc (0 : ℝ) 1 zero_le_one (flipHeight side s))).prodMk
        ((P.isLocalDiffeomorph a).contMDiff.comp
          ((contMDiff_const (c := Circle.exp (flipTurn s))).prodMk contMDiff_id)))
      ).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  exact (mfderiv_comp_apply (0 : ℝ) (hJ _) hc (1 : ℝ)).symm.trans
    (congrArg (fun g => mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) g 0 (1 : ℝ)) (funext fun r => hband _))

/-- **The flip is multiplicative for disjoint unions.** -/
theorem flipMap_sum (P : CircleModel θ S) (Q : CircleModel θ T) :
    (flipMap Z P ⊗ₘ flipMap Z Q) ≫ (Z.μ _ _).hom ≫
        eqToHom (congrArg Z.obj (marked_circleModelSum P Q true).symm) =
      (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj (marked_circleModelSum P Q false).symm) ≫
        flipMap Z (circleModelSum P Q) := by
  obtain ⟨GP, hP⟩ := exists_isFlipGraph P
  obtain ⟨GQ, hQ⟩ := exists_isFlipGraph Q
  obtain ⟨G, hG⟩ := exists_isFlipGraph (circleModelSum P Q)
  obtain ⟨G₁, hfig, hmap⟩ := exists_graph_eqToHom Z.map
    (X := BordismB.cylinder (S.surface.sum T.surface))
    (X₁ := BordismB.cylinder (S.surface.sum T.surface))
    (marked_circleModelSum P Q false).symm (marked_circleModelSum P Q true).symm HEq.rfl G
  let p := cylinderSum S.surface T.surface
  have hl : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (p ∘ Sum.inl) :=
    (p.contMDiff.comp ContMDiff.inl).mdifferentiable (by simp)
  have hr : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (p ∘ Sum.inr) :=
    (p.contMDiff.comp ContMDiff.inr).mdifferentiable (by simp)
  have hbl : ∀ a x, (p ∘ Sum.inl) (bandPoint P a x) =
      bandPoint (circleModelSum P Q) (Fin.castAdd Q.count a) x := fun a x => by
    refine Eq.trans ?_ (congrArg (cylinderPoint _ x.1)
      (congrFun (sumAnnulus_left P Q a) (Circle.exp x.2.1, x.2.2)).symm)
    refine (cylinderSum_inl S.surface T.surface _).trans ?_
    simp only [bandPoint, cylinderPoint, Function.comp_apply, Diffeomorph.apply_symm_apply]
  have hbr : ∀ a x, (p ∘ Sum.inr) (bandPoint Q a x) =
      bandPoint (circleModelSum P Q) (Fin.natAdd P.count a) x := fun a x => by
    refine Eq.trans ?_ (congrArg (cylinderPoint _ x.1)
      (congrFun (sumAnnulus_right P Q a) (Circle.exp x.2.1, x.2.2)).symm)
    refine (cylinderSum_inr S.surface T.surface _).trans ?_
    simp only [bandPoint, cylinderPoint, Function.comp_apply, Diffeomorph.apply_symm_apply]
  have hu : DecoratedCobordism.IsDisjointUnion
      (S₁ := P.marked false) (S₁' := P.marked true) (S₂ := Q.marked false) (S₂' := Q.marked true)
      ⟨BordismB.cylinder S.surface, GP, 0⟩ ⟨BordismB.cylinder T.surface, GQ, 0⟩
      ⟨BordismB.cylinder (S.surface.sum T.surface), G₁, 0⟩ := by
    refine ⟨p, ⟨preserves_cylinderSum _ _, ⟨1, one_pos, fun q _ => cylinderSum_inCollar _ _ q⟩,
      ⟨1, one_pos, fun q _ => cylinderSum_outCollar _ _ q⟩⟩, ?_, ?_, rfl⟩
    · change G₁.figure.1 = pushFigure _ _ (p ∘ Sum.inl) GP.figure.1 ∪
        pushFigure _ _ (p ∘ Sum.inr) GQ.figure.1
      rw [show G₁.figure = _ from (eq_of_heq hfig).trans hG, hP, hQ]
      simp only [pushFigure, image_iUnion]
      refine (iUnion_sum_count _).trans ?_
      refine congrArg₂ (· ∪ ·) (iUnion_congr fun b => ?_) (iUnion_congr fun b => ?_)
      · rw [show (circleModelSum P Q).algebra (Fin.castAdd Q.count b.1) = P.algebra b.1 from
          Fin.addCases_left (motive := fun _ => WallAlgebra θ) b.1]
        exact (map_flip_circle hl (hbl b.1) b.2).symm
      · rw [show (circleModelSum P Q).algebra (Fin.natAdd P.count b.1) = Q.algebra b.1 from
          Fin.addCases_right (motive := fun _ => WallAlgebra θ) b.1]
        exact (map_flip_circle hr (hbr b.1) b.2).symm
    · change G₁.figure.2 = (fun w => ((p ∘ Sum.inl) ∘ w.1, w.2)) '' GP.figure.2 ∪
        (fun w => ((p ∘ Sum.inr) ∘ w.1, w.2)) '' GQ.figure.2
      rw [show G₁.figure = _ from (eq_of_heq hfig).trans hG, hP, hQ]
      have hsl : ∀ a, unitSquare.domRestrict (flipSquare (circleModelSum P Q)
          (Fin.castAdd Q.count a)) = (p ∘ Sum.inl) ∘
            unitSquare.domRestrict (flipSquare P a) := fun a => funext fun q => (hbl a _).symm
      have hsr : ∀ a, unitSquare.domRestrict (flipSquare (circleModelSum P Q)
          (Fin.natAdd P.count a)) = (p ∘ Sum.inr) ∘
            unitSquare.domRestrict (flipSquare Q a) := fun a => funext fun q => (hbr a _).symm
      ext w
      constructor
      · rintro ⟨a, hw, hsame⟩
        induction a using Fin.addCases with
        | left a =>
          rw [hsl a] at hsame
          obtain ⟨w', hw', e⟩ := (isSameCoupon_comp_iff _ _ _).1 hsame
          exact Or.inl ⟨(w', w.2), ⟨a, hw.trans (congrArg (fun A : WallAlgebra θ =>
            Arrow.mk (fan A.obj 1)) (Fin.addCases_left
              (motive := fun _ => WallAlgebra θ) a)), hw'⟩,
            Prod.ext e rfl⟩
        | right a =>
          rw [hsr a] at hsame
          obtain ⟨w', hw', e⟩ := (isSameCoupon_comp_iff _ _ _).1 hsame
          exact Or.inr ⟨(w', w.2), ⟨a, hw.trans (congrArg (fun A : WallAlgebra θ =>
            Arrow.mk (fan A.obj 1)) (Fin.addCases_right
              (motive := fun _ => WallAlgebra θ) a)), hw'⟩,
            Prod.ext e rfl⟩
      · rintro (⟨w', ⟨a, hw, hsame⟩, rfl⟩ | ⟨w', ⟨a, hw, hsame⟩, rfl⟩)
        · exact ⟨Fin.castAdd Q.count a, hw.trans (congrArg (fun A : WallAlgebra θ =>
            Arrow.mk (fan A.obj 1)) (Fin.addCases_left (motive := fun _ => WallAlgebra θ) a).symm),
            hsl a ▸ (isSameCoupon_comp_iff _ _ _).2 ⟨_, hsame, rfl⟩⟩
        · exact ⟨Fin.natAdd P.count a, hw.trans (congrArg (fun A : WallAlgebra θ =>
            Arrow.mk (fan A.obj 1)) (Fin.addCases_right (motive := fun _ => WallAlgebra θ) a).symm),
            hsr a ▸ (isSameCoupon_comp_iff _ _ _).2 ⟨_, hsame, rfl⟩⟩
  have h := Z.isGraphTQFT.1.μ_natural _ _ _ hu
  rw [flipMap_eq _ Z hP, flipMap_eq _ Z hQ, flipMap_eq _ Z hG]
  refine Eq.trans ((Category.assoc _ _ _).symm.trans (eq_whisker h _)) ?_
  rw [Category.assoc]
  refine whisker_eq _ ?_
  refine (eq_whisker (hmap 0) _).trans ?_
  simp
  rfl

end FieldTheoryResults.RTDefect

end

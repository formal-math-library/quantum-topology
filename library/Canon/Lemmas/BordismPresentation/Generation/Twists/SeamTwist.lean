/-
The Dehn twist of a circle of the seam, whiskered between two bordisms, is the twist about it.
-/
import Canon.Bordism.CircleCells.PlanarModels
import Canon.Lemmas.Bordism.CircleTwistProfile
import Canon.Lemmas.Bordism.CircleBalanceTwists
import Canon.Lemmas.Bordism.DehnTwistClass
import Canon.Lemmas.Bordism.Oriented.CompanionCell
import Canon.Lemmas.Bordism.Oriented.TwoClassSum

/-!
# Seam twists

A twist of one circle of a closed 1-manifold `N`, whiskered by a bordism `f` which ends in `N`
and read through the right unitor, is the mapping cylinder of a diffeomorphism of `f` that turns
the levels of that circle of the outgoing collar and fixes everything else.  Followed by a
bordism `g` it is therefore a twist about that circle of the seam of `f ≫ g`.

## Main definitions

* `BordismPresentation.IsCollarTurn c G p`: the map `p` turns the level `t` of the collar `c` by
  the angle `2π G(t)` and fixes every other point.
* `BordismPresentation.IsCylinderTurn j G D`: the isomorphism `D` of the cylinder over `N` is a
  twist of the circle `j` which, squeezed into a collar, turns it with the profile `G`.

## Main results

* `BordismPresentation.exists_cylinderTurn`: the Dehn twist of the circle.
* `BordismPresentation.IsCylinderTurn.sumLeft`, `sumRight`: twists of circles of disjoint unions.
* `BordismPresentation.exists_collarTurn`: a twist glued to an outgoing end.
* `BordismPresentation.exists_whiskerLeft_cylinderTurn`: the twist whiskered on the left.
* `BordismPresentation.exists_seamTwist`: the twist whiskered on both sides.
-/

open Set Filter CategoryTheory Bicategory
open scoped ContDiff Topology
open Manifold (halfLineCoord halfLineMk halfLineMap)
open SmoothReparam (shrink step)
open Unoriented.BordismB (stdReparam isCylinderReparam_stdReparam)

noncomputable section

namespace BordismPresentation

open BordismB BordismB.TwoBordism Oriented Oriented.CobBicat

/-- The map `p` of `X` turns the level `t` of the collar `c` by the angle `2π G(t)` and fixes
every point outside the collar. -/
def IsCollarTurn {X : Type} (c : EuclideanHalfSpace 1 × Circle → X) (G : ℝ → ℝ) (p : X → X) :
    Prop :=
  (∀ t w, p (c (t, w)) = c (t, Circle.exp (2 * Real.pi * G (halfLineCoord t)) * w)) ∧
    ∀ x, x ∉ range c → p x = x

/-- The height of the part of a collar into which the right unitor squeezes a cylinder. -/
def collarWidth : ℝ :=
  shrink 1 1

/-- The width of the squeezed part of a collar is positive and less than `1`. -/
theorem collarWidth_mem : 0 < collarWidth ∧ collarWidth < 1 :=
  ⟨(SmoothReparam.shrink_zero one_pos).symm.trans_lt
    (SmoothReparam.strictMono_shrink one_pos zero_lt_one), SmoothReparam.shrink_lt one_pos _⟩

/-- The height in the collar to which the right unitor squeezes the level `u` of a cylinder. -/
def turnHeight (u : ℝ) : ℝ :=
  shrink 1 (1 - stdReparam u)

/-- A profile of a twist inside the collar: it is `1` near the boundary and `0` from some height
below `BordismPresentation.collarWidth` on. -/
def IsCollarProfile (G : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ G ∧
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < collarWidth ∧ (∀ t ≤ a, G t = 1) ∧ ∀ t, b ≤ t → G t = 0

/-- A turn of a collar is carried by an injective map of the manifold to a turn of the image of
the collar. -/
theorem IsCollarTurn.map {X Y : Type} {c : EuclideanHalfSpace 1 × Circle → X} {G : ℝ → ℝ}
    {p : X → X} (h : IsCollarTurn c G p) {j : X → Y} {q : Y → Y} (hq : ∀ x, q (j x) = j (p x))
    (hrest : ∀ y, y ∉ range j → q y = y) : IsCollarTurn (j ∘ c) G q := by
  refine ⟨fun t w => (hq _).trans (congrArg j (h.1 t w)), fun y hy => ?_⟩
  by_cases hj : y ∈ range j
  · obtain ⟨x, rfl⟩ := hj
    rw [hq, h.2 x fun ⟨z, hz⟩ => hy ⟨z, congrArg j hz⟩]
  · exact hrest y hj

variable {M N N' : ClosedOrientedManifold 1}

/-- The isomorphism `D` of the cylinder over `N` is a twist of the circle `j` of `N` which,
squeezed into a collar, turns it with the profile `G`, and fixes everything else. -/
def IsCylinderTurn (j : Circle → N.carrier) (G : ℝ → ℝ)
    (D : CollarDiffeo (cylinder N) (cylinder N)) : Prop :=
  (∀ (u : Icc (0 : ℝ) 1) (w : Circle), D ((cylinderDiffeomorph N).symm (u, j w)) =
      (cylinderDiffeomorph N).symm
        (u, j (Circle.exp (2 * Real.pi * G (turnHeight u)) * w))) ∧
    ∀ (u : Icc (0 : ℝ) 1) (y : N.carrier), y ∉ range j →
      D ((cylinderDiffeomorph N).symm (u, y)) = (cylinderDiffeomorph N).symm (u, y)

/-- **The twist of the circle**: for every profile some Dehn twist of the cylinder over the
circle is a twist which turns a collar with this profile. -/
theorem exists_cylinderTurn {G : ℝ → ℝ} (hGp : IsCollarProfile G) :
    ∃ D : CollarDiffeo (cylinder circle) (cylinder circle),
      IsCylinderTurn (N := circle) (fun w => w) G D ∧ (Class.ofDiffeo D).IsDehnTwist := by
  obtain ⟨hG, a, b, ha, hab, hb, hG1, hG0⟩ := hGp
  have hβ := isCylinderReparam_stdReparam
  have hT : ContDiff ℝ ∞ turnHeight :=
    (SmoothReparam.contDiff_shrink 1).comp (contDiff_const.sub hβ.contDiff)
  have hT1 : turnHeight 1 = 0 := by
    simp only [turnHeight, hβ.apply_one, sub_self, SmoothReparam.shrink_zero one_pos]
  have hT0 : turnHeight 0 = collarWidth := by
    simp only [turnHeight, hβ.apply_zero, sub_zero, collarWidth]
  obtain ⟨D, hD, hDt⟩ := exists_twist_of_profile (hG.comp hT)
    (by
      filter_upwards [(continuousAt_const (y := b)).eventually_lt
        hT.continuous.continuousAt (hT0 ▸ hb : b < turnHeight 0)] with u hu
      exact hG0 _ hu.le)
    (by
      filter_upwards [hT.continuous.continuousAt.eventually_lt continuousAt_const
        (hT1.symm ▸ ha : turnHeight 1 < a)] with u hu
      exact hG1 _ hu.le)
  exact ⟨D, ⟨hD, fun u y hy => absurd ⟨y, rfl⟩ hy⟩, hDt⟩

/-- A twist of a circle of the first summand is a twist of the circle in the disjoint union. -/
theorem IsCylinderTurn.sumLeft {j : Circle → N.carrier} {G : ℝ → ℝ}
    {D : CollarDiffeo (cylinder N) (cylinder N)} (h : IsCylinderTurn j G D)
    (N' : ClosedOrientedManifold 1) :
    IsCylinderTurn (N := N.sum N') (Sum.inl ∘ j) G ((cylinderSumIso N N').symm.trans
      ((D.sum (CollarDiffeo.refl (cylinder N'))).trans (cylinderSumIso N N'))) := by
  let e := cylinderSumIso N N'
  have hl : ∀ (u : Icc (0 : ℝ) 1) (y : N.carrier),
      e (Sum.inl ((cylinderDiffeomorph N).symm (u, y))) =
        (cylinderDiffeomorph (N.sum N')).symm (u, Sum.inl y) := fun u y =>
    (cylinderSumIso_inl N N' _).trans (congrArg (fun q : Icc (0 : ℝ) 1 × N.carrier =>
      (cylinderDiffeomorph (N.sum N')).symm (q.1, Sum.inl q.2))
        ((cylinderDiffeomorph N).apply_symm_apply (u, y)))
  have hr : ∀ (u : Icc (0 : ℝ) 1) (y : N'.carrier),
      e (Sum.inr ((cylinderDiffeomorph N').symm (u, y))) =
        (cylinderDiffeomorph (N.sum N')).symm (u, Sum.inr y) := fun u y =>
    (cylinderSumIso_inr N N' _).trans (congrArg (fun q : Icc (0 : ℝ) 1 × N'.carrier =>
      (cylinderDiffeomorph (N.sum N')).symm (q.1, Sum.inr q.2))
        ((cylinderDiffeomorph N').apply_symm_apply (u, y)))
  have hc : ∀ x, ((cylinderSumIso N N').symm.trans
      ((D.sum (CollarDiffeo.refl (cylinder N'))).trans (cylinderSumIso N N'))) (e x) =
      e (D.sum (CollarDiffeo.refl (cylinder N')) x) := fun x =>
    congrArg (fun z => e (D.sum (CollarDiffeo.refl (cylinder N')) z)) (e.symm_apply_apply x)
  refine ⟨fun u w => ?_, fun u y hy => ?_⟩
  · exact (((congrArg _ (hl u (j w)).symm).trans (hc _)).trans
      (congrArg (fun z => e (Sum.inl z)) (h.1 u w))).trans (hl u _)
  · rcases y with y | y
    · exact (((congrArg _ (hl u y).symm).trans (hc _)).trans
        (congrArg (fun z => e (Sum.inl z))
          (h.2 u y fun ⟨w, hw⟩ => hy ⟨w, congrArg Sum.inl hw⟩))).trans
          (hl u y)
    · exact ((congrArg _ (hr u y).symm).trans (hc _)).trans (hr u y)

/-- A twist of a circle of the second summand is a twist of the circle in the disjoint union. -/
theorem IsCylinderTurn.sumRight {j : Circle → N'.carrier} {G : ℝ → ℝ}
    {D : CollarDiffeo (cylinder N') (cylinder N')} (h : IsCylinderTurn j G D)
    (N : ClosedOrientedManifold 1) :
    IsCylinderTurn (N := N.sum N') (Sum.inr ∘ j) G ((cylinderSumIso N N').symm.trans
      (((CollarDiffeo.refl (cylinder N)).sum D).trans (cylinderSumIso N N'))) := by
  let e := cylinderSumIso N N'
  have hl : ∀ (u : Icc (0 : ℝ) 1) (y : N.carrier),
      e (Sum.inl ((cylinderDiffeomorph N).symm (u, y))) =
        (cylinderDiffeomorph (N.sum N')).symm (u, Sum.inl y) := fun u y =>
    (cylinderSumIso_inl N N' _).trans (congrArg (fun q : Icc (0 : ℝ) 1 × N.carrier =>
      (cylinderDiffeomorph (N.sum N')).symm (q.1, Sum.inl q.2))
        ((cylinderDiffeomorph N).apply_symm_apply (u, y)))
  have hr : ∀ (u : Icc (0 : ℝ) 1) (y : N'.carrier),
      e (Sum.inr ((cylinderDiffeomorph N').symm (u, y))) =
        (cylinderDiffeomorph (N.sum N')).symm (u, Sum.inr y) := fun u y =>
    (cylinderSumIso_inr N N' _).trans (congrArg (fun q : Icc (0 : ℝ) 1 × N'.carrier =>
      (cylinderDiffeomorph (N.sum N')).symm (q.1, Sum.inr q.2))
        ((cylinderDiffeomorph N').apply_symm_apply (u, y)))
  have hc : ∀ x, ((cylinderSumIso N N').symm.trans
      (((CollarDiffeo.refl (cylinder N)).sum D).trans (cylinderSumIso N N'))) (e x) =
      e ((CollarDiffeo.refl (cylinder N)).sum D x) := fun x =>
    congrArg (fun z => e ((CollarDiffeo.refl (cylinder N)).sum D z)) (e.symm_apply_apply x)
  refine ⟨fun u w => ?_, fun u y hy => ?_⟩
  · exact (((congrArg _ (hr u (j w)).symm).trans (hc _)).trans
      (congrArg (fun z => e (Sum.inr z)) (h.1 u w))).trans (hr u _)
  · rcases y with y | y
    · exact ((congrArg _ (hl u y).symm).trans (hc _)).trans (hl u y)
    · exact (((congrArg _ (hr u y).symm).trans (hc _)).trans
        (congrArg (fun z => e (Sum.inr z))
          (h.2 u y fun ⟨w, hw⟩ => hy ⟨w, congrArg Sum.inr hw⟩))).trans
          (hr u y)

/-- **A twist glued to an outgoing end** becomes, when the cylinder is squeezed into the collar,
a turn of the collar of its circle. -/
theorem exists_collarTurn (W : BordismB M N) {G : ℝ → ℝ} (hGp : IsCollarProfile G)
    {j : Circle → N.carrier}
    {D : CollarDiffeo (cylinder N) (cylinder N)} (hD : IsCylinderTurn j G D) :
    ∃ L : CollarDiffeo W W, IsCollarTurn (fun q => W.outCollar (q.1, j q.2)) G L ∧
      L = (rightUnitDiffeo W 1 one_pos).symm.trans
        ((glueDiffeo (CollarDiffeo.refl W) D).trans (rightUnitDiffeo W 1 one_pos)) := by
  obtain ⟨-, a, b, -, -, hb, -, hG0⟩ := hGp
  have hβ := isCylinderReparam_stdReparam
  have hT : ContDiff ℝ ∞ turnHeight :=
    (SmoothReparam.contDiff_shrink 1).comp (contDiff_const.sub hβ.contDiff)
  have hT1 : turnHeight 1 = 0 := by
    simp only [turnHeight, hβ.apply_one, sub_self, SmoothReparam.shrink_zero one_pos]
  have hT0 : turnHeight 0 = collarWidth := by
    simp only [turnHeight, hβ.apply_zero, sub_zero, collarWidth]
  let U := rightUnitDiffeo W 1 one_pos
  refine ⟨U.symm.trans ((glueDiffeo (CollarDiffeo.refl W) D).trans U), ?_, rfl⟩
  -- the image of the cylinder in the collar
  have hcyl : ∀ (u : Icc (0 : ℝ) 1) (y : N.carrier),
      U (glueR W (cylinder N) ((cylinderDiffeomorph N).symm (u, y))) =
        W.outCollar (halfLineMk (turnHeight u), y) := fun u y => by
    rw [rightUnitDiffeo_glueR, Diffeomorph.apply_symm_apply]
    change W.outCollar (halfLineMap (shrink 1) (halfLineMk (1 - stdReparam u)), y) = _
    rw [halfLineMap, Manifold.halfLineCoord_mk_of_nonneg (sub_nonneg.2 (hβ.le_one u.2.2))]
    rfl
  have hnn : ∀ u : Icc (0 : ℝ) 1, 0 ≤ turnHeight u ∧ turnHeight u ≤ turnHeight 0 := fun u => by
    refine ⟨SmoothReparam.shrink_nonneg one_pos (sub_nonneg.2 (hβ.le_one u.2.2)),
      (SmoothReparam.strictMono_shrink one_pos).monotone ?_⟩
    linarith [hβ.strictMono.monotone u.2.1, hβ.apply_zero]
  constructor
  · intro t w
    have ht := Manifold.halfLineCoord_nonneg t
    by_cases htle : halfLineCoord t ≤ turnHeight 0
    · obtain ⟨u, hu, hTu⟩ := intermediate_value_Icc' zero_le_one hT.continuous.continuousOn
        (show halfLineCoord t ∈ Icc (turnHeight 1) (turnHeight 0) from ⟨hT1.symm ▸ ht, htle⟩)
      have e : halfLineMk (turnHeight u) = t := by rw [hTu]; exact Manifold.halfLineMk_coord t
      have hx := hcyl ⟨u, hu⟩ (j w)
      rw [e] at hx
      change U (glueDiffeo (CollarDiffeo.refl W) D (U.symm (W.outCollar (t, j w)))) = _
      rw [← hx, U.symm_apply_apply, glueDiffeo_glueR, hD.1, hcyl, e]
      simp only [hTu]
    · have hfix : G (halfLineCoord t) = 0 := hG0 _ (hb.trans (hT0 ▸ not_le.1 htle)).le
      rw [hfix, mul_zero, Circle.exp_zero, one_mul]
      obtain ⟨y, hy⟩ : ∃ y, U y = W.outCollar (t, j w) := U.toDiffeomorph.surjective _
      change U (glueDiffeo (CollarDiffeo.refl W) D (U.symm (W.outCollar (t, j w)))) = _
      rw [← hy, U.symm_apply_apply]
      rcases glue_cases W (cylinder N) y with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · rw [glueDiffeo_glueL, CollarDiffeo.refl_apply]
        exact hy
      · obtain ⟨⟨u, v⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective q
        replace hy := (hcyl u v).symm.trans hy
        have h1 := congrArg (fun z => halfLineCoord z.1) (W.injective_outCollar hy)
        simp only [Manifold.halfLineCoord_mk_of_nonneg (hnn u).1] at h1
        exact absurd (h1 ▸ (hnn u).2) htle
  · intro x hx
    obtain ⟨y, rfl⟩ : ∃ y, U y = x := U.toDiffeomorph.surjective x
    change U (glueDiffeo (CollarDiffeo.refl W) D (U.symm (U y))) = _
    rw [U.symm_apply_apply]
    rcases glue_cases W (cylinder N) y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [glueDiffeo_glueL]; rfl
    · obtain ⟨⟨u, v⟩, rfl⟩ := (cylinderDiffeomorph N).symm.surjective q
      by_cases hv : v ∈ range j
      · obtain ⟨w, rfl⟩ := hv
        exact absurd ⟨(halfLineMk (turnHeight u), w), (hcyl u (j w)).symm⟩ hx
      · rw [glueDiffeo_glueR]
        exact congrArg (fun z => U (glueR W (cylinder N) z)) (hD.2 u v hv)

/-- **A twist whiskered on the left**: read through the right unitor it is the mapping cylinder
of a turn of the outgoing collar of its circle. -/
theorem exists_whiskerLeft_cylinderTurn {X Y : CobBicat 1} (f : X ⟶ Y) {G : ℝ → ℝ}
    (hG : IsCollarProfile G) {j : Circle → Y.as.carrier}
    {D : CollarDiffeo (cylinder Y.as) (cylinder Y.as)} (hD : IsCylinderTurn j G D)
    {x : 𝟙 Y ⟶ 𝟙 Y} (hx : x = Class.ofDiffeo D) :
    ∃ L : CollarDiffeo f f,
      IsCollarTurn (fun q => BordismB.outCollar f (q.1, j q.2)) G L ∧
      (ρ_ f).inv ≫ f ◁ x ≫ (ρ_ f).hom = (mapCyl L).hom := by
  obtain ⟨L, hL, e⟩ := exists_collarTurn f hG hD
  refine ⟨L, hL, ?_⟩
  subst hx e
  refine (congrArg (fun z => (ρ_ f).inv ≫ z ≫ (ρ_ f).hom) (mapCyl_whiskerLeft f D)).trans ?_
  rw [mapCyl_trans, mapCyl_trans]
  rfl

/-- **The seam twist**: a twist whiskered between two bordisms is the mapping cylinder of a turn
of the seam collar of its circle on the side of the first, which fixes everything else. -/
theorem exists_seamTwist {X Y Z : CobBicat 1} (f : X ⟶ Y) (g : Y ⟶ Z) {G : ℝ → ℝ}
    (hG : IsCollarProfile G) {j : Circle → Y.as.carrier}
    {D : CollarDiffeo (cylinder Y.as) (cylinder Y.as)} (hD : IsCylinderTurn j G D)
    {x : 𝟙 Y ⟶ 𝟙 Y} (hx : x = Class.ofDiffeo D) :
    ∃ L : CollarDiffeo (f ≫ g) (f ≫ g),
      IsCollarTurn (glueL f g ∘ fun q => BordismB.outCollar f (q.1, j q.2)) G L ∧
      ((ρ_ f).inv ≫ f ◁ x ≫ (ρ_ f).hom) ▷ g = (mapCyl L).hom := by
  obtain ⟨L, hL, e⟩ := exists_whiskerLeft_cylinderTurn f hG hD hx
  refine ⟨glueDiffeo L (CollarDiffeo.refl g),
    hL.map (fun x => glueDiffeo_glueL L (CollarDiffeo.refl g) x) fun y hy => ?_, ?_⟩
  · rcases glue_cases f g y with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact absurd ⟨p, rfl⟩ hy
    · rw [glueDiffeo_glueR]; rfl
  · rw [e]
    exact mapCyl_whiskerRight L g

end BordismPresentation

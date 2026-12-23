import Canon.AlgebraicGeometry.Group.Action.HyperbolicRestriction
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.FiniteDimensional
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.Points
import Canon.Lemmas.ComplementaryLemmas.GmAction.Basic
import Canon.Lemmas.ComplementaryLemmas.GmAction.Line
import Canon.Lemmas.ComplementaryLemmas.GmAction.Rigid
import Canon.Lemmas.ComplementaryLemmas.ProAdjoint
import Canon.Lemmas.CategoryTheory.Triangulated.GeneratorReduction
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

noncomputable section

namespace AlgebraicGeometry.HyperbolicRestriction.Sanity

universe w u

open CategoryTheory Limits

variable {k : Type u} [CommRing k] {Z : CommAlgCat.{u} k ⥤ Type (max u w)} (a : GmAction Z)

/-- `Z⁻ ×_Z Z̃` is formed with `π₁`: its square `p⁻ ∘ pr₁ = π₁ ∘ pr₂` commutes; fails if it is
formed with `π₂`.
Catalogue: rt-con-fiber-products-z-z-interpolation-space-z. -/
theorem repellerInterpolationPullback_condition :
    (pullback.fst (a.attractorToSpace (-1)) a.interpolationProj₁ :
      GmAction.repellerInterpolationPullback a ⟶ _) ≫ a.attractorToSpace (-1) =
        pullback.snd (a.attractorToSpace (-1)) a.interpolationProj₁ ≫ a.interpolationProj₁ :=
  pullback.condition

/-- `Z̃ ×_Z Z⁺` is formed with `π₂`: its square `π₂ ∘ pr₁ = p⁺ ∘ pr₂` commutes; fails if it is
formed with `π₁`.
Catalogue: rt-con-fiber-products-z-z-interpolation-space-z. -/
theorem interpolationAttractorPullback_condition :
    (pullback.fst (C := CommAlgCat.{u} k ⥤ Type (max u w)) a.interpolationProj₂
      (a.attractorToSpace 1) : GmAction.interpolationAttractorPullback a ⟶ _) ≫
        a.interpolationProj₂ = pullback.snd (C := CommAlgCat.{u} k ⥤ Type (max u w))
          a.interpolationProj₂ (a.attractorToSpace 1) ≫ a.attractorToSpace 1 :=
  pullback.condition

/-- `R`-points of `Z⁻ ×_Z Z̃` are the pairs `(z, x)` with `p⁻ z = π₁ x`, compatibly with the two
projections; fails if the fibre product is formed with `π₂`.
Catalogue: rt-con-fiber-products-z-z-interpolation-space-z. -/
theorem repellerInterpolationPullback_points (R : CommAlgCat.{u} k) :
    ∃ e : (GmAction.repellerInterpolationPullback a).obj R ≃
      {p : a.repeller.toFunctor.obj R × a.interpolationSpace.obj R //
        (a.attractorToSpace (-1)).app R p.1 = a.interpolationProj₁.app R p.2},
      ∀ x, (Subtype.val (e x)).1 =
          (pullback.fst (a.attractorToSpace (-1)) a.interpolationProj₁).app R x ∧
        (Subtype.val (e x)).2 =
          (pullback.snd (a.attractorToSpace (-1)) a.interpolationProj₁).app R x :=
  ⟨(pullbackObjIso _ _ R).toEquiv.trans (Types.pullbackIsoPullback _ _).toEquiv, fun x =>
    ⟨(Types.pullbackIsoPullback_hom_fst _ _ _).trans
        (by rw [← pullbackObjIso_hom_comp_fst _ _ R]; rfl),
      (Types.pullbackIsoPullback_hom_snd _ _ _).trans
        (by rw [← pullbackObjIso_hom_comp_snd _ _ R]; rfl)⟩⟩

/-- `R`-points of `Z̃ ×_Z Z⁺` are the pairs `(x, z)` with `π₂ x = p⁺ z`, compatibly with the two
projections; fails if the fibre product is formed with `π₁`.
Catalogue: rt-con-fiber-products-z-z-interpolation-space-z. -/
theorem interpolationAttractorPullback_points (R : CommAlgCat.{u} k) :
    ∃ e : (GmAction.interpolationAttractorPullback a).obj R ≃
      {p : a.interpolationSpace.obj R × a.attractor.toFunctor.obj R //
        a.interpolationProj₂.app R p.1 = (a.attractorToSpace 1).app R p.2},
      ∀ x, (Subtype.val (e x)).1 = (pullback.fst (C := CommAlgCat.{u} k ⥤ Type (max u w))
          a.interpolationProj₂ (a.attractorToSpace 1)).app R x ∧
        (Subtype.val (e x)).2 = (pullback.snd (C := CommAlgCat.{u} k ⥤ Type (max u w))
          a.interpolationProj₂ (a.attractorToSpace 1)).app R x :=
  ⟨(pullbackObjIso _ _ R).toEquiv.trans (Types.pullbackIsoPullback _ _).toEquiv, fun x =>
    ⟨(Types.pullbackIsoPullback_hom_fst _ _ _).trans
        (by rw [← pullbackObjIso_hom_comp_fst _ _ R]; rfl),
      (Types.pullbackIsoPullback_hom_snd _ _ _).trans
        (by rw [← pullbackObjIso_hom_comp_snd _ _ R]; rfl)⟩⟩

/-- Degenerate case: for the trivial action on `Z = pt` (a unique point over every `R`),
`Z̃ = 𝔸¹`, and the `R`-points of `Z⁻ ×_Z Z̃` are in bijection with `R` by the `t`-coordinate of
`pr₂`; fails if the fibre product were a point or the `t`-coordinate were forgotten.
Catalogue: rt-con-fiber-products-z-z-interpolation-space-z. -/
theorem repellerInterpolationPullback_pt (hZ : ∀ R, Unique (Z.obj R)) (R : CommAlgCat.{u} k) :
    Function.Bijective fun x : (GmAction.repellerInterpolationPullback a).obj R =>
      ((pullback.snd (a.attractorToSpace (-1)) a.interpolationProj₁).app R x).1.1 := by
  have hs (R) : Subsingleton (Z.obj R) := @Unique.instSubsingleton _ (hZ R)
  have e {R} (p q : Z.obj R) : p = q := @Subsingleton.elim _ (hs R) p q
  have hP := (IsPullback.of_hasPullback (a.attractorToSpace (-1))
    a.interpolationProj₁).map ((evaluation _ _).obj R)
  refine ⟨fun x y hxy => Types.ext_of_isPullback hP (Subtype.ext (e _ _))
    (Subtype.ext (Sigma.ext hxy (@Subsingleton.helim _ _ (hs _)
      (congrArg (fun t => Z.obj (hyperbolaRing R t)) hxy) _ _))), fun t => ?_⟩
  obtain ⟨x, -, hx⟩ := Types.exists_of_isPullback hP
    (⟨(hZ _).default, fun _ _ _ => e _ _⟩ : a.repeller.toFunctor.obj R)
    (⟨⟨t, (hZ _).default⟩, fun _ _ _ _ _ => e _ _⟩ : a.interpolationSpace.obj R) (e _ _)
  exact ⟨x, congrArg (fun p => p.1.1) hx⟩

/-- Degenerate case: for the trivial action on `Z = pt`, the `R`-points of `Z̃ ×_Z Z⁺` are in
bijection with `R` by the `t`-coordinate of `pr₁`; fails if the fibre product were a point.
Catalogue: rt-con-fiber-products-z-z-interpolation-space-z. -/
theorem interpolationAttractorPullback_pt (hZ : ∀ R, Unique (Z.obj R)) (R : CommAlgCat.{u} k) :
    Function.Bijective fun x : (GmAction.interpolationAttractorPullback a).obj R =>
      ((pullback.fst (C := CommAlgCat.{u} k ⥤ Type (max u w)) a.interpolationProj₂
        (a.attractorToSpace 1)).app R x).1.1 := by
  have hs (R) : Subsingleton (Z.obj R) := @Unique.instSubsingleton _ (hZ R)
  have e {R} (p q : Z.obj R) : p = q := @Subsingleton.elim _ (hs R) p q
  have hP := (IsPullback.of_hasPullback (C := CommAlgCat.{u} k ⥤ Type (max u w))
    a.interpolationProj₂ (a.attractorToSpace 1)).map ((evaluation _ _).obj R)
  refine ⟨fun x y hxy => Types.ext_of_isPullback hP
    (Subtype.ext (Sigma.ext hxy (@Subsingleton.helim _ _ (hs _)
      (congrArg (fun t => Z.obj (hyperbolaRing R t)) hxy) _ _))) (Subtype.ext (e _ _)),
    fun t => ?_⟩
  obtain ⟨x, hx, -⟩ := Types.exists_of_isPullback hP
    (⟨⟨t, (hZ _).default⟩, fun _ _ _ _ _ => e _ _⟩ : a.interpolationSpace.obj R)
    (⟨(hZ _).default, fun _ _ _ => e _ _⟩ : a.attractor.toFunctor.obj R) (e _ _)
  exact ⟨x, congrArg (fun p => p.1.1) hx⟩

open GmAction in
/-- `τ₁` at `σ₁(t) = (1, t)` is `1`. -/
theorem hyperbolaCoord_zero_comp_evalSection₁ {R : CommAlgCat.{u} k} (t : R) :
    hyperbolaCoord R t 0 ≫ hyperbolaRing.evalSection₁ t = polyEval 1 := by
  refine polyHom_ext (fun r => ?_) ?_
  · change (hyperbolaRing.evalSection₁ t).hom ((hyperbolaCoord R t 0).hom (Polynomial.C r)) =
      (polyEval (1 : R)).hom (Polynomial.C r)
    rw [hyperbolaCoord_C, polyEval_C]
    exact hyperbolaRing_lift_ι _ _ _ _ r
  · change (hyperbolaRing.evalSection₁ t).hom ((hyperbolaCoord R t 0).hom Polynomial.X) =
      (Polynomial.aeval (1 : R) (Polynomial.X : Polynomial R) : R)
    rw [hyperbolaCoord_X, Polynomial.aeval_X]
    exact hyperbolaRing_lift_τ _ _ _ _ 0

open GmAction in
/-- `τ₂` at `σ₂(t) = (t, 1)` is `1`. -/
theorem hyperbolaCoord_one_comp_evalSection₂ {R : CommAlgCat.{u} k} (t : R) :
    hyperbolaCoord R t 1 ≫ hyperbolaRing.evalSection₂ t = polyEval 1 := by
  refine polyHom_ext (fun r => ?_) ?_
  · change (hyperbolaRing.evalSection₂ t).hom ((hyperbolaCoord R t 1).hom (Polynomial.C r)) =
      (polyEval (1 : R)).hom (Polynomial.C r)
    rw [hyperbolaCoord_C, polyEval_C]
    exact hyperbolaRing_lift_ι _ _ _ _ r
  · change (hyperbolaRing.evalSection₂ t).hom ((hyperbolaCoord R t 1).hom Polynomial.X) =
      (Polynomial.aeval (1 : R) (Polynomial.X : Polynomial R) : R)
    rw [hyperbolaCoord_X, Polynomial.aeval_X]
    exact hyperbolaRing_lift_τ _ _ _ _ 1

/-- `pr₁ : Z̃ ×_Z Z⁺ → Z̃`. -/
abbrev attractorPr₁ : GmAction.interpolationAttractorPullback a ⟶ a.interpolationSpace :=
  pullback.fst (C := CommAlgCat.{u} k ⥤ Type (max u w)) a.interpolationProj₂ (a.attractorToSpace 1)

/-- `pr₂ : Z̃ ×_Z Z⁺ → Z⁺`. -/
abbrev attractorPr₂ : GmAction.interpolationAttractorPullback a ⟶ a.attractor.toFunctor :=
  pullback.snd (C := CommAlgCat.{u} k ⥤ Type (max u w)) a.interpolationProj₂ (a.attractorToSpace 1)

/-- (2.17) `(t, z) ↦ ((t, z ∘ τ₁), t · z)`: the first leg lies over `t` with `π₁` equal to
`p⁺ z` (`τ₁(1, t) = 1`), the second is `t · z`; fails for `τ₂` in place of `τ₁` or another action.
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
theorem lineAttractorToPullback_apply (R : CommAlgCat.{u} k)
    (x : (GmAction.lineProd.{w} a.attractor.toFunctor).obj R) :
    ((attractorPr₁ a).app R
        (a.lineAttractorToPullback.app R x)).1.1 = x.1.down ∧
      a.interpolationProj₁.app R ((attractorPr₁ a).app R
        (a.lineAttractorToPullback.app R x)) = (a.attractorToSpace 1).app R x.2 ∧
      ((attractorPr₂ a).app R
        (a.lineAttractorToPullback.app R x)).1 =
          Z.map (GmAction.polyScale (R := R) x.1.down) x.2.1 := by
  have e₁ : (attractorPr₁ a).app R
      (a.lineAttractorToPullback.app R x) =
        (a.weightedAttractorToInterpolation 1 0 GmAction.hyperbolaCoord_zero_comp_scale).app R x :=
    congrArg (fun φ => φ.app R x) (pullback.lift_fst (C := CommAlgCat.{u} k ⥤ Type (max u w))
      (a.weightedAttractorToInterpolation 1 0 GmAction.hyperbolaCoord_zero_comp_scale)
      a.attractorA1Extension.smulMap _)
  have e₂ : (attractorPr₂ a).app R
      (a.lineAttractorToPullback.app R x) = a.attractorA1Extension.smulMap.app R x :=
    congrArg (fun φ => φ.app R x) (pullback.lift_snd (C := CommAlgCat.{u} k ⥤ Type (max u w))
      (a.weightedAttractorToInterpolation 1 0 GmAction.hyperbolaCoord_zero_comp_scale)
      a.attractorA1Extension.smulMap _)
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun p => p.1.1) e₁
  · refine (congrArg (a.interpolationProj₁.app R) e₁).trans ?_
    change Z.map (hyperbolaRing.evalSection₁ (R := R) x.1.down)
      (Z.map (GmAction.hyperbolaCoord R x.1.down 0) x.2.1) =
        Z.map (GmAction.polyEval (1 : R)) x.2.1
    rw [← Functor.map_comp_apply, hyperbolaCoord_zero_comp_evalSection₁]
  · exact congrArg Subtype.val e₂

/-- (2.18) `(t, z) ↦ (t * z, (t, z ∘ τ₂))`: the second leg lies over `t` with `π₂` equal to
`p⁻ z` (`τ₂(t, 1) = 1`), the first is `t * z`; fails for `τ₁` in place of `τ₂` or another action.
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
theorem lineRepellerToPullback_apply (R : CommAlgCat.{u} k)
    (x : (GmAction.lineProd.{w} a.repeller.toFunctor).obj R) :
    ((pullback.snd (a.attractorToSpace (-1)) a.interpolationProj₁).app R
        (a.lineRepellerToPullback.app R x)).1.1 = x.1.down ∧
      a.interpolationProj₂.app R ((pullback.snd (a.attractorToSpace (-1))
        a.interpolationProj₁).app R (a.lineRepellerToPullback.app R x)) =
          (a.attractorToSpace (-1)).app R x.2 ∧
      ((pullback.fst (a.attractorToSpace (-1)) a.interpolationProj₁).app R
        (a.lineRepellerToPullback.app R x)).1 =
          Z.map (GmAction.polyScale (R := R) x.1.down) x.2.1 := by
  have e₁ : (pullback.fst (a.attractorToSpace (-1)) a.interpolationProj₁).app R
      (a.lineRepellerToPullback.app R x) = a.repellerA1Extension.smulMap.app R x :=
    congrArg (fun φ => φ.app R x) (pullback.lift_fst (C := CommAlgCat.{u} k ⥤ Type (max u w))
      a.repellerA1Extension.smulMap
      (a.weightedAttractorToInterpolation (-1) 1 GmAction.hyperbolaCoord_one_comp_scale) _)
  have e₂ : (pullback.snd (a.attractorToSpace (-1)) a.interpolationProj₁).app R
      (a.lineRepellerToPullback.app R x) =
        (a.weightedAttractorToInterpolation (-1) 1
          GmAction.hyperbolaCoord_one_comp_scale).app R x :=
    congrArg (fun φ => φ.app R x) (pullback.lift_snd (C := CommAlgCat.{u} k ⥤ Type (max u w))
      a.repellerA1Extension.smulMap
      (a.weightedAttractorToInterpolation (-1) 1 GmAction.hyperbolaCoord_one_comp_scale) _)
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun p => p.1.1) e₂
  · refine (congrArg (a.interpolationProj₂.app R) e₂).trans ?_
    change Z.map (hyperbolaRing.evalSection₂ (R := R) x.1.down)
      (Z.map (GmAction.hyperbolaCoord R x.1.down 1) x.2.1) =
        Z.map (GmAction.polyEval (1 : R)) x.2.1
    rw [← Functor.map_comp_apply, hyperbolaCoord_one_comp_evalSection₂]
  · exact congrArg Subtype.val e₁

/-- Degenerate case of (2.17): for the trivial action on `Z = pt`, `𝔸¹ × Z⁺ → Z̃ ×_Z Z⁺` is a
bijection on `R`-points (both sides are `𝔸¹`); fails if the `t`-coordinate is not kept.
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
theorem lineAttractorToPullback_pt (hZ : ∀ R, Unique (Z.obj R)) (R : CommAlgCat.{u} k) :
    Function.Bijective (a.lineAttractorToPullback.app R) := by
  have hs (R) : Subsingleton (Z.obj R) := @Unique.instSubsingleton _ (hZ R)
  have e {R} (p q : Z.obj R) : p = q := @Subsingleton.elim _ (hs R) p q
  have hP := (IsPullback.of_hasPullback (C := CommAlgCat.{u} k ⥤ Type (max u w))
    a.interpolationProj₂ (a.attractorToSpace 1)).map ((evaluation _ _).obj R)
  refine ⟨fun x y hxy => Prod.ext (ULift.ext _ _ ?_) (Subtype.ext (e _ _)), fun p => ?_⟩
  · exact ((lineAttractorToPullback_apply a R x).1.symm.trans
      (congrArg (fun p => ((attractorPr₁ a).app R p).1.1) hxy)).trans
        (lineAttractorToPullback_apply a R y).1
  · refine ⟨(ULift.up ((attractorPr₁ a).app R p).1.1,
      ⟨(hZ _).default, fun _ _ _ => e _ _⟩), Types.ext_of_isPullback hP ?_ (Subtype.ext (e _ _))⟩
    exact Subtype.ext (Sigma.ext (lineAttractorToPullback_apply a R _).1
      (@Subsingleton.helim _ _ (hs _) (congrArg (fun t => Z.obj (hyperbolaRing R t))
        (lineAttractorToPullback_apply a R _).1) _ _))

/-- Degenerate case of (2.18): for the trivial action on `Z = pt`, `𝔸¹ × Z⁻ → Z⁻ ×_Z Z̃` is a
bijection on `R`-points (both sides are `𝔸¹`); fails if the `t`-coordinate is not kept.
Catalogue: rt-con-composed-maps-1-x-z-fiber-products-interpolation-space. -/
theorem lineRepellerToPullback_pt (hZ : ∀ R, Unique (Z.obj R)) (R : CommAlgCat.{u} k) :
    Function.Bijective (a.lineRepellerToPullback.app R) := by
  have hs (R) : Subsingleton (Z.obj R) := @Unique.instSubsingleton _ (hZ R)
  have e {R} (p q : Z.obj R) : p = q := @Subsingleton.elim _ (hs R) p q
  have hP := (IsPullback.of_hasPullback (a.attractorToSpace (-1))
    a.interpolationProj₁).map ((evaluation _ _).obj R)
  refine ⟨fun x y hxy => Prod.ext (ULift.ext _ _ ?_) (Subtype.ext (e _ _)), fun p => ?_⟩
  · exact ((lineRepellerToPullback_apply a R x).1.symm.trans
      (congrArg (fun p => ((pullback.snd (a.attractorToSpace (-1))
        a.interpolationProj₁).app R p).1.1) hxy)).trans
        (lineRepellerToPullback_apply a R y).1
  · refine ⟨(ULift.up ((pullback.snd (a.attractorToSpace (-1)) a.interpolationProj₁).app R p).1.1,
      ⟨(hZ _).default, fun _ _ _ => e _ _⟩), Types.ext_of_isPullback hP (Subtype.ext (e _ _)) ?_⟩
    exact Subtype.ext (Sigma.ext (lineRepellerToPullback_apply a R _).1
      (@Subsingleton.helim _ _ (hs _) (congrArg (fun t => Z.obj (hyperbolaRing R t))
        (lineRepellerToPullback_apply a R _).1) _ _))


/-- The point `U = pt`. -/
abbrev pt : CommAlgCat.{0} ℚ ⥤ Type := (Functor.const _).obj PUnit

/-- `s = 1 : pt → V = k`. -/
def sOne : pt ⟶ vectorSpace.{0} (k := ℚ) Unit where
  app _ := ↾fun _ _ => 1
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ => funext fun _ => (map_one f.hom).symm

/-- `s = 0 : pt → V = k`. -/
def sZero : pt ⟶ vectorSpace.{0} (k := ℚ) Unit where
  app _ := ↾fun _ _ => 0
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun _ => funext fun _ => (map_zero f.hom).symm

/-- The `ℚ`-algebra `ℚ`. -/
abbrev Q : CommAlgCat.{0} ℚ := .of ℚ ℚ

/-- A point `(φ, u)` of `V* × pt` for `V = k`. -/
abbrev covector (φ : ℚ) : (FunctorToTypes.prod (vectorSpace.{0} (k := ℚ) Unit) pt).obj Q :=
  (fun _ => φ, PUnit.unit)

/-- Non-instance: for `s = 1` on the point, `(1, pt)` is not on `H` (`⟨1, s⟩ = 1 ≠ 0`); fails if
`H` is all of `V* × U` (the equation dropped).
Catalogue: rt-con-conical-hypersurface-h-quotient-stack-h-gm. -/
theorem covector_one_not_mem_conicalHypersurface :
    covector 1 ∉ (conicalHypersurface sOne).obj Q := by
  change ¬ (∑ _i : Unit, (1 : ℚ) * 1 = 0)
  simp

/-- Degenerate case: for `s = 0` (vanishing identically) `H` is all of `V* × U`, not a hypersurface.
Catalogue: rt-con-conical-hypersurface-h-quotient-stack-h-gm. -/
theorem covector_mem_conicalHypersurface_zero (φ : ℚ) :
    covector φ ∈ (conicalHypersurface sZero).obj Q := by
  change ∑ _i : Unit, φ * 0 = 0
  simp

/-- `2 · (1, pt) = (2, pt)` for the conical action on `H` (`s = 0`); fails for the trivial
action or for `t⁻¹`.
Catalogue: rt-con-conical-hypersurface-h-quotient-stack-h-gm. -/
theorem conicalHypersurfaceAction_two :
    ((conicalHypersurfaceAction sZero).smul (Units.mk0 (2 : ℚ) two_ne_zero)
      ⟨covector 1, covector_mem_conicalHypersurface_zero 1⟩).1.1 () = 2 := by
  change (2 : ℚ) * 1 = 2
  norm_num

/-- The fixed points of the conical action: `2 · (φ, pt) = (φ, pt)` iff `φ = 0` (the cone point);
fails for the trivial action (every point fixed).
Catalogue: rt-con-conical-hypersurface-h-quotient-stack-h-gm. -/
theorem conicalHypersurfaceAction_two_eq_iff (φ : ℚ) :
    (conicalHypersurfaceAction sZero).smul (Units.mk0 (2 : ℚ) two_ne_zero)
      ⟨covector φ, covector_mem_conicalHypersurface_zero φ⟩ =
        ⟨covector φ, covector_mem_conicalHypersurface_zero φ⟩ ↔ φ = 0 := by
  constructor
  · intro h
    have h' : (2 : ℚ) * φ = φ := congrFun (congrArg (fun x => x.1.1) h) ()
    linarith
  · rintro rfl
    refine Subtype.ext (Prod.ext (funext fun _ => ?_) rfl)
    change (2 : ℚ) * 0 = 0
    exact mul_zero _

end AlgebraicGeometry.HyperbolicRestriction.Sanity

namespace CategoryTheory.Triangulated.FourFunctorFormalism.HyperbolicSanity

universe w u v₁ v₂ u₁ u₂

open Limits Opposite AlgebraicGeometry ComplementaryLemmas

section Diagram

variable {k : Type u} [CommRing k] {P : ObjectProperty (CommAlgCat.{u} k ⥤ Type w)}
  {D : P.FullSubcategory → Type u₂} [∀ X, Category.{v₂} (D X)] [∀ X, Preadditive (D X)]
  [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  {F : FourFunctorFormalism P.FullSubcategory D} (H : F.HyperbolicDiagram)

/-- `p⁺ ∘ i⁺` is the inclusion `Z⁰ → Z` of the fixed points; fails for an arbitrary `i⁺`.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem gmSpace_iPlus_pPlus (X : GmSpace P) :
    X.iPlus ≫ X.pPlus = ObjectProperty.homMk X.action.fixedPoints.ι :=
  ObjectProperty.hom_ext _ (fixedPointsToAttractor_attractorToSpace X.action 1)

/-- The diagram (3.1) commutes: `p⁺ ∘ i⁺ = p⁻ ∘ i⁻`.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem iPlus_pPlus : H.iPlus ≫ H.pPlus = H.iMinus ≫ H.pMinus :=
  (gmSpace_iPlus_pPlus H.toGmSpace).trans (ObjectProperty.hom_ext _
    (fixedPointsToAttractor_attractorToSpace H.action (-1)).symm)

/-- If `p⁺` and `p⁻` are isomorphisms and `Z` is separated (a map from the line is determined on the
punctured line), then `i⁺` is an isomorphism: the square of an arbitrary map `Z⁰ → Z = Z⁺ = Z⁻`,
for which the two hyperbolic restrictions are its two inverse images, is not a diagram (3.1).
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem isIso_iPlus (hp : IsIso H.pPlus) (hm : IsIso H.pMinus)
    (hZ : ∀ R, Function.Injective (H.Z.obj.map (polyToLaurent R))) : IsIso H.iPlus := by
  have surj {Y : P.FullSubcategory} (f : Y ⟶ H.Z) [IsIso f] (R) :
      Function.Surjective (f.hom.app R) :=
    ((isIso_iff_bijective ((P.ι.map f).app R)).1 inferInstance).2
  have h : H.action.fixedPoints = ⊤ := fixedPoints_eq_top H.action (surj H.pPlus) (surj H.pMinus) hZ
  have : IsIso H.action.fixedPoints.ι := by rw [h]; infer_instance
  have : IsIso (H.iPlus ≫ H.pPlus) := by
    have : IsIso (P.ι.map (H.iPlus ≫ H.pPlus)) :=
      (congrArg IsIso (fixedPointsToAttractor_attractorToSpace H.action 1)).mpr this
    exact isIso_of_reflects_iso _ P.ι
  exact IsIso.of_isIso_comp_right H.iPlus H.pPlus

/-- The inverse image `f^!` along an equivariant map preserves invariant objects; fails if they are
tested along other maps than the translates `t · g`.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem gmInvariant_pullbackShriek {Y Z : P.FullSubcategory} {b : GmAction Y.obj}
    {a : GmAction Z.obj} (f : Y ⟶ Z) (hf : ∀ (R : CommAlgCat.{u} k) (t : Rˣ) (y : Y.obj.obj R),
      f.hom.app R (b.smul t y) = a.smul t (f.hom.app R y)) {M : D Z} (hM : gmInvariant F a M) :
    gmInvariant F b ((F.pullbackShriek f).obj M) := by
  rintro S g h ⟨t, ht, hh⟩
  obtain ⟨e⟩ := hM (g ≫ f) (h ≫ f) ⟨t, ht, fun R s => (congrArg (f.hom.app R) (hh R s)).trans
    (hf R (t R s) (g.hom.app R s))⟩
  exact ⟨(F.pullbackShriekComp h f).symm.app M ≪≫ e ≪≫ (F.pullbackShriekComp g f).app M⟩

/-- `(p⁺)^!` preserves invariant objects in every formalism.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem gmInvariant_pPlus {M : D H.Z} (hM : gmInvariant F H.action M) :
    gmInvariant F (Z := H.Zp) (H.action.weightedAttractorAction 1)
      ((F.pullbackShriek H.pPlus).obj M) :=
  gmInvariant_pullbackShriek H.pPlus (fun _ t z => attractorToSpace_smul H.action 1 t z) hM

/-- `D(Z)^{mon} = D(Z)` for the trivial action, in particular `D(Z⁰)^{mon} = D(Z⁰)`.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem gmMonodromic_trivialGmAction {Z : P.FullSubcategory} (M : D Z) :
    gmMonodromic F (trivialGmAction Z.obj) M := by
  refine fun Q _ hS => hS M ?_
  rintro S g h ⟨t, -, hh⟩
  have e : h = g := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun R =>
    ConcreteCategory.hom_ext _ _ (hh R)))
  exact ⟨eqToIso (by rw [e])⟩

/-- The pro-adjunction `Hom(⸢(i⁺)^• M⸣, ⸢c⸣) ≃ Hom(M, (i⁺)_• c)`, by evaluation at `𝟙 c`; fails if
`(i⁺)^•` is `(i⁺)^!` (or any functor not pro-left adjoint to `(i⁺)_•`).
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem pullbackPlusPro_homEquiv (M : H.monZp.FullSubcategory) (c : D H.Z₀) :
    ∃ e : (H.pullbackPlusPro.obj M ⟶ Pro.yoneda.obj c) ≃
      (M ⟶ (ObjectProperty.lift H.monZp (F.pushforward H.iPlus) H.pushforward_iPlus).obj c),
      ∀ f, e f = f.unop.hom.app c (𝟙 c) :=
  ⟨(opEquiv _ _).trans ((ObjectProperty.fullyFaithfulι _).homEquiv.trans coyonedaEquiv),
    fun _ => rfl⟩

/-- The pro-adjunction `Hom(⸢(p⁻)^• M⸣, ⸢N⸣) ≃ Hom(M, (p⁻)_• N)`; fails if `(p⁻)^•` is not
pro-left adjoint to `(p⁻)_•`.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem pullbackMinusPro_homEquiv (M : H.monZ.FullSubcategory) (N : H.monZm.FullSubcategory) :
    ∃ e : (H.pullbackMinusPro.obj M ⟶ Pro.yoneda.obj N) ≃
      (M ⟶ (ObjectProperty.lift H.monZ (H.monZm.ι ⋙ F.pushforward H.pMinus)
        fun M => H.pushforward_pMinus _ M.2).obj N), ∀ f, e f = f.unop.hom.app N (𝟙 N) :=
  ⟨(opEquiv _ _).trans ((ObjectProperty.fullyFaithfulι _).homEquiv.trans coyonedaEquiv),
    fun _ => rfl⟩

/-- `Hom((i⁺)^•(p⁺)^! M, ⸢c⸣) ≃ Hom((p⁺)^! M, (i⁺)_• c)`: the `+` hyperbolic restriction
`*`-restricts to `Z⁰`; fails if it `!`-restricts (`(i⁺)^!(p⁺)^!`).
Catalogue: rt-def-hyperbolic-restriction-functor. -/
theorem hyperbolicRestrictionPlus_homEquiv (M : H.monZ.FullSubcategory) (c : D H.Z₀) :
    ∃ e : (H.hyperbolicRestrictionPlus.obj M ⟶ Pro.yoneda.obj c) ≃ (H.pullbackShriekPlus.obj M ⟶
      (ObjectProperty.lift H.monZp (F.pushforward H.iPlus) H.pushforward_iPlus).obj c),
      ∀ f, e f = f.unop.hom.app c (𝟙 c) :=
  ⟨(opEquiv _ _).trans ((ObjectProperty.fullyFaithfulι _).homEquiv.trans coyonedaEquiv),
    fun _ => rfl⟩

/-- `(p⁺)^!` is right adjoint to `(p⁺)_!`: `Hom((p⁺)_! N, M) ≃ Hom(N, (p⁺)^! M)` by `adjShriek`;
fails if `pullbackShriekPlus` is `(p⁺)^*` (right adjoint to `(p⁺)_•`, not to `(p⁺)_!`).
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem pullbackShriekPlus_homEquiv (N : D H.Zp) (M : H.monZ.FullSubcategory) :
    ∃ e : ((F.pushforwardProper H.pPlus).obj N ⟶ M.obj) ≃ (N ⟶ (H.pullbackShriekPlus.obj M).obj),
      ∀ f, e f = (F.adjShriek H.pPlus).unit.app N ≫ (F.pullbackShriek H.pPlus).map f :=
  ⟨(F.adjShriek H.pPlus).homEquiv _ _, fun _ => rfl⟩

/-- `(i⁻)^!` is right adjoint to `(i⁻)_!`: `Hom((i⁻)_! N, M) ≃ Hom(N, (i⁻)^! M)` by `adjShriek`;
fails if `pullbackShriekMinus` is `(i⁻)^*`.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem pullbackShriekMinus_homEquiv (N : D H.Z₀) (M : H.monZm.FullSubcategory) :
    ∃ e : ((F.pushforwardProper H.iMinus).obj N ⟶ M.obj) ≃ (N ⟶ H.pullbackShriekMinus.obj M),
      ∀ f, e f = (F.adjShriek H.iMinus).unit.app N ≫ (F.pullbackShriek H.iMinus).map f :=
  ⟨(F.adjShriek H.iMinus).homEquiv _ _, fun _ => rfl⟩

end Diagram

section Universal

variable {k : Type u} [CommRing k] {P : ObjectProperty (CommAlgCat.{u} k ⥤ Type u)}
  {D : P.FullSubcategory → Type u₂} [∀ X, Category.{v₂} (D X)] [∀ X, Preadditive (D X)]
  [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : FourFunctorFormalism P.FullSubcategory D) {Z : P.FullSubcategory} (a : GmAction Z.obj)

/-- `𝔾ₘ`, `R ↦ Rˣ`. -/
abbrev gm : CommAlgCat.{u} k ⥤ Type u where
  obj R := Rˣ
  map f := ↾Units.map (f.hom : _ →* _)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- `𝔾ₘ × Z`, `R ↦ Rˣ × Z(R)`. -/
abbrev gmProd (Z : CommAlgCat.{u} k ⥤ Type u) : CommAlgCat.{u} k ⥤ Type u :=
  FunctorToTypes.prod gm Z

/-- The projection `𝔾ₘ × Z → Z`. -/
def pr (hZ : P (gmProd Z.obj)) : (⟨_, hZ⟩ : P.FullSubcategory) ⟶ Z :=
  ObjectProperty.homMk FunctorToTypes.prod.snd

/-- The action `𝔾ₘ × Z → Z`. -/
def act (hZ : P (gmProd Z.obj)) : (⟨_, hZ⟩ : P.FullSubcategory) ⟶ Z :=
  ObjectProperty.homMk (Y := Z) (X := ⟨_, hZ⟩)
    { app R := ↾fun (x : (gmProd Z.obj).obj R) => a.smul x.1 x.2
      naturality R _ f := ConcreteCategory.hom_ext _ _ fun (x : (gmProd Z.obj).obj R) =>
        (a.map_smul f x.1 x.2).symm }

/-- When `𝔾ₘ × Z` belongs to the class, the invariant objects are those with `act^! M ≅ pr^! M`.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem gmInvariant_iff_act (hZ : P (gmProd Z.obj)) (M : D Z) : gmInvariant F a M ↔
    Nonempty ((F.pullbackShriek (act a hZ)).obj M ≅ (F.pullbackShriek (pr hZ)).obj M) := by
  refine ⟨fun h => h (pr hZ) (act a hZ) ⟨fun R (x : (gmProd Z.obj).obj R) => x.1,
    fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨e⟩ S g h ⟨t, ht, hh⟩
  let τ : S.obj ⟶ gm :=
    { app R := ↾t R
      naturality _ _ f := ConcreteCategory.hom_ext _ _ (ht f) }
  let q : S ⟶ ⟨_, hZ⟩ := ObjectProperty.homMk (FunctorToTypes.prod.lift τ g.hom)
  have e₁ : h = q ≫ act a hZ := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun R =>
    ConcreteCategory.hom_ext _ _ (hh R)))
  have e₂ : g = q ≫ pr hZ := rfl
  rw [e₁, e₂]
  exact ⟨(F.pullbackShriekComp _ _).app M ≪≫ (F.pullbackShriek q).mapIso e ≪≫
    (F.pullbackShriekComp _ _).symm.app M⟩

end Universal

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  {F : FourFunctorFormalism C D}

/-- Degenerate case of (3.4): with every space `X` and every map the identity, (3.4) is an
isomorphism for any `bc` and `e`; fails if the unit of `j^* ⊣ j_•` is replaced by `0`.
Catalogue: rt-con-natural-transformation-bullet-bullet-id. -/
theorem isIso_hyperbolicCounit_id (X : C)
    (bc : F.pushforward (𝟙 X) ⋙ F.pullbackShriek (𝟙 X) ≅
      F.pullbackShriek (𝟙 X) ⋙ F.pushforward (𝟙 X))
    (e : F.pullbackShriek (𝟙 X) ≅ F.pullback (𝟙 X)) :
    IsIso (F.hyperbolicCounit (pPlus := 𝟙 X) (pMinus := 𝟙 X) (iPlus := 𝟙 X) (iMinus := 𝟙 X)
      (qPlus := 𝟙 X) (qMinus := 𝟙 X) (pp := 𝟙 X) (pm := 𝟙 X) (j := 𝟙 X)
      (IsPullback.id_vert (𝟙 X)) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Category.id_comp _) bc e) := by
  have : (F.pullback (𝟙 X)).Full := Functor.Full.of_iso (F.pullbackId X).symm
  have : (F.pullback (𝟙 X)).Faithful := Functor.Faithful.of_iso (F.pullbackId X).symm
  unfold FourFunctorFormalism.hyperbolicCounit
  infer_instance

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₁} B] (G : A ⥤ B)

/-- `Hom(a, -) ⟶ Hom(G a, G -)`, `f ↦ G f`. -/
def yonedaUnit (a : A) : (Pro.yoneda.obj a).unop.obj ⟶ G ⋙ (Pro.yoneda.obj (G.obj a)).unop.obj where
  app _ := ↾fun f => G.map f
  naturality _ _ g := by ext f; exact G.map_comp f g

/-- `Hom(G a, -)` is the left Kan extension of `Hom(a, -)` along `G` (Yoneda). -/
instance isLeftKanExtension_yonedaUnit (a : A) :
    (Pro.yoneda.obj (G.obj a)).unop.obj.IsLeftKanExtension (yonedaUnit G a) :=
  ⟨⟨IsInitial.ofUniqueHom
    (fun y => StructuredArrow.homMk (coyonedaEquiv.symm (y.hom.app a (𝟙 a))) (by
      ext b f
      have h := NatTrans.naturality_apply y.hom f (𝟙 a)
      change y.right.map (G.map f) (y.hom.app a (𝟙 a)) = y.hom.app b f
      exact h.symm.trans (congrArg (y.hom.app b) (Category.id_comp f))))
    (fun y m => StructuredArrow.hom_ext _ _ (coyonedaEquiv.injective (by
      have h := congrArg (fun φ => φ.app a (𝟙 a)) (StructuredArrow.w m)
      refine ((congrArg (m.right.app (G.obj a)) (G.map_id a).symm).trans h).trans ?_
      exact (Equiv.apply_symm_apply (coyonedaEquiv (F := y.right) (X := G.obj a))
        (y.hom.app a (𝟙 a))).symm)))⟩⟩

/-- `Pro(G) ⸢a⸣ ≅ ⸢G a⸣`, naturally in `a`. -/
def ProExtension.yonedaIso (E : G.ProExtension) : Pro.yoneda ⋙ E.functor ≅ G ⋙ Pro.yoneda :=
  NatIso.ofComponents (fun a =>
    haveI := E.isLeftKanExtension (Pro.yoneda.obj a)
    (ObjectProperty.isoMk _ (Functor.leftKanExtensionUnique (Pro.yoneda.obj (G.obj a)).unop.obj
      (yonedaUnit G a) (E.functor.obj (Pro.yoneda.obj a)).unop.obj
      (E.unit (Pro.yoneda.obj a)))).op) (fun {a a'} g => by
    have := E.isLeftKanExtension (Pro.yoneda.obj a)
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply Functor.hom_ext_of_isLeftKanExtension _ (yonedaUnit G a')
    have h₁ : yonedaUnit G a' ≫ Functor.whiskerLeft G (Pro.yoneda.map (G.map g)).unop.hom =
        (Pro.yoneda.map g).unop.hom ≫ yonedaUnit G a := by
      ext b f
      exact (G.map_comp g f).symm
    have h₂ := E.unit_naturality (Pro.yoneda.map g)
    have h₃ := Functor.descOfIsLeftKanExtension_fac (Pro.yoneda.obj (G.obj a)).unop.obj
      (yonedaUnit G a) (E.functor.obj (Pro.yoneda.obj a)).unop.obj (E.unit (Pro.yoneda.obj a))
    have h₄ := Functor.descOfIsLeftKanExtension_fac (Pro.yoneda.obj (G.obj a')).unop.obj
      (yonedaUnit G a') (E.functor.obj (Pro.yoneda.obj a')).unop.obj
      (E.unit (Pro.yoneda.obj a'))
    change yonedaUnit G a' ≫ G.whiskerLeft
        ((Pro.yoneda.obj (G.obj a')).unop.obj.descOfIsLeftKanExtension (yonedaUnit G a') _
          (E.unit (Pro.yoneda.obj a')) ≫ (E.functor.map (Pro.yoneda.map g)).unop.hom) =
      yonedaUnit G a' ≫ (G.whiskerLeft (Pro.yoneda.map (G.map g)).unop.hom ≫
        G.whiskerLeft ((Pro.yoneda.obj (G.obj a)).unop.obj.descOfIsLeftKanExtension
          (yonedaUnit G a) _ (E.unit (Pro.yoneda.obj a))))
    rw [Functor.whiskerLeft_comp, ← Category.assoc, h₄, ← Category.assoc, h₁, Category.assoc, h₃,
      h₂])

/-- `Pro(G)` on constant pro-objects: `Pro(G) ⸢a⸣ ≅ ⸢G a⸣`; fails if `Functor.ProExtension` does
not make `Pro(G) P` the left Kan extension of `Hom(P, -)` along `G`.
Catalogue: rt-def-hyperbolic-restriction-functor. -/
theorem proExtension_functor_obj_yoneda (E : G.ProExtension) (a : A) :
    Nonempty (E.functor.obj (Pro.yoneda.obj a) ≅ Pro.yoneda.obj (G.obj a)) :=
  ⟨(ProExtension.yonedaIso G E).app a⟩

/-- Uniqueness of `Pro(G)`: any two `Functor.ProExtension`s of `G` are isomorphic functors
`Pro(A) ⥤ Pro(B)`; fails if the left Kan extension condition or the naturality of the unit is
dropped.
Catalogue: rt-def-hyperbolic-restriction-functor. -/
theorem proExtension_functor_unique (E E' : G.ProExtension) : Nonempty (E.functor ≅ E'.functor) :=
  ⟨NatIso.ofComponents (fun P =>
    haveI := E.isLeftKanExtension P
    haveI := E'.isLeftKanExtension P
    (ObjectProperty.isoMk _ (Functor.leftKanExtensionUnique (E'.functor.obj P).unop.obj
      (E'.unit P) (E.functor.obj P).unop.obj (E.unit P))).op) (fun {P Q} f => by
    have := E.isLeftKanExtension P
    have := E'.isLeftKanExtension P
    have := E.isLeftKanExtension Q
    have := E'.isLeftKanExtension Q
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply Functor.hom_ext_of_isLeftKanExtension _ (E'.unit Q)
    have hP := Functor.descOfIsLeftKanExtension_fac (E'.functor.obj P).unop.obj
      (E'.unit P) (E.functor.obj P).unop.obj (E.unit P)
    have hQ := Functor.descOfIsLeftKanExtension_fac (E'.functor.obj Q).unop.obj
      (E'.unit Q) (E.functor.obj Q).unop.obj (E.unit Q)
    change E'.unit Q ≫ G.whiskerLeft
        ((E'.functor.obj Q).unop.obj.descOfIsLeftKanExtension (E'.unit Q) _ (E.unit Q) ≫
          (E.functor.map f).unop.hom) =
      E'.unit Q ≫ G.whiskerLeft ((E'.functor.map f).unop.hom ≫
        (E'.functor.obj P).unop.obj.descOfIsLeftKanExtension (E'.unit P) _ (E.unit P))
    rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, ← Category.assoc, hQ,
      ← E.unit_naturality, ← Category.assoc, ← E'.unit_naturality, Category.assoc, hP])⟩

end CategoryTheory.Triangulated.FourFunctorFormalism.HyperbolicSanity

namespace HyperbolicPoint

open CategoryTheory

/-- The homotopy category `K(Vect_ℚ)` of `ℤ`-indexed complexes of `ℚ`-vector spaces. -/
abbrev KQ := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)

/-- The one-point formalism: `D(pt) = K(Vect_ℚ)`, all four functors the identity. -/
def formalism :
    Triangulated.FourFunctorFormalism (Discrete PUnit.{1}) (fun _ => KQ) where
  pushforward _ := 𝟭 KQ
  pushforwardProper _ := 𝟭 KQ
  pullback _ := 𝟭 KQ
  pullbackShriek _ := 𝟭 KQ
  adjPullback _ := Adjunction.id
  adjShriek _ := Adjunction.id
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := (Functor.leftUnitor _).symm
  pullbackShriekId _ := Iso.refl _
  pullbackShriekComp _ _ := (Functor.leftUnitor _).symm
  forgetSupports _ := 𝟙 _

end HyperbolicPoint

namespace CategoryTheory.Triangulated.FourFunctorFormalism.HyperbolicSanity

open HyperbolicPoint

/-- Characterisation of (3.4): for the trivial action on a point (`K(Vect_ℚ)`, all maps the
identity, `bc = e = 𝟙`) it is an isomorphism; fails if the unit of `j^* ⊣ j_•` is `0`.
Catalogue: rt-con-natural-transformation-bullet-bullet-id. -/
theorem isIso_hyperbolicCounit_point :
    IsIso (formalism.hyperbolicCounit (Z := ⟨PUnit.unit⟩) (Z₀ := ⟨PUnit.unit⟩)
      (Zp := ⟨PUnit.unit⟩) (Zm := ⟨PUnit.unit⟩) (P := ⟨PUnit.unit⟩)
      (pPlus := 𝟙 _) (pMinus := 𝟙 _) (iPlus := 𝟙 _) (iMinus := 𝟙 _) (qPlus := 𝟙 _)
      (qMinus := 𝟙 _) (pp := 𝟙 _) (pm := 𝟙 _) (j := 𝟙 _) (IsPullback.id_vert (𝟙 _))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Iso.refl _) (Iso.refl _)) :=
  isIso_hyperbolicCounit_id _ _ _

end CategoryTheory.Triangulated.FourFunctorFormalism.HyperbolicSanity

namespace ComplementaryLemmas.Points

universe v u u₀

open AlgebraicGeometry CategoryTheory Limits Pretriangulated Triangulated Opposite

variable {k : Type u₀} [CommRing k] {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- The structure map `k → R`. -/
abbrev unit (R : CommAlgCat.{u₀} k) : base k ⟶ R := CommAlgCat.ofHom (Algebra.ofId k R)

theorem unit_comp {R R' : CommAlgCat.{u₀} k} (f : R ⟶ R') : unit R ≫ f = unit R' :=
  CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] R') _ _)

theorem unit_base : unit (base k) = 𝟙 (base k) :=
  CommAlgCat.hom_ext (Subsingleton.elim (α := k →ₐ[k] k) _ _)

/-- The point. -/
def pt : (finite k).FullSubcategory := ⟨(Functor.const _).obj PUnit, inferInstanceAs (Finite PUnit)⟩

variable {Z : (finite k).FullSubcategory}

/-- The map `pt → Z` at a `k`-point. -/
def ofPoint (z : Z.obj.obj (base k)) : pt ⟶ Z := ObjectProperty.homMk
  { app R := ↾fun _ => Z.obj.map (unit R) z
    naturality _ _ f := by
      ext
      exact (congrArg (fun g => Z.obj.map g z) (unit_comp f).symm).trans
        (Functor.map_comp_apply _ _ _ _) }

theorem ofPoint_apply (z : Z.obj.obj (base k)) :
    (ofPoint z).hom.app (base k) PUnit.unit = z :=
  (congrArg (fun g => Z.obj.map g z) unit_base).trans (Functor.map_id_apply _ _ _)

/-- A family is invariant under the action when its members at the points of an orbit of `kˣ` are
isomorphic. -/
theorem gmInvariant_iff (a : GmAction Z.obj) (M : Sheaf T Z) :
    gmInvariant (formalism T) a M ↔ ∀ (t : kˣ) (z : Z.obj.obj (base k)),
      Nonempty (M.obj (a.smul (R := base k) t z) ≅ M.obj z) := by
  constructor
  · intro h t z
    obtain ⟨e⟩ := h (ofPoint z) (ofPoint (a.smul (R := base k) t z))
      ⟨fun R _ => Units.map (unit R).hom.toMonoidHom t,
        fun f _ => Units.ext (f.hom.commutes _).symm, fun R _ => a.map_smul (unit R) t z⟩
    exact ⟨eqToIso (congrArg M.obj (ofPoint_apply _).symm) ≪≫
      (Family.eval T (PUnit.unit : PUnit)).mapIso e ≪≫ eqToIso (congrArg M.obj (ofPoint_apply _))⟩
  · rintro h S f g ⟨t, -, ht⟩
    exact ⟨Family.isoMk fun s => eqToIso (congrArg M.obj (ht (base k) s)) ≪≫
      (h (t (base k) s) (f.hom.app (base k) s)).some⟩

section Equivariant

variable {Z' : (finite k).FullSubcategory} {a : GmAction Z.obj} {a' : GmAction Z'.obj} (f : Z' ⟶ Z)

/-- A functor that is exact, preserves sums and sends invariant objects to monodromic ones preserves
monodromic objects. -/
theorem monodromic_of_functor (Φ : Sheaf T Z' ⥤ Sheaf T Z) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    [Φ.IsLeftAdjoint]
    (h : gmInvariant (formalism T) a' ≤ (gmMonodromic (formalism T) a).inverseImage Φ)
    {M : Sheaf T Z'} (hM : gmMonodromic (formalism T) a' M) :
    gmMonodromic (formalism T) a (Φ.obj M) := fun Q hQ hS => by
  have (J : Type v) : PreservesColimitsOfShape (Discrete J) Φ :=
    (Adjunction.ofIsLeftAdjoint Φ).leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact hM (Q.inverseImage Φ) (Q.isLocalizing_inverseImage Φ) fun N hN => h N hN Q hQ hS

variable (hf : ∀ (t : kˣ) (z : Z'.obj.obj (base k)),
  f.hom.app (base k) (a'.smul (R := base k) t z) = a.smul (R := base k) t (f.hom.app (base k) z))

include hf

/-- The inverse image along an equivariant map preserves monodromic objects. -/
theorem monodromic_pullback {M : Sheaf T Z} (hM : gmMonodromic (formalism T) a M) :
    gmMonodromic (formalism T) a' (((formalism T).pullback f).obj M) := by
  have : ((formalism T).pullback f).IsLeftAdjoint := ⟨_, ⟨(formalism T).adjPullback f⟩⟩
  refine monodromic_of_functor ((formalism T).pullback f) (fun N hN Q _ hS => hS _ ?_) hM
  rw [gmInvariant_iff] at hN ⊢
  intro t z
  obtain ⟨e⟩ := hN t (f.hom.app (base k) z)
  exact ⟨eqToIso (congrArg N.obj (hf t z)) ≪≫ e⟩

/-- The direct image along an equivariant map preserves monodromic objects. -/
theorem monodromic_pushforward {M : Sheaf T Z'} (hM : gmMonodromic (formalism T) a' M) :
    gmMonodromic (formalism T) a (((formalism T).pushforward f).obj M) := by
  have : ((formalism T).pushforward f).IsLeftAdjoint := ⟨_, ⟨(formalism T).adjShriek f⟩⟩
  refine monodromic_of_functor ((formalism T).pushforward f) (fun N hN Q _ hS => hS _ ?_) hM
  rw [gmInvariant_iff] at hN ⊢
  intro t z
  have : Finite (Z'.obj.obj (base k)) := Z'.property
  let g : Z'.obj.obj (base k) → Z.obj.obj (base k) := f.hom.app (base k)
  let e : {i // g i = z} ≃ {i // g i = a.smul (R := base k) t z} :=
    { toFun i := ⟨a'.smul (R := base k) t i.1, (hf t i.1).trans (congrArg _ i.2)⟩
      invFun i := ⟨a'.smul (R := base k) t⁻¹ i.1, (hf _ i.1).trans (by
        rw [show f.hom.app (base k) i.1 = _ from i.2, ← a.mul_smul, inv_mul_cancel, a.one_smul])⟩
      left_inv i := Subtype.ext (by
        change a'.smul t⁻¹ (a'.smul t i.1) = i.1
        rw [← a'.mul_smul, inv_mul_cancel, a'.one_smul])
      right_inv i := Subtype.ext (by
        change a'.smul t (a'.smul t⁻¹ i.1) = i.1
        rw [← a'.mul_smul, mul_inv_cancel, a'.one_smul]) }
  have h (y : Z.obj.obj (base k)) : HasBiproduct fun i : {i // g i = y} => N.obj i.1 := by
    have : Finite {i // g i = y} := inferInstance
    have : HasFiniteBiproducts T := inferInstance
    infer_instance
  have w := biproduct.whiskerEquiv (f := fun i : {i // g i = z} => N.obj i.1)
    (g := fun i : {i // g i = a.smul (R := base k) t z} => N.obj i.1) e fun i => (hN t i.1).some
  exact ⟨w.symm⟩

end Equivariant

/-- Every family is monodromic for the trivial action. -/
theorem monodromic_trivialGmAction (M : Sheaf T Z) :
    gmMonodromic (formalism T) (trivialGmAction Z.obj) M := fun _ _ hS =>
  hS _ ((gmInvariant_iff _ _).2 fun _ _ => ⟨Iso.refl _⟩)

variable (T) (X : GmSpace (finite k))

/-- The inverse image along `p⁻` on monodromic families. -/
def pullbackMinus : (gmMonodromic (formalism T) X.action).FullSubcategory ⥤
    (gmMonodromic (formalism T) (Z := X.Zm)
      (X.action.weightedAttractorAction (-1))).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (formalism T).pullback X.pMinus) fun M =>
    monodromic_pullback X.pMinus (fun t z => attractorToSpace_smul X.action (-1) (R := base k) t z)
      M.2

/-- The hyperbolic diagram of a space with finitely many points and an action of `𝔾ₘ`. -/
def diagram : (formalism (k := k) T).HyperbolicDiagram where
  toGmSpace := X
  pullbackShriek_pPlus _ hM := monodromic_pullback X.pPlus
    (fun t z => attractorToSpace_smul X.action 1 (R := base k) t z) hM
  pushforward_pMinus _ hM := monodromic_pushforward X.pMinus
    (fun t z => attractorToSpace_smul X.action (-1) (R := base k) t z) hM
  pushforward_iPlus M := monodromic_pushforward (a' := trivialGmAction X.Z₀.obj) X.iPlus
    (fun t z => (smul_fixedPointsToAttractor X.action 1 (R := base k) t z).symm)
    (monodromic_trivialGmAction M)
  hasProLeftAdjoint_pMinus := ProAdjoint.hasProLeftAdjoint (L := pullbackMinus T X)
    (((formalism T).adjPullback X.pMinus).restrictFullyFaithful (ObjectProperty.fullyFaithfulι _)
      (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _))
  hasProLeftAdjoint_iPlus := ProAdjoint.hasProLeftAdjoint
    (L := ObjectProperty.ι _ ⋙ (formalism T).pullback X.iPlus)
    (((formalism T).adjPullback X.iPlus).restrictFullyFaithful (ObjectProperty.fullyFaithfulι _)
      (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _))

/-- The restriction of monodromic families to the fixed points. -/
def restriction : (gmMonodromic (formalism T) X.action).FullSubcategory ⥤ Sheaf T X.Z₀ :=
  ObjectProperty.ι _ ⋙ (formalism T).pullback (ObjectProperty.homMk X.action.fixedPoints.ι)

/-- The restriction along `Z⁰ → Z⁺ → Z`. -/
def restrictionPlusIso : ObjectProperty.ι (gmMonodromic (formalism T) X.action) ⋙
    (formalism T).pullback X.pPlus ⋙ (formalism T).pullback X.iPlus ≅ restriction T X :=
  Functor.isoWhiskerLeft _ (((formalism T).pullbackComp X.iPlus X.pPlus).symm ≪≫
    eqToIso (congrArg (formalism T).pullback (ObjectProperty.hom_ext _
      (fixedPointsToAttractor_attractorToSpace X.action 1))))

/-- The restriction along `Z⁰ → Z⁻ → Z`. -/
def restrictionMinusIso : ObjectProperty.ι (gmMonodromic (formalism T) X.action) ⋙
    (formalism T).pullback X.pMinus ⋙ (formalism T).pullback X.iMinus ≅ restriction T X :=
  Functor.isoWhiskerLeft _ (((formalism T).pullbackComp X.iMinus X.pMinus).symm ≪≫
    eqToIso (congrArg (formalism T).pullback (ObjectProperty.hom_ext _
      (fixedPointsToAttractor_attractorToSpace X.action (-1)))))

/-- The hyperbolic restriction `(i⁺)^•(p⁺)^!` is the restriction to the fixed points. -/
def hyperbolicRestrictionPlusIso :
    (diagram T X).hyperbolicRestrictionPlus ≅ restriction T X ⋙ Pro.yoneda :=
  Functor.isoWhiskerLeft _ (ProAdjoint.proLeftAdjointIso (L := ObjectProperty.ι _ ⋙
    (formalism T).pullback X.iPlus) (((formalism T).adjPullback X.iPlus).restrictFullyFaithful
      (ObjectProperty.fullyFaithfulι _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _))
        _) ≪≫ Functor.isoWhiskerRight (restrictionPlusIso T X) Pro.yoneda

end ComplementaryLemmas.Points

namespace CategoryTheory.Triangulated.FourFunctorFormalism.HyperbolicSanity

universe v u u₀

open Limits Opposite AlgebraicGeometry ComplementaryLemmas ZeroObject

section Points

variable {k : Type u₀} [CommRing k] (T : Type u) [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (X : GmSpace (Points.finite k))

/-- `(i⁺)^•` for the sheaves on the finite set of `k`-points: the constant pro-object on the inverse
image along `i⁺`; fails if `(i⁺)^•` is not pro-left adjoint to `(i⁺)_•`.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem pullbackPlusPro_points : Nonempty ((Points.diagram T X).pullbackPlusPro ≅
    (ObjectProperty.ι _ ⋙ (Points.formalism T).pullback X.iPlus) ⋙ Pro.yoneda) :=
  ⟨ProAdjoint.proLeftAdjointIso (((Points.formalism T).adjPullback X.iPlus).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _)) _⟩

/-- `(p⁻)^•` for the sheaves on the finite set of `k`-points: the constant pro-object on the inverse
image along `p⁻`; fails if `(p⁻)^•` is not pro-left adjoint to `(p⁻)_•`.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem pullbackMinusPro_points : Nonempty ((Points.diagram T X).pullbackMinusPro ≅
    Points.pullbackMinus T X ⋙ Pro.yoneda) :=
  ⟨ProAdjoint.proLeftAdjointIso (((Points.formalism T).adjPullback X.pMinus).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _) (Iso.refl _)
      (Iso.refl _)) _⟩

/-- For the sheaves on the finite set of `k`-points the hyperbolic restriction `(i⁺)^•(p⁺)^!` is the
restriction to the fixed points.
Catalogue: rt-def-hyperbolic-restriction-functor. -/
theorem hyperbolicRestrictionPlus_points : Nonempty
    ((Points.diagram T X).hyperbolicRestrictionPlus ≅ Points.restriction T X ⋙ Pro.yoneda) :=
  ⟨Points.hyperbolicRestrictionPlusIso T X⟩

/-- Braden's theorem for the sheaves on the finite set of `k`-points: the hyperbolic restriction
`(i⁻)^!(p⁻)^•` is the restriction to the fixed points too, for every extension `E` of `(i⁻)^!` to
pro-objects.
Catalogue: rt-def-hyperbolic-restriction-functor. -/
theorem hyperbolicRestrictionMinus_points
    (E : (Points.diagram T X).pullbackShriekMinus.ProExtension) : Nonempty
      ((Points.diagram T X).hyperbolicRestrictionMinus E ≅ Points.restriction T X ⋙ Pro.yoneda) :=
  ⟨Functor.isoWhiskerRight (pullbackMinusPro_points T X).some E.functor ≪≫
    Functor.isoWhiskerLeft (Points.pullbackMinus T X) (ProExtension.yonedaIso _ E) ≪≫
      Functor.isoWhiskerRight (Points.restrictionMinusIso T X) Pro.yoneda⟩

end Points

section Line

variable (k : Type) [CommRing k] [Finite k]

/-- The line over a finite ring with the dilation `t · z = t z`, so that `Z⁺ = Z` and
`Z⁻ = Z⁰ = {0}`. -/
def lineSpace : GmSpace (Points.finite k) where
  Z := ⟨Dilation.line k, inferInstanceAs (Finite k)⟩
  action := Dilation.dilation k
  prop_fixedPoints :=
    have : Finite ((Dilation.line k).obj (Points.base k)) := inferInstanceAs (Finite k)
    Subtype.finite
  prop_attractor :=
    have : Finite ((Dilation.line k).obj (Points.base k)) := inferInstanceAs (Finite k)
    Finite.of_injective _ Dilation.bijective_attractorToSpace.1
  prop_repeller :=
    have : Subsingleton ((Dilation.dilation k).repeller.toFunctor.obj (Points.base k)) :=
      ⟨fun p q => Subtype.ext ((Dilation.poly_repeller p).trans (Dilation.poly_repeller q).symm)⟩
    Finite.of_subsingleton

variable {k} {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- For the dilation of the line the hyperbolic restriction of a family is its member at the origin.
Catalogue: rt-def-hyperbolic-restriction-functor. -/
theorem restriction_line (M) (z : ((Points.points k).obj (lineSpace k).Z₀).obj) :
    ((Points.restriction T (lineSpace k)).obj M).obj z = M.obj.obj (0 : k) :=
  let y : (Dilation.dilation k).fixedPoints.toFunctor.obj (Points.base k) := z
  congrArg M.obj.obj (Dilation.fixedPoints_eq_zero (R := Points.base k) y.1 y.2)

/-- A family on the line over the field with three elements whose members at `1` and `-1` are not
isomorphic is not invariant.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem not_gmInvariant (M : Points.Sheaf T (lineSpace (ZMod 3)).Z)
    (hM : IsEmpty (M.obj (-1 : ZMod 3) ≅ M.obj (1 : ZMod 3))) :
    ¬ gmInvariant (Points.formalism T) (Dilation.dilation (ZMod 3)) M := fun h =>
  ((Points.gmInvariant_iff _ _).1 h (-1) (1 : ZMod 3)).elim fun e =>
    hM.elim (eqToIso (congrArg M.obj (mul_one (-1 : ZMod 3)).symm) ≪≫ e)

/-- A family of vector spaces of finite dimension on the line over the field with three elements is
monodromic only if its members at `1` and `-1` have dimensions of the same parity.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem even_of_gmMonodromic
    (M : Points.Sheaf finiteDimensional.FullSubcategory (lineSpace (ZMod 3)).Z)
    (hM : gmMonodromic (Points.formalism _) (Dilation.dilation (ZMod 3)) M) :
    Even (M.dim (1 : ZMod 3) + M.dim (-1 : ZMod 3)) :=
  hM _ (Family.isLocalizing_sameParity (I := ZMod 3) 1 (-1)) fun N hN => by
    obtain ⟨e⟩ := (Points.gmInvariant_iff _ _).1 hN (-1) (1 : ZMod 3)
    have h : N.dim (-1 : ZMod 3) = N.dim (1 : ZMod 3) :=
      (congrArg N.dim (mul_one (-1 : ZMod 3))).symm.trans
        (Iso.toLinearEquiv (X := (N.obj ((-1 : ZMod 3) * 1)).obj.space)
          (Y := (N.obj (1 : ZMod 3)).obj.space) (finiteDimensional.ι.mapIso e)).finrank_eq
    exact ⟨_, congrArg _ h⟩

/-- Not every object is monodromic; fails if the monodromic subcategory is the whole category.
Catalogue: rt-con-functors-their-pro-category-left-adjoints-bullet-bullet. -/
theorem exists_not_gmMonodromic : ∃ (Z : (Points.finite (ZMod 3)).FullSubcategory)
    (a : GmAction Z.obj) (M : Points.Sheaf finiteDimensional.FullSubcategory Z),
    ¬ gmMonodromic (Points.formalism finiteDimensional.FullSubcategory) a M := by
  let L : finiteDimensional.FullSubcategory :=
    ⟨ModuleCat.of ℚ ℚ, inferInstanceAs (Module.Finite ℚ ℚ)⟩
  let M : Family finiteDimensional.FullSubcategory (ZMod 3) := ⟨fun z => if z = 1 then L else 0⟩
  have h₁ : M.dim 1 = 1 := (congrArg dimension (if_pos rfl)).trans (Module.finrank_self ℚ)
  have h₂ : M.dim (-1) = 0 :=
    (congrArg dimension (if_neg (by decide))).trans (dimension_of_isZero (isZero_zero _))
  refine ⟨(lineSpace (ZMod 3)).Z, Dilation.dilation _, M, fun h => Nat.not_even_one ?_⟩
  exact (congrArg₂ (fun m n => Even (m + n)) h₁ h₂).mp (even_of_gmMonodromic M h)

end Line

end CategoryTheory.Triangulated.FourFunctorFormalism.HyperbolicSanity

namespace CategoryTheory.Triangulated.FourFunctorFormalism.HyperbolicSanity

open HyperbolicPoint

/-- Value of (3.4) for the trivial action on a point with `bc = e = 𝟙`: the identity of `𝟭`
(every unit, unitor and `eqToHom` in the composite is the identity); fails if the unit of
`j^* ⊣ j_•` is replaced by `0`, or if the composite is built from non-identity data.
Catalogue: rt-con-natural-transformation-bullet-bullet-id. -/
theorem hyperbolicCounit_point :
    formalism.hyperbolicCounit (Z := ⟨PUnit.unit⟩) (Z₀ := ⟨PUnit.unit⟩)
      (Zp := ⟨PUnit.unit⟩) (Zm := ⟨PUnit.unit⟩) (P := ⟨PUnit.unit⟩)
      (pPlus := 𝟙 _) (pMinus := 𝟙 _) (iPlus := 𝟙 _) (iMinus := 𝟙 _) (qPlus := 𝟙 _)
      (qMinus := 𝟙 _) (pp := 𝟙 _) (pm := 𝟙 _) (j := 𝟙 _) (IsPullback.id_vert (𝟙 _))
      (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
      (Iso.refl _) (Iso.refl _) = 𝟙 (𝟭 KQ) := by
  ext X
  simp only [hyperbolicCounit, formalism, pushforwardComp, pushforwardId]
  simp
  change (conjugateEquiv Adjunction.id (Adjunction.id.comp Adjunction.id)
      (𝟭 KQ).leftUnitor.inv).app X ≫ (conjugateEquiv Adjunction.id
      (Adjunction.id.comp Adjunction.id) (𝟭 KQ).leftUnitor.inv).app X ≫
    (conjugateEquiv Adjunction.id Adjunction.id (𝟙 (𝟭 KQ))).app X = 𝟙 X
  simp [conjugateEquiv_apply_app, Adjunction.comp_unit_app]

end CategoryTheory.Triangulated.FourFunctorFormalism.HyperbolicSanity

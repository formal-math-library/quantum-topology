/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.Picard.ConnectedBase
import Canon.Lemmas.ClassicalLanglands.CurveField.TorsionClass
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.Representable
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveDivisorClasses
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClassPoint
import Canon.MainEquivalence.CurveGenus

/-!
# Line bundles of degree zero that are not trivial

In a family of line bundles of degree zero on a curve the members that are not trivial form an open
part of the base, as a family is a map to the Jacobian. On a curve of positive genus there are line
bundles of degree zero with non-trivial powers.

## Main results

* `AlgebraicGeometry.Autoduality.exists_opens_along_ne_one`
* `AlgebraicGeometry.Autoduality.exists_isDegreeClass_zpow_ne_one`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory ClassicalLanglands
open AlgebraicGeometry.Scheme (LineClass)
open AlgebraicGeometry.Scheme.LineClass (along along_along along_one)
open SatakeTheory.MainEquivalence (curveGenus)

namespace AlgebraicGeometry.Autoduality

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
  {J : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor x 0).RepresentableBy J)

/-- Over a base with one point a class whose point of the Jacobian is zero is trivial. -/
theorem eq_one_of_classPoint_eq [Subsingleton S.left] [Nonempty S.left]
    {c : (X ⊗ S).left.LineClass} (h : IsDegreeClass c 0) (h₁ : IsDegreeClass 1 0)
    (hc : classPoint r c h = classPoint r 1 h₁) : c = 1 := by
  obtain ⟨M, hM, rfl⟩ := LineClass.mk_surjective c
  have h₂ := (homEquiv_classPoint r _ h).symm.trans
    ((congrArg (fun z ↦ (r.homEquiv z).1) hc).trans (homEquiv_classPoint r _ h₁))
  obtain ⟨p⟩ := (inferInstance : Nonempty S.left)
  obtain ⟨U, j, hj, hp, ⟨e⟩⟩ := (classOf_eq_classOf_iff x (surjective_app_snd_left x) ⟨M, hM⟩
    (Scheme.LineBundle.trivial _)).1 h₂ p
  have : IsIso j.left :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨hj, ⟨fun q ↦ Subsingleton.elim p q ▸ hp⟩⟩
  have : IsIso ((Over.forget _).map j) := this
  have : IsIso j := isIso_of_reflects_iso j (Over.forget _)
  have h₃ : along (X ◁ j) (LineClass.mk M hM) = 1 :=
    (LineClass.mk_eq_mk_iff.2 ⟨e⟩).trans (along_one _)
  have h₄ := congrArg (along (X ◁ inv j)) h₃
  rw [along_along, ← MonoidalCategory.whiskerLeft_comp, IsIso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, along_one] at h₄
  exact (LineClass.pullback_id _).symm.trans h₄

/-- **The points at which a family of lines is not trivial** form an open set. -/
theorem exists_opens_along_ne_one {c : (X ⊗ S).left.LineClass}
    (h : IsDegreeClass c 0) {s : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ S}
    (hs : along (X ◁ s) c ≠ 1) : ∃ W : S.left.Opens, (W : Set S.left).Nonempty ∧
      ∀ {Z : Over (Spec (CommRingCat.of k))} (t : Z ⟶ S), Nonempty Z.left →
        Set.range t.left ⊆ W → along (X ◁ t) c ≠ 1 := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨x⟩ := ComplementaryLemmas.Picard.nonempty_unit_hom (X := X)
  obtain ⟨J, r, -, -, -, -, hJ⟩ := C.exists_picardScheme x (d := 0)
  have : Smooth J.hom := SmoothOfRelativeDimension.smooth
    (n := (ClassicalLanglands.Picard.TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) _
  have h₁ (Z : Over (Spec (CommRingCat.of k))) : IsDegreeClass (1 : (X ⊗ Z).left.LineClass) 0 :=
    ⟨_, Scheme.Modules.isInvertible_unit _, rfl, hasFibreDegree_unit C⟩
  let o : 𝟙_ _ ⟶ J := classPoint r 1 (h₁ _)
  let q := o.left (IsLocalRing.closedPoint k)
  have hq : IsClosed {q} := (pointEquivClosedPoint J.hom ⟨o.left, Over.w o⟩).2
  have ho (Z : Over (Spec (CommRingCat.of k))) : classPoint r 1 (h₁ Z) = toUnit Z ≫ o := by
    rw [comp_classPoint]
    congr 1
    exact (along_one _).symm
  refine ⟨(classPoint r c h).left ⁻¹ᵁ ⟨{q}ᶜ, hq.isOpen_compl⟩,
    ⟨s.left (IsLocalRing.closedPoint k), fun hsq ↦ hs ?_⟩, fun {Z} t ⟨z⟩ ht hc ↦ ht ⟨z, rfl⟩ ?_⟩
  · have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have : Nonempty (𝟙_ (Over (Spec (CommRingCat.of k)))).left := ⟨IsLocalRing.closedPoint k⟩
    refine eq_one_of_classPoint_eq r (h.along s) (h₁ _) ((comp_classPoint r s c h).symm.trans ?_)
    exact Over.OverMorphism.ext (ext_of_apply_closedPoint_eq J.hom (Over.w _) (Over.w o) hsq)
  · have h₂ : t ≫ classPoint r c h = toUnit Z ≫ o := by
      rw [comp_classPoint, ← ho]
      congr 1
    have h₃ := congrArg (fun f : Z ⟶ J ↦ f.left z) h₂
    exact h₃.trans (congrArg o.left (Subsingleton.elim (α := PrimeSpectrum k) _ _))

/-- **Torsion**: on a curve of positive genus there is a class of degree zero whose `n`-th power is
not trivial. -/
theorem exists_isDegreeClass_zpow_ne_one [CharZero k] (hg : curveGenus X ≠ 0) {n : ℤ}
    (hn : n ≠ 0) : ∃ c : (X ⊗ 𝟙_ (Over (Spec (CommRingCat.of k)))).left.LineClass,
      IsDegreeClass c 0 ∧ c ^ n ≠ 1 := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  let _ := AlgebraicSet.functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  obtain ⟨e, -⟩ := LanglandsSpectral.RankOne.exists_divisorClassEquiv X.hom
  obtain ⟨b, m, hm, hb, hbn⟩ := CurveField.exists_nsmul_ne_zero hg (Int.natAbs_ne_zero.2 hn)
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff] at hb
  let φ := LineClass.pullback (fst X (𝟙_ (Over (Spec (CommRingCat.of k))))).left
  have hφ : Function.Injective φ := Function.LeftInverse.injective
    (g := along (ρ_ X).inv) fun z ↦ (along_along _ _ _).trans ?_
  have : ConnectedSpace (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (ConnectedSpace (Spec (CommRingCat.of k)))
  obtain ⟨L, hL, hc⟩ := LineClass.mk_surjective (φ a.toMul)
  obtain ⟨d, hd⟩ := ComplementaryLemmas.Picard.exists_hasFibreDegree ⟨L, hL⟩
  have h₁ : IsDegreeClass (φ a.toMul) d := ⟨L, hL, hc, hd⟩
  refine ⟨φ a.toMul, ?_, fun h ↦ hbn ?_⟩
  · have h₂ := h₁.zpow m
    rw [← map_zpow, zpow_natCast, show a.toMul ^ m = 1 from hb, map_one] at h₂
    have h₃ := HasFibreDegree.eq (Scheme.Modules.isInvertible_unit _) (IsLocalRing.closedPoint k)
      (h₂.hasFibreDegree (hL := Scheme.Modules.isInvertible_unit _) rfl) (hasFibreDegree_unit C)
    rwa [(mul_eq_zero.1 h₃).resolve_left (Nat.cast_ne_zero.2 hm)] at h₁
  · rw [← map_zpow, hφ.eq_iff' (map_one φ), ← pow_natAbs_eq_one] at h
    rw [← map_nsmul, show n.natAbs • a = 0 from h, map_zero]
  · rw [rightUnitor_inv_fst]
    exact LineClass.pullback_id z

end AlgebraicGeometry.Autoduality

end

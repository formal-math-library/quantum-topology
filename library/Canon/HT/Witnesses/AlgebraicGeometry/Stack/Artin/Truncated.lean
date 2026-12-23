import Canon.AlgebraicGeometry.Stack.Artin.Truncated
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RingHom.Smooth

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace HT.Witnesses.AlgebraicGeometry.Stack.Artin.Truncated

open _root_.AlgebraicGeometry

section Classifying

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- Composition in `G ⇉ S` is the product of generalized points of `G`. -/
lemma lift_mul_left {T : Over S} (a b : T ⟶ G) (h : a.left ≫ G.hom = b.left ≫ G.hom) :
    pullback.lift a.left b.left h ≫ μ[G].left = (a * b).left := rfl

/-- The same, for generalized points given as scheme maps over `t : T ⟶ S`. -/
lemma mul_left_eq {T : Scheme.{u}} (t : T ⟶ S) (a b : T ⟶ G.left) (ha : a ≫ G.hom = t)
    (hb : b ≫ G.hom = t) (h : a ≫ G.hom = b ≫ G.hom) :
    pullback.lift a b h ≫ μ[G].left =
      ((Over.homMk a ha : Over.mk t ⟶ G) * (Over.homMk b hb : Over.mk t ⟶ G)).left := rfl

/-- The unit of the group `G ⟶ G` of generalized points, on underlying schemes. -/
lemma one_left : (1 : G ⟶ G).left = G.hom ≫ η[G].left := rfl

/-- The presentation `G ⇉ S` of the classifying stack `BG = [S/G]` of a smooth group scheme. -/
noncomputable def classifying (hG : Smooth G.hom) : ArtinStack S where
  obj := S
  arr := G.left
  toBase := 𝟙 S
  src := G.hom
  tgt := G.hom
  unit := η[G].left
  inv := ι[G].left
  comp := μ[G].left
  src_toBase := rfl
  unit_src := Over.w η[G]
  unit_tgt := Over.w η[G]
  inv_src := Over.w ι[G]
  inv_tgt := Over.w ι[G]
  comp_src := (Over.w μ[G]).trans pullback.condition
  comp_tgt := Over.w μ[G]
  unit_comp := by
    exact congrArg CommaMorphism.left (one_mul (𝟙 G))
  comp_unit := by
    exact congrArg CommaMorphism.left (mul_one (𝟙 G))
  inv_comp := by
    exact (congrArg CommaMorphism.left (inv_mul_cancel (𝟙 G)) :)
  comp_inv := by
    exact (congrArg CommaMorphism.left (mul_inv_cancel (𝟙 G)) :)
  assoc := by
    let t : pullback (pullback.snd G.hom G.hom ≫ G.hom) G.hom ⟶ S := pullback.snd _ _ ≫ G.hom
    have hb : (pullback.fst _ _ ≫ pullback.snd G.hom G.hom) ≫ G.hom = t := by
      rw [Category.assoc]; exact pullback.condition
    have ha : (pullback.fst _ _ ≫ pullback.fst G.hom G.hom) ≫ G.hom = t := by
      rw [Category.assoc, pullback.condition (f := G.hom), ← Category.assoc]; exact hb
    let a : Over.mk t ⟶ G := Over.homMk _ ha
    let b : Over.mk t ⟶ G := Over.homMk _ hb
    let c : Over.mk t ⟶ G := Over.homMk (pullback.snd _ _) rfl
    have hP : pullback.fst (pullback.snd G.hom G.hom ≫ G.hom) G.hom =
        pullback.lift a.left b.left (ha.trans hb.symm) := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).symm
      · exact (pullback.lift_snd _ _ _).symm
    have hL : pullback.fst (pullback.snd G.hom G.hom ≫ G.hom) G.hom ≫ μ[G].left =
        (a * b).left := by
      rw [hP]; rfl
    simp only [hL]
    exact congrArg CommaMorphism.left (mul_assoc a b c)
  smooth_src := hG
  smooth_tgt := hG

end Classifying

section Gm

open LaurentPolynomial Polynomial

/-- The multiplicative group `𝔾ₘ = Spec ℤ[T, T⁻¹]` over `Spec ℤ`, with the group structure of
the Hopf algebra `ℤ[T, T⁻¹] = ℤ[ℤ]` (`T ↦ T ⊗ T`). -/
noncomputable abbrev gm : Over (Spec (CommRingCat.of ℤ)) :=
  (Spec (CommRingCat.of ℤ[T;T⁻¹])).asOver (Spec (CommRingCat.of ℤ))

/-- `ℤ[T, T⁻¹] = ℤ[X][X⁻¹]` is smooth over `ℤ`. -/
theorem algebraSmooth_laurent : Algebra.Smooth ℤ ℤ[T;T⁻¹] := by
  have : Algebra.Smooth ℤ ℤ[X] := {}
  have : Algebra.Smooth ℤ[X] ℤ[T;T⁻¹] := Algebra.Smooth.of_isLocalization_Away (X : ℤ[X])
  exact Algebra.Smooth.comp ℤ ℤ[X] ℤ[T;T⁻¹]

/-- `𝔾ₘ → Spec ℤ` is smooth. -/
theorem smooth_gm : Smooth gm.hom := by
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℤ ℤ[T;T⁻¹])))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  exact algebraSmooth_laurent

/-- The classifying stack `B𝔾ₘ = [Spec ℤ / 𝔾ₘ]`, presented by the groupoid `𝔾ₘ ⇉ Spec ℤ`. -/
noncomputable def bGm : ArtinStack (Spec (CommRingCat.of ℤ)) := classifying gm smooth_gm

end Gm

end HT.Witnesses.AlgebraicGeometry.Stack.Artin.Truncated

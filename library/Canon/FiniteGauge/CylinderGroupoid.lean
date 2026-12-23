/-
The groupoid of isomorphism classes of based bundles over the cylinder.
-/
import Canon.FiniteGauge.CylinderCut
import Canon.Lemmas.FiniteGauge.CylinderModel
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# The groupoid of based bundles over the cylinder

The isomorphism classes of based bundles over the cylinder are the arrows of a groupoid.  Two
classes are composed by gluing the cylinders along the middle circle: the composite of the class
of a lower piece with the class of an upper piece is the class of the bundle which restricts to
the two, the chosen point of the lower piece at its upper end and the chosen point of the upper
piece at its lower end being one point over the middle circle.  This operation has at most one
value, it is associative, and every class has a unit on each side and an inverse.  The objects of
the groupoid are the units, and an arrow from `u` to `v` is a class which has `u` as its unit at
the end `{0} × S¹` and `v` as its unit at the end `{1} × S¹`.

## Main definitions

* `FiniteGauge.cylinderGroupoid Γ`: the groupoid of based `Γ`-bundles over the cylinder.
-/

universe v

noncomputable section

namespace FiniteGauge

open CategoryTheory MulOpposite

variable {Γ : Type v} [Group Γ]

/-- The isomorphism classes of based bundles over the cylinder. -/
abbrev CylinderClasses (Γ : Type v) [Group Γ] :=
  Quotient (isIsomorphicSetoid (BasedBundle Γ cylinderPoints))

/-- The class `c` is glued from the classes `a` and `b`: some based bundle `Q` of class `c`, cut
along the middle circle `{1/2} × S¹` at a point `p` over its base point, has a piece of class `a`
on `[0, 1/2] × S¹` and a piece of class `b` on `[1/2, 1] × S¹`. -/
def IsCylinderGluing (a b c : CylinderClasses Γ) : Prop :=
  ∃ (Q : BasedBundle Γ cylinderPoints) (p : Q.bundle.TotalSpace)
    (hp : Q.bundle.proj p = cylinderMid),
    Quotient.mk _ (Q.cylinderFirst p hp) = a ∧ Quotient.mk _ (Q.cylinderSecond p hp) = b ∧
      Quotient.mk _ Q = c

/-- The classes of the models with the labels `⟨x₁, g₁⟩` and `⟨x₂, g₂⟩` are glued exactly when
`x₂ = g₁ x₁ g₁⁻¹`, to the class with the labels `⟨x₁, g₂ g₁⟩`. -/
theorem isCylinderGluing_cylinderClass_iff (R R' : PrincipalBundleB Γ Circle) (e : R.TotalSpace)
    (he : R.proj e = 1) (e' : R'.TotalSpace) (he' : R'.proj e' = 1) (g₁ g₂ : Γ)
    (c : CylinderClasses Γ) :
    IsCylinderGluing (cylinderClass R e he g₁) (cylinderClass R' e' he' g₂) c ↔
      circleLoopHolonomy R' e' he' = g₁ * circleLoopHolonomy R e he * g₁⁻¹ ∧
        c = cylinderClass R e he (g₂ * g₁) := by
  constructor
  · rintro ⟨Q, p, hp, ha, hb, rfl⟩
    obtain ⟨S, f, hf, g, a, hQ, h₁, h₂⟩ := exists_cylinderClass_cut Q p hp
    obtain ⟨hx, rfl⟩ := (cylinderClass_eq_iff S R f hf e he a g₁).mp (h₁.symm.trans ha)
    obtain ⟨hy, hg⟩ := (cylinderClass_eq_iff S R' _ _ e' he' _ g₂).mp (h₂.symm.trans hb)
    refine ⟨by rw [← hy, circleLoopHolonomy_op_inv_smul S f hf, hx], hQ.trans ?_⟩
    exact (cylinderClass_eq_iff S R f hf e he _ _).mpr ⟨hx, eq_mul_of_mul_inv_eq hg⟩
  · rintro ⟨hx, rfl⟩
    refine ⟨cylinderModel R e he (g₂ * g₁), cylinderModelMid R e he g₁, rfl,
      cylinderClass_cylinderFirst R e he (g₂ * g₁) g₁,
      (cylinderClass_cylinderSecond R e he (g₂ * g₁) g₁).trans ?_, rfl⟩
    exact (cylinderClass_eq_iff _ _ _ _ _ _ _ _).mpr
      ⟨(circleLoopHolonomy_op_inv_smul R e he g₁).trans hx.symm, mul_inv_cancel_right g₂ g₁⟩

namespace IsCylinderGluing

/-- Gluing has at most one value. -/
theorem unique {a b c c' : CylinderClasses Γ} (h : IsCylinderGluing a b c)
    (h' : IsCylinderGluing a b c') : c = c' := by
  obtain ⟨R, e, he, g, rfl⟩ := exists_eq_cylinderClass a
  obtain ⟨R', e', he', g', rfl⟩ := exists_eq_cylinderClass b
  rw [isCylinderGluing_cylinderClass_iff] at h h'
  exact h.2.trans h'.2.symm

/-- Two classes which share the unit between them are glued, and the glued class keeps the unit
at either of its ends. -/
theorem exists_of_unit {u a v b w : CylinderClasses Γ} (ha₀ : IsCylinderGluing u a a)
    (ha₁ : IsCylinderGluing a v a) (hb₀ : IsCylinderGluing v b b)
    (hb₁ : IsCylinderGluing b w b) :
    ∃ c, IsCylinderGluing a b c ∧ IsCylinderGluing u c c ∧ IsCylinderGluing c w c := by
  obtain ⟨Ru, eu, heu, gu, rfl⟩ := exists_eq_cylinderClass u
  obtain ⟨Ra, ea, hea, ga, rfl⟩ := exists_eq_cylinderClass a
  obtain ⟨Rv, ev, hev, gv, rfl⟩ := exists_eq_cylinderClass v
  obtain ⟨Rb, eb, heb, gb, rfl⟩ := exists_eq_cylinderClass b
  obtain ⟨Rw, ew, hew, gw, rfl⟩ := exists_eq_cylinderClass w
  simp only [isCylinderGluing_cylinderClass_iff, cylinderClass_eq_iff, true_and] at ha₀ ha₁ hb₀ hb₁
  obtain ⟨hu, hu', hu''⟩ := ha₀
  obtain ⟨hv, hv'⟩ := ha₁
  obtain ⟨hb, -, -⟩ := hb₀
  obtain ⟨hw, hw'⟩ := hb₁
  have hgv : gv = 1 := right_eq_mul.mp hv'
  have hgw : gw = 1 := right_eq_mul.mp hw'
  have hgu : gu = 1 := left_eq_mul.mp hu''
  subst hgu hgv hgw
  have hxb : circleLoopHolonomy Rb eb heb = ga * circleLoopHolonomy Ra ea hea * ga⁻¹ := by
    rw [hb, hv]; simp
  refine ⟨_, (isCylinderGluing_cylinderClass_iff ..).mpr ⟨hxb, rfl⟩,
    (isCylinderGluing_cylinderClass_iff ..).mpr ⟨hu, (cylinderClass_eq_iff ..).mpr
      ⟨hu', by rw [mul_one]⟩⟩,
    (isCylinderGluing_cylinderClass_iff ..).mpr ⟨?_, (cylinderClass_eq_iff ..).mpr
      ⟨rfl, by rw [one_mul]⟩⟩⟩
  rw [hw, hxb]; group

/-- Gluing is associative. -/
theorem assoc {a b c ab bc l r : CylinderClasses Γ} (hab : IsCylinderGluing a b ab)
    (hl : IsCylinderGluing ab c l) (hbc : IsCylinderGluing b c bc)
    (hr : IsCylinderGluing a bc r) : l = r := by
  obtain ⟨R, e, he, g, rfl⟩ := exists_eq_cylinderClass a
  obtain ⟨R', e', he', g', rfl⟩ := exists_eq_cylinderClass b
  obtain ⟨R'', e'', he'', g'', rfl⟩ := exists_eq_cylinderClass c
  rw [isCylinderGluing_cylinderClass_iff] at hab hbc
  obtain ⟨-, rfl⟩ := hab
  obtain ⟨-, rfl⟩ := hbc
  rw [isCylinderGluing_cylinderClass_iff] at hl hr
  rw [hl.2, hr.2, mul_assoc]

/-- A class with units `u` and `v` at its two ends has an inverse, with the units `v` and `u`. -/
theorem exists_inverse {u a v : CylinderClasses Γ} (hu : IsCylinderGluing u u u)
    (hv : IsCylinderGluing v v v) (ha₀ : IsCylinderGluing u a a)
    (ha₁ : IsCylinderGluing a v a) :
    ∃ i, IsCylinderGluing v i i ∧ IsCylinderGluing i u i ∧ IsCylinderGluing a i u ∧
      IsCylinderGluing i a v := by
  obtain ⟨Ru, eu, heu, gu, rfl⟩ := exists_eq_cylinderClass u
  obtain ⟨Ra, ea, hea, ga, rfl⟩ := exists_eq_cylinderClass a
  obtain ⟨Rv, ev, hev, gv, rfl⟩ := exists_eq_cylinderClass v
  simp only [isCylinderGluing_cylinderClass_iff, cylinderClass_eq_iff, true_and] at hu hv ha₀ ha₁
  have hgu : gu = 1 := left_eq_mul.mp hu.2
  have hgv : gv = 1 := left_eq_mul.mp hv.2
  subst hgu hgv
  refine ⟨cylinderClass Rv ev hev ga⁻¹, ?_, ?_, ?_, ?_⟩ <;>
  · simp only [isCylinderGluing_cylinderClass_iff, cylinderClass_eq_iff]
    simp [ha₁.1, ha₀.2.1, mul_assoc]

end IsCylinderGluing

/-- A unit: a class which is glued with itself to itself. -/
def CylinderUnit (Γ : Type v) [Group Γ] := {u : CylinderClasses Γ // IsCylinderGluing u u u}

namespace CylinderUnit

/-- An arrow from the unit `u` to the unit `v`: a class whose unit at the end `{0} × S¹` is `u`
and whose unit at the end `{1} × S¹` is `v`. -/
def Arrow (u v : CylinderUnit Γ) :=
  {a : CylinderClasses Γ // IsCylinderGluing u.1 a a ∧ IsCylinderGluing a v.1 a}

/-- The glued class of two arrows that follow each other. -/
def Arrow.glue {u v w : CylinderUnit Γ} (f : Arrow u v) (g : Arrow v w) : Arrow u w :=
  ⟨(IsCylinderGluing.exists_of_unit f.2.1 f.2.2 g.2.1 g.2.2).choose,
    (IsCylinderGluing.exists_of_unit f.2.1 f.2.2 g.2.1 g.2.2).choose_spec.2⟩

/-- The glued arrow is glued from the two arrows, the first on the half next to `{0} × S¹`. -/
theorem Arrow.glue_spec {u v w : CylinderUnit Γ} (f : Arrow u v) (g : Arrow v w) :
    IsCylinderGluing f.1 g.1 (f.glue g).1 :=
  (IsCylinderGluing.exists_of_unit f.2.1 f.2.2 g.2.1 g.2.2).choose_spec.1

/-- The inverse class of an arrow. -/
def Arrow.inverse {u v : CylinderUnit Γ} (f : Arrow u v) : Arrow v u :=
  ⟨(IsCylinderGluing.exists_inverse u.2 v.2 f.2.1 f.2.2).choose,
    (IsCylinderGluing.exists_inverse u.2 v.2 f.2.1 f.2.2).choose_spec.1,
    (IsCylinderGluing.exists_inverse u.2 v.2 f.2.1 f.2.2).choose_spec.2.1⟩

/-- An arrow and its inverse are glued to the units at the two ends of the arrow. -/
theorem Arrow.inverse_spec {u v : CylinderUnit Γ} (f : Arrow u v) :
    IsCylinderGluing f.1 f.inverse.1 u.1 ∧ IsCylinderGluing f.inverse.1 f.1 v.1 :=
  (IsCylinderGluing.exists_inverse u.2 v.2 f.2.1 f.2.2).choose_spec.2.2

/-- The units and the classes between them form a groupoid under gluing. -/
instance instGroupoid : Groupoid.{v + 1} (CylinderUnit Γ) where
  Hom u v := Arrow u v
  id u := ⟨u.1, u.2, u.2⟩
  comp f g := f.glue g
  inv f := f.inverse
  id_comp f := Subtype.ext ((Arrow.glue_spec _ f).unique f.2.1)
  comp_id f := Subtype.ext ((Arrow.glue_spec f _).unique f.2.2)
  assoc f g h := Subtype.ext ((Arrow.glue_spec f g).assoc (Arrow.glue_spec _ h)
    (Arrow.glue_spec g h) (Arrow.glue_spec f _))
  inv_comp f := Subtype.ext ((Arrow.glue_spec _ f).unique (Arrow.inverse_spec f).2)
  comp_inv f := Subtype.ext ((Arrow.glue_spec f _).unique (Arrow.inverse_spec f).1)

/-- The class of a based bundle over the cylinder which an arrow of the groupoid is. -/
def classOfHom {u v : CylinderUnit Γ} (f : u ⟶ v) : CylinderClasses Γ := f.1

end CylinderUnit

/-- The **groupoid of based bundles over the cylinder**.  Its arrows are the isomorphism classes
of based `Γ`-bundles over the cylinder `[0, 1] × S¹`, two classes being composable when they have
the same unit between them, and the composite is the class glued from the two along the middle
circle, chosen point to chosen point.  Its objects are the units.

See more: freed-quinn-finite-gauge-group p.16
See more: freed-quinn-finite-gauge-group p.17
Convention: objects are the unit classes; `f ≫ g` is the source's `f ∘ g`, with `f` on the half next to `{0} × S¹`, so `⟨x, g⟩` then `⟨g x g⁻¹, h⟩` is `⟨x, h g⟩`; `Γ` is any group with the discrete topology, finiteness not needed; bundles are topological. -/
def cylinderGroupoid (Γ : Type v) [Group Γ] : Grpd.{v + 1, v + 1} :=
  Grpd.of (CylinderUnit Γ)

end FiniteGauge

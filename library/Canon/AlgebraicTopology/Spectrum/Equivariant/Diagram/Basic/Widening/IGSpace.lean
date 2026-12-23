import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic

noncomputable section

namespace IGSpaceWidening

open CategoryTheory ContAction ContAction.Based

/-- The sign line: `ℝ` with the generator of `Multiplicative ℤ` acting by `x ↦ -x`. -/
def signLine : GInnerProductSpace.{0, 0} (Multiplicative ℤ) where
  carrier := ℝ
  act := zpowersHom _ (LinearIsometryEquiv.neg ℝ)
  continuous_act _ := continuous_of_discreteTopology

/-- The generator acts on the sign line by `-1`, so the action is not trivial. -/
theorem signLine_act_ofAdd_one :
    signLine.act (Multiplicative.ofAdd 1) (1 : ℝ) = (-1 : ℝ) := by
  change (zpowersHom _ (LinearIsometryEquiv.neg ℝ) (Multiplicative.ofAdd 1)) (1 : ℝ) = (-1 : ℝ)
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  rfl

/-- The sphere functor `V ↦ S^V` on `I_G^{σ}`, an `I_G`-space for the infinite cyclic group. -/
abbrev signSphere : IGSpace (Multiplicative ℤ) ({signLine} : Set _) :=
  GIsoCat.sphereFunctor _

/-- The object `σ` of `I_G^{σ}`. -/
def signObj : GIsoCat ({signLine} : Set (GInnerProductSpace.{0, 0} (Multiplicative ℤ))) :=
  ⟨signLine, rfl⟩

/-- `I_GT(X, X)` for the sphere `I_G`-space `X` over `Multiplicative ℤ`: the
conjugation action of the generator fixes the identity. -/
theorem smul_id_signSphere :
    Multiplicative.ofAdd (1 : ℤ) • 𝟙 signSphere = 𝟙 signSphere :=
  InducedCategory.Hom.ext (NatTrans.ext (funext fun V => Arrows.hom_ext fun x => by
    change act _ _ (act _ _ x) = x
    rw [← act_mul_apply, mul_inv_cancel, act_one_apply]))

/-- `SX = ⋁_V S^V` for the sphere `I_G`-space over `Multiplicative ℤ`, a based `G`-space. -/
def signSphereWedge : Based (Multiplicative ℤ) := signSphere.underlyingSpace

/-- In `SX` the generator acts summandwise: `g [V, x] = [V, g x]` on `S^V`. -/
theorem signSphereWedge_act (i : ComplementaryLemmas.SkIsoCat ({signLine} : Set _))
    (x : (signSphere.obj i.obj).obj.right.obj.V) :
    act signSphereWedge (Multiplicative.ofAdd 1) (Quot.mk _ (Sum.inr ⟨i, x⟩)) =
      (Quot.mk _ (Sum.inr ⟨i, act _ (Multiplicative.ofAdd 1) x⟩) :
        Quot fun p q : signSphere.WedgeSum =>
          signSphere.IsWedgeBase p ∧ signSphere.IsWedgeBase q) :=
  rfl

/-- The infinite cyclic group is not compact, so it is not a compact Lie group: the source's
standing assumption fails of it. -/
theorem not_compactSpace : ¬ CompactSpace (Multiplicative ℤ) := by
  intro h
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  exact not_finite (Multiplicative ℤ)

end IGSpaceWidening

import Canon.Lemmas.ClassicalLanglands.SixOperations.KashiwaraUnitIso

/-!
# Weyl operators on a stalk from derivations dual to the presenting sections

Commuting sections `D` of the left ring with `[D_i, a_j] = δ_ij` act with the presenting sections
`a` on the stalks of a bimodule by operators of the Weyl algebra, rational as soon as the ring
contains the rationals.

## Main results

* `SheafRightQuotient.exists_isKashiwaraAt_D`, `SheafRightQuotient.exists_isKashiwaraAt`.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace ClassicalLanglands.SixOperations.SheafRightQuotient

open RightQuotient
open DerivedTensor (ringStalk)

variable {X : TopCat.{u}} {R R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {U : Opens X}
  {d : ℕ} (T : RelativeBimodule (𝟙 X) R.obj R'.obj) {e : T.carrier.obj (op U)}
  {a : Fin d → R.obj.obj (op U)} {x : X} (hx : x ∈ U)

/-- Sections killing `e` kill its germ. -/
theorem IsPresentedBy.leftSMul_rightGerm {T : RelativeBimodule (𝟙 X) R.obj R'.obj}
    {e : T.carrier.obj (op U)} (hT : IsPresentedBy T e a) (l : Fin d) :
    T.leftSMul hx (a l) (T.rightGerm U x hx e) = 0 := by
  refine (T.leftSMulHom_germ hx (a l) le_rfl hx e).trans ?_
  have h : resRing R (le_refl U) (a l) = a l :=
    ConcreteCategory.congr_hom (R.obj.map_id (op U)) (a l)
  rw [h, hT.killed l, map_zero]

/-- **The hypothesis of Kashiwara's unit from derivations.** Sections `D` dual to the `a` give
the Weyl operators, when the `a` are locally nilpotent on the stalk and their common kernel is
free of rank one on the germ of `e`. -/
theorem exists_isKashiwaraAt_D (hT : IsPresentedBy T e a) (ι : ℚ →+* R.obj.obj (op U))
    (D : Fin d → R.obj.obj (op U)) (hc : ∀ i j, Commute (a i) (a j))
    (hD : ∀ i j, Commute (D i) (D j))
    (hDa : ∀ i j, D i * a j - a j * D i = if i = j then 1 else 0)
    (htorsion : ∀ (t : T.RightStalk x) l, ∃ p : ℕ, T.leftSMul hx (a l ^ p) t = 0)
    (hspans : ∀ t, (∀ l, T.leftSMul hx (a l) t = 0) →
      ∃ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x), MulOpposite.op c • T.rightGerm U x hx e = t)
    (hfree : ∀ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x),
      MulOpposite.op c • T.rightGerm U x hx e = 0 → c = 0) :
    ∃ (_ : Module ℚ (T.RightStalk x)) (W : WeylAction ℚ d (T.RightStalk x)),
      IsKashiwaraAt T e a hx W ∧ ∀ l t, W.D l t = T.leftSMul hx (D l) t := by
  let : Module ℚ (T.RightStalk x) := Module.compHom _ ((T.leftSMul hx).comp ι)
  let φ : R.obj.obj (op U) →+* Module.End ℚ (T.RightStalk x) :=
    { toFun := fun r => (T.leftSMul hx r).toAddMonoidHom.toRatLinearMap
      map_one' := LinearMap.ext (LinearMap.congr_fun (map_one (T.leftSMul hx)) :)
      map_mul' := fun r r' => LinearMap.ext (LinearMap.congr_fun (map_mul (T.leftSMul hx) r r') :)
      map_zero' := LinearMap.ext (LinearMap.congr_fun (map_zero (T.leftSMul hx)) :)
      map_add' := fun r r' => LinearMap.ext (LinearMap.congr_fun (map_add (T.leftSMul hx) r r') :) }
  let W : WeylAction ℚ d (T.RightStalk x) :=
    { X := fun l => φ (a l)
      D := fun l => φ (D l)
      commute_X := fun i j => (hc i j).map φ
      commute_D := fun i j => (hD i j).map φ
      commutator := fun i j => by
        rw [← map_mul, ← map_mul, ← map_sub, hDa i j]
        split
        · exact map_one φ
        · exact map_zero φ }
  refine ⟨_, W, ⟨fun _ _ => rfl, fun l c t => (T.leftSMul hx (D l)).map_smul c t, fun t l => ?_,
    hT.leftSMul_rightGerm hx, hspans, hfree⟩, fun _ _ => rfl⟩
  obtain ⟨p, hp⟩ := htorsion t l
  exact ⟨p, (LinearMap.congr_fun (map_pow φ (a l) p) t).symm.trans hp⟩

/-- The Weyl operators of `exists_isKashiwaraAt_D`, without their derivations. -/
theorem exists_isKashiwaraAt (hT : IsPresentedBy T e a) (ι : ℚ →+* R.obj.obj (op U))
    (D : Fin d → R.obj.obj (op U)) (hc : ∀ i j, Commute (a i) (a j))
    (hD : ∀ i j, Commute (D i) (D j))
    (hDa : ∀ i j, D i * a j - a j * D i = if i = j then 1 else 0)
    (htorsion : ∀ (t : T.RightStalk x) l, ∃ p : ℕ, T.leftSMul hx (a l ^ p) t = 0)
    (hspans : ∀ t, (∀ l, T.leftSMul hx (a l) t = 0) →
      ∃ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x), MulOpposite.op c • T.rightGerm U x hx e = t)
    (hfree : ∀ c : ringStalk R'.obj ((𝟙 X : X ⟶ X) x),
      MulOpposite.op c • T.rightGerm U x hx e = 0 → c = 0) :
    ∃ (_ : Module ℚ (T.RightStalk x)) (W : WeylAction ℚ d (T.RightStalk x)),
      IsKashiwaraAt T e a hx W :=
  let ⟨i, W, hW, _⟩ :=
    exists_isKashiwaraAt_D T hx hT ι D hc hD hDa htorsion hspans hfree
  ⟨i, W, hW⟩

end ClassicalLanglands.SixOperations.SheafRightQuotient

end

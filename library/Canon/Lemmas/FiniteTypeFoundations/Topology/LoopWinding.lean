/-
The homology classes of loops and their winding numbers under a map to the circle.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.SingularHomology.TubeCoreComplement

/-!
# Homology classes of loops and winding numbers

A loop followed by a map to the circle has a winding number, which is read on the first homology
class of the loop.

## Main results

* `FiniteTypeFoundations.loopClassInt_conj`: a loop moved along a path keeps its class.
* `FiniteTypeFoundations.loopClassInt_circleLoop`: the class of the loop run `k` times.
* `FiniteTypeFoundations.mul_eq_zero_of_smul_loopClassInt_eq_zero`: a loop of winding number `k`
  whose class is killed by `j` has `j * k = 0`.
* `FiniteTypeFoundations.loopClassInt_eq_zero_of_simplyConnected`: a loop coming from a simply
  connected space has class zero.
-/

open CategoryTheory AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}

/-- The class of a loop in the first integral homology. -/
abbrev loopClassInt (γ : Path x x) : firstHomology X :=
  Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))

/-- A map with a left inverse has one on the first homology. -/
theorem firstHomologyMap_leftInverse {u : C(X, Y)} {v : C(Y, X)} (h : ∀ x, v (u x) = x)
    (a : firstHomology X) : firstHomologyMap v (firstHomologyMap u a) = a := by
  have e : TopCat.ofHom u ≫ TopCat.ofHom v = 𝟙 (TopCat.of X) :=
    TopCat.hom_ext (ContinuousMap.ext h)
  have := congrArg (fun φ => ((singularHomologyB ℤ 1).map φ).hom a) e
  simp only [Functor.map_comp, CategoryTheory.Functor.map_id] at this
  exact this

/-- The class of a loop is natural. -/
theorem firstHomologyMap_loopClassInt (φ : C(X, Y)) (γ : Path x x) :
    firstHomologyMap φ (loopClassInt γ) = loopClassInt (γ.map φ.continuous) :=
  TubeCores.map_loopClass φ x _

/-- A loop moved along a path keeps its class. -/
theorem loopClassInt_conj (p : Path x y) (β : Path y y) :
    loopClassInt ((p.trans β).trans p.symm) = loopClassInt β := by
  refine Eq.trans ?_ (TubeCores.loopClass_transport p.symm
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β)))
  unfold loopClassInt
  congr 2
  exact FundamentalGroup.mk_trans_trans_symm p β

/-- The class of a loop homotopic to one loop followed by another is the sum of their classes. -/
theorem loopClassInt_eq_add {p q r : Path x x}
    (h : Path.Homotopic.Quotient.mk p =
      (Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk r)) :
    loopClassInt p = loopClassInt q + loopClassInt r := by
  have hmul : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk r) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) :=
    congrArg FundamentalGroup.fromPath h
  unfold loopClassInt
  rw [hmul, ofMul_mul, map_add, add_comm]
  rfl

/-- The class of the loop run `k` times round the circle is `k` times that of the loop run once. -/
theorem loopClassInt_circleLoop (a : ℝ) (k : ℤ) :
    loopClassInt (Circle.loop a k) = k • loopClassInt (Circle.loop a 1) := by
  have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop a k)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop a 1)) ^ k := by
    apply (Circle.fundamentalGroupEquiv (Circle.exp a)).injective
    rw [map_zpow, Circle.fundamentalGroupEquiv_loop, Circle.fundamentalGroupEquiv_loop,
      ← ofAdd_zsmul, smul_eq_mul, mul_one]
  unfold loopClassInt
  rw [h, ofMul_zpow, map_zsmul]
  rfl

/-- A loop which a map to the circle winds `k` times, and whose class is killed by `j`, has
`j * k = 0`. -/
theorem mul_eq_zero_of_smul_loopClassInt_eq_zero (φ : C(X, Circle)) (γ : Path x x) {a : ℝ}
    {k j : ℤ} (hx : φ x = Circle.exp a) (h : ∀ t, φ (γ t) = Circle.loop a k t)
    (hj : j • loopClassInt γ = 0) : j * k = 0 := by
  have h' : (γ.map φ.continuous).cast hx.symm hx.symm = Circle.loop a k := Path.ext (funext h)
  have h1 : j • loopClassInt ((γ.map φ.continuous).cast hx.symm hx.symm) = 0 := by
    have e : ∀ {z : Circle} (hz : φ x = z),
        loopClassInt ((γ.map φ.continuous).cast hz.symm hz.symm) =
          loopClassInt (γ.map φ.continuous) := by
      rintro z rfl
      rfl
    rw [e hx, ← firstHomologyMap_loopClassInt, ← map_zsmul, hj, map_zero]
  rw [h', loopClassInt_circleLoop, smul_smul, ← loopClassInt_circleLoop] at h1
  have : PathConnectedSpace Circle := inferInstance
  have h2 := (Hurewicz.loopClass_eq_zero_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv _ _).1 h1
  have h3 := Abelianization.commutator_subset_ker
    (Circle.fundamentalGroupEquiv (Circle.exp a)).toMonoidHom h2
  rw [MonoidHom.mem_ker, MulEquiv.coe_toMonoidHom, Circle.fundamentalGroupEquiv_loop] at h3
  exact congrArg Multiplicative.toAdd h3

/-- A loop which comes from a simply connected space has class zero. -/
theorem loopClassInt_eq_zero_of_simplyConnected [SimplyConnectedSpace Y] (φ : C(Y, X)) {y₀ : Y}
    (γ : Path x x) (hx : φ y₀ = x) (δ : Path y₀ y₀) (h : ∀ t, φ (δ t) = γ t) :
    loopClassInt γ = 0 := by
  subst hx
  rw [show γ = δ.map φ.continuous from Path.ext (funext fun t => (h t).symm),
    ← firstHomologyMap_loopClassInt]
  have : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) = 1 := Subsingleton.elim _ _
  unfold loopClassInt
  rw [this, ofMul_one, map_zero]
  exact map_zero _

end FiniteTypeFoundations

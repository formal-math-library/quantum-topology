/-
The graded bimodule of a resolution of a tangle diagram and the maps of its saddles.
-/
import Canon.GradedModule.GradedBimoduleCat
import Canon.Khovanov.ArcAlgebra.Algebra

/-!
# The bimodules of flat tangles

A resolution `s` of a tangle diagram with `2 n` bottom and `2 m` top end points gives the graded
`Hᵐ`-`Hⁿ`-bimodule `F(D(s)) = ⊕ F(W(c) D(s) a){n}`.  A saddle at a crossing gives a map of
bimodules of degree one.

## Main definitions

* `KhovanovArc.resolutionBimodule D s`: the bimodule `F(D(s))`.
* `KhovanovArc.saddleHom`: the saddle as a morphism of shifted bimodules.
-/

open TangleB MulOpposite RightGradedModuleCat

namespace KhovanovArc

variable {m n : ℕ}

/-- The two actions on coordinate vectors of `F(D(s))` commute. -/
theorem smulCommClass_mul (D : PD (2 * n) (2 * m)) (s : D.State) (x : ArcAlgebra m)
    (y : (ArcAlgebra n)ᵐᵒᵖ) (v : Generator D s → ℤ) :
    leftMul D s x (rightMul D s v y.unop) = rightMul D s (leftMul D s x v) y.unop :=
  leftMul_rightMul D s x v y.unop

/-- The left action of `Hᵐ` on coordinate vectors. -/
abbrev leftModule (D : PD (2 * n) (2 * m)) (s : D.State) :
    Module (ArcAlgebra m) (Generator D s → ℤ) where
  smul x v := leftMul D s x v
  one_smul v := leftMul_unitVector D s v
  mul_smul x y v := (leftMul_leftMul D s x y v).symm
  smul_zero x := map_zero (leftMul D s x)
  smul_add x := map_add (leftMul D s x)
  add_smul x y v := LinearMap.map_add₂ (leftMul D s) x y v
  zero_smul v := LinearMap.map_zero₂ (leftMul D s) v

/-- The right action of `Hⁿ` on coordinate vectors. -/
abbrev rightModule (D : PD (2 * n) (2 * m)) (s : D.State) :
    Module (ArcAlgebra n)ᵐᵒᵖ (Generator D s → ℤ) where
  smul y v := rightMul D s v y.unop
  one_smul v := rightMul_unitVector D s v
  mul_smul x y v := (rightMul_rightMul D s v y.unop x.unop).symm
  smul_zero y := LinearMap.map_zero₂ (rightMul D s) y.unop
  smul_add y v w := LinearMap.map_add₂ (rightMul D s) v w y.unop
  add_smul x y v := map_add (rightMul D s v) x.unop y.unop
  zero_smul v := map_zero (rightMul D s v)

/-- An integer acts on coordinate vectors through the left action as it does itself. -/
theorem leftMul_algebraMap (D : PD (2 * n) (2 * m)) (s : D.State) (r : ℤ) (v : Generator D s → ℤ) :
    leftMul D s (algebraMap ℤ (ArcAlgebra m) r) v = r • v := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact ((congrArg (fun f => f v) (map_zsmul (leftMul D s) r (unitVector m))).trans
    (congrArg (r • ·) (leftMul_unitVector D s v)))

/-- An integer acts on coordinate vectors through the right action as it does itself. -/
theorem rightMul_algebraMap (D : PD (2 * n) (2 * m)) (s : D.State) (r : ℤ)
    (v : Generator D s → ℤ) : rightMul D s v (algebraMap ℤ (ArcAlgebra n) r) = r • v := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (map_zsmul (rightMul D s v) r (unitVector n)).trans
    (congrArg (r • ·) (rightMul_unitVector D s v))

/-- The graded `Hᵐ`-`Hⁿ`-bimodule `F(D(s))` of the flat tangle that is the resolution `s` of the
code `D`: the sum over the matchings `a` below and `c` above of `F(W(c) D(s) a){n}`, with the
actions that contract matchings at the top and at the bottom line.

See more: khovanov-functor-valued-tangles p.21
Convention: a flat tangle is a resolution of a code; `2 n` is the number of bottom end points, and the degree of a labelling is the number of circles with `X` minus the number with `1`, plus `n`. -/
def resolutionBimodule (D : PD (2 * n) (2 * m)) (s : D.State) :
    GradedBimodule (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ where
  carrier := Generator D s → ℤ
  isLeftModule := leftModule D s
  isRightModule := rightModule D s
  smulComm :=
    letI := leftModule D s
    letI := rightModule D s
    ⟨smulCommClass_mul D s⟩
  central r v := (leftMul_algebraMap D s r v).trans (rightMul_algebraMap D s r v).symm
  deg z := (supportedIn Generator.degree z).toAddSubgroup
  isInternal := isInternal_supportedIn _
  smul_mem ha hp := bilinearOfCoeff_mem
    (κ := leftCoeff D s) (fun _ _ _ h => degree_of_leftCoeff_ne_zero D s h) ha hp
  op_smul_mem hb hp := bilinearOfCoeff_mem
    (κ := rightCoeff D s) (fun _ _ _ h => degree_of_rightCoeff_ne_zero D s h) hp hb
  algebraMap_smul_mem r _ p hp :=
    (congrArg (· ∈ _) (leftMul_algebraMap D s r p)).mpr (zsmul_mem hp r)

/-- The saddle at the crossing `k` as a morphism `F(D(s)){a} ⟶ F(D(t)){b}` of graded bimodules,
where `t` is `s` with `k` changed from the 0-resolution to the 1-resolution and `a = b + 1`. -/
def saddleHom (D : PD (2 * n) (2 * m)) {s t : D.State} (k : D.Crossing) (hs : s k = false)
    (ht : t = Function.update s k true) {a b : ℤ} (hab : a = b + 1) :
    (resolutionBimodule D s).shift a ⟶ (resolutionBimodule D t).shift b :=
  ⟨(saddleMap D s t k).toAddMonoidHom,
    fun x v => by subst ht; exact saddleMap_leftMul D s hs x v,
    fun y v => by subst ht; exact saddleMap_rightMul D s hs v y.unop,
    fun z v hv w hw => by
      subst ht hab
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      rw [degree_of_saddleCoeff_ne_zero D s hs (right_ne_zero_of_mul hu),
        hv u (left_ne_zero_of_mul hu), sub_add_eq_sub_sub, sub_add_cancel]⟩

end KhovanovArc

import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.ChartData
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.CocycleTwist

/-!
# The twisting sheaves of projective chart data

For projective chart data and a natural number `m`, the sheaf `𝒪(m)` is the module of families of
functions `f j` on the charts that change by the `m`-th powers of the ratios, and `𝒪(-m)` the one
of families that change by the powers of their inverses. They are quasi-coherent, and on the chart
`j` free of rank one on a generator.

## Main definitions and results

* `AlgebraicGeometry.ProjectiveChartData.twist`: the sheaf `𝒪(m)`.
* `AlgebraicGeometry.ProjectiveChartData.bijective_smul_twistGenerator`: it is free on a chart.
* `AlgebraicGeometry.ProjectiveChartData.res_twistGenerator`: the change of generators.
* `AlgebraicGeometry.ProjectiveChartData.negTwistCocycle`: the transition functions of `𝒪(-m)`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ProjectiveChartData

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} {t : Y ⟶ Spec (.of A)}
  (D : ProjectiveChartData t) (m : ℕ)

/-- Ratios multiply on any open inside the two charts. -/
theorem ratio_mul_res {W : Y.Opens} {j k : D.index} (hj : W ≤ D.chart j) (hk : W ≤ D.chart k)
    (l : D.index) :
    Y.presheaf.map (homOfLE hj).op (D.ratio j k) * Y.presheaf.map (homOfLE hk).op (D.ratio k l) =
      Y.presheaf.map (homOfLE hj).op (D.ratio j l) := by
  have h := congrArg (Y.presheaf.map (homOfLE (le_inf hj hk)).op) (D.ratio_mul j k l)
  simpa only [map_mul, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    homOfLE_comp] using h

/-- The transition functions of `𝒪(m)`: the powers of the ratios. -/
def twistCocycle : TransitionCocycle D.chart where
  g j k := Y.presheaf.map (homOfLE inf_le_left).op (D.ratio j k ^ m)
  self j := by rw [D.ratio_self, one_pow, map_one]
  mul j k l := by
    simp only [map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    rw [← mul_pow, ← D.ratio_mul_res (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right) l]

/-- The transition functions of `𝒪(-m)`: the powers of the inverse ratios. -/
def negTwistCocycle : TransitionCocycle D.chart where
  g j k := Y.presheaf.map (homOfLE inf_le_right).op (D.ratio k j ^ m)
  self j := by rw [D.ratio_self, one_pow, map_one]
  mul j k l := by
    simp only [map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    rw [← mul_pow, mul_comm, D.ratio_mul_res inf_le_right (inf_le_left.trans inf_le_right) j]

/-- The twisting sheaf `𝒪(m)`. -/
abbrev twist : Y.Modules :=
  (D.twistCocycle m).module

/-- The twisting sheaf `𝒪(-m)`. -/
abbrev negTwist : Y.Modules :=
  (D.negTwistCocycle m).module

/-- The generator of `𝒪(m)` on the chart `j`. -/
def twistGenerator (j : D.index) : Γ(D.twist m, D.chart j) :=
  (D.twistCocycle m).generator j

/-- On a chart, `𝒪(m)` is free on the generator. -/
theorem bijective_smul_twistGenerator {W : Y.Opens} {j : D.index} (hW : W ≤ D.chart j) :
    Function.Bijective fun r : Γ(Y, W) ↦ r • (D.twist m).res hW (D.twistGenerator m j) :=
  (D.twistCocycle m).bijective_smul_generator hW

/-- The generators change by the powers of the ratios. -/
theorem res_twistGenerator {W : Y.Opens} {j l : D.index} (hj : W ≤ D.chart j)
    (hl : W ≤ D.chart l) :
    (D.twist m).res hl (D.twistGenerator m l) =
      Y.presheaf.map (homOfLE hj).op (D.ratio j l ^ m) •
        (D.twist m).res hj (D.twistGenerator m j) := by
  rw [twistGenerator, twistGenerator, (D.twistCocycle m).res_generator hj hl]
  congr 1
  simp only [twistCocycle, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    homOfLE_comp]

instance isQuasicoherent_twist [Y.IsSeparated] : (D.twist m).IsQuasicoherent :=
  (D.twistCocycle m).isQuasicoherent_module D.isAffineOpen_chart

instance isQuasicoherent_negTwist [Y.IsSeparated] : (D.negTwist m).IsQuasicoherent :=
  (D.negTwistCocycle m).isQuasicoherent_module D.isAffineOpen_chart

end ProjectiveChartData

end AlgebraicGeometry

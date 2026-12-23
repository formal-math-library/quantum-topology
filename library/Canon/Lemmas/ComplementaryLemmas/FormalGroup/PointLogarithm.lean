/-
The logarithm of a formal group law on nilpotent elements.
-/
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.NilpotentValues
import Canon.Lemmas.ComplementaryLemmas.Landweber.Logarithm

/-!
# The logarithm on nilpotent elements

A power series without constant term acts on the nilpotent elements of algebras.  The action is
bijective if the linear term is invertible.  The action of a logarithm of a formal group law turns
its operation into addition.

## Main definitions and results

* `ComplementaryLemmas.NilpotentValues.pointMap`: the action.
* `ComplementaryLemmas.NilpotentValues.bijective_pointMap`: the action is bijective.
* `ComplementaryLemmas.NilpotentValues.pointMap_evalNilpotent`: the action of a logarithm.
-/

open MvPowerSeries

noncomputable section

namespace ComplementaryLemmas.NilpotentValues

variable {R B C : Type*} [CommRing R] [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]

/-- The value of a power series in one variable at a nilpotent element. -/
def seriesValue (x : {b : B // IsNilpotent b}) : PowerSeries R →ₐ[R] B :=
  value fun _ : Unit => x.2

/-- The value of the variable. -/
theorem seriesValue_X (x : {b : B // IsNilpotent b}) :
    seriesValue x (PowerSeries.X : PowerSeries R) = x.1 :=
  value_X _ ()

/-- The value of a power series without constant term at a nilpotent element. -/
def pointMap (f : PowerSeries R) (hf : f.constantCoeff = 0) (x : {b : B // IsNilpotent b}) :
    {b : B // IsNilpotent b} :=
  ⟨seriesValue x f, by
    obtain ⟨g, rfl⟩ := PowerSeries.X_dvd_iff.2 hf
    rw [map_mul, seriesValue_X]
    exact (Commute.all _ _).isNilpotent_mul_right x.2⟩

/-- Homomorphisms of algebras commute with values. -/
theorem map_pointMap (f : PowerSeries R) (hf : f.constantCoeff = 0) (φ : B →ₐ[R] C)
    (x : {b : B // IsNilpotent b}) :
    φ (pointMap f hf x).1 = (pointMap f hf ⟨φ x.1, x.2.map φ⟩).1 :=
  map_value _ φ f

/-- The value of a substitution. -/
theorem pointMap_subst {f g : PowerSeries R} (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0)
    (h : (f.subst g : PowerSeries R).constantCoeff = 0) (x : {b : B // IsNilpotent b}) :
    pointMap (f.subst g : PowerSeries R) h x = pointMap f hf (pointMap g hg x) :=
  Subtype.ext (value_subst _ (PowerSeries.HasSubst.of_constantCoeff_zero' hg).const
    (fun _ => (pointMap g hg x).2) f)

/-- A power series with invertible linear term gives a bijection on nilpotent elements. -/
theorem bijective_pointMap (f : PowerSeries R) (hf : f.constantCoeff = 0)
    (hu : IsUnit (PowerSeries.coeff 1 f)) :
    Function.Bijective (pointMap f hf : {b : B // IsNilpotent b} → {b : B // IsNilpotent b}) := by
  have hg := PowerSeries.constantCoeff_substInvOfIsUnit f hu
  have key {p q : PowerSeries R} (hp : p.constantCoeff = 0) (hq : q.constantCoeff = 0)
      (h : p.subst q = (PowerSeries.X : PowerSeries R)) (x : {b : B // IsNilpotent b}) :
      pointMap p hp (pointMap q hq x) = x :=
    (pointMap_subst hp hq (h ▸ PowerSeries.constantCoeff_X) x).symm.trans
      (Subtype.ext ((congrArg (seriesValue x) h).trans (seriesValue_X x)))
  exact Function.bijective_iff_has_inverse.2 ⟨pointMap _ hg,
    key hg hf (PowerSeries.subst_substInvOfIsUnit_left f hf hu),
    key hf hg (PowerSeries.subst_substInvOfIsUnit_right f hf hu)⟩

/-- **The logarithm.**  The values of a logarithm of a formal group law turn its operation into
addition. -/
theorem pointMap_evalNilpotent {F : FormalGroup R} {f : PowerSeries R}
    (h : FormalGroup.IsLogarithm F f) (x y z : {b : B // IsNilpotent b})
    (hz : z.1 = F.evalNilpotent x.1 y.1) :
    (pointMap f h.1 z).1 = (pointMap f h.1 x).1 + (pointMap f h.1 y).1 := by
  have hb (i) : IsNilpotent (![x.1, y.1] i) := match i with
    | 0 => x.2
    | 1 => y.2
  have hz' : value hb F.toPowerSeries = z.1 := (evalNilpotent_eq_value F hb).symm.trans hz.symm
  have key {a : MvPowerSeries (Fin 2) R} (ha : constantCoeff a = 0) (w : {b : B // IsNilpotent b})
      (hw : value hb a = w.1) : value hb (f.subst a) = (pointMap f h.1 w).1 :=
    (value_subst hb (PowerSeries.HasSubst.of_constantCoeff_zero ha).const (fun _ => hw ▸ w.2)
      f).trans (value_congr _ (fun _ => hw) _ f)
  have h₁ := congrArg (value hb) h.2.2
  rwa [map_add, key F.zero_constantCoeff z hz', key (constantCoeff_X 0) x (value_X hb 0),
    key (constantCoeff_X 1) y (value_X hb 1)] at h₁

end ComplementaryLemmas.NilpotentValues

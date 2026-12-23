/-
The equation of holomorphic curves in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Stable.Contact

/-!
# The equation of holomorphic curves

A map of a surface to the symplectisation of a contact manifold is a holomorphic curve where its
differential is complex linear for the almost complex structure of the symplectisation.

## Main results

* `EmbeddedContact.complexStructure_apply_apply`: the square of the structure is minus one.
* `EmbeddedContact.complexStructure_curveDeriv`: the differential is complex linear.
-/

open FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  (hS : IsStableStructure α (Manifold.extDeriv (𝓡 3) α) (reebVector α) J)

omit [IsManifold (𝓡 3) ∞ M] in
theorem contactCovector_apply (x : M) (v : Space) :
    contactCovector α x v = α x (fun _ => v) :=
  congrArg (α x) (funext fun i => by
    rw [Subsingleton.elim i 0]
    exact Function.update_self ..)

include hS

/-- The almost complex structure of the symplectisation has square minus one. -/
theorem complexStructure_apply_apply (x : M) (v : ℝ × Space) :
    complexStructure α J x (complexStructure α J x v) = -v := by
  obtain ⟨a, v⟩ := v
  let L : Space →L[ℝ] Space := J x
  have h1 : contactCovector α x (reebVector α x) = 1 :=
    (contactCovector_apply x _).trans (hS.form_field x)
  have h2 (v : Space) : contactCovector α x (L v) = 0 :=
    (contactCovector_apply x _).trans (hS.form_complex x v)
  have h3 : L (reebVector α x) = 0 := hS.complex_field x
  have h4 : L (L (v - contactCovector α x v • reebVector α x)) =
      -(v - contactCovector α x v • reebVector α x) :=
    hS.complex_complex x _ ((contactCovector_apply x _).symm.trans (by
      rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]))
  rw [map_sub, map_smul, h3, smul_zero, sub_zero] at h4
  refine Prod.ext ?_ ?_
  · change -(contactCovector α x (a • reebVector α x + L v)) = -a
    rw [map_add, map_smul, h1, h2, smul_eq_mul, mul_one, add_zero]
  · change (-(contactCovector α x v)) • reebVector α x + L (a • reebVector α x + L v) = -v
    rw [map_add, map_smul, h3, smul_zero, zero_add, h4, neg_sub, neg_smul]
    abel

/-- The equation of a holomorphic map of a surface. -/
theorem complexStructure_curveDeriv {u : Parametrisation M} {z : u.Domain}
    (hz : u.IsHolomorphicAt α J z) (h : ℂ) :
    complexStructure α J (u.map z).2 (curveDeriv u z h) = curveDeriv u z (Complex.I * h) := by
  set x := (u.map z).2
  let L : Space →L[ℝ] Space := J x
  let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α x
  have hη (v w : Space) : η.toContinuousLinearMap ![0, w] 0 v = η ![v, w] :=
    congrArg η (funext fun i => by fin_cases i <;> rfl)
  have h1 : contactCovector α x (reebVector α x) = 1 :=
    (contactCovector_apply x _).trans (hS.form_field x)
  have h2 (v : Space) : contactCovector α x (L v) = 0 :=
    (contactCovector_apply x _).trans (hS.form_complex x v)
  have h3 : -u.heightDeriv z h = -contactCovector α x (u.projDeriv z (Complex.I * h)) := by
    rw [contactCovector_apply, ← (hz (Complex.I * h)).1, ← mul_assoc, Complex.I_mul_I, neg_one_mul,
      map_neg]
  set q : Space := u.projDeriv z (Complex.I * h) - L (u.projDeriv z h)
  have h4 (w : Space) : η ![q, w] = 0 := (hz h).2 w
  have h5 : contactCovector α x q = u.heightDeriv z h := by
    rw [map_sub, h2, sub_zero, neg_inj.1 h3]
  have h6 (w : Space) : η ![q - contactCovector α x q • reebVector α x, w] = 0 := by
    have h6 : η ![reebVector α x, w] = 0 := hS.extDeriv_field x w
    rw [← hη, map_sub, map_smul, hη, hη, h4, h6, smul_zero, sub_zero]
  have h7 : q - contactCovector α x q • reebVector α x = 0 := by
    by_contra h7
    exact (hS.area_pos x _ ((contactCovector_apply x _).symm.trans (by
      rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self])) h7).ne' (h6 _)
  refine Prod.ext ?_ ?_
  · exact (congrArg Neg.neg (contactCovector_apply x _)).trans (hz h).1.symm
  · change u.heightDeriv z h • reebVector α x + L (u.projDeriv z h) = _
    rw [← h5, ← sub_eq_zero.1 h7, sub_add_cancel]
    rfl

end EmbeddedContact

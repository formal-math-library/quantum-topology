/-
The cup product of singular cochains in barycentric coordinates.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.FurtherNotions.WeightFiltration.Descent.Cone
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# The cup product of singular cochains in barycentric coordinates

The library defines the cup product of cochains on a simplicial set, by maps of the simplex
category.  For the singular cochains of a space `X` this is the product defined with singular
simplices `σ : Δⁿ → X`: the front face of `σ` is `(t₀, …, t_p) ↦ σ (t₀, …, t_p, 0, …, 0)`, the back
face is `(t₀, …, t_q) ↦ σ (0, …, 0, t₀, …, t_q)`, and the product of `φ` and `ψ` takes on `σ` the
value of `φ` on the front face times the value of `ψ` on the back face.

## Main definitions

* `Checks.CochainCup.front σ`, `Checks.CochainCup.back σ`: the faces in coordinates.

## Main results

* `Checks.CochainCup.cochainCup_apply`: the cup product in this form.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology
open FurtherNotions.WeightFiltration (map_apply_of_injective map_apply_of_forall_ne)

universe u v v' v'' w

namespace Checks.CochainCup

variable {p q : ℕ}

/-- The coordinates `(t₀, …, t_p, 0, …, 0)` are those of the image of `(t₀, …, t_p)` under the
inclusion of the first vertices. -/
theorem frontCoord_eq (t : stdSimplex ℝ (Fin (p + 1))) :
    (fun i : Fin (p + q + 1) => if h : (i : ℕ) < p + 1 then t ⟨i, h⟩ else 0) =
      ⇑(stdSimplex.map (frontFace p (p + q)).toOrderHom t) := by
  have hv (j : Fin (p + 1)) : ((frontFace p (p + q)).toOrderHom j : ℕ) = j :=
    min_eq_left (by have := j.isLt; omega)
  funext i
  split_ifs with h
  · have hi : i = (frontFace p (p + q)).toOrderHom ⟨i, h⟩ := Fin.ext (hv ⟨i, h⟩).symm
    conv_rhs => rw [hi]
    exact (map_apply_of_injective (fun a b hab => Fin.ext <| by
      rw [← hv a, ← hv b, hab]) t _).symm
  · refine (map_apply_of_forall_ne t ?_).symm
    rintro j rfl
    exact h ((hv j).trans_lt j.isLt)

/-- The coordinates `(0, …, 0, t₀, …, t_q)` are those of the image of `(t₀, …, t_q)` under the
inclusion of the last vertices. -/
theorem backCoord_eq (t : stdSimplex ℝ (Fin (q + 1))) :
    (fun i : Fin (p + q + 1) => if h : p ≤ (i : ℕ) then t ⟨i - p, by omega⟩ else 0) =
      ⇑(stdSimplex.map (backFace q (p + q)).toOrderHom t) := by
  have hv (j : Fin (q + 1)) : ((backFace q (p + q)).toOrderHom j : ℕ) = p + j := by
    show p + q - (q - j) = p + j
    have := j.isLt
    omega
  funext i
  split_ifs with h
  · have hi : i = (backFace q (p + q)).toOrderHom (⟨i - p, by omega⟩ : Fin (q + 1)) :=
      Fin.ext (((hv _).trans (Nat.add_sub_cancel' h)).symm)
    conv_rhs => rw [hi]
    exact (map_apply_of_injective (fun a b hab => Fin.ext <| by
      have := (hv a).symm.trans ((congrArg Fin.val hab).trans (hv b))
      omega) t _).symm
  · refine (map_apply_of_forall_ne t ?_).symm
    rintro j rfl
    exact h ((hv j).ge.trans' (Nat.le_add_right _ _))

variable {X : Type u} [TopologicalSpace X]

/-- The front face `(t₀, …, t_p) ↦ σ (t₀, …, t_p, 0, …, 0)` of a singular simplex `σ`. -/
def front (σ : C(stdSimplex ℝ (Fin (p + q + 1)), X)) : C(stdSimplex ℝ (Fin (p + 1)), X) where
  toFun t := σ ⟨fun i => if h : (i : ℕ) < p + 1 then t ⟨i, h⟩ else 0,
    by rw [frontCoord_eq t]; exact Subtype.property _⟩
  continuous_toFun := by
    simp only [frontCoord_eq]
    exact σ.continuous.comp (stdSimplex.continuous_map _)

/-- The back face `(t₀, …, t_q) ↦ σ (0, …, 0, t₀, …, t_q)` of a singular simplex `σ`. -/
def back (σ : C(stdSimplex ℝ (Fin (p + q + 1)), X)) : C(stdSimplex ℝ (Fin (q + 1)), X) where
  toFun t := σ ⟨fun i => if h : p ≤ (i : ℕ) then t ⟨i - p, by omega⟩ else 0,
    by rw [backCoord_eq t]; exact Subtype.property _⟩
  continuous_toFun := by
    simp only [backCoord_eq]
    exact σ.continuous.comp (stdSimplex.continuous_map _)

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B] {C : Type v''} [AddCommGroup C] [Module R C]

/-- **The cup product of singular cochains.** On a singular simplex `σ` of dimension `p + q`, the
product of a `p`-cochain `φ` and a `q`-cochain `ψ` is the value of `φ` on the front face of `σ`
times the value of `ψ` on the back face. -/
theorem cochainCup_apply (m : A →ₗ[R] B →ₗ[R] C) (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A)
    (ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → B) (σ : C(stdSimplex ℝ (Fin (p + q + 1)), X)) :
    cochainCup m p q φ ψ (SingularSimplex.ofMap σ) =
      m (φ (SingularSimplex.ofMap (front σ))) (ψ (SingularSimplex.ofMap (back σ))) := by
  have h1 : front σ = σ.comp
      ⟨stdSimplex.map (frontFace p (p + q)).toOrderHom, stdSimplex.continuous_map _⟩ :=
    ContinuousMap.ext fun t => congrArg σ (Subtype.ext (frontCoord_eq t))
  have h2 : back σ = σ.comp
      ⟨stdSimplex.map (backFace q (p + q)).toOrderHom, stdSimplex.continuous_map _⟩ :=
    ContinuousMap.ext fun t => congrArg σ (Subtype.ext (backCoord_eq t))
  rw [h1, h2]
  rfl

end Checks.CochainCup

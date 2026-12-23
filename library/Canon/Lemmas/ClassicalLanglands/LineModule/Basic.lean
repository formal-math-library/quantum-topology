import Mathlib.Algebra.Module.LinearMap.Prod
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel

/-!
# Direct images along the projective line in two charts

A quasi-coherent sheaf on the projective line over a ring is given by its sections over the charts
with coordinates `t` and `1 / t` and over their intersection. For a map from such a sheaf to its
twist by the differential forms, a connection or a symbol, the hypercohomology is that of a complex
in three degrees.

## Main definitions

* `LineSheaf`: sheaves on the projective line in two charts.
* `LineSheaf.flip`: the same sheaf with the charts exchanged.
* `LineSheaf.FormMap`: maps to the twist by the differential forms.
* `LinearMap.Homology`: the homology of two linear maps.
* `LineSheaf.FormMap.d`, `LineSheaf.FormMap.e`: the complex.

## Main result

* `LineSheaf.FormMap.e_comp_d`: it is a complex.
-/

noncomputable section

/-- The homology of two linear maps. -/
abbrev LinearMap.Homology {S A B C : Type*} [Ring S] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C] (f : A →ₗ[S] B) (g : B →ₗ[S] C) :
    Type _ :=
  LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)

/-- A quasi-coherent sheaf on the projective line over a ring: its sections over the charts with
coordinates `t` and `1 / t`, and over their intersection. -/
structure LineSheaf (S N₀ N₁ N : Type*) [Ring S] [AddCommGroup N₀] [Module S N₀]
    [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N] where
  /-- Multiplication by `t`. -/
  coord₀ : Module.End S N₀
  /-- Multiplication by `1 / t`. -/
  coord₁ : Module.End S N₁
  /-- Multiplication by `t` on the intersection. -/
  coord : N ≃ₗ[S] N
  /-- Restriction from the chart with coordinate `t`. -/
  res₀ : N₀ →ₗ[S] N
  /-- Restriction from the chart with coordinate `1 / t`. -/
  res₁ : N₁ →ₗ[S] N
  res₀_coord₀ : ∀ x, res₀ (coord₀ x) = coord (res₀ x)
  coord_res₁ : ∀ x, coord (res₁ (coord₁ x)) = res₁ x
  exists_res₀ : ∀ y, ∃ (i : ℕ) (x : N₀), res₀ x = (coord ^ i) y
  exists_res₁ : ∀ y, ∃ (i : ℕ) (x : N₁), (coord ^ i) (res₁ x) = y
  exists_coord₀ : ∀ x, res₀ x = 0 → ∃ i : ℕ, (coord₀ ^ i) x = 0
  exists_coord₁ : ∀ x, res₁ x = 0 → ∃ i : ℕ, (coord₁ ^ i) x = 0

namespace LineSheaf

variable {S N₀ N₁ N : Type*} [Ring S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N]

section Flip

variable (L : LineSheaf S N₀ N₁ N)

/-- The same sheaf with the charts exchanged. -/
def flip : LineSheaf S N₁ N₀ N where
  coord₀ := L.coord₁
  coord₁ := L.coord₀
  coord := L.coord⁻¹
  res₀ := L.res₁
  res₁ := L.res₀
  res₀_coord₀ x := L.coord.injective ((L.coord_res₁ x).trans (L.coord.apply_symm_apply _).symm)
  coord_res₁ x := L.coord.injective ((L.coord.apply_symm_apply _).trans (L.res₀_coord₀ x))
  exists_res₀ y := by
    obtain ⟨i, x, hx⟩ := L.exists_res₁ y
    exact ⟨i, x, by rw [← hx, inv_pow]; exact ((L.coord ^ i).symm_apply_apply _).symm⟩
  exists_res₁ y := by
    obtain ⟨i, x, hx⟩ := L.exists_res₀ y
    exact ⟨i, x, by rw [hx, inv_pow]; exact (L.coord ^ i).symm_apply_apply _⟩
  exists_coord₀ := L.exists_coord₁
  exists_coord₁ := L.exists_coord₀

theorem res₀_pow_coord₀ (i : ℕ) (x : N₀) :
    L.res₀ ((L.coord₀ ^ i) x) = (L.coord ^ i) (L.res₀ x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, L.res₀_coord₀, ih]
    rfl

theorem pow_coord_res₁ (i : ℕ) (x : N₁) : (L.coord ^ i) (L.res₁ ((L.coord₁ ^ i) x)) = L.res₁ x := by
  rw [show L.res₁ ((L.coord₁ ^ i) x) = _ from L.flip.res₀_pow_coord₀ i x]
  show (L.coord ^ i) ((L.coord⁻¹ ^ i) (L.res₁ x)) = _
  rw [inv_pow]
  exact (L.coord ^ i).apply_symm_apply _

end Flip

/-- A map from a sheaf on the projective line to its twist by the differential forms: it multiplies
`dt` in the chart with coordinate `t`, and `d(1/t)` in the other one. -/
structure FormMap (L : LineSheaf S N₀ N₁ N) where
  /-- The coefficient of `dt`. -/
  op₀ : Module.End S N₀
  /-- The coefficient of `d(1/t)`. -/
  op₁ : Module.End S N₁
  /-- The coefficient of `dt` on the intersection. -/
  op : Module.End S N
  res₀_op₀ : ∀ x, L.res₀ (op₀ x) = op (L.res₀ x)
  res₁_op₁ : ∀ x, L.res₁ (op₁ x) = -L.coord (L.coord (op (L.res₁ x)))

namespace FormMap

variable {L : LineSheaf S N₀ N₁ N} (f : L.FormMap)

/-- The same map with the charts exchanged. -/
def flip : L.flip.FormMap where
  op₀ := f.op₁
  op₁ := f.op₀
  op := -(L.coord.toLinearMap ∘ₗ L.coord.toLinearMap ∘ₗ f.op)
  res₀_op₀ := f.res₁_op₁
  res₁_op₁ x := by
    change L.res₀ (f.op₀ x) =
      -L.coord.symm (L.coord.symm (-L.coord (L.coord (f.op (L.res₀ x)))))
    rw [map_neg, map_neg, L.coord.symm_apply_apply, L.coord.symm_apply_apply, neg_neg, f.res₀_op₀]

/-- The differential from sections over the charts to forms over the charts and sections over the
intersection. -/
def d : N₀ × N₁ →ₗ[S] N₀ × N₁ × N :=
  (f.op₀ ∘ₗ .fst S N₀ N₁).prod
    ((f.op₁ ∘ₗ .snd S N₀ N₁).prod (L.res₀ ∘ₗ .fst S N₀ N₁ - L.res₁ ∘ₗ .snd S N₀ N₁))

/-- The differential from forms over the charts and sections over the intersection to forms over
the intersection. -/
def e : N₀ × N₁ × N →ₗ[S] N :=
  L.res₀.coprod
    (((L.coord.symm.toLinearMap ∘ₗ L.coord.symm.toLinearMap) ∘ₗ L.res₁).coprod (-f.op))

@[simp]
theorem d_apply (x : N₀ × N₁) : f.d x = (f.op₀ x.1, f.op₁ x.2, L.res₀ x.1 - L.res₁ x.2) := rfl

@[simp]
theorem e_apply (x : N₀ × N₁ × N) :
    f.e x = L.res₀ x.1 + (L.coord.symm (L.coord.symm (L.res₁ x.2.1)) - f.op x.2.2) := by
  simp [e, sub_eq_add_neg]

theorem e_comp_d : f.e ∘ₗ f.d = 0 := by
  ext x <;> simp [f.res₀_op₀, f.res₁_op₁]

end FormMap

end LineSheaf

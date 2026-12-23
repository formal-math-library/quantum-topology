/-
The exterior current algebra of sl2 by generators and relations.
-/
import Canon.Lemmas.FurtherTheory.AnnularCurrent.Universal

/-!
# The presentation of `sl₂(∧)`

Grigsby, Licata and Wehrli define the Lie superalgebra `sl₂(∧)` by the generators `e`, `f`, `h` of
degree `0` and `v₂`, `v₋₂`, `v₀` of degree `1` and their brackets.  The elements `e ⊗ 1`, `f ⊗ 1`,
`h ⊗ 1`, `e ⊗ ω`, `f ⊗ ω`, `h ⊗ ω` of `KhovanovB.slTwoWedge` have these brackets, and they are
universal with them; so `KhovanovB.slTwoWedge` is the Lie superalgebra with this presentation.

## Main results

* `Checks.AnnularSl2.IsWedgeBasis`: the defining relations.
* `Checks.AnnularSl2.isWedgeBasis_slTwoWedge`: they hold in `KhovanovB.slTwoWedge`.
* `Checks.AnnularSl2.existsUnique_wedgeHom`: the universal property.
-/

namespace Checks.AnnularSl2

open KhovanovB FurtherTheory.AnnularCurrent

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Six elements `e`, `f`, `h`, `v₂`, `v₋₂`, `v₀` of a Lie superalgebra with the parities and the
defining relations of the generators of `sl₂(∧)`; here `v` is `v₂`, `w` is `v₋₂` and `u` is `v₀`. -/
structure IsWedgeBasis (L : LieSuperalgebraB ℂ M) (e f h v w u : M) : Prop where
  e_mem : e ∈ L.part 0
  f_mem : f ∈ L.part 0
  h_mem : h ∈ L.part 0
  v_mem : v ∈ L.part 1
  w_mem : w ∈ L.part 1
  u_mem : u ∈ L.part 1
  e_f : L.bracket e f = h
  h_e : L.bracket h e = (2 : ℂ) • e
  h_f : L.bracket h f = (-2 : ℂ) • f
  e_v : L.bracket e v = 0
  e_u : L.bracket e u = (-2 : ℂ) • v
  e_w : L.bracket e w = u
  f_v : L.bracket f v = -u
  f_u : L.bracket f u = (2 : ℂ) • w
  f_w : L.bracket f w = 0
  h_v : L.bracket h v = (2 : ℂ) • v
  h_u : L.bracket h u = 0
  h_w : L.bracket h w = (-2 : ℂ) • w
  v_v : L.bracket v v = 0
  w_w : L.bracket w w = 0
  u_u : L.bracket u u = 0
  v_w : L.bracket v w = 0
  v_u : L.bracket v u = 0
  w_u : L.bracket w u = 0

/-- The elements `e ⊗ 1`, `f ⊗ 1`, `h ⊗ 1`, `e ⊗ ω`, `f ⊗ ω`, `h ⊗ ω` of `KhovanovB.slTwoWedge`
satisfy the defining relations. -/
theorem isWedgeBasis_slTwoWedge :
    IsWedgeBasis slTwoWedge (slOf 1 0 0, 0) (slOf 0 1 0, 0) (slOf 0 0 1, 0)
      (0, slOf 1 0 0) (0, slOf 0 1 0) (0, slOf 0 0 1) := by
  have hb : ∀ a b c a' b' c' : ℂ, ⁅slOf a b c, slOf a' b' c'⁆ =
      slOf (2 * (c * a' - a * c')) (2 * (b * c' - c * b')) (a * b' - b * a') := by
    intro a b c a' b' c'
    obtain ⟨h00, h01, h10⟩ := bracket_entries (slOf a b c) (slOf a' b' c')
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have h11 := CurrentRelations.sl_diag ⁅slOf a b c, slOf a' b' c'⁆
    fin_cases i <;> fin_cases j
    · simpa [slOf] using h00
    · simpa [slOf] using h01
    · simpa [slOf] using h10
    · refine h11.trans ?_
      rw [h00]
      simp [slOf]
  have hs : ∀ r a b c : ℂ, r • slOf a b c = slOf (r * a) (r * b) (r * c) := by
    intro r a b c
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [slOf]
  have hn : ∀ a b c : ℂ, -slOf a b c = slOf (-a) (-b) (-c) := by
    intro a b c
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [slOf]
  constructor <;>
    simp [slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket,
      LieSuperalgebraB.currentPart, hb, hs, hn]

/-- The linear map sending the basis of `sl₂(∧)` to `e`, `f`, `h`, `v`, `w`, `u`. -/
def wedgeHom (e f h v w u : M) :
    (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) × ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) →ₗ[ℂ] M :=
  LinearMap.coprod (combine h e f) (combine u v w)

/-- **The presentation.**  One and only one homomorphism sends the generators of
`KhovanovB.slTwoWedge` to six given elements with the defining relations. -/
theorem existsUnique_wedgeHom (L : LieSuperalgebraB ℂ M) {e f h v w u : M}
    (r : IsWedgeBasis L e f h v w u) :
    ∃! φ : (↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ×
        ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) →ₗ[ℂ] M,
      (∀ i x, x ∈ slTwoWedge.part i → φ x ∈ L.part i) ∧
      (∀ x y, φ (slTwoWedge.bracket x y) = L.bracket (φ x) (φ y)) ∧
      φ (slOf 1 0 0, 0) = e ∧ φ (slOf 0 1 0, 0) = f ∧ φ (slOf 0 0 1, 0) = h ∧
      φ (0, slOf 1 0 0) = v ∧ φ (0, slOf 0 1 0) = w ∧ φ (0, slOf 0 0 1) = u := by
  refine ⟨wedgeHom e f h v w u, ⟨fun i x hx => ?_, ?_, ?_⟩, ?_⟩
  · rcases LieSuperalgebraB.exists_of_mem_currentPart ℂ _ hx with ⟨rfl, a, rfl⟩ | ⟨rfl, b, rfl⟩
    · simp only [wedgeHom, LinearMap.coprod_apply, map_zero, add_zero, combine_apply]
      exact add_mem (add_mem (Submodule.smul_mem _ _ r.h_mem) (Submodule.smul_mem _ _ r.e_mem))
        (Submodule.smul_mem _ _ r.f_mem)
    · simp only [wedgeHom, LinearMap.coprod_apply, map_zero, zero_add, combine_apply]
      exact add_mem (add_mem (Submodule.smul_mem _ _ r.u_mem) (Submodule.smul_mem _ _ r.v_mem))
        (Submodule.smul_mem _ _ r.w_mem)
  · rintro ⟨a, b⟩ ⟨c, d⟩
    obtain ⟨p1, p2, p3⟩ := bracket_entries a c
    obtain ⟨q1, q2, q3⟩ := bracket_entries a d
    obtain ⟨s1, s2, s3⟩ := bracket_entries b c
    simp only [wedgeHom, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
      LieSuperalgebraB.currentBracket, LinearMap.mk₂_apply, LinearMap.coprod_apply, map_add,
      combine_apply, p1, p2, p3, q1, q2, q3, s1, s2, s3]
    simp only [map_smul, LinearMap.add_apply, LinearMap.smul_apply, self_even L r.e_mem,
      self_even L r.f_mem, self_even L r.h_mem, r.e_f, r.h_e, r.h_f, skew_even L r.e_mem r.f_mem,
      skew_even L r.h_mem r.e_mem, skew_even L r.h_mem r.f_mem, r.e_v, r.f_v, r.h_v, r.e_u, r.f_u,
      r.h_u, r.e_w, r.f_w, r.h_w, skew_even L r.e_mem r.v_mem, skew_even L r.e_mem r.w_mem,
      skew_even L r.e_mem r.u_mem, skew_even L r.f_mem r.v_mem, skew_even L r.f_mem r.w_mem,
      skew_even L r.f_mem r.u_mem, skew_even L r.h_mem r.v_mem, skew_even L r.h_mem r.w_mem,
      skew_even L r.h_mem r.u_mem, r.v_v, r.w_w, r.u_u, r.v_w, r.v_u, r.w_u,
      symm_odd L r.v_mem r.w_mem, symm_odd L r.v_mem r.u_mem, symm_odd L r.w_mem r.u_mem]
    module
  · simp [wedgeHom, combine_apply, slOf]
  · rintro ψ ⟨-, -, he, hf, hh, hv, hw, hu⟩
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, b⟩ := x
    have hx : ((a, b) : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) ×
        ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) =
        a.1 0 0 • (slOf 0 0 1, 0) + a.1 0 1 • (slOf 1 0 0, 0) + a.1 1 0 • (slOf 0 1 0, 0) +
          (b.1 0 0 • (0, slOf 0 0 1) + b.1 0 1 • (0, slOf 1 0 0) + b.1 1 0 • (0, slOf 0 1 0)) := by
      refine Prod.ext ?_ ?_ <;> refine Subtype.ext (Matrix.ext fun i j => ?_) <;>
        fin_cases i <;> fin_cases j <;> simp [slOf, CurrentRelations.sl_diag]
    refine (congrArg ψ hx).trans ?_
    simp only [map_add, map_smul, he, hf, hh, hv, hw, hu]
    rfl

end Checks.AnnularSl2

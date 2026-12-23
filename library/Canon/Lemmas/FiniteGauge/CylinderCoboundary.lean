/-
The Dijkgraaf–Witten state sum of a triangulated cylinder for a coboundary.
-/
import Canon.Lemmas.FiniteGauge.CylinderWeight

/-!
# The state sum of a triangulated cylinder for a coboundary

Let `C` be a triangulated cylinder over a triangulation `T`, with an orientation `ε`, and let `β`
be a function of two elements of a group `G` with values in the circle group.  For the coboundary
`(x, y, z) ↦ β (y, z) β (xy, z)⁻¹ β (x, yz) β (x, y)⁻¹` of `β` the weight of a flat colouring of
the cylinder depends on its restrictions to the two ends only, by Stokes' formula.  So the state
sum for the coboundary is the state sum for the constant function `1`, conjugated by the operator
that multiplies a function by the value of `β` on the triangles of `T`.

## Main results

* `TriangulationB.Cylinder.Orientation.weight_coboundary`: the weight of a flat colouring for the
  coboundary of `β`.
* `TriangulationB.Cylinder.stateSum_coboundary_apply`: the state sum for the coboundary of `β`.
-/

universe u v

namespace TriangulationB.Cylinder

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {G : Type v} [Group G]

/-- The weight of a flat colouring of an oriented triangulated cylinder for the coboundary of a
function `β` of two group elements is the product over the triangles of the base, with their
signs, of the value of `β` on the top copy divided by the value on the bottom copy. -/
theorem Orientation.weight_coboundary {C : T.Cylinder} {o : T.Orientation 2}
    (ε : C.Orientation o) (β : G → G → Circle) (c : C.toTriangulationB.FlatColouring G) :
    ε.weight (fun x y z => β y z * (β (x * y) z)⁻¹ * β x (y * z) * (β x y)⁻¹) c =
      ∏ᶠ s : T.Simplex 2,
        (β (C.restrictTop c (s.edge 0 1 (by decide))) (C.restrictTop c (s.edge 1 2 (by decide))) /
          β (C.restrictBottom c (s.edge 0 1 (by decide)))
            (C.restrictBottom c (s.edge 1 2 (by decide)))) ^ ((o.sign s : ℤˣ) : ℤ) := by
  have hface : ∀ (Δ : C.toTriangulationB.Simplex 3) (i : Fin 4) (a b : Fin 3) (p q : Fin 4)
      (hab : a < b) (hpq : p < q), i.succAbove a = p → i.succAbove b = q →
      (Δ.face i).edge a b hab = Δ.edge p q hpq := by
    rintro Δ i a b _ _ hab hpq rfl rfl
    apply Subtype.ext
    change ({(Δ.face i).vertex a, (Δ.face i).vertex b} : Finset _) = {Δ.vertex _, Δ.vertex _}
    rw [Simplex.face_vertex, Simplex.face_vertex]
  have hflat : ∀ Δ : C.toTriangulationB.Simplex 3,
      c (Δ.edge 0 1 (by decide)) * c (Δ.edge 1 2 (by decide)) = c (Δ.edge 0 2 (by decide)) ∧
      c (Δ.edge 1 2 (by decide)) * c (Δ.edge 2 3 (by decide)) = c (Δ.edge 1 3 (by decide)) := by
    intro Δ
    have h3 := c.2 (Δ.face 3)
    have h0 := c.2 (Δ.face 0)
    rw [hface Δ 3 0 1 0 1 (by decide) (by decide) (by decide) (by decide),
      hface Δ 3 1 2 1 2 (by decide) (by decide) (by decide) (by decide),
      hface Δ 3 0 2 0 2 (by decide) (by decide) (by decide) (by decide)] at h3
    rw [hface Δ 0 0 1 1 2 (by decide) (by decide) (by decide) (by decide),
      hface Δ 0 1 2 2 3 (by decide) (by decide) (by decide) (by decide),
      hface Δ 0 0 2 1 3 (by decide) (by decide) (by decide) (by decide)] at h0
    exact ⟨h3, h0⟩
  have hS := ε.sum_zsmul_sum_face (A := Additive Circle)
    (fun t => Additive.ofMul (β (c (t.edge 0 1 (by decide))) (c (t.edge 1 2 (by decide)))))
  unfold Orientation.weight
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine Additive.ofMul.injective ?_
  rw [ofMul_prod, ofMul_prod]
  refine Eq.trans (Finset.sum_congr rfl fun Δ _ => ?_) (hS.trans
    (Finset.sum_congr rfl fun s _ => ?_))
  · rw [ofMul_zpow]
    congr 1
    rw [Fin.sum_univ_four,
      hface Δ 0 0 1 1 2 (by decide) (by decide) (by decide) (by decide),
      hface Δ 0 1 2 2 3 (by decide) (by decide) (by decide) (by decide),
      hface Δ 1 0 1 0 2 (by decide) (by decide) (by decide) (by decide),
      hface Δ 1 1 2 2 3 (by decide) (by decide) (by decide) (by decide),
      hface Δ 2 0 1 0 1 (by decide) (by decide) (by decide) (by decide),
      hface Δ 2 1 2 1 3 (by decide) (by decide) (by decide) (by decide),
      hface Δ 3 0 1 0 1 (by decide) (by decide) (by decide) (by decide),
      hface Δ 3 1 2 1 2 (by decide) (by decide) (by decide) (by decide),
      ← (hflat Δ).1, ← (hflat Δ).2]
    simp only [ofMul_mul, ofMul_inv, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
      neg_smul, Fin.val_two, neg_one_sq, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      show (-1 : ℤ) ^ 3 = -1 from rfl]
  · rw [ofMul_zpow, ofMul_div, Simplex.map_edge, Simplex.map_edge, Simplex.map_edge,
      Simplex.map_edge]
    rfl

/-- Cohomologous functions have conjugate state sums: for the coboundary of a function `β` of two
group elements the state sum of an oriented triangulated cylinder is the state sum for the
constant function `1`, conjugated by the multiplication with the value `B γ` of `β` on the
triangles of the base, with their signs. -/
theorem stateSum_coboundary_apply [Finite G] (C : T.Cylinder) {o : T.Orientation 2}
    (ε : C.Orientation o) (β : G → G → Circle) (B : T.FlatColouring G → Circle)
    (hB : ∀ γ, B γ = ∏ᶠ s : T.Simplex 2, β (γ (s.edge 0 1 (by decide)))
      (γ (s.edge 1 2 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ))
    (f : T.ColouringSpace G) (γ : T.FlatColouring G) :
    C.stateSum ε (fun x y z => β y z * (β (x * y) z)⁻¹ * β x (y * z) * (β x y)⁻¹)
        (fun γ' => (B γ' : ℂ) * f γ') γ =
      (B γ : ℂ) * C.stateSum ε (fun _ _ _ => 1) f γ := by
  classical
  refine (stateSum_apply C ε _ _ γ).trans (Eq.trans ?_
    (congrArg ((B γ : ℂ) * ·) (stateSum_apply C ε _ f γ)).symm)
  refine Eq.trans (congrArg (_ * ·) ?_) (mul_left_comm _ _ _)
  refine Eq.trans (finsum_congr fun c => ?_) (mul_finsum _ _).symm
  by_cases h : C.restrictTop c = γ
  · subst h
    have h1 : ε.weight (fun _ _ _ => 1) c = 1 := by
      unfold Orientation.weight
      simp
    have h2 : B (C.restrictTop c) = ε.weight
        (fun x y z => β y z * (β (x * y) z)⁻¹ * β x (y * z) * (β x y)⁻¹) c *
          B (C.restrictBottom c) := by
      rw [ε.weight_coboundary, hB, hB, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
        finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [div_zpow, div_mul_cancel]
    rw [if_pos rfl, if_pos rfl, h1, h2, Circle.coe_mul, Circle.coe_one, one_mul, mul_assoc]
  · rw [if_neg h, if_neg h, mul_zero]

end TriangulationB.Cylinder

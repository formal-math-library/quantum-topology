/-
Cancellation of two generators of a differential on a free vector space over the field with two
elements.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Abel

/-!
# Cancelling a pair of generators

Let `d` be a differential on the vector space over the field with two elements spanned by `G`, and
let `x ≠ y` be generators such that `y` appears in `d x`.  The space spanned by the other
generators carries a differential `Cancellation.reduced d x y`, to which the first complex is
homotopy equivalent, by `Cancellation.proj`, `Cancellation.incl` and `Cancellation.homotopy`.

The lemmas on the supports say which generators these maps reach, so that every grading or
filtration that is equal on `x` and `y` up to the degree of `d` is kept.

## Main results

* `FloerAnalysis.Cancellation.reduced_comp_reduced`, `.proj_comp`, `.incl_comp`: the reduced map is
  a differential and the two maps are chain maps.
* `FloerAnalysis.Cancellation.proj_comp_incl`, `.incl_comp_proj`: they are inverse up to the
  homotopy.
* `FloerAnalysis.Cancellation.mem_support_proj`, `.mem_support_incl`, `.mem_support_homotopy`,
  `.mem_support_reduced`: the generators that the maps reach.
-/

namespace FloerAnalysis.Cancellation

variable {G : Type*} (d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)) (x y : G)

/-- The generators other than `x` and `y`. -/
abbrev Rest (x y : G) : Type _ := {z : G // z ≠ x ∧ z ≠ y}

/-- The homotopy of the cancellation: it sends `y` to `x` and the other generators to zero. -/
noncomputable def homotopy : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  (Finsupp.lapply y).smulRight (Finsupp.single x 1)

/-- The inclusion of the span of the other generators. -/
noncomputable def restIncl : (Rest x y →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) Subtype.val

/-- The coordinates at the other generators. -/
noncomputable def restProj : (G →₀ ZMod 2) →ₗ[ZMod 2] (Rest x y →₀ ZMod 2) :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective

/-- The projection of the cancellation: `y` is replaced by `y + d x`, and the coordinates at `x`
and `y` are forgotten. -/
noncomputable def proj : (G →₀ ZMod 2) →ₗ[ZMod 2] (Rest x y →₀ ZMod 2) :=
  restProj x y ∘ₗ (LinearMap.id + d ∘ₗ homotopy x y)

/-- The inclusion of the cancellation: a combination `u` of the other generators goes to
`u + (d u)_y x`. -/
noncomputable def incl : (Rest x y →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  (LinearMap.id + homotopy x y ∘ₗ d) ∘ₗ restIncl x y

/-- The differential after the cancellation. -/
noncomputable def reduced : (Rest x y →₀ ZMod 2) →ₗ[ZMod 2] (Rest x y →₀ ZMod 2) :=
  proj d x y ∘ₗ d ∘ₗ incl d x y

/-- The homotopy on a vector. -/
theorem homotopy_apply (v : G →₀ ZMod 2) : homotopy x y v = v y • Finsupp.single x 1 :=
  rfl

/-- The inclusion of the other generators does not change a coordinate. -/
theorem restIncl_apply_coe (u : Rest x y →₀ ZMod 2) (z : Rest x y) : restIncl x y u z = u z :=
  Finsupp.mapDomain_apply Subtype.val_injective u z

/-- The included vectors vanish at `x` and at `y`. -/
theorem restIncl_apply_eq_zero (u : Rest x y →₀ ZMod 2) {g : G} (hg : g = x ∨ g = y) :
    restIncl x y u g = 0 :=
  Finsupp.mapDomain_of_notMem_range u g fun ⟨z, hz⟩ => hg.elim
    (fun h => z.2.1 (hz.trans h)) fun h => z.2.2 (hz.trans h)

/-- The coordinates at the other generators. -/
theorem restProj_apply (v : G →₀ ZMod 2) (z : Rest x y) : restProj x y v z = v z :=
  rfl

/-- Forgetting the coordinates at `x` and `y` and including gives the vector with these two
coordinates removed. -/
theorem restIncl_restProj (v : G →₀ ZMod 2) (hxy : x ≠ y) :
    restIncl x y (restProj x y v) = v + v x • Finsupp.single x 1 + v y • Finsupp.single y 1 := by
  ext g
  by_cases hx : g = x
  · rw [hx, restIncl_apply_eq_zero x y _ (Or.inl rfl)]
    simp [hxy, ZModModule.add_self]
  by_cases hy : g = y
  · rw [hy, restIncl_apply_eq_zero x y _ (Or.inr rfl)]
    simp [Ne.symm hxy, ZModModule.add_self]
  rw [restIncl_apply_coe x y _ ⟨g, hx, hy⟩, restProj_apply]
  simp [hx, hy]

/-- Including and reading the coordinates at the other generators changes nothing. -/
theorem restProj_restIncl (u : Rest x y →₀ ZMod 2) : restProj x y (restIncl x y u) = u := by
  ext z
  rw [restProj_apply, restIncl_apply_coe]

/-- The generator `x` has no coordinate at the other generators. -/
theorem restProj_single_left : restProj x y (Finsupp.single x 1) = 0 := by
  ext z
  simp [restProj_apply, z.2.1]

/-- The projection on a vector. -/
theorem proj_apply (v : G →₀ ZMod 2) :
    proj d x y v = restProj x y (v + v y • d (Finsupp.single x 1)) := by
  simp only [proj, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, homotopy_apply,
    map_smul]

/-- The inclusion on a vector. -/
theorem incl_apply (u : Rest x y →₀ ZMod 2) :
    incl d x y u = restIncl x y u + d (restIncl x y u) y • Finsupp.single x 1 := by
  simp [incl, homotopy_apply]

variable {d x y} (hd : d ∘ₗ d = 0) (hxy : x ≠ y) (hx : d (Finsupp.single x 1) y = 1)

include hxy in
/-- The inclusion followed by the projection is the identity. -/
theorem proj_comp_incl : proj d x y ∘ₗ incl d x y = LinearMap.id := by
  refine LinearMap.ext fun u => ?_
  have h0 : incl d x y u y = 0 := by
    rw [incl_apply, Finsupp.add_apply, restIncl_apply_eq_zero x y u (Or.inr rfl)]
    simp [Ne.symm hxy]
  rw [LinearMap.comp_apply, LinearMap.id_apply, proj_apply, h0, zero_smul, add_zero, incl_apply,
    map_add, map_smul, restProj_restIncl, restProj_single_left, smul_zero, add_zero]

include hd hxy hx in
/-- The projection followed by the inclusion differs from the identity by the homotopy. -/
theorem incl_comp_proj :
    d ∘ₗ homotopy x y + homotopy x y ∘ₗ d = incl d x y ∘ₗ proj d x y - LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  have hdd : d (d (Finsupp.single x 1)) = 0 := LinearMap.congr_fun hd _
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    homotopy_apply, map_smul]
  rw [incl_apply, proj_apply, restIncl_restProj x y _ hxy]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hdd, hx,
    Finsupp.zero_apply, mul_zero, mul_one, add_zero, ZModModule.add_self, zero_smul, add_smul]
  rw [ZModModule.sub_eq_add]
  have aux : ∀ v a b e : G →₀ ZMod 2, a + e = v + a + b + (e + b) + v := fun v a b e =>
    calc a + e = a + e + (b + b) + (v + v) := by simp only [ZModModule.add_self, add_zero]
      _ = _ := by abel
  exact aux _ _ _ _

include hx in
/-- The projection kills the boundary of `x`. -/
theorem proj_d_single : proj d x y (d (Finsupp.single x 1)) = 0 := by
  rw [proj_apply, hx, one_smul, ZModModule.add_self, map_zero]

include hd hxy hx in
/-- The projection is a chain map. -/
theorem proj_comp : proj d x y ∘ₗ d = reduced d x y ∘ₗ proj d x y := by
  refine LinearMap.ext fun v => ?_
  have h := congrArg (fun w => proj d x y (d w))
    (LinearMap.congr_fun (incl_comp_proj hd hxy hx) v)
  have hdd : ∀ w, d (d w) = 0 := LinearMap.congr_fun hd
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    homotopy_apply, map_add, map_sub, map_smul, hdd, smul_zero, zero_add,
    proj_d_single hx] at h
  exact (sub_eq_zero.1 h.symm).symm

include hd hxy hx in
/-- The inclusion is a chain map. -/
theorem incl_comp : incl d x y ∘ₗ reduced d x y = d ∘ₗ incl d x y := by
  refine LinearMap.ext fun u => ?_
  have h := LinearMap.congr_fun (incl_comp_proj hd hxy hx) (d (incl d x y u))
  have hdd : ∀ w, d (d w) = 0 := LinearMap.congr_fun hd
  have h0 : d (incl d x y u) y = 0 := by
    rw [incl_apply, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, hx, smul_eq_mul,
      mul_one, ZModModule.add_self]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    hdd, map_zero, add_zero, homotopy_apply, h0, zero_smul] at h
  exact sub_eq_zero.1 h.symm

include hd hxy hx in
/-- The reduced map is a differential. -/
theorem reduced_comp_reduced : reduced d x y ∘ₗ reduced d x y = 0 := by
  calc reduced d x y ∘ₗ reduced d x y
      = proj d x y ∘ₗ d ∘ₗ (incl d x y ∘ₗ reduced d x y) := by rfl
    _ = proj d x y ∘ₗ (d ∘ₗ d) ∘ₗ incl d x y := by rw [incl_comp hd hxy hx]; rfl
    _ = 0 := by rw [hd, LinearMap.zero_comp, LinearMap.comp_zero]

omit hd hxy hx in
/-- The generators that the projection reaches. -/
theorem mem_support_proj {z : G} {w : Rest x y}
    (h : w ∈ (proj d x y (Finsupp.single z 1)).support) :
    (w : G) = z ∨ z = y ∧ (w : G) ∈ (d (Finsupp.single x 1)).support := by
  classical
  rw [Finsupp.mem_support_iff, proj_apply, restProj_apply, Finsupp.add_apply,
    Finsupp.smul_apply] at h
  by_cases hwz : (w : G) = z
  · exact Or.inl hwz
  rw [Finsupp.single_apply, if_neg (Ne.symm hwz), zero_add, smul_eq_mul] at h
  refine Or.inr ⟨?_, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul h)⟩
  by_contra hzy
  exact h (by rw [Finsupp.single_eq_of_ne (Ne.symm hzy), zero_mul])

omit hd hxy hx in
/-- The inclusion on a generator. -/
theorem incl_single (w : Rest x y) : incl d x y (Finsupp.single w 1) =
    Finsupp.single (w : G) 1 + d (Finsupp.single (w : G) 1) y • Finsupp.single x 1 := by
  rw [incl_apply, restIncl, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

omit hd hxy hx in
/-- The generators that the inclusion reaches. -/
theorem mem_support_incl {z : G} {w : Rest x y}
    (h : z ∈ (incl d x y (Finsupp.single w 1)).support) :
    z = w ∨ z = x ∧ y ∈ (d (Finsupp.single (w : G) 1)).support := by
  classical
  rw [Finsupp.mem_support_iff, incl_single, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul] at h
  by_cases hzw : z = w
  · exact Or.inl hzw
  rw [Finsupp.single_apply, if_neg (Ne.symm hzw), zero_add] at h
  refine Or.inr ⟨?_, Finsupp.mem_support_iff.2 (left_ne_zero_of_mul h)⟩
  by_contra hzx
  exact h (by rw [Finsupp.single_eq_of_ne hzx, mul_zero])

omit hd hxy hx in
/-- The generators that the homotopy reaches. -/
theorem mem_support_homotopy {z w : G}
    (h : w ∈ (homotopy x y (Finsupp.single z 1)).support) : w = x ∧ z = y := by
  classical
  rw [Finsupp.mem_support_iff, homotopy_apply, Finsupp.smul_apply, smul_eq_mul] at h
  refine ⟨?_, ?_⟩ <;> by_contra hne
  · exact h (by rw [Finsupp.single_eq_of_ne hne, mul_zero])
  · exact h (by rw [Finsupp.single_eq_of_ne (Ne.symm hne), zero_mul])

include hx in
/-- The coefficient of the reduced differential: `d_zw + d_zy d_xw`. -/
theorem reduced_single (z w : Rest x y) : reduced d x y (Finsupp.single z 1) w =
    d (Finsupp.single (z : G) 1) w +
      d (Finsupp.single (z : G) 1) y * d (Finsupp.single x 1) w := by
  have h : d (incl d x y (Finsupp.single z 1)) y = 0 := by
    rw [incl_single, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, hx, smul_eq_mul,
      mul_one, ZModModule.add_self]
  rw [reduced, LinearMap.comp_apply, LinearMap.comp_apply, proj_apply, h, zero_smul, add_zero,
    restProj_apply, incl_single, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    smul_eq_mul]

include hx in
/-- The generators that the reduced differential reaches. -/
theorem mem_support_reduced {z w : Rest x y}
    (h : w ∈ (reduced d x y (Finsupp.single z 1)).support) :
    (w : G) ∈ (d (Finsupp.single (z : G) 1)).support ∨
      y ∈ (d (Finsupp.single (z : G) 1)).support ∧ (w : G) ∈ (d (Finsupp.single x 1)).support := by
  simp only [Finsupp.mem_support_iff] at h ⊢
  rw [reduced_single hx] at h
  by_cases h0 : d (Finsupp.single (z : G) 1) w = 0
  · rw [h0, zero_add] at h
    exact Or.inr ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
  · exact Or.inl h0

end FloerAnalysis.Cancellation

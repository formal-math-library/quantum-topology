import Canon.FusionRules.HomSystem.Sanity

/-!
# Tests for cyclic Hom systems

* In the Hom system of a group the identification (iii) on
  `W^x_{yl}` may be multiplied by `h(x⁻¹) / h(y)`, for any function `h` from the group to the units
  of the field.  The factor does not depend on `l`, and the product of the factors of `n + 2` uses
  of (iii) is `1`, since they run once through the cyclic sequence `(x⁻¹, y, l)`.
-/

namespace ComplementaryLemmas.CyclicHomSystem

universe u v w

open scoped DirectSum TensorProduct

open FusionRules FusionRules.HomSystemSanity

section Group

variable {k : Type w} [Field k] {G : Type*} [Group G]

theorem vec_rotate_split_head [DecidableEq G] (x y : G) (l₁ l₂ : List G) (z : G)
    (v : vecSpace k G x (y :: (l₁ ++ l₂))) :
    TensorProduct.comm k (vecSpace k G z⁻¹ (l₂ ++ [x⁻¹])) (vecSpace k G y⁻¹ (l₁ ++ [z⁻¹]))
        (TensorProduct.map (vecRotate x z l₂).toLinearMap (vecRotate z y l₁).toLinearMap
          (splitComponent (vecSpace k G) vecSplit x [] (y :: l₁) l₂ (l := y :: (l₁ ++ l₂))
            (by simp) z v)) =
      splitComponent (vecSpace k G) vecSplit y⁻¹ l₁ (l₂ ++ [x⁻¹]) [] (l := l₁ ++ l₂ ++ [x⁻¹])
        (by simp) z⁻¹ (vecRotate x y (l₁ ++ l₂) v) := by
  simp only [splitComponent_vec, vecRotate_apply, map_smul, TensorProduct.map_tmul,
    TensorProduct.comm_tmul, LinearEquiv.coe_coe, ← TensorProduct.smul_tmul', smul_smul,
    TensorProduct.tmul_smul]
  dsimp only [List.nil_append]
  refine Line.smul_tmul_unit_congr fun h1 h2 => ?_
  have h3 := (rotate_iff z y l₁).2 h1
  have h4 := (rotate_iff x z l₂).2 h2
  rw [Line.val_unit_of h3, Line.val_unit_of h4, mul_one, Line.val_unit_of ((rotate_iff x y _).1
    (by rw [h4, h3]; simp [List.prod_append, mul_assoc]))]

/-- The identification (iii) of the lines of a group, multiplied by `h(x⁻¹) / h(y)`. -/
noncomputable def scaledRotate (h : G → kˣ) (x y : G) (l : List G) :
    vecSpace k G x (y :: l) ≃ₗ[k] vecSpace k G y⁻¹ (l ++ [x⁻¹]) :=
  LinearEquiv.smulOfUnit (h x⁻¹ * (h y)⁻¹) ≪≫ₗ vecRotate x y l

theorem scaledRotate_apply (h : G → kˣ) (x y : G) (l : List G) (v : vecSpace k G x (y :: l)) :
    scaledRotate h x y l v = ((h x⁻¹ * (h y)⁻¹ : kˣ) : k) • vecRotate x y l v := by
  change vecRotate x y l ((h x⁻¹ * (h y)⁻¹) • v) = _
  rw [Units.smul_def, map_smul]

/-- The cyclic sequence `(x⁻¹, l)` of a vector of `W^x_l`, and its scalar times `h(x⁻¹)`. -/
noncomputable def scaledCode (h : G → kˣ) (s : Σ (x : G) (l : List G), vecSpace k G x l) :
    List G × k :=
  (s.1⁻¹ :: s.2.1, Line.val (s.1 = s.2.1.prod) s.2.2 * h s.1⁻¹)

theorem scaledCode_injective (h : G → kˣ) : Function.Injective (scaledCode (k := k) h) := by
  rintro ⟨x, l, v⟩ ⟨x', l', v'⟩ e
  simp only [scaledCode, Prod.mk.injEq, List.cons.injEq, inv_inj] at e
  obtain ⟨⟨rfl, rfl⟩, hv⟩ := e
  rw [show v = v' from Subtype.ext (mul_right_cancel₀ (h x⁻¹).ne_zero hv)]

theorem scaledCode_rotateTotal (h : G → kˣ) (s : Σ (x : G) (l : List G), vecSpace k G x l) :
    scaledCode h (rotateTotal (vecSpace k G) (fun a => a⁻¹) (scaledRotate h) s) =
      ((scaledCode h s).1.rotate 1, (scaledCode h s).2) := by
  obtain ⟨x, l, v⟩ := s
  cases l with
  | nil =>
    refine Prod.ext ?_ rfl
    simp [scaledCode, rotateTotal]
  | cons y l =>
    refine Prod.ext ?_ ?_
    · simp [scaledCode, rotateTotal, List.rotate_cons_succ]
    · change Line.val _ (scaledRotate h x y l v) * (h y⁻¹⁻¹ : k) =
        Line.val (x = (y :: l).prod) v * (h x⁻¹ : k)
      rw [scaledRotate_apply, Line.val_smul, inv_inv]
      change ((h x⁻¹ * (h y)⁻¹ : kˣ) : k) * Line.val (x = (y :: l).prod) v * (h y : k) = _
      rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel_right, mul_comm]

theorem scaledCode_iterate (h : G → kˣ) (n : ℕ) (s : Σ (x : G) (l : List G), vecSpace k G x l) :
    scaledCode h ((rotateTotal (vecSpace k G) (fun a => a⁻¹) (scaledRotate h))^[n] s) =
      ((scaledCode h s).1.rotate n, (scaledCode h s).2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', scaledCode_rotateTotal, ih, List.rotate_rotate]

theorem scaledRotate_iterate (h : G → kˣ) (x y : G) (l : List G) (v : vecSpace k G x (y :: l)) :
    (rotateTotal (vecSpace k G) (fun a => a⁻¹) (scaledRotate h))^[l.length + 2] ⟨x, y :: l, v⟩ =
      ⟨x, y :: l, v⟩ :=
  scaledCode_injective h (by
    rw [scaledCode_iterate]
    exact Prod.ext (List.rotate_length (x⁻¹ :: y :: l)) rfl)

theorem scaledRotate_split [DecidableEq G] (h : G → kˣ) (x y : G) (l₁ l₂ l₃ : List G) (z : G)
    (v : vecSpace k G x (y :: (l₁ ++ l₂ ++ l₃))) :
    LinearMap.rTensor (vecSpace k G z l₂)
        ((spaceCast (vecSpace k G) y⁻¹ (l := l₁ ++ z :: l₃ ++ [x⁻¹])
            (l' := l₁ ++ z :: (l₃ ++ [x⁻¹])) (by simp)).toLinearMap ∘ₗ
          (scaledRotate h x y (l₁ ++ z :: l₃)).toLinearMap)
        (splitComponent (vecSpace k G) vecSplit x (y :: l₁) l₂ l₃ rfl z v) =
      splitComponent (vecSpace k G) vecSplit y⁻¹ l₁ l₂ (l₃ ++ [x⁻¹]) (by simp) z
        (scaledRotate h x y (l₁ ++ l₂ ++ l₃) v) := by
  have e : ∀ l, (scaledRotate h x y l).toLinearMap =
      ((h x⁻¹ * (h y)⁻¹ : kˣ) : k) • (vecRotate x y l).toLinearMap := fun l =>
    LinearMap.ext (scaledRotate_apply h x y l)
  rw [e, LinearMap.comp_smul, LinearMap.rTensor_smul, LinearMap.smul_apply, vec_rotate_split,
    scaledRotate_apply, map_smul]

end Group

end ComplementaryLemmas.CyclicHomSystem

/-
Recognition of the specialised elliptic Hall algebra.
-/
import Canon.Lemmas.EllipticHall.Bracket
import Canon.Lemmas.EllipticHall.OrderedProducts

/-!
# Recognition of the specialised elliptic Hall algebra

An algebra with elements that have the bracket of the rescaled generators, generate it and have
linearly independent ordered products is the specialised elliptic Hall algebra.

## Main results

* `EllipticHall.DiagonalAlgebra.exists_algEquiv`: recognition of the algebra.
-/

noncomputable section

open EllipticHall EllipticHall.DiagonalAlgebra

variable {K : Type*} [Field K] (s : Kˣ)

/-- The rescaled generators generate. -/
theorem Supplements.adjoin_range_wVec (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) :
    Algebra.adjoin K (Set.range (wVec s)) = ⊤ := by
  let π : FreeAlgebra K Index →ₐ[K] DiagonalAlgebra s :=
    RingQuot.mkAlgHom K (IsHallRelation (diagonalTerm s))
  have h : (Algebra.adjoin K (Set.range (wVec s))).comap π = ⊤ := by
    rw [eq_top_iff, ← FreeAlgebra.adjoin_range_ι, Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    have hc : qDiff s (-(deg (x : ℤ × ℤ) : ℤ)) ≠ 0 :=
      qDiff_ne_zero s hs (by have := deg_pos x.2; omega)
    have e : (qDiff s (-(deg (x : ℤ × ℤ) : ℤ)))⁻¹ • wVec s x = π (FreeAlgebra.ι K x) := by
      rw [wVec, dif_neg x.2, inv_smul_smul₀ hc]
      rfl
    rw [SetLike.mem_coe, Subalgebra.mem_comap, ← e]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) _
  refine eq_top_iff.2 fun m _ => ?_
  obtain ⟨a, rfl⟩ : ∃ a, π a = m := RingQuot.mkAlgHom_surjective K (IsHallRelation _) m
  exact (h.ge trivial : a ∈ _)

/-- An algebra with elements that satisfy the bracket of all pairs, generate it and have
independent ordered monomials is the specialised elliptic Hall algebra. -/
theorem EllipticHall.DiagonalAlgebra.exists_algEquiv {A : Type*} [Ring A] [Algebra K A]
    (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) (P : ℤ × ℤ → A) (h0 : P 0 = 0)
    (hP : ∀ x y, P x * P y - P y * P x = qDiff s (det x y) • P (x + y))
    (hgen : Algebra.adjoin K (Set.range P) = ⊤)
    (r : ℤ × ℤ → ℤ × ℤ → Prop) [DecidableRel r] [Std.Total r] [IsTrans (ℤ × ℤ) r]
    (hind : LinearIndependent K fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
      (l.1.map P).prod) :
    ∃ e : DiagonalAlgebra s ≃ₐ[K] A, ∀ x, e (wVec s x) = P x := by
  have hc : ∀ {x : ℤ × ℤ}, x ≠ 0 → qDiff s (-(deg x : ℤ)) ≠ 0 := fun hx =>
    qDiff_ne_zero s hs (by have := deg_pos hx; omega)
  let F : FreeAlgebra K Index →ₐ[K] A :=
    FreeAlgebra.lift K fun x => (qDiff s (-(deg (x : ℤ × ℤ) : ℤ)))⁻¹ • P x
  have hF : ∀ x : Index, F (gen x) = (qDiff s (-(deg (x : ℤ × ℤ) : ℤ)))⁻¹ • P x :=
    fun x => FreeAlgebra.lift_ι_apply _ _
  let ψ : DiagonalAlgebra s →ₐ[K] A := RingQuot.liftAlgHom K ⟨F, fun {a b} hab => by
    induction hab using IsHallRelation.elim with
    | collinear x y h =>
      simp only [map_mul, hF, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      rw [smul_comm, sub_eq_zero.1 ((hP x y).trans (by rw [h, qDiff_zero, zero_smul]))]
    | triangle x y z hx h hz =>
      simp only [map_sub, map_mul, map_smul, diagonalTerm, hF, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul]
      rw [mul_comm (qDiff s (-(deg (x : ℤ × ℤ) : ℤ)))⁻¹, ← smul_sub, ← neg_sub (P x * P y), hP,
        smul_neg, ← neg_smul, smul_smul, hz]
      congr 1
      have h3 := hc (hz ▸ z.2 : (x : ℤ × ℤ) + y ≠ 0)
      have h1 := hc x.2
      have h2 := hc y.2
      field_simp
      linear_combination -triangle_coeff s hx h⟩
  have hψ : ∀ x, ψ (wVec s x) = P x := by
    intro x
    unfold wVec
    split_ifs with hx
    · simp [hx, h0]
    · rw [map_smul, show ψ (u s ⟨x, hx⟩) = F (gen ⟨x, hx⟩) from
        RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _, hF, smul_smul, mul_inv_cancel₀ (hc hx),
        one_smul]
  have hsurj : Function.Surjective ψ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact ⟨wVec s x, hψ x⟩
  have hinj : Function.Injective ψ := by
    refine Supplements.injective_of_linearIndependent (w_mul_w_sub s hs) r (dif_pos rfl)
      (Supplements.adjoin_range_wVec s hs) ψ.toLinearMap ?_
    simpa only [AlgHom.toLinearMap_apply, map_list_prod, List.map_map, Function.comp_def, hψ]
      using hind
  exact ⟨AlgEquiv.ofBijective ψ ⟨hinj, hsurj⟩, hψ⟩

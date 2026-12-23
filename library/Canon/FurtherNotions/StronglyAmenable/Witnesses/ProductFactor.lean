import Canon.Lemmas.VonNeumann.TracialAF.Compactness
import Canon.Lemmas.VonNeumann.TracialAF.OfTracial
import Canon.FurtherNotions.StronglyAmenable.Witnesses.ProductState

/-!
# The factor of the centralizer of a product state

The product state is a trace on its centralizer. In the Gelfand–Naimark–Segal construction of this
trace the elements of the centralizer at infinitely many sites generate a factor, and the operators
that are generated at some sites and commute with those at all but finitely many of them are the
elements of the centralizer at the remaining sites.

Both follow from one fact. Suppose that a vector has the same inner product with `x` and with
`s x s`, for the exchanges `s` of two sites of an infinite set `A`. Then each site of `A` can be
integrated out: `s` moves it away to a site that the vector hardly sees.

## Main definition

* `ComparisonTheorems.StronglyAmenable.ProductState.onSites S`: the elements of the centralizer at
  finitely many sites of `S`.

## Main results

* `ComparisonTheorems.StronglyAmenable.ProductState.exists_tracialData`: the trace on the centralizer.
* `ComparisonTheorems.StronglyAmenable.ProductState.isFactorB_onSites`: infinitely many sites generate a
  factor.
* `ComparisonTheorems.StronglyAmenable.ProductState.exists_eq_rep`: the relative commutants.
-/

open TensorTower
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace ComparisonTheorems.StronglyAmenable.ProductState

/-! ### The elements at some sites -/

/-- The elements of the centralizer at finitely many sites of `S`. -/
noncomputable def onSites (S : Set ℕ) : StarSubalgebra ℂ centralizer where
  carrier := {x | ∃ T : Finset ℕ, (T : Set ℕ) ⊆ S ∧ (x : TensorTower 2) ∈ loc 2 T}
  mul_mem' := by
    rintro x y ⟨T, hT, hx⟩ ⟨T', hT', hy⟩
    exact ⟨T ∪ T', by simp [hT, hT'], mul_mem (loc_mono Finset.subset_union_left hx)
      (loc_mono Finset.subset_union_right hy)⟩
  add_mem' := by
    rintro x y ⟨T, hT, hx⟩ ⟨T', hT', hy⟩
    exact ⟨T ∪ T', by simp [hT, hT'], add_mem (loc_mono Finset.subset_union_left hx)
      (loc_mono Finset.subset_union_right hy)⟩
  algebraMap_mem' c := ⟨∅, by simp, algebraMap_mem (loc 2 ∅) c⟩
  star_mem' := by
    rintro x ⟨T, hT, hx⟩
    exact ⟨T, hT, star_mem hx⟩

/-- More sites carry more elements. -/
theorem onSites_mono {S S' : Set ℕ} (h : S ⊆ S') : onSites S ≤ onSites S' := by
  rintro x ⟨T, hT, hx⟩
  exact ⟨T, hT.trans h, hx⟩

/-- The elements of the centralizer at the sites of a finite set. -/
theorem mem_onSites_coe {C : Finset ℕ} {x : centralizer} :
    x ∈ onSites (C : Set ℕ) ↔ (x : TensorTower 2) ∈ loc 2 C :=
  ⟨fun ⟨_, hT, hx⟩ => loc_mono (Finset.coe_subset.1 hT) hx, fun hx => ⟨C, subset_rfl, hx⟩⟩

/-- The elements of the centralizer at the sites of a finite set, as elements of the tensor power
at these sites. -/
noncomputable def toLoc (C : Finset ℕ) : onSites (C : Set ℕ) →ₗ[ℂ] loc 2 C where
  toFun x := ⟨x.1.1, mem_onSites_coe.1 x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The centralizer is a part of the tensor power. -/
theorem toLoc_injective (C : Finset ℕ) : Function.Injective (toLoc C) := fun _ _ h =>
  Subtype.ext (Subtype.ext (congrArg (fun z : loc 2 C => (z : TensorTower 2)) h))

/-- Finitely many sites carry a finite-dimensional algebra. -/
instance finiteDimensional_onSites (C : Finset ℕ) :
    FiniteDimensional ℂ (onSites (C : Set ℕ)) :=
  FiniteDimensional.of_injective (toLoc C) (toLoc_injective C)

/-- The exchange of two sites, in the centralizer. -/
noncomputable def exchange (a b : ℕ) : centralizer := ⟨swap a b, swap_mem_centralizer a b⟩

/-- The exchange of two sites is an involution. -/
theorem exchange_mul_exchange {a b : ℕ} (hab : a ≠ b) : exchange a b * exchange a b = 1 :=
  Subtype.ext (swap_mul_swap hab)

/-- The exchange of two sites is self-adjoint. -/
theorem star_exchange {a b : ℕ} (hab : a ≠ b) : star (exchange a b) = exchange a b :=
  Subtype.ext (star_swap hab)

/-- The exchange of two sites of `S` lies at the sites of `S`. -/
theorem exchange_mem_onSites {S : Set ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    exchange a b ∈ onSites S :=
  ⟨{a, b}, by simp [Set.insert_subset_iff, ha, hb], swap_mem (by simp) (by simp)⟩

/-- Integrating out a site, in the centralizer. -/
noncomputable def average (a : ℕ) (x : centralizer) : centralizer :=
  ⟨integrate a x, integrate_mem_centralizer x.2 a⟩

/-- Integrating out a site adds no other sites. -/
theorem average_mem_onSites {S : Set ℕ} {x : centralizer} (hx : x ∈ onSites S) (a : ℕ) :
    average a x ∈ onSites S := by
  obtain ⟨T, hT, hx⟩ := hx
  exact ⟨T, hT, loc_mono (Finset.erase_subset a T) (integrate_mem a hx)⟩

/-! ### The trace -/

/-- **The trace on the centralizer.** There are tracial data whose algebra is a quotient of the
centralizer and whose trace is the product state. -/
theorem exists_tracialData :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (D : TracialData K) (π : centralizer →⋆ₐ[ℂ] D.alg), Function.Surjective π ∧
        ∀ x, D.tr (π x) = state x := by
  obtain ⟨K, _, _, _, π, Ω, hπ, -⟩ := AlgebraicGNS.exists_gns.{0, 0} state state_star state_nonneg
    {a | star a * a * (star a * a) = star a * a} (by
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨T, X, rfl⟩ := exists_of x
      rw [Matrix.matrix_eq_sum_single X, map_sum]
      refine sum_mem fun p _ => ?_
      rw [map_sum]
      refine sum_mem fun q _ => ?_
      rw [← mul_one (X p q), ← smul_eq_mul, ← Matrix.smul_single, map_smul]
      refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
      simp [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single])
    (fun a ha => ⟨1, fun b => TracialData.re_mul_le_of_idempotent state state_nonneg ha b⟩)
  have hΩ : ∀ a, ⟪Ω, π a Ω⟫_ℂ = state a := fun a => by
    have h := hπ 1 a
    rwa [map_one, one_apply_eq_self, star_one, one_mul] at h
  have hΩ1 : ‖Ω‖ = 1 := by
    have h := hΩ 1
    rw [map_one, one_apply_eq_self, state_one] at h
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg Ω) two_ne_zero).1 ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
    exact Complex.one_re
  refine ⟨K, inferInstance, inferInstance, inferInstance,
    TracialData.ofVector (centralizer.map π) Ω hΩ1 ?_,
    (π.comp centralizer.subtype).codRestrict (centralizer.map π) fun x => ⟨x, x.2, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, -, rfl⟩
    show ⟪Ω, (π x * π y) Ω⟫_ℂ = ⟪Ω, (π y * π x) Ω⟫_ℂ
    rw [← map_mul, ← map_mul, hΩ, hΩ, hx]
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  · exact fun x => hΩ x

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {D : TracialData K} {π : centralizer →⋆ₐ[ℂ] D.alg} (hsurj : Function.Surjective π)
  (htr : ∀ x, D.tr (π x) = state x)

include htr in
/-- The trace on the centralizer is faithful. -/
theorem eq_zero_of_tr_eq_zero {x : centralizer} (h : D.tr (star (π x) * π x) = 0) : π x = 0 := by
  rw [← map_star, ← map_mul, htr] at h
  rw [show x = 0 from Subtype.ext (eq_zero_of_state_eq_zero h), map_zero]

variable {A S : Set ℕ} (hA : A.Infinite)

include hsurj htr hA

section Vector

variable {ζ : D.Space} (hζ : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x ∈ onSites S,
  ⟪ζ, D.vec (π (exchange a b * x * exchange a b))⟫_ℂ = ⟪ζ, D.vec (π x)⟫_ℂ)

include hζ

/-- **Integrating out a site.** A vector that does not see the exchanges of the sites of the
infinite set `A` has the same inner product with `x` and with the element in which a site of `A` is
integrated out. -/
theorem inner_vec_average {a : ℕ} (ha : a ∈ A) {x : centralizer} (hx : x ∈ onSites S) :
    ⟪ζ, D.vec (π x)⟫_ℂ = ⟪ζ, D.vec (π (average a x))⟫_ℂ := by
  rw [← sub_eq_zero, ← inner_sub_right, ← D.vec_sub, ← map_sub]
  obtain ⟨m, hm⟩ := exists_mem_loc_range (x : TensorTower 2)
  have hm' := integrate_mem a hm
  set z := x - average a x with hz
  have hzS : z ∈ onSites S := sub_mem hx (average_mem_onSites hx a)
  have hzm : (z : TensorTower 2) ∈ loc 2 (Finset.range m) :=
    sub_mem hm (loc_mono (Finset.erase_subset _ _) hm')
  have hz0 : integrate a z = 0 := by
    show integrate a (x - integrate a x) = 0
    rw [map_sub, integrate_of_notMem (Finset.notMem_erase a _) hm', sub_self]
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  have hC : 0 < ‖D.vec (π z)‖ + 1 := by positivity
  obtain ⟨y, hy⟩ := D.denseRange_vec.exists_dist_lt ζ (div_pos hε hC)
  obtain ⟨y, rfl⟩ := hsurj y
  obtain ⟨k, hk⟩ := exists_mem_loc_range (y : TensorTower 2)
  obtain ⟨n, hn, hn'⟩ := hA.exists_notMem_finset (Finset.range k ∪ Finset.range m ∪ {a})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hn'
  have han : a ≠ n := Ne.symm hn'.2
  have h1 : ⟪D.vec (π y), D.vec (π (exchange a n * z * exchange a n))⟫_ℂ = 0 := by
    rw [D.inner_vec, ← map_star, ← map_mul, htr]
    refine (state_mul_swap_mul_swap han hn'.1.1 hn'.1.2 (star_mem hk) hzm).trans ?_
    rw [hz0, mul_zero, map_zero]
  have h2 : ‖D.vec (π (exchange a n * z * exchange a n))‖ = ‖D.vec (π z)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    have h3 : star (exchange a n * z * exchange a n) * (exchange a n * z * exchange a n) =
        exchange a n * (star z * z * exchange a n) := by
      simp only [star_mul, star_exchange han, mul_assoc]
      rw [← mul_assoc (exchange a n) (exchange a n), exchange_mul_exchange han, one_mul]
    rw [D.norm_vec_sq, D.norm_vec_sq, ← map_star, ← map_star, ← map_mul, ← map_mul, h3, map_mul,
      D.tr_mul_comm, ← map_mul, mul_assoc, exchange_mul_exchange han, mul_one]
  calc ‖⟪ζ, D.vec (π z)⟫_ℂ‖
      = ‖⟪ζ - D.vec (π y), D.vec (π (exchange a n * z * exchange a n))⟫_ℂ‖ := by
        rw [inner_sub_left, h1, sub_zero, hζ a ha n hn han z hzS]
    _ ≤ ε / (‖D.vec (π z)‖ + 1) * ‖D.vec (π z)‖ := by
        rw [← h2]
        refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [← dist_eq_norm, h2]
        exact hy.le
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hC]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le

/-- Integrating out finitely many sites of `A`. -/
theorem exists_inner_vec_eq {T : Finset ℕ} (hT : (T : Set ℕ) ⊆ S) {x : centralizer}
    (hx : (x : TensorTower 2) ∈ loc 2 T) (R : Finset ℕ) (hR : (R : Set ℕ) ⊆ A) :
    ∃ y : centralizer, (y : TensorTower 2) ∈ loc 2 (T \ R) ∧
      ⟪ζ, D.vec (π x)⟫_ℂ = ⟪ζ, D.vec (π y)⟫_ℂ ∧ ∀ T' : Finset ℕ, Disjoint T' R →
        ∀ z ∈ loc 2 T', state (z * y) = state (z * x) := by
  induction R using Finset.induction_on with
  | empty => exact ⟨x, by rwa [Finset.sdiff_empty], rfl, fun _ _ _ _ => rfl⟩
  | insert a R ha ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hR
    obtain ⟨y, hy, h1, h2⟩ := ih hR.2
    refine ⟨average a y, ?_, h1.trans (inner_vec_average hsurj htr hA hζ hR.1
      ⟨T \ R, (Finset.coe_subset.2 Finset.sdiff_subset).trans hT, hy⟩), fun T' hT' z hz => ?_⟩
    · rw [Finset.sdiff_insert]
      exact integrate_mem a hy
    · rw [Finset.disjoint_insert_right] at hT'
      exact (state_mul_integrate hT'.1 hz y).trans (h2 T' hT'.2 z hz)

/-- A vector in the closure of the elements at the sites of `S`, where `S` has finitely many sites
outside `A`, is an element at these finitely many sites when it does not see the exchanges of the
sites of `A`. -/
theorem exists_eq_vec {C : Finset ℕ} (hCS : S ⊆ A ∪ C) (hC : (C : Set ℕ) ⊆ S)
    (hcl : ζ ∈ closure (D.vec '' ((onSites S).map π : Set D.alg))) :
    ∃ x ∈ onSites (C : Set ℕ), ζ = D.vec (π x) := by
  let f : centralizer →ₗ[ℂ] D.Space :=
    { toFun := fun x => D.vec (π x)
      map_add' := fun x y => by rw [map_add, D.vec_add]
      map_smul' := fun c x => by rw [map_smul, D.vec_smul, RingHom.id_apply] }
  let V := (onSites (C : Set ℕ)).toSubalgebra.toSubmodule.map f
  let U := (onSites S).toSubalgebra.toSubmodule.map f
  have : FiniteDimensional ℂ (onSites (C : Set ℕ)).toSubalgebra.toSubmodule :=
    finiteDimensional_onSites C
  have hVU : V ≤ U := Submodule.map_mono fun x hx => onSites_mono hC hx
  have hU : ζ ∈ U.topologicalClosure := by
    refine closure_mono ?_ hcl
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  obtain ⟨p, hp, hpζ⟩ := Submodule.mem_map.1 (Submodule.starProjection_apply_mem V ζ)
  refine ⟨p, hp, sub_eq_zero.1 ?_⟩
  have hη : ζ - D.vec (π p) ∈ U.topologicalClosure :=
    sub_mem hU (U.le_topologicalClosure (hVU ⟨p, hp, rfl⟩))
  have hη' : ζ - D.vec (π p) ∈ Uᗮ := by
    rintro _ ⟨x, ⟨T, hT, hx⟩, rfl⟩
    obtain ⟨y, hy, h1, h2⟩ := exists_inner_vec_eq hsurj htr hA hζ hT hx (T \ C) fun a ha =>
      (hCS (hT (Finset.mem_sdiff.1 ha).1)).resolve_right (Finset.mem_sdiff.1 ha).2
    rw [Finset.sdiff_sdiff_self_left] at hy
    have h3 : ⟪D.vec (π p), D.vec (π x)⟫_ℂ = ⟪D.vec (π p), D.vec (π y)⟫_ℂ := by
      rw [D.inner_vec, D.inner_vec, ← map_star, ← map_mul, ← map_mul, htr, htr]
      exact (h2 C Finset.disjoint_sdiff _ (star_mem (mem_onSites_coe.1 hp))).symm
    refine inner_eq_zero_symm.1 ?_
    show ⟪ζ - D.vec (π p), D.vec (π x)⟫_ℂ = 0
    rw [inner_sub_left, h1, h3, ← inner_sub_left, show D.vec (π p) = V.starProjection ζ from hpζ]
    exact V.starProjection_inner_eq_zero ζ _
      ⟨y, mem_onSites_coe.2 (loc_mono Finset.inter_subset_right hy), rfl⟩
  rw [← U.orthogonal_closure] at hη'
  exact (Submodule.mem_bot ℂ).1 (U.topologicalClosure.inf_orthogonal_eq_bot.le ⟨hη, hη'⟩)

end Vector

/-! ### The factor and the relative commutants -/

/-- **A factor.** The elements of the centralizer at infinitely many sites generate a factor. -/
theorem isFactorB_onSites : (D.subAlg ((onSites A).map π)).IsFactorB := by
  refine TracialData.isFactor_subAlg _ fun ζ hζ hc => ?_
  have hfix : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ x ∈ onSites A,
      ⟪ζ, D.vec (π (exchange a b * x * exchange a b))⟫_ℂ = ⟪ζ, D.vec (π x)⟫_ℂ :=
    fun a ha b hb hab x hx => by
      have he := exchange_mem_onSites ha hb
      have h := hc _ ⟨_, he, rfl⟩ _ ⟨_, mul_mem hx he, rfl⟩
      have h2 : π (x * exchange a b) * π (exchange a b) = π x := by
        rw [← map_mul, mul_assoc, exchange_mul_exchange hab, mul_one]
      rw [mul_assoc, map_mul]
      exact h.trans (by rw [← h2]; rfl)
  obtain ⟨x, hx, rfl⟩ := exists_eq_vec (S := A) (C := ∅) hsurj htr hA hfix (by simp) (by simp) hζ
  have hx' := mem_onSites_coe.1 hx
  rw [loc_empty, StarSubalgebra.mem_bot] at hx'
  obtain ⟨c, hc⟩ := hx'
  refine ⟨c, ?_⟩
  rw [show x = c • 1 from Subtype.ext (hc.symm.trans (Algebra.algebraMap_eq_smul_one c)), map_smul,
    map_one, D.vec_smul]
  rfl

/-- **The relative commutants.** An operator that is generated at the sites of `A` and finitely many
further sites, and commutes with the elements at the sites of `A`, is an element at the further
sites. -/
theorem exists_eq_rep {C : Finset ℕ} {y : D.Space →L[ℂ] D.Space}
    (hy : y ∈ D.subAlg ((onSites (A ∪ C)).map π))
    (hc : ∀ x ∈ onSites A, D.rep (π x) * y = y * D.rep (π x)) :
    ∃ x ∈ onSites (C : Set ℕ), y = D.rep (π x) := by
  have hyV := TracialData.subAlg_le_vnAlg _ hy
  obtain ⟨x, hx, h⟩ := exists_eq_vec (ζ := y D.Ω) (S := A ∪ C) hsurj htr hA
    (fun a ha b hb hab x _ => by
      have h := TracialData.inner_vec_star_mul_apply_Ω hyV (hc _ (exchange_mem_onSites ha hb))
        (π (x * exchange a b))
      rw [← map_star, star_exchange hab, ← map_mul, ← map_mul, mul_assoc x,
        exchange_mul_exchange hab, mul_one, ← mul_assoc] at h
      rw [← inner_conj_symm, h, inner_conj_symm])
    subset_rfl Set.subset_union_right (TracialData.apply_Ω_mem_closure hy)
  exact ⟨x, hx, D.eq_of_apply_Ω_eq hyV (D.rep_mem_vnAlg _) (by rw [h, D.rep_Ω])⟩

end ComparisonTheorems.StronglyAmenable.ProductState

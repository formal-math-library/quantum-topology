/-
The orders of the poles of functions with one pole on a compact Riemann surface.
-/
import Canon.Lemmas.ComplementaryLemmas.PoleOrderBasis.Basis
import Canon.Lemmas.FurtherProofs.UnitaryBundles.RiemannRoch
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension

/-!
# The orders of the poles of functions with one pole

On a compact connected Riemann surface of genus `g` all numbers but `g` are orders of the pole at
`Q` of a function that is holomorphic off `Q`. On a torus `1` is the only exception.

## Main results

* `ComplementaryLemmas.PoleOrderBasis.encard_compl_poleOrders`: the number of the missing orders.
* `ComplementaryLemmas.PoleOrderBasis.poleOrders_eq_of_genus_eq_one`: the orders on a torus.
-/

open Filter Module RiemannSurface Set
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.PoleOrderBasis

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c : BoundaryCoordinates X 1}

/-- The functions with a pole of order at most `N`, in terms of their expansions. -/
theorem mem_riemannRochSpace_single (φ : functionsRegularAway (c.point 0)) (N : ℕ) :
    φ.1 ∈ riemannRochSpace (Finsupp.single (c.point 0) (N : ℤ)) ↔
      ∀ m : ℤ, m < -N → (expansion c φ).coeff m = 0 := by
  obtain ⟨φ, hφ⟩ := φ
  obtain ⟨n, f, rfl, hf, hn⟩ := mem_functionsRegularAway.1 hφ
  have h := Laurent.meromorphicOrderAt_eq_orderTop (hasLaurentSeriesAt_expansion ⟨_, hφ⟩ rfl)
  rw [coe_mem_riemannRochSpace hf]
  constructor
  · intro h1 m hm
    have h2 := h1 (c.point 0)
    rw [order_point, h, HahnSeries.le_orderTop_iff_forall, Finsupp.single_eq_same] at h2
    exact h2 m (WithTop.coe_lt_coe.2 hm)
  · intro h1 P
    by_cases hP : P = c.point 0
    · subst hP
      rw [order_point, h, HahnSeries.le_orderTop_iff_forall, Finsupp.single_eq_same]
      exact fun m hm => h1 m (WithTop.coe_lt_coe.1 hm)
    · simpa [Finsupp.single_apply, Ne.symm hP] using hn P

/-- The order of the pole of a function is in the list. -/
theorem mem_poleOrders_of_order {n : ℕ} {f : X → ℂ}
    (hf : (f : Germ (codiscrete X) ℂ) ∈ functionsRegularAway (c.point 0))
    (h : order f (c.point 0) = ((-n : ℤ) : WithTop ℤ)) : n ∈ poleOrders (laurentSubspace c) := by
  rw [order_point, Laurent.meromorphicOrderAt_eq_orderTop (hasLaurentSeriesAt_expansion ⟨_, hf⟩
    rfl)] at h
  exact mem_poleOrders ((range_expansion c).le ⟨_, rfl⟩) (HahnSeries.coeff_orderTop_ne h)
    fun m hm => HahnSeries.coeff_eq_zero_of_lt_orderTop (h ▸ WithTop.coe_lt_coe.2 hm)

/-- The orders in terms of functions. -/
theorem mem_poleOrders_iff {n : ℕ} : n ∈ poleOrders (laurentSubspace c) ↔
    ∃ f : X → ℂ, RiemannSurface.MeromorphicOn f univ ∧ (∀ P ≠ c.point 0, 0 ≤ order f P) ∧
      order f (c.point 0) = ((-n : ℤ) : WithTop ℤ) := by
  constructor
  · rintro ⟨F, hF, h1, h2⟩
    rw [← range_expansion] at hF
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := hF
    obtain ⟨m, f, rfl, hf, hm⟩ := mem_functionsRegularAway.1 hφ
    refine ⟨f, hf, fun P hP => by simpa [Finsupp.single_apply, Ne.symm hP] using hm P, ?_⟩
    rw [order_point, Laurent.meromorphicOrderAt_eq_orderTop (hasLaurentSeriesAt_expansion
      ⟨_, hφ⟩ rfl)]
    exact le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero))
      (HahnSeries.le_orderTop_iff_forall.2 fun m hm => h2 m (WithTop.coe_lt_coe.1 hm))
  · rintro ⟨f, hf, h1, h2⟩
    refine mem_poleOrders_of_order (mem_functionsRegularAway.2 ⟨n,
      (coe_mem_riemannRochSpace hf).2 fun P => ?_⟩) h2
    by_cases hP : P = c.point 0
    · rw [hP, h2, Finsupp.single_eq_same]
    · simpa [Finsupp.single_apply, Ne.symm hP] using h1 P hP

/-- The orders are closed under addition. -/
theorem add_mem_poleOrders {m n : ℕ} (hm : m ∈ poleOrders (laurentSubspace c))
    (hn : n ∈ poleOrders (laurentSubspace c)) : m + n ∈ poleOrders (laurentSubspace c) := by
  rw [mem_poleOrders_iff] at hm hn ⊢
  obtain ⟨f, hf, hf1, hf2⟩ := hm
  obtain ⟨g, hg, hg1, hg2⟩ := hn
  have h (P : X) : order (f * g) P = order f P + order g P :=
    meromorphicOrderAt_mul (hf P trivial) (hg P trivial)
  refine ⟨f * g, fun P _ => (hf P trivial).mul (hg P trivial), fun P hP => ?_, ?_⟩
  · rw [h]
    exact add_nonneg (hf1 P hP) (hg1 P hP)
  · rw [h, hf2, hg2, ← WithTop.coe_add, Nat.cast_add, neg_add]

variable [CompactSpace X] [ConnectedSpace X]

/-- The functions with a pole of order at most `N` are spanned by those members of the basis. -/
theorem riemannRochSpace_single_eq_span (N : ℕ) :
    riemannRochSpace (Finsupp.single (c.point 0) (N : ℤ)) =
      Submodule.span ℂ (range fun n : {n : poleOrders (laurentSubspace c) // (n : ℕ) ≤ N} =>
        (basis c n : Germ (codiscrete X) ℂ)) := by
  refine le_antisymm (fun φ hφ => ?_) (Submodule.span_le.2 ?_)
  · have h := (mem_riemannRochSpace_single (c := c) ⟨φ, mem_functionsRegularAway.2 ⟨N, hφ⟩⟩ N).1 hφ
    set ψ : functionsRegularAway (c.point 0) := ⟨φ, mem_functionsRegularAway.2 ⟨N, hφ⟩⟩
    rw [show φ = (functionsRegularAway (c.point 0)).subtype ψ from rfl,
      ← (basis c).linearCombination_repr ψ, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun n hn => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨n, ?_⟩, rfl⟩)
    by_contra hN
    exact Finsupp.mem_support_iff.1 hn (h _ (by omega))
  · rintro _ ⟨⟨n, hn⟩, rfl⟩
    exact (mem_riemannRochSpace_single _ N).2 fun m hm =>
      coeff_expansion_basis_of_lt n (by omega)

/-- The number of orders up to `N`. -/
theorem finrank_riemannRochSpace_single (N : ℕ) :
    finrank ℂ (riemannRochSpace (Finsupp.single (c.point 0) (N : ℤ))) =
      (poleOrders (laurentSubspace c) ∩ Iic N).ncard := by
  let e := Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ poleOrders (laurentSubspace c)) (· ≤ N)
  have : Fintype {n : poleOrders (laurentSubspace c) // (n : ℕ) ≤ N} :=
    have : Finite {n // n ∈ poleOrders (laurentSubspace c) ∧ n ≤ N} :=
      ((finite_Iic N).subset fun _ h => h.2).to_subtype
    have := Finite.of_equiv _ e.symm
    Fintype.ofFinite _
  rw [riemannRochSpace_single_eq_span, finrank_span_eq_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr e]
  · rfl
  · exact ((basis c).linearIndependent.comp (Subtype.val : {n : poleOrders (laurentSubspace c) //
      (n : ℕ) ≤ N} → _) Subtype.val_injective).map' (functionsRegularAway (c.point 0)).subtype
        (Submodule.ker_subtype _)

/-- **The missing orders.** On a surface of genus `g` all numbers but `g` are orders of poles. -/
theorem encard_compl_poleOrders :
    (poleOrders (laurentSubspace c))ᶜ.encard = Surface.genus X := by
  rw [← StableMappingClass.Moduli.finrank_holomorphicOneForms]
  obtain ⟨d, hd⟩ := exists_forall_finrank_riemannRochSpace (X := X)
  have h (N : ℕ) (hN : d ≤ N) : ((poleOrders (laurentSubspace c))ᶜ ∩ Iic N).ncard =
      finrank ℂ (holomorphicOneForms X) := by
    have h1 := hd (Finsupp.single (c.point 0) (N : ℤ)) (by simpa using hN)
    rw [finrank_riemannRochSpace_single, Finsupp.degree_single] at h1
    have h2 := ncard_inter_add_ncard_sdiff_eq_ncard (Iic N) (poleOrders (laurentSubspace c))
      (finite_Iic N)
    rw [inter_comm, sdiff_eq_compl_inter] at h2
    have h3 : (Iic N).ncard = N + 1 := by
      rw [ncard_eq_toFinset_card']
      simp
    omega
  have h1 : (poleOrders (laurentSubspace c))ᶜ ⊆ Iic d.toNat := fun n hn => by
    by_contra hnd
    rw [mem_Iic, not_le] at hnd
    have h2 : (poleOrders (laurentSubspace c))ᶜ ∩ Iic d.toNat =
        (poleOrders (laurentSubspace c))ᶜ ∩ Iic n :=
      eq_of_subset_of_ncard_le (inter_subset_inter_right _ (Iic_subset_Iic.2 hnd.le))
        (by rw [h _ (by omega), h _ (by omega)]) ((finite_Iic n).inter_of_right _)
    exact hnd.not_ge (h2.ge ⟨hn, mem_Iic.2 le_rfl⟩).2
  rw [← h d.toNat (by omega), inter_eq_left.2 h1, ((finite_Iic _).subset h1).cast_ncard_eq]

/-- On a surface with handles no function has a simple pole and no other. -/
theorem one_notMem_poleOrders (h : Surface.genus X ≠ 0) :
    1 ∉ poleOrders (laurentSubspace c) := fun h1 => by
  have h2 (n : ℕ) : n ∈ poleOrders (laurentSubspace c) := by
    induction n with
    | zero => exact mem_poleOrders_iff.2 ⟨fun _ => 1, fun P _ => MeromorphicAt.const 1 _,
        fun P _ => by simp [order, Function.comp_def, meromorphicOrderAt_const], by
          simp [order, Function.comp_def, meromorphicOrderAt_const]⟩
    | succ n ih => exact add_mem_poleOrders ih h1
  have h3 := encard_compl_poleOrders (c := c)
  rw [eq_univ_of_forall h2, compl_univ, encard_empty] at h3
  exact h (by exact_mod_cast h3.symm)

/-- **The orders on a torus** are all numbers but `1`. -/
theorem poleOrders_eq_of_genus_eq_one (h : Surface.genus X = 1) :
    poleOrders (laurentSubspace c) = {1}ᶜ := by
  have h1 := encard_compl_poleOrders (c := c)
  rw [h, Nat.cast_one, encard_eq_one] at h1
  obtain ⟨n, hn⟩ := h1
  have h2 : 1 ∈ (poleOrders (laurentSubspace c))ᶜ := one_notMem_poleOrders (by omega)
  rw [hn, mem_singleton_iff] at h2
  rw [← compl_compl (poleOrders _), hn, h2]

end ComplementaryLemmas.PoleOrderBasis

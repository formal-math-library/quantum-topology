/-
The order of the absolute module and the first elementary ideal of the relative module.
-/
import Canon.Lemmas.Alexander.MultiFoxCrowell
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.RingTheory.FittingMatrix
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Orders of the Alexander module and the universal crossed homomorphism

Let `G` be finitely generated, `pr` a homomorphism onto a free abelian group `H` of rank at least
two, and `A` a module over `ℤ[H]` with a universal crossed homomorphism over `pr`.  A free
presentation of `G` gives a relation matrix of `A`, the matrix of Fox derivatives, so the orders
of the Alexander module of `(G, pr)` are the greatest common divisors of the first elementary
ideal of any relation matrix of `A`.

* `Alexander.McMullen.ker_linearCombination_eq_multiRel`: Fox derivatives present `A`.
* `Alexander.McMullen.isOrder_multiModule_iff_elementaryIdeal`: the comparison.
-/

universe u v

namespace Alexander.McMullen

open AddMonoidAlgebra

variable {G : Type u} [Group G] {H : Type} [AddCommGroup H] {pr : G →* Multiplicative H}
  {A : Type v} [AddCommGroup A] [_root_.Module (AddMonoidAlgebra ℤ H) A] {c : G → A}

/-- A crossed homomorphism vanishes at `1`. -/
theorem crossed_one
    (hc : ∀ g h, c (g * h) = c g + single (pr g).toAdd (1 : ℤ) • c h) : c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, map_one, toAdd_one, ← one_def, one_smul] at h
  simpa using h

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A crossed homomorphism is the linear image of the free differential of a word. -/
theorem linearCombination_multiRow (π : FreeGroup α →* G)
    (hc : ∀ g h, c (g * h) = c g + single (pr g).toAdd (1 : ℤ) • c h) (w : FreeGroup α) :
    Fintype.linearCombination (AddMonoidAlgebra ℤ H) (fun j => c (π (FreeGroup.of j)))
      (multiRow (pr.comp π) w) = c (π w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [multiRow_one, map_zero, map_one, crossed_one hc]
  | of a => rw [multiRow_of, Fintype.linearCombination_apply_single, one_smul]
  | inv_of a ha =>
    have h := hc (π (FreeGroup.of a))⁻¹ (π (FreeGroup.of a))
    rw [inv_mul_cancel, crossed_one hc] at h
    rw [multiRow_inv, map_neg, map_smul, ha, map_inv π, eq_neg_of_add_eq_zero_left h.symm,
      MonoidHom.comp_apply, map_inv π]
  | mul x y hx hy => rw [multiRow_mul, map_add, map_smul, hx, hy, map_mul, hc]; rfl

/-- **Fox derivatives present the universal target.** -/
theorem ker_linearCombination_eq_multiRel {G : Type} [Group G] {pr : G →* Multiplicative H}
    {A : Type v} [AddCommGroup A] [_root_.Module (AddMonoidAlgebra ℤ H) A] {c : G → A}
    (hc : ∀ g h, c (g * h) = c g + single (pr g).toAdd (1 : ℤ) • c h)
    (huniv : ∀ (N : Type) [AddCommGroup N] [_root_.Module (AddMonoidAlgebra ℤ H) N] (f : G → N),
      (∀ g h, f (g * h) = f g + single (pr g).toAdd (1 : ℤ) • f h) →
      ∃ L : A →ₗ[AddMonoidAlgebra ℤ H] N, ∀ g, L (c g) = f g)
    {ι : Type*} (r : ι → FreeGroup α) (π : FreeGroup α →* G) (hπ : Function.Surjective π)
    (hker : π.ker = Subgroup.normalClosure (Set.range r)) :
    LinearMap.ker (Fintype.linearCombination (AddMonoidAlgebra ℤ H)
      (fun j => c (π (FreeGroup.of j)))) = multiRel r (pr.comp π) := by
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨L, hL⟩ := huniv ((α → AddMonoidAlgebra ℤ H) ⧸ multiRel r (pr.comp π))
      (fun g => Submodule.Quotient.mk (multiRow (pr.comp π) (Function.surjInv hπ g)))
      (fun g h => by
        rw [quotMk_multiRow_eq r π pr hker (w := Function.surjInv hπ (g * h))
          (w' := Function.surjInv hπ g * Function.surjInv hπ h)
          (by rw [map_mul, Function.surjInv_eq hπ, Function.surjInv_eq hπ, Function.surjInv_eq hπ]),
          multiRow_mul, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
          MonoidHom.comp_apply, Function.surjInv_eq hπ])
    have h : L ∘ₗ Fintype.linearCombination (AddMonoidAlgebra ℤ H)
        (fun j => c (π (FreeGroup.of j))) = (multiRel r (pr.comp π)).mkQ := by
      refine LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_
      change L (Fintype.linearCombination _ _ (Pi.single j 1)) =
        Submodule.Quotient.mk (Pi.single j 1)
      rw [Fintype.linearCombination_apply_single, one_smul, hL, ← multiRow_of (pr.comp π) j]
      exact quotMk_multiRow_eq r π pr hker (Function.surjInv_eq hπ _)
    rw [← (multiRel r (pr.comp π)).ker_mkQ, ← h]
    exact LinearMap.mem_ker.2 (by rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero])
  · rintro _ ⟨i, rfl⟩
    have h1 : π (r i) = 1 := MonoidHom.mem_ker.1 (hker ▸ Subgroup.subset_normalClosure ⟨i, rfl⟩)
    exact (linearCombination_multiRow π hc (r i)).trans (by rw [h1, crossed_one hc])

/-- **The comparison.**  The orders of the Alexander module of `(G, pr)` are the greatest common
divisors of the first elementary ideal of a relation matrix of the universal target of crossed
homomorphisms over `pr`. -/
theorem isOrder_multiModule_iff_elementaryIdeal {G : Type} [Group G]
    [Module.Free ℤ H] [Module.Finite ℤ H] (hH : 2 ≤ Module.finrank ℤ H) (hG : Group.FG G)
    {pr : G →* Multiplicative H} (hpr : Function.Surjective pr)
    {A : Type v} [AddCommGroup A] [_root_.Module (AddMonoidAlgebra ℤ H) A] {c : G → A}
    (hc : ∀ g h, c (g * h) = c g + single (pr g).toAdd (1 : ℤ) • c h)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) = ⊤)
    (huniv : ∀ (N : Type) [AddCommGroup N] [_root_.Module (AddMonoidAlgebra ℤ H) N] (f : G → N),
      (∀ g h, f (g * h) = f g + single (pr g).toAdd (1 : ℤ) • f h) →
      ∃ L : A →ₗ[AddMonoidAlgebra ℤ H] N, ∀ g, L (c g) = f g)
    {s : ℕ} {κ : Type*} (B : Matrix κ (Fin s) (AddMonoidAlgebra ℤ H))
    (P : (Fin s → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H] A) (hP : Function.Surjective P)
    (hker : LinearMap.ker P = Submodule.span (AddMonoidAlgebra ℤ H) (Set.range B))
    (d : AddMonoidAlgebra ℤ H) :
    _root_.Module.IsOrderB (AddMonoidAlgebra ℤ H) (MultiModule pr hpr) d ↔
      B.elementaryIdeal 1 ≤ Ideal.span {d} ∧
        ∀ e : AddMonoidAlgebra ℤ H, B.elementaryIdeal 1 ≤ Ideal.span {e} → e ∣ d := by
  classical
  obtain ⟨S, _, π, hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 hG
  have := Fintype.ofFinite S
  let r : π.ker → FreeGroup S := Subtype.val
  have hπker : π.ker = Subgroup.normalClosure (Set.range r) := by
    rw [show Set.range r = (π.ker : Set (FreeGroup S)) from Subtype.range_coe]
    exact (Subgroup.normalClosure_eq_self π.ker).symm
  set P₀ := Fintype.linearCombination (AddMonoidAlgebra ℤ H) fun j => c (π (FreeGroup.of j))
  have hP₀ : Function.Surjective P₀ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    obtain ⟨w, rfl⟩ := hπ g
    exact ⟨_, linearCombination_multiRow π hc w⟩
  rw [Matrix.elementaryIdeal_eq_of_surjective B (multiMatrix r (pr.comp π)) P P₀ hP hP₀ hker
    (ker_linearCombination_eq_multiRel hc huniv r π hπ hπker) 1]
  let n := Module.finrank ℤ H
  let e : (Fin n → ℤ) ≃+ H := (Module.finBasis ℤ H).equivFun.symm.toAddEquiv
  let E : AddMonoidAlgebra ℤ (Fin n → ℤ) ≃+* AddMonoidAlgebra ℤ H :=
    AddMonoidAlgebra.mapDomainRingEquiv ℤ e
  have : IsDomain (AddMonoidAlgebra ℤ H) :=
    E.symm.toMulEquiv.isDomain (AddMonoidAlgebra ℤ (Fin n → ℤ))
  have : UniqueFactorizationMonoid (AddMonoidAlgebra ℤ H) :=
    E.toMulEquiv.uniqueFactorizationMonoid (uniqueFactorizationMonoid_int_pi n)
  have : IsGCDMonoid (AddMonoidAlgebra ℤ H) :=
    nonempty_normalizedGCDMonoid_iff_isGCDMonoid.1 inferInstance
  have := isNoetherianRing_int_pi n
  have : IsNoetherianRing (AddMonoidAlgebra ℤ H) := isNoetherianRing_of_ringEquiv _ E
  obtain ⟨a₁, ha₁⟩ := hpr (Multiplicative.ofAdd (e (Pi.single ⟨0, by omega⟩ 1)))
  obtain ⟨a₂, ha₂⟩ := hpr (Multiplicative.ofAdd (e (Pi.single ⟨1, by omega⟩ 1)))
  obtain ⟨g₁, rfl⟩ := hπ a₁
  obtain ⟨g₂, rfl⟩ := hπ a₂
  refine isOrder_multiModule_iff_of_isRelPrime r π pr hπ hπker hpr g₁ g₂ ?_ d
  have hE : ∀ a : Fin n → ℤ, E (single a (1 : ℤ) - 1) =
      single (e a) (1 : ℤ) - 1 := fun a => by
    rw [map_sub, map_one]
    simp [E]
  have key := isRelPrime_single_sub_one (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff])
  rw [ha₁, ha₂, toAdd_ofAdd, toAdd_ofAdd, ← hE, ← hE]
  intro x h1 h2
  exact (isUnit_map_iff E.symm x).1
    (key (by simpa using map_dvd E.symm h1) (by simpa using map_dvd E.symm h2))

end Alexander.McMullen

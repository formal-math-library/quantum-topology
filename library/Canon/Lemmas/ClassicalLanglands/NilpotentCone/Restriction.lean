/-
Chevalley restriction for a Lie algebra with a root-spanned subspace.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.CartanConjugate
import Canon.Lemmas.InvariantTheory.Restriction.Cone
import Canon.Lemmas.InvariantTheory.Restriction.PolynomialFunctions

/-!
# Restriction of invariants to a root-spanned subspace

Let a group act by automorphisms on a finite-dimensional Lie algebra, realising the exponentials
of root vectors, and let `c` be a root-spanned subspace.  An invariant polynomial function is
determined by its restriction to `c`.  If a linear family of endomorphisms has invariant
characteristic polynomial and eigenvalues that span the dual of `c`, then every polynomial function
on `c` fixed by the stabiliser of `c` is such a restriction, and the homogeneous
invariants of positive degree vanish exactly where the family is nilpotent.

## Main results

* `LieAlgebra.IsRootSpanned.eq_zero_of_forall_eq_zero`: injectivity.
* `LieAlgebra.IsRootSpanned.exists_mem_polynomialInvariantFunctions_eq`: surjectivity.
* `LieAlgebra.IsRootSpanned.forall_invariant_eq_zero_iff_isNilpotent`: the null cone.
-/

open Module MvPolynomial

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {Γ : Type*} [Group Γ] {ρ : Representation K Γ L}
  {c : Submodule K L} {m : ℕ} {e : Fin m → L} {α : Fin m → Dual K c}

omit [FiniteDimensional K L] in
/-- A point carrying a regular element of the subspace back into it carries the subspace into
itself. -/
theorem IsRootSpanned.apply_mem_of_apply_mem (hc : IsRootSpanned c e α) [FiniteDimensional K c]
    (hρ : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆) {g : Γ} {x : c} (hx : ∀ l, α l x ≠ 0)
    (hgx : ρ g (x : L) ∈ c) {z : L} (hz : z ∈ c) : ρ g z ∈ c := by
  have hinv : ∀ z ∈ c, ρ g⁻¹ z ∈ c := fun z hz => hc.mem_of_lie_eq_zero hx <| by
    rw [← Representation.inv_self_apply ρ g (x : L), ← hρ,
      show ⁅ρ g (x : L), z⁆ = 0 from hc.lie_eq_zero ⟨_, hgx⟩ ⟨z, hz⟩, map_zero]
  have hinj : Function.Injective ((ρ g⁻¹).restrict hinv) := fun a b h => Subtype.ext <| by
    have := congrArg (fun u : c => ρ g (u : L)) h
    simpa using this
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨z, hz⟩
  rw [show z = ρ g⁻¹ (w : L) from (congrArg Subtype.val hw).symm, Representation.self_inv_apply]
  exact w.2

variable [CharZero K] [IsAlgClosed K]

/-- **Injectivity**: an invariant function that vanishes on the subspace vanishes. -/
theorem IsRootSpanned.eq_zero_of_forall_eq_zero (hexp : HasExponentials ρ)
    (hc : IsRootSpanned c e α) {F : L → K} (hF : F ∈ ρ.polynomialInvariantFunctions)
    (h0 : ∀ x ∈ c, F x = 0) : F = 0 := by
  let b := Module.finBasis K L
  obtain ⟨Q, rfl⟩ := b.exists_polynomialFunctionHom_eq hF.1
  obtain ⟨P, hP, hlift⟩ := hc.exists_ne_zero_forall_exists_conj hexp b
  suffices h : P * Q = 0 by rw [(mul_eq_zero.1 h).resolve_left hP, map_zero]
  refine MvPolynomial.funext fun v => ?_
  rw [map_mul, map_zero]
  by_cases hv : eval v P = 0
  · rw [hv, zero_mul]
  obtain ⟨g, x, -, hgx⟩ := hlift (b.equivFun.symm v) (by rwa [LinearEquiv.apply_symm_apply])
  have hQ := hF.2 g (x : L)
  rw [hgx, h0 _ x.2] at hQ
  rw [b.polynomialFunctionHom_apply, LinearEquiv.apply_symm_apply] at hQ
  rw [hQ, mul_zero]

variable {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  {π : L →ₗ[K] Module.End K U}

omit [FiniteDimensional K L] [CharZero K] in
/-- Every polynomial on the subspace is integral over the restricted coefficients of the
characteristic polynomial. -/
theorem isIntegral_restriction {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Basis ι K L) (bc : Basis κ K c) {s : Set (Dual K c)} (hs : Submodule.span K s = ⊤)
    (hroot : ∀ μ ∈ s, ∀ x : c, (π x).charpoly.IsRoot (μ x)) (f : MvPolynomial κ K) :
    IsIntegral ((charpolyCoeffs (π ∘ₗ b.equivFun.symm.toLinearMap)).map
      (linearPullback (b.equivFun.toLinearMap ∘ₗ c.subtype ∘ₗ bc.equivFun.symm.toLinearMap))) f := by
  refine isIntegral_map_linearPullback_charpolyCoeffs
    (s := (LinearMap.lcomp K K bc.equivFun.symm.toLinearMap) '' s) ?_ ?_ f
  · rw [Submodule.span_image, hs, Submodule.map_top, LinearMap.range_eq_top]
    intro μ
    exact ⟨μ ∘ₗ bc.equivFun.toLinearMap, LinearMap.ext fun x =>
      congrArg μ (bc.equivFun.apply_symm_apply x)⟩
  · rintro _ ⟨μ, hμ, rfl⟩ x
    simpa using hroot μ hμ (bc.equivFun.symm x)

/-- **Surjectivity**: a polynomial function on the subspace fixed by its stabiliser is the
restriction of an invariant. -/
theorem IsRootSpanned.exists_mem_polynomialInvariantFunctions_eq (hexp : HasExponentials ρ)
    (hρ : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆) (hc : IsRootSpanned c e α)
    (hπ : ∀ g x, (π (ρ g x)).charpoly = (π x).charpoly) {s : Set (Dual K c)}
    (hs : Submodule.span K s = ⊤) (hroot : ∀ μ ∈ s, ∀ x : c, (π x).charpoly.IsRoot (μ x))
    {f : c → K} (hf : f ∈ polynomialFunctions K c)
    (hinv : ∀ g, ∀ hg : ∀ x ∈ c, ρ g x ∈ c, ∀ x : c, f ⟨ρ g x, hg x x.2⟩ = f x) :
    ∃ F ∈ ρ.polynomialInvariantFunctions, ∀ x : c, F x = f x := by
  classical
  let b := Module.finBasis K L
  let bc := Module.finBasis K c
  set j := b.equivFun.toLinearMap ∘ₗ c.subtype ∘ₗ bc.equivFun.symm.toLinearMap with hj
  obtain ⟨fp, rfl⟩ := bc.exists_polynomialFunctionHom_eq hf
  obtain ⟨Φ, hΦ, hfib⟩ := hc.exists_sweep hexp b bc
  obtain ⟨h₀, hh₀⟩ := hc.exists_regular
  let Δ : MvPolynomial (Fin (finrank K c)) K := ∏ l, ∑ i, C (α l (bc i)) * X i
  have hΔ : ∀ z, eval z Δ = ∏ l, α l (bc.equivFun.symm z) := fun z => by
    simp only [Δ, map_prod, map_sum, map_mul, eval_C, eval_X, Basis.equivFun_symm_apply, map_smul,
      smul_eq_mul, mul_comm]
  have hΔ0 : Δ ≠ 0 := fun h => by
    have := congrArg (eval (bc.equivFun h₀)) h
    rw [hΔ, map_zero, Finset.prod_eq_zero_iff] at this
    obtain ⟨l, -, hl⟩ := this
    exact hh₀ l (by simpa using hl)
  have hL : ∀ g v, ((π ∘ₗ b.equivFun.symm.toLinearMap) (b.coordRepresentation ρ g v)).charpoly =
      ((π ∘ₗ b.equivFun.symm.toLinearMap) v).charpoly := fun g v => by
    simpa [Basis.coordRepresentation_apply] using hπ g (b.equivFun.symm v)
  obtain ⟨G, hG, hGf⟩ := exists_mem_pointInvariants_linearPullback_eq (ρ := b.coordRepresentation ρ)
    (j := j) (Φ := Φ) (p := fun l => X (Sum.inr l)) hΦ
    (show Function.Injective (aeval (R := K) (X ∘ Sum.inr)) from
      rename_eq_aeval (R := K) (Sum.inr : _ → Fin m ⊕ Fin (finrank K c)) ▸
        rename_injective _ Sum.inr_injective)
    (fun z => by
      obtain ⟨g, hg⟩ := hfib z
      exact ⟨g, by simpa [hj, Basis.coordRepresentation_apply] using hg⟩)
    (fun (w : {g : Γ // ∀ x ∈ c, ρ g x ∈ c}) x =>
      bc.equivFun ⟨ρ w.1 (bc.equivFun.symm x : c), w.2 _ (bc.equivFun.symm x).2⟩) hΔ0
    (fun g x y hx hxy => by
      rw [hΔ, Finset.prod_ne_zero_iff] at hx
      have hgy : ρ g ((bc.equivFun.symm x : c) : L) = (bc.equivFun.symm y : c) :=
        b.equivFun.injective (by simpa [hj, Basis.coordRepresentation_apply] using hxy)
      refine ⟨⟨g, fun z hz => hc.apply_mem_of_apply_mem hρ (fun l => hx l (Finset.mem_univ l))
        (hgy ▸ SetLike.coe_mem _) hz⟩, bc.equivFun.symm.injective ?_⟩
      rw [LinearEquiv.symm_apply_apply]
      exact Subtype.ext hgy)
    (f := fp)
    (fun w x => by
      simpa only [Basis.polynomialFunctionHom_apply, LinearEquiv.apply_symm_apply] using
        hinv w.1 w.2 (bc.equivFun.symm x))
    (isIntegral_map_pointInvariants hL (isIntegral_restriction b bc hs hroot fp))
  refine ⟨b.polynomialFunctionHom G, (b.polynomialFunctionHom_mem_invariants_iff ρ G).2 hG,
    fun x => ?_⟩
  rw [← hGf, ← b.polynomialFunctionHom_comp bc c.subtype]
  rfl

/-- **The null cone**: the common zeros of the homogeneous invariants of positive degree. -/
theorem IsRootSpanned.forall_invariant_eq_zero_iff_isNilpotent (hexp : HasExponentials ρ)
    (hc : IsRootSpanned c e α) (hπ : ∀ g x, (π (ρ g x)).charpoly = (π x).charpoly)
    {s : Set (Dual K c)} (hs : Submodule.span K s = ⊤)
    (hroot : ∀ μ ∈ s, ∀ x : c, (π x).charpoly.IsRoot (μ x)) (v : L) :
    (∀ d, 0 < d → ∀ F ∈ homogeneousPolynomialFunctions K L d, F ∈ ρ.polynomialInvariantFunctions →
      F v = 0) ↔ IsNilpotent (π v) := by
  classical
  let b := Module.finBasis K L
  let bc := Module.finBasis K c
  have hL : ∀ g w, ((π ∘ₗ b.equivFun.symm.toLinearMap) (b.coordRepresentation ρ g w)).charpoly =
      ((π ∘ₗ b.equivFun.symm.toLinearMap) w).charpoly := fun g w => by
    simpa [Basis.coordRepresentation_apply] using hπ g (b.equivFun.symm w)
  have hinj : ∀ G ∈ pointInvariants (b.coordRepresentation ρ),
      linearPullback (b.equivFun.toLinearMap ∘ₗ c.subtype ∘ₗ bc.equivFun.symm.toLinearMap) G = 0 →
        G = 0 := fun G hG h0 => by
    refine b.polynomialFunctionHom_injective ?_
    rw [map_zero]
    refine hc.eq_zero_of_forall_eq_zero hexp
      ((b.polynomialFunctionHom_mem_invariants_iff ρ G).2 hG) fun x hx => ?_
    have := congrFun (b.polynomialFunctionHom_comp bc c.subtype G) ⟨x, hx⟩
    rw [h0, map_zero] at this
    exact this
  have h := forall_isHomogeneous_eval_eq_zero_iff_isNilpotent hL hinj
    (isIntegral_restriction b bc hs hroot) (b.equivFun v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
  rw [← h]
  refine ⟨fun h' d G hd hGd hG => ?_, fun h' d hd F hFd hF => ?_⟩
  · simpa using h' d hd _ (b.polynomialFunctionHom_mem_homogeneous hGd)
      ((b.polynomialFunctionHom_mem_invariants_iff ρ G).2 hG)
  · obtain ⟨G, hGd, rfl⟩ := b.exists_isHomogeneous_polynomialFunctionHom_eq hFd
    simpa using h' d G hd hGd ((b.polynomialFunctionHom_mem_invariants_iff ρ G).1 hF)

end LieAlgebra

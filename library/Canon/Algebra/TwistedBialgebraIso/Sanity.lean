/-
Tests for isomorphisms of twisted bialgebras.
-/
import Canon.Algebra.TwistedBialgebraIso
import Canon.Algebra.TwistedBialgebra.Sanity
import Canon.Algebra.SmallQuantumGroup.Sanity
import Canon.Lemmas.Algebra.TwistedBialgebraPieces

/-!
# Tests for isomorphisms of twisted bialgebras

An isomorphism of algebras that respects degrees and comultiplications gives one, in particular
the pieces of a twisted bialgebra are isomorphic to it; the products it carries are associative
and it determines the comultiplication of the target. The exterior algebra on one generator is
an example. It stops being one without the sign twist, with a wrong unit, product or coproduct,
and when all of it is put in degree zero. The example of the source is `u⁺_O`: an isomorphism onto
it carries `Δ E^(m+n)` to `q^(-mn)` times the tensor of the divided powers, and for `p = 3`, where
`q²` is not its inverse, neither the opposite twist nor the coproduct with conjugate coefficients
gives one.
-/

noncomputable section

open scoped TensorProduct DirectSum DualNumber

namespace TwistedBialgebra

namespace IsoSanity

section General

variable {R : Type*} [CommRing R] {q : Rˣ} {Γ : Type*} [DecidableEq Γ] [AddCommMonoid Γ]
  {b : Γ →+ Γ →+ ℤ} {B B' : Type*} [Ring B] [Algebra R B] [Ring B'] [Algebra R B']
  {ℬ : Γ → Submodule R B} [GradedAlgebra ℬ] {ℬ' : Γ → Submodule R B'} [GradedAlgebra ℬ']
  {Δ : B →ₗ[R] B ⊗[R] B} {Δ' : B' →ₗ[R] B' ⊗[R] B'}

/-- Give-back. An isomorphism of algebras that respects degrees and comultiplications is an
isomorphism of twisted bialgebras. -/
theorem iso_of_algEquiv (h : IsTwistedBialgebra q b ℬ Δ) (ψ : B' ≃ₐ[R] B)
    (hψ : ∀ n x, x ∈ ℬ' n → ψ x ∈ ℬ n)
    (hΔ : ∀ x, Δ (ψ x) = TensorProduct.map ψ.toLinearMap ψ.toLinearMap (Δ' x)) :
    IsTwistedBialgebraIso q b ℬ Δ (pieceOne ℬ') (pieceMul ℬ') (pieceComul ℬ' Δ')
      ((DirectSum.decomposeLinearEquiv ℬ').symm.trans ψ.toLinearEquiv) := by
  have hΦ : ∀ n (x : ℬ' n), ((DirectSum.decomposeLinearEquiv ℬ').symm.trans ψ.toLinearEquiv)
      (DirectSum.lof R Γ (fun i => ℬ' i) n x) = ψ (x : B') := fun n x =>
    congrArg ψ (DirectSum.decompose_symm_of ℬ' x)
  refine ⟨h, fun n x => ?_, ?_, fun m n x y => ?_, fun m n x => ?_⟩
  · rw [hΦ]
    exact hψ n x x.2
  · rw [hΦ]
    exact map_one ψ
  · rw [hΦ, hΦ, hΦ]
    exact map_mul ψ (x : B') y
  · rw [hΦ, hΔ, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have e : ∀ i, (DirectSum.component R Γ (fun j => ℬ' j) i ∘ₗ
        ((DirectSum.decomposeLinearEquiv ℬ').symm.trans ψ.toLinearEquiv).symm.toLinearMap) ∘ₗ
          ψ.toLinearMap = pieceProj ℬ' i := fun i => LinearMap.ext fun y => by
      show DirectSum.component R Γ (fun j => ℬ' j) i
        (DirectSum.decomposeLinearEquiv ℬ' (ψ.symm (ψ y))) = _
      rw [AlgEquiv.symm_apply_apply]
      rfl
    rw [e, e]
    rfl

/-- Example. A twisted bialgebra is isomorphic to the sum of its pieces. -/
theorem iso_self (h : IsTwistedBialgebra q b ℬ Δ) :
    IsTwistedBialgebraIso q b ℬ Δ (pieceOne ℬ) (pieceMul ℬ) (pieceComul ℬ Δ)
      ((DirectSum.decomposeLinearEquiv ℬ).symm.trans (AlgEquiv.refl (A₁ := B)).toLinearEquiv) :=
  iso_of_algEquiv h AlgEquiv.refl (fun _ _ hx => hx) fun x => by
    rw [show (AlgEquiv.refl (A₁ := B)).toLinearMap = (LinearMap.id : B →ₗ[R] B) from rfl,
      TensorProduct.map_id]
    rfl

variable {K : Γ → Type*} [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)] {one : K 0}
  {mul : ∀ m n, K m →ₗ[R] K n →ₗ[R] K (m + n)} {comul : ∀ m n, K (m + n) →ₗ[R] K m ⊗[R] K n}
  {Φ : (⨁ n, K n) ≃ₗ[R] B}

/-- Law. The products carried by an isomorphism are associative, with `one` as unit. -/
theorem mul_assoc_of_iso (h : IsTwistedBialgebraIso q b ℬ Δ one mul comul Φ) {l m n : Γ} (x : K l)
    (y : K m) (z : K n) :
    DirectSum.lof R Γ K (l + m + n) (mul _ _ (mul _ _ x y) z) =
        DirectSum.lof R Γ K (l + (m + n)) (mul _ _ x (mul _ _ y z)) ∧
      DirectSum.lof R Γ K (0 + l) (mul _ _ one x) = DirectSum.lof R Γ K l x :=
  ⟨Φ.injective (by simp only [h.map_mul, _root_.mul_assoc]),
    Φ.injective (by simp only [h.map_mul, h.map_one, _root_.one_mul])⟩

/-- The component in degree `k` of an element of a piece. -/
theorem component_symm_of_mem (hmem : ∀ n x, Φ (DirectSum.lof R Γ K n x) ∈ ℬ n) {k μ : Γ}
    (hk : k ≠ μ) {y : B} (hy : y ∈ ℬ μ) : DirectSum.component R Γ K k (Φ.symm y) = 0 := by
  have e : GradedAlgebra.proj ℬ k ∘ₗ Φ.toLinearMap =
      Φ.toLinearMap ∘ₗ DirectSum.lof R Γ K k ∘ₗ DirectSum.component R Γ K k := by
    refine DirectSum.linearMap_ext R fun i => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, GradedAlgebra.proj_apply]
    rcases eq_or_ne i k with rfl | hik
    · rw [DirectSum.decompose_of_mem_same ℬ (hmem i x), DirectSum.component.lof_self]
    · rw [DirectSum.decompose_of_mem_ne ℬ (hmem i x) hik, DirectSum.component.of, dif_neg hik,
        map_zero, map_zero]
  have h := LinearMap.congr_fun e (Φ.symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne ℬ hy hk.symm] at h
  have h' := (map_eq_zero_iff Φ Φ.injective).1 h.symm
  have h'' := congrArg (DirectSum.component R Γ K k) h'
  rwa [DirectSum.component.lof_self, map_zero] at h''

omit [AddCommMonoid Γ] in
/-- An element of the tensor square is determined by its components. -/
theorem eq_of_components {u v : (⨁ n, K n) ⊗[R] (⨁ n, K n)}
    (huv : ∀ m n, TensorProduct.map (DirectSum.component R Γ K m) (DirectSum.component R Γ K n) u =
      TensorProduct.map (DirectSum.component R Γ K m) (DirectSum.component R Γ K n) v) : u = v := by
  have e : ∀ (m n : Γ) (u : (⨁ n, K n) ⊗[R] (⨁ n, K n)),
      TensorProduct.map (DirectSum.component R Γ K m) (DirectSum.component R Γ K n) u =
        TensorProduct.directSum R R K K u (m, n) := by
    intro m n u
    have hm : TensorProduct.map (DirectSum.component R Γ K m) (DirectSum.component R Γ K n) =
        DirectSum.component R (Γ × Γ) (fun i => K i.1 ⊗[R] K i.2) (m, n) ∘ₗ
          (TensorProduct.directSum R R K K).toLinearMap := by
      refine TensorProduct.ext (DirectSum.linearMap_ext R fun i => LinearMap.ext fun x =>
        DirectSum.linearMap_ext R fun j => LinearMap.ext fun y => ?_)
      simp only [TensorProduct.mk_apply, LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.map_tmul, TensorProduct.directSum_lof_tmul_lof]
      rcases eq_or_ne i m with rfl | hi
      · rcases eq_or_ne j n with rfl | hj
        · simp [DirectSum.component.lof_self]
        · rw [DirectSum.component.of, DirectSum.component.of, DirectSum.component.of,
            dif_neg hj, TensorProduct.tmul_zero, dif_neg (by simp [hj])]
      · rw [DirectSum.component.of, DirectSum.component.of, DirectSum.component.of,
          dif_neg hi, TensorProduct.zero_tmul, dif_neg (by simp [hi])]
    exact LinearMap.congr_fun hm u
  refine (TensorProduct.directSum R R K K).injective (DirectSum.ext fun i => ?_)
  obtain ⟨m, n⟩ := i
  exact (e m n u).symm.trans ((huv m n).trans (e m n v))

/-- Law. An isomorphism determines the comultiplication of the target: it carries all of it. -/
theorem comul_unique {Δ₁ : B →ₗ[R] B ⊗[R] B}
    (h : IsTwistedBialgebraIso q b ℬ Δ one mul comul Φ)
    (h₁ : IsTwistedBialgebraIso q b ℬ Δ₁ one mul comul Φ) : Δ = Δ₁ := by
  suffices hs : Δ ∘ₗ Φ.toLinearMap = Δ₁ ∘ₗ Φ.toLinearMap by
    refine LinearMap.ext fun y => ?_
    simpa using LinearMap.congr_fun hs (Φ.symm y)
  refine DirectSum.linearMap_ext R fun r => LinearMap.ext fun x => ?_
  refine (TensorProduct.congr Φ.symm Φ.symm).injective (eq_of_components fun m n => ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  show TensorProduct.map _ _ (TensorProduct.map Φ.symm.toLinearMap Φ.symm.toLinearMap _) =
    TensorProduct.map _ _ (TensorProduct.map Φ.symm.toLinearMap Φ.symm.toLinearMap _)
  simp only [← LinearMap.comp_apply (f := TensorProduct.map (DirectSum.component R Γ K m)
    (DirectSum.component R Γ K n)), ← TensorProduct.map_comp]
  rcases eq_or_ne (m + n) r with rfl | hmn
  · exact (h.map_comul m n x).trans (h₁.map_comul m n x).symm
  have key : ∀ {D : B →ₗ[R] B ⊗[R] B}, IsTwistedBialgebra q b ℬ D →
      TensorProduct.map (DirectSum.component R Γ K m ∘ₗ Φ.symm.toLinearMap)
        (DirectSum.component R Γ K n ∘ₗ Φ.symm.toLinearMap)
        (D (Φ (DirectSum.lof R Γ K r x))) = 0 := fun {D} hD => by
    have hle : (⨆ i : {i : Γ × Γ // i.1 + i.2 = r},
        LinearMap.range (TensorProduct.map (ℬ i.1.1).subtype (ℬ i.1.2).subtype)) ≤
        LinearMap.ker (TensorProduct.map (DirectSum.component R Γ K m ∘ₗ Φ.symm.toLinearMap)
          (DirectSum.component R Γ K n ∘ₗ Φ.symm.toLinearMap)) := by
      refine iSup_le fun ⟨⟨μ, ν⟩, hμν⟩ => ?_
      rw [LinearMap.range_le_ker_iff, ← TensorProduct.map_comp]
      refine TensorProduct.ext' fun y z => ?_
      rw [TensorProduct.map_tmul, LinearMap.zero_apply]
      rcases eq_or_ne m μ with rfl | hm
      · have hn : n ≠ ν := fun e => hmn (by subst e; exact hμν)
        simp [component_symm_of_mem h.map_mem hn z.2]
      · simp [component_symm_of_mem h.map_mem hm y.2]
    exact hle (hD.comul_mem r _ (h.map_mem r x))
  exact (key h.isTwistedBialgebra).trans (key h₁.isTwistedBialgebra).symm

end General

section Dual

open DualNumber

attribute [local instance] DualNumber.gradedAlgebra

/-- The pairing `m n`. -/
abbrev natMul : ℕ →+ ℕ →+ ℤ :=
  (AddMonoidHom.mul (R := ℕ)).compr₂ (Nat.castAddMonoidHom ℤ)

/-- The dual numbers are the sum of their pieces. -/
abbrev pieceEquiv : (⨁ n, grading ℚ n) ≃ₗ[ℚ] ℚ[ε] :=
  (DirectSum.decomposeLinearEquiv (grading ℚ)).symm.trans
    (AlgEquiv.refl (R := ℚ) (A₁ := ℚ[ε])).toLinearEquiv

/-- Example. The exterior algebra on one generator, by its pieces. -/
theorem iso_dual :
    IsTwistedBialgebraIso (-1 : ℚˣ) natMul (grading ℚ) (primitiveComul ℚ)
      (pieceOne (grading ℚ)) (pieceMul (grading ℚ))
      (pieceComul (grading ℚ) (primitiveComul ℚ)) pieceEquiv :=
  iso_self (Sanity.isTwistedBialgebra_dualNumber (-1) natMul (by simp))

/-- Non-example. Without the sign twist it is none, as the target is not a twisted bialgebra. -/
theorem not_iso_untwisted :
    ¬ IsTwistedBialgebraIso (1 : ℚˣ) natMul (grading ℚ) (primitiveComul ℚ)
      (pieceOne (grading ℚ)) (pieceMul (grading ℚ))
      (pieceComul (grading ℚ) (primitiveComul ℚ)) pieceEquiv := fun h =>
  Sanity.not_isTwistedBialgebra_dualNumber_untwisted natMul h.isTwistedBialgebra

/-- Non-example. Zero is not the unit. -/
theorem not_iso_one_zero :
    ¬ IsTwistedBialgebraIso (-1 : ℚˣ) natMul (grading ℚ) (primitiveComul ℚ)
      0 (pieceMul (grading ℚ)) (pieceComul (grading ℚ) (primitiveComul ℚ)) pieceEquiv := fun h => by
  have h1 := h.map_one
  simp at h1

/-- Non-example. The zero maps are not the products. -/
theorem not_iso_mul_zero :
    ¬ IsTwistedBialgebraIso (-1 : ℚˣ) natMul (grading ℚ) (primitiveComul ℚ)
      (pieceOne (grading ℚ)) (fun _ _ => 0)
      (pieceComul (grading ℚ) (primitiveComul ℚ)) pieceEquiv := fun h => by
  have h1 := h.map_mul 0 0 (pieceOne (grading ℚ)) (pieceOne (grading ℚ))
  rw [h.map_one] at h1
  simp at h1

/-- Non-example. The zero maps are not the coproducts: `Δ 1 = 1 ⊗ 1`. -/
theorem not_iso_comul_zero :
    ¬ IsTwistedBialgebraIso (-1 : ℚˣ) natMul (grading ℚ) (primitiveComul ℚ)
      (pieceOne (grading ℚ)) (pieceMul (grading ℚ)) (fun _ _ => 0) pieceEquiv := fun h => by
  have h' := (iso_dual.map_comul 0 0 (pieceOne (grading ℚ))).symm.trans
    (h.map_comul 0 0 (pieceOne (grading ℚ)))
  let c : grading ℚ 0 →ₗ[ℚ] ℚ :=
    (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap ∘ₗ (grading ℚ 0).subtype
  have h2 := congrArg (fun t => TensorProduct.lid ℚ ℚ (TensorProduct.map c c t)) h'
  have hp : (pieceProj (grading ℚ) 0 1 : ℚ[ε]) = 1 :=
    DirectSum.decompose_of_mem_same (grading ℚ) SetLike.GradedOne.one_mem
  simp [pieceComul, pieceOne, primitiveComul_one, c, hp] at h2

/-- Non-example. With everything in degree zero the degrees are not preserved. -/
theorem not_iso_flat :
    ¬ IsTwistedBialgebraIso (-1 : ℚˣ) natMul (grading ℚ) (primitiveComul ℚ)
      flatOne flatMul flatComul flatEquiv := fun h => by
  have h1 : flatEquiv (DirectSum.lof ℚ ℕ (fun n => flat n) 0 ⟨ε, mem_flat.2 fun h => absurd rfl h⟩) =
      (ε : ℚ[ε]) := by
    simp [flatEquiv]
  have h2 := h.map_mem 0 ⟨ε, mem_flat.2 fun h => absurd rfl h⟩
  rw [h1] at h2
  have h3 := h2.2 zero_ne_one
  simp at h3

end Dual

section SmallPlus

open SmallQuantumPlus Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- Value. An isomorphism onto `u⁺_O` that takes `e n` to `E^(n)` carries the coproduct to
`e (m+n) ↦ q^(-mn) e m ⊗ e n` in degrees `m` and `n`. -/
theorem comul_of_iso_smallPlus [GradedAlgebra (piece p)] {K : ℕ → Type*} [∀ n, AddCommGroup (K n)]
    [∀ n, Module (SmallQuantumRing p) (K n)] {one : K 0}
    {mul : ∀ m n, K m →ₗ[SmallQuantumRing p] K n →ₗ[SmallQuantumRing p] K (m + n)}
    {comul : ∀ m n, K (m + n) →ₗ[SmallQuantumRing p] K m ⊗[SmallQuantumRing p] K n}
    {Φ : (⨁ n, K n) ≃ₗ[SmallQuantumRing p] SmallQuantumPlus p}
    (h : IsTwistedBialgebraIso (SmallQuantumRing.q p ^ 2) natMul (piece p)
      (SmallQuantumPlus.comul p) one mul comul Φ) (e : ∀ n, K n)
    (he : ∀ n < p, Φ (DirectSum.lof (SmallQuantumRing p) ℕ K n (e n)) = dividedPower p n) {m n : ℕ} (hmn : m + n < p) :
    comul m n (e (m + n)) =
      ((SmallQuantumRing.q p ^ (-((m * n : ℕ) : ℤ)) : (SmallQuantumRing p)ˣ) :
        SmallQuantumRing p) • (e m ⊗ₜ[SmallQuantumRing p] e n) := by
  have hs : ∀ a < p, Φ.symm (dividedPower p a) = DirectSum.lof (SmallQuantumRing p) ℕ K a (e a) := fun a ha => by
    rw [← he a ha, LinearEquiv.symm_apply_apply]
  rw [← h.map_comul, he _ hmn, Sanity.comul_dividedPower hmn, map_sum,
    Finset.sum_eq_single (m, n)]
  · simp [hs m (by omega), hs n (by omega), DirectSum.component.lof_self]
  · rintro ⟨a, c⟩ hac hne
    have hac' : a + c = m + n := by simpa using hac
    have ha : a ≠ m := fun ha => hne (Prod.ext ha (by omega))
    simp [hs a (by omega), DirectSum.component.of, ha]
  · simp

/-- The coefficient of `E ⊗ E`. -/
theorem eq_zero_of_smul_gen_tmul_gen {c : SmallQuantumRing p}
    (hc : c • (gen p ⊗ₜ[SmallQuantumRing p] gen p) = 0) : c = 0 := by
  obtain ⟨b, hb⟩ := Sanity.exists_basis (p := p)
  let i : Fin p := ⟨1, hp.out.one_lt⟩
  have h1 : b i = gen p := (hb i).trans Sanity.dividedPower_one
  have h := congrArg (fun t => TensorProduct.lid _ _ (TensorProduct.map (b.coord i) (b.coord i) t)) hc
  simpa [← h1] using h

/-- Example. `u⁺_O` by its pieces, with the twist `q^(-2mn)`; there the component of `Δ E^(2)` in
degrees `1` and `1` is `q⁻¹ E ⊗ E`. -/
theorem exists_iso_smallPlus :
    ∃ _ : GradedAlgebra (piece p),
      IsTwistedBialgebraIso (SmallQuantumRing.q p ^ 2) natMul (piece p) (SmallQuantumPlus.comul p)
        (pieceOne (piece p)) (pieceMul (piece p))
        (pieceComul (piece p) (SmallQuantumPlus.comul p))
        ((DirectSum.decomposeLinearEquiv (piece p)).symm.trans
          (AlgEquiv.refl (A₁ := SmallQuantumPlus p)).toLinearEquiv) ∧
      (2 < p → pieceComul (piece p) (SmallQuantumPlus.comul p) 1 1
          ⟨dividedPower p 2, Submodule.mem_span_singleton_self _⟩ =
        (((SmallQuantumRing.q p)⁻¹ : (SmallQuantumRing p)ˣ) : SmallQuantumRing p) •
          ((⟨dividedPower p 1, Submodule.mem_span_singleton_self _⟩ : piece p 1) ⊗ₜ[SmallQuantumRing p]
            (⟨dividedPower p 1, Submodule.mem_span_singleton_self _⟩ : piece p 1))) := by
  obtain ⟨inst, h⟩ := exists_gradedAlgebra_isTwistedBialgebra p
  refine ⟨inst, iso_self h, fun h2 => ?_⟩
  have h' := comul_of_iso_smallPlus (iso_self h)
    (fun n => ⟨dividedPower p n, Submodule.mem_span_singleton_self _⟩)
    (fun n _ => DirectSum.decompose_symm_of (piece p) _) (m := 1) (n := 1) h2
  simpa using h'

/-- Non-example. For `p = 3` the opposite twist `q^(2mn)` gives none, whatever the structure
maps. -/
theorem not_iso_smallPlus_inv [GradedAlgebra (piece 3)] {K : ℕ → Type*} [∀ n, AddCommGroup (K n)]
    [∀ n, Module (SmallQuantumRing 3) (K n)] (one : K 0)
    (mul : ∀ m n, K m →ₗ[SmallQuantumRing 3] K n →ₗ[SmallQuantumRing 3] K (m + n))
    (comul : ∀ m n, K (m + n) →ₗ[SmallQuantumRing 3] K m ⊗[SmallQuantumRing 3] K n)
    (Φ : (⨁ n, K n) ≃ₗ[SmallQuantumRing 3] SmallQuantumPlus 3) :
    ¬ IsTwistedBialgebraIso ((SmallQuantumRing.q 3 ^ 2)⁻¹) natMul (piece 3)
      (SmallQuantumPlus.comul 3) one mul comul Φ := fun h => by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 := h.isTwistedBialgebra.comul_mul (gen 3) (gen 3)
  rw [← sq, Sanity.comul_sq (by norm_num), Sanity.comul_root] at h1
  have m0 : (1 : SmallQuantumPlus 3) ∈ piece 3 0 :=
    Submodule.subset_span Sanity.dividedPower_zero.symm
  have m1 : gen 3 ∈ piece 3 1 := Submodule.subset_span Sanity.dividedPower_one.symm
  simp only [map_add, LinearMap.add_apply, TwistedBialgebra.mul_tmul_of_mem _ _ (piece 3) _ _ m0 m0,
    TwistedBialgebra.mul_tmul_of_mem _ _ (piece 3) _ _ m0 m1,
    TwistedBialgebra.mul_tmul_of_mem _ _ (piece 3) _ _ m1 m0,
    TwistedBialgebra.mul_tmul_of_mem _ _ (piece 3) _ _ m1 m1] at h1
  simp [add_smul, ← sq, inv_pow] at h1
  have h2 := eq_zero_of_smul_gen_tmul_gen (p := 3)
    (c := (((SmallQuantumRing.q 3)⁻¹ ^ 2 : (SmallQuantumRing 3)ˣ) : SmallQuantumRing 3) -
      ((SmallQuantumRing.q 3 ^ 2 : (SmallQuantumRing 3)ˣ) : SmallQuantumRing 3))
    (by push_cast; linear_combination (norm := module) h1)
  have h3 : (SmallQuantumRing.q 3)⁻¹ ^ 2 = SmallQuantumRing.q 3 ^ 2 := Units.ext (sub_eq_zero.1 h2)
  rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add] at h3
  have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h3)
  rw [Sanity.orderOf_q 3] at this
  omega

/-- Non-example. For `p = 3` the coproduct with the conjugate coefficients `q^(mn)` is not the
one carried by the isomorphism. -/
theorem not_iso_smallPlus_bar [GradedAlgebra (piece 3)] :
    ¬ IsTwistedBialgebraIso (SmallQuantumRing.q 3 ^ 2) natMul (piece 3)
      (SmallQuantumPlus.comul 3) (pieceOne (piece 3)) (pieceMul (piece 3))
      (fun m n => ((SmallQuantumRing.q 3 ^ (2 * m * n) : (SmallQuantumRing 3)ˣ) :
        SmallQuantumRing 3) • pieceComul (piece 3) (SmallQuantumPlus.comul 3) m n)
      ((DirectSum.decomposeLinearEquiv (piece 3)).symm.trans
        (AlgEquiv.refl (A₁ := SmallQuantumPlus 3)).toLinearEquiv) := fun h => by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let e : ∀ n, piece 3 n := fun n => ⟨dividedPower 3 n, Submodule.mem_span_singleton_self _⟩
  have he : ∀ n < 3, ((DirectSum.decomposeLinearEquiv (piece 3)).symm.trans
      (AlgEquiv.refl (A₁ := SmallQuantumPlus 3)).toLinearEquiv)
      (DirectSum.lof (SmallQuantumRing 3) ℕ (fun i => piece 3 i) n (e n)) = dividedPower 3 n :=
    fun n _ => DirectSum.decompose_symm_of (piece 3) _
  have h' := comul_of_iso_smallPlus h e he (m := 1) (n := 1) (by norm_num)
  have h0 := comul_of_iso_smallPlus (iso_self h.isTwistedBialgebra) e he (m := 1) (n := 1)
    (by norm_num)
  rw [LinearMap.smul_apply, h0, smul_smul] at h'
  have h1 := congrArg (TensorProduct.map (piece 3 1).subtype (piece 3 1).subtype) h'
  simp only [map_smul, TensorProduct.map_tmul, Submodule.coe_subtype, e,
    Sanity.dividedPower_one] at h1
  have h2 := eq_zero_of_smul_gen_tmul_gen (p := 3) ((sub_smul _ _ _).trans (sub_eq_zero.2 h1))
  rw [sub_eq_zero, ← Units.val_mul] at h2
  have h3 := mul_eq_right.1 (Units.ext h2)
  have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h3)
  rw [Sanity.orderOf_q 3] at this
  omega

end SmallPlus

end IsoSanity

end TwistedBialgebra

end

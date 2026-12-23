import Canon.AlgebraicGeometry.Shimura.LanglandsRapoport

set_option backward.isDefEq.respectTransparency.types false

universe u v

open CategoryTheory IsDedekindDomain SemidirectProduct AlgebraicGroup
open scoped RestrictedProduct

noncomputable section

namespace ShimuraDatum

variable {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {X : Type*} [MulAction (G.obj (.of ℚ ℚ)) X]
  (v : HeightOneSpectrum ℤ) (Kp : Subgroup (G.obj (.of ℚ (v.adicCompletion ℚ))))

/-- `I(x)` identifies `(a, y)` with `(q a, q y)` for `q ∈ I(x)`, acting on both factors on the left.
Catalogue: nt-con-the-sets-i-x-and-s-x-of-the-langlands-rapoport-set. -/
theorem stabilizerQuotient_mk_eq (x : X) (q : G.obj (.of ℚ ℚ))
    (hq : q ∈ MulAction.stabilizer (G.obj (.of ℚ ℚ)) x)
    (a : G.obj (.of ℚ (PrimeToFiniteAdeleRing ℤ ℚ v)))
    (y : G.obj (.of ℚ (v.adicCompletion ℚ)) ⧸ Kp) :
    (Quot.mk _ (a, y) : stabilizerQuotient v Kp x) =
      Quot.mk _ ((G.map (CommAlgCat.ofHom (Algebra.ofId ℚ _))).hom q * a,
        (G.map (CommAlgCat.ofHom (Algebra.ofId ℚ (v.adicCompletion ℚ)))).hom q • y) :=
  Quot.sound ⟨q, hq, rfl, rfl⟩

/-- If `I(x)` is trivial, `S(x) = X^p(x) × X_p(x)`: the quotient map is injective.
Catalogue: nt-con-the-sets-i-x-and-s-x-of-the-langlands-rapoport-set. -/
theorem stabilizerQuotient_mk_injective (x : X)
    (h : MulAction.stabilizer (G.obj (.of ℚ ℚ)) x = ⊥) :
    Function.Injective fun p : G.obj (.of ℚ (PrimeToFiniteAdeleRing ℤ ℚ v)) ×
      (G.obj (.of ℚ (v.adicCompletion ℚ)) ⧸ Kp) => (Quot.mk _ p : stabilizerQuotient v Kp x) := by
  intro a b hab
  have hg := Quot.eqvGen_exact hab
  clear hab
  induction hg with
  | rel a b hr =>
    obtain ⟨q, hq, h1, h2⟩ := hr
    rw [h, Subgroup.mem_bot] at hq
    subst hq
    simp only [map_one, one_mul, one_smul] at h1 h2
    exact Prod.ext h1.symm h2.symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Left translation by `q ∈ G(ℚ)`, `S(x) → S(y)` for `q • x = y`. -/
private def stabilizerQuotientTranslate (q : G.obj (.of ℚ ℚ)) {x y : X} (hxy : q • x = y) :
    stabilizerQuotient v Kp x → stabilizerQuotient v Kp y :=
  Quot.lift (fun a => Quot.mk _
    ((G.map (CommAlgCat.ofHom (Algebra.ofId ℚ (PrimeToFiniteAdeleRing ℤ ℚ v)))).hom q * a.1,
      (G.map (CommAlgCat.ofHom (Algebra.ofId ℚ (v.adicCompletion ℚ)))).hom q • a.2)) <| by
    rintro a b ⟨i, hi, h1, h2⟩
    apply Quot.sound
    refine ⟨q * i * q⁻¹, ?_, ?_, ?_⟩
    · rw [MulAction.mem_stabilizer_iff] at hi ⊢
      rw [← hxy, mul_smul, mul_smul, inv_smul_smul, hi]
    · simp only [h1, map_mul, map_inv]
      group
    · rw [h2, ← mul_smul, ← mul_smul]
      simp only [map_mul, map_inv]
      group

/-- `S(q x) ≃ S(x)` for `q ∈ G(ℚ)`: `I(q x) = q I(x) q⁻¹`, so left translation by `q⁻¹` on both
factors descends to the quotients.
Catalogue: nt-con-the-sets-i-x-and-s-x-of-the-langlands-rapoport-set. -/
theorem stabilizerQuotient_smul_equiv (q : G.obj (.of ℚ ℚ)) (x : X) :
    Nonempty (stabilizerQuotient v Kp (q • x) ≃ stabilizerQuotient v Kp x) := by
  refine ⟨⟨stabilizerQuotientTranslate v Kp q⁻¹ (inv_smul_smul q x),
    stabilizerQuotientTranslate v Kp q rfl, ?_, ?_⟩⟩ <;>
  · rintro ⟨a⟩
    refine congrArg (Quot.mk _) (Prod.ext ?_ ?_)
    · simp only [← mul_assoc, ← map_mul, mul_inv_cancel,
        inv_mul_cancel, map_one, one_mul]
    · simp only [← mul_smul, ← map_mul, mul_inv_cancel,
        inv_mul_cancel, map_one, one_smul]

end ShimuraDatum

namespace LanglandsRapoport

section Local

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {F' L' : Type u} [Field F']
  [Field L'] [Algebra F F'] [Algebra F' L'] [Algebra F L'] [IsScalarTower F F' L']

/-- `(a, 1)` commutes with `(1, τ)` iff `τ` fixes `a`. -/
private theorem inl_mul_inr_comm_iff (a : G.obj (.of F L')) (τ : L' ≃ₐ[F'] L') :
    (inl a : localSplit G F' L') * inr τ = inr τ * inl a ↔
      ((galoisAut L' G).comp (AlgEquiv.restrictScalarsHom F)) τ a = a := by
  have h := inl_aut (φ := (galoisAut L' G).comp (AlgEquiv.restrictScalarsHom F)) τ a
  rw [map_inv] at h
  rw [← (inl_injective : Function.Injective (inl : _ → localSplit G F' L')).eq_iff, h,
    mul_inv_eq_iff_eq_mul, eq_comm]

/-- `X_ℓ(ξ_ℓ) = Aut(ξ_ℓ)` is the group `G(L')^{Γ'}` of `Γ'`-fixed points (`= G(F')` by descent).
Catalogue: nt-def-the-set-x-isom-attached-to-p-e-g-at-a-prime-p. -/
theorem mem_localIsom_inr_iff (g : G.obj (.of F L')) :
    g ∈ localIsom (F' := F') inr ↔
      ∀ τ : L' ≃ₐ[F'] L', ((galoisAut L' G).comp (AlgEquiv.restrictScalarsHom F)) τ g = g := by
  simp only [localIsom, Set.mem_ofPred_eq]
  refine forall_congr' fun τ => ?_
  rw [← inl_mul_inr_comm_iff, eq_comm, mul_inv_eq_iff_eq_mul]

/-- `G(L')^{Γ'}` acts on `X_ℓ(ψ)` on the right: `g ∈ X_ℓ`, `a` fixed ⟹ `g a ∈ X_ℓ`.
Catalogue: nt-def-the-set-x-isom-attached-to-p-e-g-at-a-prime-p. -/
theorem mul_mem_localIsom {s : (L' ≃ₐ[F'] L') →* localSplit G F' L'} {g a : G.obj (.of F L')}
    (hg : g ∈ localIsom s)
    (ha : ∀ τ : L' ≃ₐ[F'] L', ((galoisAut L' G).comp (AlgEquiv.restrictScalarsHom F)) τ a = a) :
    g * a ∈ localIsom s := fun τ => by
  have hc := (inl_mul_inr_comm_iff a τ).2 (ha τ)
  rw [hg τ, map_mul, mul_assoc (inl g) (inl a) (inr τ), hc]
  group

/-- Every conjugate `ad(h) ∘ ξ_ℓ` is admissible at `ℓ`.
Catalogue: nt-def-admissibility-condition-at-a-prime-ell-p-for-a-homomorphism. -/
theorem isAdmissibleAtPrime_conj (h : G.obj (.of F L')) :
    IsAdmissibleAtPrime ((MulAut.conj (inl h : localSplit G F' L')).toMonoidHom.comp inr) :=
  ⟨h, fun _ => rfl⟩

/-- A homomorphism `Γ' → E_G(ℓ)` not over `Γ'` (the trivial one, `Γ' ≠ 1`) is not admissible.
Catalogue: nt-def-admissibility-condition-at-a-prime-ell-p-for-a-homomorphism. -/
theorem not_isAdmissibleAtPrime_one (τ : L' ≃ₐ[F'] L') (hτ : τ ≠ 1) :
    ¬ IsAdmissibleAtPrime (1 : (L' ≃ₐ[F'] L') →* localSplit G F' L') := by
  rintro ⟨g, hg⟩
  apply hτ
  have := congrArg SemidirectProduct.right (hg τ)
  simpa using this.symm

end Local

section PrimeTo

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {ι : Type*}
  {F' L' : ι → Type u} [∀ i, Field (F' i)] [∀ i, Field (L' i)] [∀ i, Algebra F (F' i)]
  [∀ i, Algebra (F' i) (L' i)] [∀ i, Algebra F (L' i)] [∀ i, IsScalarTower F (F' i) (L' i)]

/-- Over infinitely many places, `U_ℓ = ∅` for all `ℓ` gives `X^p = ∅` (not the full product).
Catalogue: nt-def-the-g-a-f-p-torsor-x-p. -/
theorem isEmpty_primeToIsom [Infinite ι]
    (s : ∀ i, (L' i ≃ₐ[F' i] L' i) →* localSplit G (F' i) (L' i)) :
    IsEmpty (primeToIsom s fun _ => ∅) :=
  ⟨fun x => by
    obtain ⟨i, hi⟩ := x.2.exists
    simp at hi⟩

/-- `U_ℓ = ∅` at one place only: the family `(1)_ℓ` of `X_ℓ(ξ_ℓ)` lies in `X^p`.
Catalogue: nt-def-the-g-a-f-p-torsor-x-p. -/
theorem nonempty_primeToIsom [DecidableEq ι] (i₀ : ι) :
    Nonempty (primeToIsom (G := G) (F' := F') (L' := L') (fun _ => inr)
      fun i => if i = i₀ then ∅ else Set.univ) :=
  ⟨⟨fun _ => ⟨1, fun _ => by simp⟩,
    (Filter.eventually_cofinite_ne i₀).mono fun i hi => by simp [hi]⟩⟩

end PrimeTo

section AtP

variable {F : Type u} [Field F] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {L : Type u} [Field L]
  [Algebra F L] (σ : L ≃ₐ[F] L) (K : Subgroup (G.obj (.of F L)))

/-- `b = μ(p)` is admissible at `p` (`g = 1`).
Catalogue: nt-def-admissibility-condition-at-p-for-a-homomorphism-psi-p-e-g. -/
theorem isAdmissibleAtP_self (μp : G.obj (.of F L)) : IsAdmissibleAtP σ K μp μp :=
  ⟨_, 1, ⟨1, K.one_mem, 1, K.one_mem, by simp⟩, rfl⟩

/-- The condition depends on `b` only up to `σ`-conjugacy `b ↦ h⁻¹ b σ(h)`.
Catalogue: nt-def-admissibility-condition-at-p-for-a-homomorphism-psi-p-e-g. -/
theorem IsAdmissibleAtP.sigma_conj {b μp : G.obj (.of F L)} (hb : IsAdmissibleAtP σ K b μp)
    (h : G.obj (.of F L)) : IsAdmissibleAtP σ K (h⁻¹ * b * galoisAut L G σ h) μp := by
  obtain ⟨_, g, ⟨k, hk, k', hk', e⟩, -⟩ := hb
  refine ⟨_, h⁻¹ * g, ⟨k, hk, k', hk', ?_⟩, rfl⟩
  rw [map_mul, map_inv, ← e]
  group

/-- The condition depends on `μ(p)` only through `K μ(p) K`.
Catalogue: nt-def-admissibility-condition-at-p-for-a-homomorphism-psi-p-e-g. -/
theorem IsAdmissibleAtP.of_doubleCoset {b μp k₁ k₂ : G.obj (.of F L)} (h₁ : k₁ ∈ K) (h₂ : k₂ ∈ K)
    (hb : IsAdmissibleAtP σ K b (k₁ * μp * k₂)) : IsAdmissibleAtP σ K b μp := by
  obtain ⟨_, g, ⟨k, hk, k', hk', e⟩, -⟩ := hb
  refine ⟨_, g, ⟨k * k₁, K.mul_mem hk h₁, k₂ * k', K.mul_mem h₂ hk', ?_⟩, rfl⟩
  rw [e]
  group

end AtP

section Infinity

variable {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {X : Set (ShimuraDatum.DeligneHom G)} {E : Type*}
  [Group E] {c : ℂˣ →* E} {j : E}

/-- `ξ_h` itself (given by the formulas of Proposition 16.7 for `h ∈ X`) is admissible at `∞`.
Catalogue: nt-def-admissibility-condition-at-infinity-for-a-homomorphism-psi-p. -/
theorem isAdmissibleAtInfinity_of_formulas {h : ShimuraDatum.DeligneHom G} (hh : h ∈ X)
    (ξ : E →* localSplit G ℝ ℂ) (h₁ : ∀ z, ξ (c z) = inl (h.complex (z, z))⁻¹)
    (h₂ : ξ j = inl (h.complex (-1, 1))⁻¹ * inr Complex.conjAe) :
    IsAdmissibleAtInfinity X c j ξ :=
  ⟨h, hh, ξ, h₁, h₂, 1, fun _ => by simp⟩

/-- An admissible `s` sends `j` over complex conjugation and `ℂˣ` into `G(ℂ)`.
Catalogue: nt-def-admissibility-condition-at-infinity-for-a-homomorphism-psi-p. -/
theorem IsAdmissibleAtInfinity.right {s : E →* localSplit G ℝ ℂ}
    (hs : IsAdmissibleAtInfinity X c j s) :
    (s j).right = Complex.conjAe ∧ ∀ z, (s (c z)).right = 1 := by
  obtain ⟨h, -, ξ, h₁, h₂, g, e⟩ := hs
  exact ⟨by simp [e, h₂], fun z => by simp [e, h₁]⟩

/-- On `ℂˣ` an admissible `s` is a conjugate of the weight `w_X(z) = h_ℂ(z, z)⁻¹`.
Catalogue: nt-def-admissibility-condition-at-infinity-for-a-homomorphism-psi-p. -/
theorem IsAdmissibleAtInfinity.weight {s : E →* localSplit G ℝ ℂ}
    (hs : IsAdmissibleAtInfinity X c j s) :
    ∃ h ∈ X, ∃ g, ∀ z, s (c z) = inl (g * (h.complex (z, z))⁻¹ * g⁻¹) := by
  obtain ⟨h, hh, ξ, h₁, -, g, e⟩ := hs
  exact ⟨h, hh, g, fun z => by rw [e, h₁]; simp only [map_mul, map_inv]⟩

end Infinity

section Global

variable {F : Type u} [Field F] {L : Type u} [Field L] [Algebra F L]
  {G H : CommAlgCat.{u} F ⥤ GrpCat.{u}} {P : GaloisGroupExtension L H}
  {D : CommAlgCat.{u} F ⥤ CommGrpCat.{u}} (ν : G ⟶ D ⋙ forget₂ CommGrpCat GrpCat)
  (ψ : P.Hom (AffineExtension.split L G).toGaloisGroupExtension)

/-- `ψ_h = q ∘ ψ` satisfies the global condition (the identity isomorphism).
Catalogue: nt-def-global-admissibility-condition-for-a-homomorphism-psi-p-e-g. -/
theorem isGloballyAdmissible_self :
    IsGloballyAdmissible ν ψ ((FakeMotive.splitMap L ν).comp ψ) :=
  ⟨{ g := 1
     conj := fun _ => by simp only [map_one, one_mul, inv_one, mul_one]
     conj_kerHom := fun _ _ _ _ _ _ => by simp only [map_one, one_mul, inv_one, mul_one] }⟩

/-- Globally admissible forces `ψ_h` and `q ∘ ψ` to agree on the kernels `P(L) → T(L)`.
Catalogue: nt-def-global-admissibility-condition-for-a-homomorphism-psi-p-e-g. -/
theorem IsGloballyAdmissible.kerHom_eq
    {ψh : P.Hom (AffineExtension.split L (D ⋙ forget₂ CommGrpCat GrpCat)).toGaloisGroupExtension}
    (hψ : IsGloballyAdmissible ν ψ ψh) (k : H.obj (.of F L)) :
    ψh.kerHom L k = ((FakeMotive.splitMap L ν).comp ψ).kerHom L k := by
  obtain ⟨c⟩ := hψ
  rw [c.conj_kerHom L k]
  exact @mul_inv_cancel_comm (D.obj (.of F L)) _ _ _

end Global

section LR

variable {F : Type u} [Field F] {L : Type u} [Field L] [Algebra F L]
  {G H : CommAlgCat.{u} F ⥤ GrpCat.{u}} {P : GaloisGroupExtension L H}
  {Adm : P.Hom (AffineExtension.split L G).toGaloisGroupExtension → Prop}
  {S : P.Hom (AffineExtension.split L G).toGaloisGroupExtension → Type v}

/-- With no admissible `ψ`, `LR(G, X) = ∅`.
Catalogue: nt-con-langlands-rapoport-set. -/
theorem isEmpty_langlandsRapoportSet (h : ∀ ψ, ¬ Adm ψ) :
    IsEmpty (langlandsRapoportSet Adm S) :=
  ⟨fun ⟨c, _⟩ => h _ c.out.2⟩

/-- One isomorphism class of admissible `ψ`, each `S(ψ)` a subsingleton: `LR` is a subsingleton
(isomorphic `ψ` contribute once).
Catalogue: nt-con-langlands-rapoport-set. -/
theorem subsingleton_langlandsRapoportSet
    (h : ∀ ψ ψ', Adm ψ → Adm ψ' → Nonempty (ψ.TwoCell ψ')) (hS : ∀ ψ, Subsingleton (S ψ)) :
    Subsingleton (langlandsRapoportSet Adm S) := by
  refine ⟨fun ⟨c, s⟩ ⟨c', s'⟩ => ?_⟩
  obtain rfl : c = c' :=
    Quot.inductionOn c fun a => Quot.inductionOn c' fun b => Quot.sound (h _ _ a.2 b.2)
  rw [Subsingleton.elim s s']

end LR

end LanglandsRapoport

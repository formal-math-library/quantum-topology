import Canon.AlgebraicGeometry.Group.MultiplicativeType
import Canon.AlgebraicGeometry.Group.Reductive.Split
import Mathlib.RingTheory.Norm.Basic
import Mathlib.FieldTheory.Finite.Basic
import Canon.AlgebraicGeometry.Group.Linear.Torus.Sanity
import Mathlib.Algebra.Polynomial.SpecificDegree

universe u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K]

/-- The tautological character `t ↦ t` of `𝔾_m`, as an element of `X(𝔾_m)`. -/
def tautCharacter : galoisCharacterGroup (multiplicativeGroup K) :=
  ⟨fun _ _ => MonoidHom.id _, fun _ _ _ _ _ => rfl⟩

/-- The character `χ_τ : (L ⊗_K R)ˣ → Rˣ`, `l ⊗ r ↦ s(τ l) r`, of `Res_{L/K} 𝔾_m`
attached to a `K`-embedding `τ : L → K_s`. -/
def embeddingCharacter {L : Type u} [Field L] [Algebra K L] (τ : L →ₐ[K] SeparableClosure K) :
    galoisCharacterGroup (weilRestrictionMultiplicativeGroup K L) :=
  ⟨fun R s => Units.map (Algebra.TensorProduct.lift (s.comp τ) (AlgHom.id K R)
      fun _ _ => Commute.all _ _ : L ⊗[K] R →* R),
    fun R S φ s g => Units.ext <| by
      have h : ((Algebra.TensorProduct.lift ((φ.hom.comp s).comp τ) (AlgHom.id K S)
          fun _ _ => Commute.all _ _).comp (Algebra.TensorProduct.map (AlgHom.id K L) φ.hom) :
          L ⊗[K] R →ₐ[K] S) = φ.hom.comp (Algebra.TensorProduct.lift (s.comp τ) (AlgHom.id K R)
          fun _ _ => Commute.all _ _) :=
        Algebra.TensorProduct.ext' fun a b => by
          simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.map_tmul,
            AlgHom.coe_id, id_eq, Algebra.TensorProduct.lift_tmul, map_mul]
      exact congrArg (fun f : L ⊗[K] R →ₐ[K] S => f g.1) h⟩

/-- `ℤ ↪ X(𝔾_m)`: the powers `χ^a` of the tautological character are pairwise distinct (the rank-one
case of `X(𝔾_m^n) ≅ ℤ^n`), seen on the universal point `t ∈ K_s[t^{±1}]ˣ`.
Catalogue: nt-not-character-group-of-a-torus. -/
theorem tautCharacter_zpow_injective :
    Function.Injective fun a : ℤ => (tautCharacter (K := K)) ^ a := by
  intro a b hab
  have h : (tautCharacter (K := K)) ^ a = tautCharacter ^ b := hab
  let R := CommAlgCat.of K (MonoidAlgebra (SeparableClosure K) (Multiplicative ℤ))
  let s : SeparableClosure K →ₐ[K] R := IsScalarTower.toAlgHom K (SeparableClosure K) _
  let ev : galoisCharacterGroup (multiplicativeGroup K) →* Rˣ :=
    { toFun := fun χ => χ.1 R s
        ((MonoidAlgebra.of (SeparableClosure K) (Multiplicative ℤ)).toHomUnits (.ofAdd 1))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have key : ∀ c : ℤ, ((ev (tautCharacter ^ c) : Rˣ) : MonoidAlgebra (SeparableClosure K)
      (Multiplicative ℤ)) =
        MonoidAlgebra.of (SeparableClosure K) (Multiplicative ℤ) (.ofAdd c) := by
    intro c
    have e : (Multiplicative.ofAdd (1 : ℤ)) ^ c = .ofAdd c := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
    rw [map_zpow]
    show (((MonoidAlgebra.of (SeparableClosure K) (Multiplicative ℤ)).toHomUnits (.ofAdd 1) ^ c :
      Rˣ) : MonoidAlgebra (SeparableClosure K) (Multiplicative ℤ)) = _
    rw [← map_zpow, e]
    rfl
  have := key a
  rw [h, key b] at this
  exact Multiplicative.ofAdd.injective (MonoidAlgebra.of_injective this).symm

/-- The Galois action is not trivial: if `σ ∈ G_K` moves `τ(l)`, then `σ • χ_τ ≠ χ_τ` in
`X(Res_{L/K} 𝔾_m)` (indeed `σ • χ_τ = χ_{σ ∘ τ}`).
Catalogue: nt-def-character-group. -/
theorem smul_embeddingCharacter_ne {L : Type u} [Field L] [Algebra K L]
    (τ : L →ₐ[K] SeparableClosure K) (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) (l : L)
    (hl : σ (τ l) ≠ τ l) : σ • embeddingCharacter τ ≠ embeddingCharacter τ := by
  intro h
  have hl0 : l ≠ 0 := by rintro rfl; simp only [map_zero, ne_eq, not_true_eq_false] at hl
  let R := CommAlgCat.of K (SeparableClosure K)
  let x : (L ⊗[K] SeparableClosure K)ˣ :=
    Units.map ((Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] SeparableClosure K) :
      L →* L ⊗[K] SeparableClosure K) (Units.mk0 l hl0)
  have key : ((σ • embeddingCharacter τ).1 R (AlgHom.id K _) x : SeparableClosure K) =
      ((embeddingCharacter τ).1 R (AlgHom.id K _) x : SeparableClosure K) := by rw [h]
  have e : σ (τ l) * 1 = τ l * 1 := key
  exact hl (by simpa only [mul_one] using e)

/-- Degenerate case: the character group of the trivial torus `𝔾_m^0` is trivial (its points
`Fin 0 → Rˣ` are trivial, so every `χ_{R,s}` is `1`).
Catalogue: nt-not-character-group-of-a-torus, nt-def-character-group. -/
theorem galoisCharacterGroup_splitTorus_zero_subsingleton :
    Subsingleton (galoisCharacterGroup (splitTorus K 0)) :=
  ⟨fun a b => Subtype.ext <| funext fun R => funext fun _ => MonoidHom.ext fun x => by
    rw [show x = 1 from funext fun i => i.elim0, map_one, map_one]⟩

/-- The Galois action fixes the tautological character of `𝔾_m` (the rank-one case of the
trivial-action half of `X(𝔾_m^n) ≅ ℤ^n`): `σ • χ_taut = χ_taut`.
Catalogue: nt-not-character-group-of-a-torus, nt-def-character-group. -/
theorem smul_tautCharacter (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) :
    σ • tautCharacter (K := K) = tautCharacter :=
  Subtype.ext rfl

/-- Yoneda (the naturality condition): a character of `𝔾_m` is determined by its value at the
universal point `t ∈ K_s[t^{±1}]ˣ`, over `R₀ = K_s[ℤ]` with `s₀ : K_s → R₀` the structure map. False
for the carrier `⊤` of all families: `χ = 1` and `ψ_{R,s} = id` for `s` surjective, `1` otherwise,
agree at `(R₀, s₀)` and differ at `(K_s, id)`.
Catalogue: nt-not-character-group-of-a-torus, nt-def-character-group. -/
theorem galoisCharacterGroup_eq_of_universal
    (χ ψ : galoisCharacterGroup (multiplicativeGroup K))
    (h : χ.1 (CommAlgCat.of K (MonoidAlgebra (SeparableClosure K) (Multiplicative ℤ)))
        (IsScalarTower.toAlgHom K (SeparableClosure K) _)
        ((MonoidAlgebra.of (SeparableClosure K) (Multiplicative ℤ)).toHomUnits (.ofAdd 1)) =
      ψ.1 (CommAlgCat.of K (MonoidAlgebra (SeparableClosure K) (Multiplicative ℤ)))
        (IsScalarTower.toAlgHom K (SeparableClosure K) _)
        ((MonoidAlgebra.of (SeparableClosure K) (Multiplicative ℤ)).toHomUnits (.ofAdd 1))) :
    χ = ψ := by
  refine Subtype.ext <| funext fun R => funext fun s => MonoidHom.ext fun g => ?_
  let _ : Algebra (SeparableClosure K) R := s.toRingHom.toAlgebra
  have : IsScalarTower K (SeparableClosure K) R :=
    IsScalarTower.of_algebraMap_eq fun x => (s.commutes x).symm
  let f := MonoidAlgebra.lift (SeparableClosure K) R (Multiplicative ℤ)
    ((Units.coeHom R).comp (zpowersHom Rˣ g))
  let φ : CommAlgCat.of K (MonoidAlgebra (SeparableClosure K) (Multiplicative ℤ)) ⟶ R :=
    CommAlgCat.ofHom (f.restrictScalars K)
  have hs : φ.hom.comp (IsScalarTower.toAlgHom K (SeparableClosure K) _) = s :=
    AlgHom.ext fun x => f.commutes x
  have hg : ((multiplicativeGroup K).map φ).hom
      ((MonoidAlgebra.of (SeparableClosure K) (Multiplicative ℤ)).toHomUnits (.ofAdd 1)) = g := by
    apply Units.ext
    show f (MonoidAlgebra.of (SeparableClosure K) (Multiplicative ℤ) (.ofAdd 1)) =
      ((show (R : Type u)ˣ from g) : R)
    rw [MonoidAlgebra.lift_of]
    simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply]
    exact congrArg Units.val (zpow_one (show (R : Type u)ˣ from g))
  have e1 := χ.2 _ R φ (IsScalarTower.toAlgHom K (SeparableClosure K) _)
    ((MonoidAlgebra.of (SeparableClosure K) (Multiplicative ℤ)).toHomUnits (.ofAdd 1))
  have e2 := ψ.2 _ R φ (IsScalarTower.toAlgHom K (SeparableClosure K) _)
    ((MonoidAlgebra.of (SeparableClosure K) (Multiplicative ℤ)).toHomUnits (.ofAdd 1))
  rw [hs, hg] at e1 e2
  rw [e1, e2, h]

/-- `D(0) = μ_0 ≅ 𝔾_m` as group functors: a factor with `d_i = 0` is `𝔾_m`
(`rootsOfUnity 0 R = ⊤`).
Catalogue: nt-def-group-of-multiplicative-type. -/
theorem diagonalizableGroup_zero_iso_multiplicativeGroup (k : Type u) [CommRing k] :
    Nonempty (diagonalizableGroup k ![0] ≅ multiplicativeGroup k) :=
  ⟨NatIso.ofComponents (fun R => MulEquiv.toGrpIso
    ((MulEquiv.piUnique fun i : Fin 1 => rootsOfUnity (![0] i) (R : Type u)).trans
      ((MulEquiv.subgroupCongr (rootsOfUnity_zero (R : Type u))).trans Subgroup.topEquiv)))
    fun _ => GrpCat.hom_ext (MonoidHom.ext fun _ => Units.ext rfl)⟩

/-- Every torus is of multiplicative type: `𝔾_m^n ≅ μ_0^n = D(0, …, 0)` over `K_s`.
Catalogue: nt-def-group-of-multiplicative-type. -/
theorem isOfMultiplicativeType_of_isTorus {T : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(T ⋙ forget GrpCat).IsCorepresentable] (hT : IsTorus T) : IsOfMultiplicativeType T := by
  obtain ⟨n, ⟨e⟩⟩ := hT
  refine ⟨n, fun _ => 0, ⟨e ≪≫ NatIso.ofComponents (fun R => MulEquiv.toGrpIso
    { toFun := fun (u : Fin n → (R : Type u)ˣ) i => ⟨u i, (mem_rootsOfUnity _ _).2 (pow_zero _)⟩
      invFun := fun v i => (v i).1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }) fun _ =>
    GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun _ => Subtype.ext rfl)⟩⟩

/-- Every diagonalizable group `D(d) = ∏ μ_{d_i}`, in particular every `μ_n`, is of multiplicative
type; its affineness is the module's instance (`D(d) = Spec k[∏ ℤ/d_i]`).
Catalogue: nt-def-group-of-multiplicative-type. -/
theorem diagonalizableGroup_isOfMultiplicativeType {m : ℕ} (d : Fin m → ℕ) :
    IsOfMultiplicativeType (diagonalizableGroup K d) :=
  ⟨m, d, ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun _ => Subtype.ext rfl)⟩⟩

/-- `μ_n = D(n)` is of multiplicative type, with no hypothesis.
Catalogue: nt-def-group-of-multiplicative-type. -/
theorem mu_isOfMultiplicativeType (n : ℕ) : IsOfMultiplicativeType (diagonalizableGroup K ![n]) :=
  diagonalizableGroup_isOfMultiplicativeType ![n]

/-- Exclusion: a group with two non-commuting `K_s`-points is not of multiplicative type, since
every `D(d)(R)` is commutative.
Catalogue: nt-def-group-of-multiplicative-type. -/
theorem not_isOfMultiplicativeType_of_mul_ne (G : CommAlgCat.{u} K ⥤ GrpCat.{u})
    [(G ⋙ forget GrpCat).IsCorepresentable]
    (a b : (restrictBase (SeparableClosure K) G).obj (CommAlgCat.of _ (SeparableClosure K)))
    (hab : a * b ≠ b * a) : ¬ IsOfMultiplicativeType G := by
  rintro ⟨m, d, ⟨e⟩⟩
  apply hab
  let f := (e.app (CommAlgCat.of _ (SeparableClosure K))).groupIsoToMulEquiv
  apply f.injective
  rw [map_mul, map_mul]
  funext i
  exact Subtype.ext (mul_comm _ _)

section NormOne

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A point of `Res¹_{L/K} 𝔾_m(R)` has norm `1`: `N_{L ⊗ R/R}(x) = 1` (the inclusion
`Res¹(R) ⊆ ker N_R`).
Catalogue: nt-con-norm-one-torus. -/
theorem normOneTorus_norm_eq_one (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
    (R : CommAlgCat.{u} K) (x : normOneSubgroup K L R) :
    Algebra.norm R (@Units.val (L ⊗[K] R) _ (x : (weilRestrictionMultiplicativeGroup K L).obj R)) =
      1 := by
  have hk := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 x.2 R) (𝟙 R)
  rw [MonoidHom.mem_ker] at hk
  have h2 : Algebra.norm R (@Units.val (L ⊗[K] R) _
      (((weilRestrictionMultiplicativeGroup K L).map (𝟙 R)).hom x.1)) = 1 := congrArg Units.val hk
  have h1 : ((weilRestrictionMultiplicativeGroup K L).map (𝟙 R)).hom x.1 = x.1 :=
    congrArg (fun f : (weilRestrictionMultiplicativeGroup K L).obj R ⟶
      (weilRestrictionMultiplicativeGroup K L).obj R => f.hom x.1)
      ((weilRestrictionMultiplicativeGroup K L).map_id R)
  have h3 := congrArg (fun y : (weilRestrictionMultiplicativeGroup K L).obj R =>
    Algebra.norm R (@Units.val (L ⊗[K] R) _ y)) h1
  exact h3.symm.trans h2

/-- When `[L : K] = 1` the norm-one torus is trivial: `Res¹_{K/K} 𝔾_m(R) = 1` for every `R`.
Catalogue: nt-con-norm-one-torus. -/
theorem normOneTorus_self_eq_one (R : CommAlgCat.{u} K) (x : (normOneTorus K K).obj R) :
    x = 1 := by
  obtain ⟨x, hx⟩ := x
  let y : (K ⊗[K] R)ˣ := x
  have hn : Algebra.norm R (y : K ⊗[K] R) = 1 := normOneTorus_norm_eq_one K R ⟨x, hx⟩
  have hb : Function.Bijective (Algebra.ofId R (K ⊗[K] R)) := by
    have : ⇑(Algebra.ofId R (K ⊗[K] R)) = ⇑(Algebra.TensorProduct.lid K R).symm :=
      funext fun _ => rfl
    exact this ▸ (Algebra.TensorProduct.lid K R).symm.bijective
  let e := AlgEquiv.ofBijective (Algebra.ofId R (K ⊗[K] R)) hb
  have h2 : e.symm (y : K ⊗[K] R) = 1 := by
    have := Algebra.norm_eq_of_algEquiv e (e.symm (y : K ⊗[K] R))
    rw [e.apply_symm_apply, Algebra.norm_self, hn] at this
    exact this.symm
  refine Subtype.ext (Units.ext ?_)
  show (y : K ⊗[K] R) = 1
  rw [← e.apply_symm_apply (y : K ⊗[K] R), h2, map_one]

/-- For `[L : K]` even, `N_{L ⊗ S/S}(-1) = (-1)^{[L : K]} = 1` for every `K`-algebra `S`
(`L ⊗_K S ≅ S ⊗_K L` is free of rank `[L : K]` over `S` when `S ≠ 0`). -/
theorem norm_neg_one_tensor_eq_one (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
    (hL : Even (Module.finrank K L)) (S : Type u) [CommRing S] [Algebra K S] :
    Algebra.norm S (-1 : L ⊗[K] S) = 1 := by
  cases subsingleton_or_nontrivial S with
  | inl _ => exact Subsingleton.elim _ _
  | inr _ =>
    let e := Algebra.TensorProduct.commRight K S L
    have : Module.Free S (L ⊗[K] S) := Module.Free.of_equiv e.toLinearEquiv
    have hr : Module.finrank S (L ⊗[K] S) = Module.finrank K L :=
      e.toLinearEquiv.finrank_eq.symm.trans Module.finrank_baseChange
    rw [← map_one (algebraMap S (L ⊗[K] S)), ← map_neg, Algebra.norm_algebraMap, hr,
      hL.neg_one_pow]

open MonoidalCategory in
/-- Res¹ admits a point: for `[L : K]` even, `-1 ∈ Res¹_{L/K} 𝔾_m(R) ⊆ (L ⊗_K R)ˣ` for every `R`,
since `N(-1) = (-1)^{[L : K]} = 1` after any base change `R → S`.
Catalogue: nt-con-norm-one-torus. -/
theorem neg_one_mem_normOneSubgroup (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
    (hL : Even (Module.finrank K L)) (R : CommAlgCat.{u} K) :
    ((-1 : (L ⊗[K] R)ˣ) : (weilRestrictionMultiplicativeGroup K L).obj R) ∈
      normOneSubgroup K L R := by
  refine Subgroup.mem_iInf.2 fun S => Subgroup.mem_iInf.2 fun φ => ?_
  have h : @Units.val (L ⊗[K] S) _
      (((weilRestrictionMultiplicativeGroup K L).map φ).hom (-1 : (L ⊗[K] R)ˣ)) = -1 := by
    show (CommAlgCat.of K L ◁ φ).hom (-1 : L ⊗[K] R) = (-1 : L ⊗[K] S)
    rw [map_neg, map_one]
  refine MonoidHom.mem_ker.2 (Units.ext ?_)
  show Algebra.norm S (@Units.val (L ⊗[K] S) _
    (((weilRestrictionMultiplicativeGroup K L).map φ).hom (-1 : (L ⊗[K] R)ˣ))) = 1
  rw [h]
  exact norm_neg_one_tensor_eq_one L hL S

/-- Res¹ is not trivial: for `[L : K]` even and `2 ≠ 0` in `K`, the point `-1` of
`Res¹_{L/K} 𝔾_m(K)` is not the identity (e.g. `-1` on the circle `Res¹_{ℂ/ℝ} 𝔾_m`).
Catalogue: nt-con-norm-one-torus. -/
theorem exists_normOneTorus_ne_one (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
    (hL : Even (Module.finrank K L)) (h2 : (2 : K) ≠ 0) :
    ∃ x : (normOneTorus K L).obj (CommAlgCat.of K K), x ≠ 1 := by
  refine ⟨⟨(-1 : (L ⊗[K] K)ˣ), neg_one_mem_normOneSubgroup L hL _⟩, fun h => h2 ?_⟩
  have h1 : (-1 : L ⊗[K] K) = 1 := congrArg (fun x : (normOneTorus K L).obj
    (CommAlgCat.of K K) => @Units.val (L ⊗[K] K) _ x.1) h
  have h3 : Algebra.TensorProduct.rid K K L (-1) = Algebra.TensorProduct.rid K K L 1 := by rw [h1]
  rw [map_neg, map_one, neg_eq_iff_add_eq_zero, one_add_one_eq_two] at h3
  exact (algebraMap K L).injective (by rw [map_ofNat, h3, map_zero])

end NormOne

/-- `𝔾_m^n` as a closed subgroup of itself (the identity embedding). -/
def splitTorusSelf (n : ℕ) : ClosedSubgroup (splitTorus K n) where
  group := splitTorus K n
  ι := 𝟙 _
  isClosedEmbedding := by
    have h : comorphism (Functor.whiskerRight (𝟙 (splitTorus K n)) (forget GrpCat)) = 𝟙 _ := by
      rw [Functor.whiskerRight_id']
      exact (Functor.corepresentableBy _).homEquiv.symm_apply_apply (𝟙 _)
    rw [IsClosedEmbedding, h]
    exact fun x => ⟨x, rfl⟩

/-- The split torus `𝔾_m^n` is split for every `n`, including `n = 0` (the trivial group): it is
its own maximal torus.
Catalogue: nt-def-split-algebraic-group. -/
theorem splitTorus_isSplit (n : ℕ) : IsSplit (splitTorus K n) :=
  ⟨splitTorusSelf n,
    ⟨⟨n, ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun _ => Units.ext rfl)⟩⟩,
     fun _ _ _ _ => by intro x _; exact MonoidHom.mem_range.2 ⟨x, rfl⟩⟩,
    ⟨n, ⟨Iso.refl _⟩⟩⟩

/-- An affine group as a closed subgroup of itself (the identity embedding). -/
def closedSubgroupSelf (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable] :
    ClosedSubgroup G where
  group := G
  ι := 𝟙 _
  isClosedEmbedding := by
    have h : comorphism (Functor.whiskerRight (𝟙 G) (forget GrpCat)) = 𝟙 _ := by
      rw [Functor.whiskerRight_id']
      exact (Functor.corepresentableBy _).homEquiv.symm_apply_apply (𝟙 _)
    rw [IsClosedEmbedding, h]
    exact fun x => ⟨x, rfl⟩

/-- `R ⊗_K K¹ ≃ R` as `R`-modules. -/
def gl1Trivialization (R : Type u) [CommRing R] [Algebra K R] :
    R ⊗[K] (Fin 1 → K) ≃ₗ[R] R :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R)
    (LinearEquiv.funUnique (Fin 1) K K)).trans (TensorProduct.AlgebraTensorModule.rid K R R)

/-- Every `R`-linear endomorphism of `R ⊗_K K¹` is a scalar, uniquely. -/
theorem algebraMap_end_gl1_bijective (R : Type u) [CommRing R] [Algebra K R] :
    Function.Bijective (algebraMap R (Module.End R (R ⊗[K] (Fin 1 → K)))) := by
  set ε := gl1Trivialization (K := K) R
  refine ⟨fun c c' h => ?_, fun g => ⟨ε (g (ε.symm 1)), LinearMap.ext fun x => ?_⟩⟩
  · have := congrArg (fun g : Module.End R (R ⊗[K] (Fin 1 → K)) => ε (g (ε.symm 1))) h
    simpa only [Module.algebraMap_end_apply, map_smul, LinearEquiv.apply_symm_apply,
      smul_eq_mul, mul_one] using this
  · rw [Module.algebraMap_end_apply]
    conv_rhs => rw [← ε.symm_apply_apply x]
    rw [← mul_one (ε x), ← smul_eq_mul, map_smul, map_smul, ← ε.symm_apply_apply (g (ε.symm 1)),
      ← map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, map_smul, ε.symm_apply_apply,
      ε.symm_apply_apply]

/-- `𝔾_m^1(R) = Rˣ ≃* GL_1(R) = Aut_R(R ⊗_K K¹)`, `u ↦ u · id`. -/
def gl1MulEquiv (R : Type u) [CommRing R] [Algebra K R] :
    (Fin 1 → Rˣ) ≃* LinearMap.GeneralLinearGroup R (R ⊗[K] (Fin 1 → K)) :=
  (MulEquiv.piUnique fun _ : Fin 1 => Rˣ).trans
    (Units.mapEquiv (AlgEquiv.ofBijective (Algebra.ofId R _)
      (algebraMap_end_gl1_bijective R)).toMulEquiv)

/-- `𝔾_m^1 ≅ GL_1` over `K`, by scalar matrices. -/
def splitTorusOneIsoGL : splitTorus K 1 ≅ Module.generalLinearGroupFunctor K (Fin 1 → K) :=
  NatIso.ofComponents (fun R => (gl1MulEquiv (K := K) R).toGrpIso) fun {R S} φ => by
    refine GrpCat.hom_ext <| MonoidHom.ext fun u => Units.ext <| LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul s v =>
      change (algebraMap S (Module.End S (S ⊗[K] (Fin 1 → K))) (φ.hom ((u 0 : Rˣ) : R)))
          (s ⊗ₜ[K] v) = LinearMap.liftBaseChange S (LinearMap.rTensor (Fin 1 → K) φ.hom.toLinearMap
          ∘ₗ (algebraMap R (Module.End R (R ⊗[K] (Fin 1 → K))) ((u 0 : Rˣ) : R)).restrictScalars K
          ∘ₗ TensorProduct.mk K R (Fin 1 → K) 1) (s ⊗ₜ[K] v)
      simp only [Fin.isValue, Module.algebraMap_end_apply, TensorProduct.smul_tmul', smul_eq_mul,
        mul_comm, LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
        Function.comp_apply, TensorProduct.mk_apply, one_mul, LinearMap.rTensor_tmul,
        AlgHom.toLinearMap_apply]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- At `n = 1`: `GL_1` is split, its diagonal torus being all of `GL_1 ≅ 𝔾_m`
(with `GL_1`'s affineness as hypothesis: the library has no such instance).
Catalogue: nt-def-split-algebraic-group. -/
theorem generalLinearGroupFunctor_one_isSplit
    [(Module.generalLinearGroupFunctor K (Fin 1 → K) ⋙ forget GrpCat).IsCorepresentable] :
    IsSplit (Module.generalLinearGroupFunctor K (Fin 1 → K)) :=
  ⟨closedSubgroupSelf _,
    ⟨⟨1, ⟨Functor.isoWhiskerLeft (CommAlgCat.restrictScalarsAlgebraMap K (SeparableClosure K))
        splitTorusOneIsoGL.symm ≪≫ NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
          GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun _ => Units.ext rfl)⟩⟩,
     fun _ _ _ _ => by intro x _; exact MonoidHom.mem_range.2 ⟨x, rfl⟩⟩,
    ⟨1, ⟨splitTorusOneIsoGL.symm⟩⟩⟩

/-- The Galois action on `X(G)` is not trivial, on a concrete group: over `𝔽_2`, with `x ∈ 𝔽_2^sep`
a root of `X² + X + 1`, the Frobenius `σ(y) = y²` moves the character `n ↦ x^n` of the constant
group `ℤ` (`σ(x) = x + 1 ≠ x`). Fails for a trivial action (`σ • χ = χ`).
Catalogue: nt-def-character-group, nt-not-character-group-of-a-torus. -/
theorem exists_smul_ne_galoisCharacterGroup_const :
    ∃ (σ : SeparableClosure (ZMod 2) ≃ₐ[ZMod 2] SeparableClosure (ZMod 2))
      (χ : galoisCharacterGroup
        ((Functor.const (CommAlgCat.{0} (ZMod 2))).obj (GrpCat.of (Multiplicative ℤ)))),
      σ • χ ≠ χ := by
  have h2 : (2 : SeparableClosure (ZMod 2)) = 0 := by
    have := map_ofNat (algebraMap (ZMod 2) (SeparableClosure (ZMod 2))) 2
    rw [show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero] at this
    exact this.symm
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root (k := SeparableClosure (ZMod 2))
    (Polynomial.X ^ 2 + Polynomial.X + 1)
    (ne_of_eq_of_ne (b := (2 : WithBot ℕ)) (by compute_degree!) (by decide)) (by
      rw [Polynomial.separable_def]
      have hd : Polynomial.derivative (Polynomial.X ^ 2 + Polynomial.X + 1 :
          Polynomial (SeparableClosure (ZMod 2))) = 1 := by
        simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_X,
          Polynomial.derivative_one, add_zero]
        rw [Nat.cast_ofNat, h2]
        simp
      rw [hd]; exact isCoprime_one_right)
  have hx' : x ^ 2 + x + 1 = 0 := by simpa using hx
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx'
  refine ⟨FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (SeparableClosure (ZMod 2)),
    ⟨fun R s => zpowersHom Rˣ (Units.map (s : SeparableClosure (ZMod 2) →* R) (Units.mk0 x hx0)),
      fun R S φ s g => ?_⟩, fun h => ?_⟩
  · show Units.map ((φ.hom.comp s : SeparableClosure (ZMod 2) →ₐ[ZMod 2] S) :
        SeparableClosure (ZMod 2) →* S) (Units.mk0 x hx0) ^
          Multiplicative.toAdd (show Multiplicative ℤ from g) =
      Units.map (φ.hom : R →* S) (Units.map (s : SeparableClosure (ZMod 2) →* R)
        (Units.mk0 x hx0) ^ Multiplicative.toAdd (show Multiplicative ℤ from g))
    rw [map_zpow]; rfl
  · have e := congrArg (fun χ : galoisCharacterGroup ((Functor.const (CommAlgCat.{0} (ZMod 2))).obj
      (GrpCat.of (Multiplicative ℤ))) => ((χ.1 (CommAlgCat.of (ZMod 2) (SeparableClosure (ZMod 2)))
        (AlgHom.id _ _) (Multiplicative.ofAdd (1 : ℤ)) : (SeparableClosure (ZMod 2))ˣ) :
          SeparableClosure (ZMod 2))) h
    change ((Units.map (((AlgHom.id (ZMod 2) (SeparableClosure (ZMod 2))).comp
        (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (SeparableClosure (ZMod 2))).toAlgHom :
          SeparableClosure (ZMod 2) →ₐ[ZMod 2] SeparableClosure (ZMod 2)) :
            SeparableClosure (ZMod 2) →* SeparableClosure (ZMod 2)) (Units.mk0 x hx0) ^ (1 : ℤ) :
              (SeparableClosure (ZMod 2))ˣ) : SeparableClosure (ZMod 2)) =
      ((Units.map ((AlgHom.id (ZMod 2) (SeparableClosure (ZMod 2)) :
        SeparableClosure (ZMod 2) →* SeparableClosure (ZMod 2))) (Units.mk0 x hx0) ^ (1 : ℤ) :
          (SeparableClosure (ZMod 2))ˣ) : SeparableClosure (ZMod 2)) at e
    rw [zpow_one, zpow_one] at e
    change FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (SeparableClosure (ZMod 2)) x = x at e
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] at e
    exact one_ne_zero (by linear_combination hx' - e - x * h2 : (1 : SeparableClosure (ZMod 2)) = 0)

/-- The factor `μ_0` of `D(d)` is `𝔾_m`, on a concrete ring: `D(0)(ℤ) = ℤˣ` has the point
`-1 ≠ 1`. Fails for a shifted index (`μ_{d_i + 1}`, so `μ_1`, trivial) or for `μ_0 = 1`.
Catalogue: nt-def-group-of-multiplicative-type. -/
theorem diagonalizableGroup_int_zero_exists_ne_one :
    ∃ x : (diagonalizableGroup ℤ (fun _ : Fin 1 => 0)).obj (CommAlgCat.of ℤ ℤ), x ≠ 1 :=
  ⟨fun _ => ⟨-1, (mem_rootsOfUnity _ _).2 (pow_zero _)⟩, fun h => by
    have := congrArg (fun y : (∀ _ : Fin 1, rootsOfUnity 0 ℤ) => ((y 0 : ℤˣ) : ℤ)) h
    change (-1 : ℤ) = 1 at this
    norm_num at this⟩

/-- `Res¹_{ℚ/ℚ} 𝔾_m(ℚ)` is trivial (`N_{ℚ/ℚ} = id`). Fails when the norm condition is dropped
(`Res¹ = Res`, whose `ℚ`-points `(ℚ ⊗_ℚ ℚ)ˣ` contain `-1`).
Catalogue: nt-con-norm-one-torus. -/
theorem normOneTorus_rat_self_eq_one (x : (normOneTorus ℚ ℚ).obj (CommAlgCat.of ℚ ℚ)) : x = 1 :=
  normOneTorus_self_eq_one _ x

/-- The trivial group `𝔾_m^0` over `ℚ` is split (its maximal torus has rank `0`). Fails when a
split maximal torus must have positive rank.
Catalogue: nt-def-split-algebraic-group. -/
theorem splitTorus_rat_zero_isSplit : IsSplit (splitTorus ℚ 0) :=
  splitTorus_isSplit 0

section NormOneConics

/-- `(1/2) · 2 = 1` in every `ℝ`-algebra. -/
theorem algebraMap_half_mul_two (R : Type) [CommRing R] [Algebra ℝ R] :
    algebraMap ℝ R (1 / 2) * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℝ R) 2, ← map_mul]
  norm_num

/-- The hyperbola `x² - y² = 1` over `ℝ` is `𝔾_m^1`, by `(x, y) ↦ x + y`, with inverse
`u ↦ ((u + u⁻¹)/2, (u - u⁻¹)/2)`. -/
def hyperbolaIsoSplitTorusOne : TorusExample.normOneGroup (1 : ℝ) ≅ splitTorus ℝ 1 :=
  NatIso.ofComponents (fun R => MulEquiv.toGrpIso
    { toFun := fun a _ => (TorusExample.hyperbolaChar.app R).hom a
      invFun := fun t => (⟨algebraMap ℝ R (1 / 2) * ((t 0 : (R : Type)ˣ) + ↑(t 0)⁻¹),
        algebraMap ℝ R (1 / 2) * ((t 0 : (R : Type)ˣ) - ↑(t 0)⁻¹), by
          rw [map_one, one_mul]
          linear_combination (4 * algebraMap ℝ R (1 / 2) ^ 2) * (t 0).mul_inv +
            (2 * algebraMap ℝ R (1 / 2) + 1) * algebraMap_half_mul_two R⟩ :
          TorusExample.NormOne (1 : ℝ) R)
      left_inv := fun a => TorusExample.NormOne.ext
        (by
          change algebraMap ℝ R (1 / 2) * ((a.x + a.y) + (a.x - a.y)) = a.x
          linear_combination a.x * algebraMap_half_mul_two R)
        (by
          change algebraMap ℝ R (1 / 2) * ((a.x + a.y) - (a.x - a.y)) = a.y
          linear_combination a.y * algebraMap_half_mul_two R)
      right_inv := fun t => funext fun i => by
        rw [Subsingleton.elim i 0]
        apply Units.ext
        change algebraMap ℝ R (1 / 2) * ((t 0 : (R : Type)ˣ) + ↑(t 0)⁻¹) +
          algebraMap ℝ R (1 / 2) * ((t 0 : (R : Type)ˣ) - ↑(t 0)⁻¹) = t 0
        linear_combination ((t 0 : (R : Type)ˣ) : (R : Type)) * algebraMap_half_mul_two R
      map_mul' := fun a b => funext fun _ => map_mul (TorusExample.hyperbolaChar.app R).hom a b })
    fun φ => GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun _ =>
      Units.ext (map_add φ.hom _ _).symm)

/-- The hyperbola over `ℝ` is affine, corepresented as `𝔾_m^1` is, through
`hyperbolaIsoSplitTorusOne`. -/
local instance hyperbolaIsCorepresentable :
    (TorusExample.normOneGroup (1 : ℝ) ⋙ forget GrpCat).IsCorepresentable :=
  ((splitTorusCorepresentableBy ℝ 1).ofIso
    (Functor.isoWhiskerRight hyperbolaIsoSplitTorusOne.symm (forget GrpCat))).isCorepresentable

/-- `X² + 1` is irreducible over `ℝ` (degree two, no real root). -/
theorem real_X_sq_add_one_irreducible : Irreducible (Polynomial.X ^ 2 + 1 : Polynomial ℝ) := by
  have hd : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by compute_degree!
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [hd]; simp
  · intro x hx
    simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hx
    nlinarith [sq_nonneg x]

/-- Some `ℝ`-automorphism of `ℝ̄` sends a square root `z` of `-1` to `-z` (both have
minimal polynomial `X² + 1`, and `ℝ̄/ℝ` is normal). -/
theorem exists_algEquiv_algebraicClosure_real_neg (z : AlgebraicClosure ℝ) (hz : z * z = -1) :
    ∃ σ : AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ, σ z = -z := by
  have hm : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).Monic := by monicity!
  have h1 := minpoly.eq_of_irreducible_of_monic real_X_sq_add_one_irreducible (x := z)
    (by simp [sq, hz]) hm
  have h2 := minpoly.eq_of_irreducible_of_monic real_X_sq_add_one_irreducible (x := -z)
    (by simp [sq, hz]) hm
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℝ)
    (E := AlgebraicClosure ℝ)).1 (h2.symm.trans h1)
  exact ⟨σ, hσ⟩

/-- `ℝ̄` has a square root of `-1`. -/
theorem exists_mul_self_eq_neg_one_algebraicClosure_real :
    ∃ z : AlgebraicClosure ℝ, z * z = -1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℝ) (by norm_num : 0 < 2)
  exact ⟨z, by rw [← sq]; exact hz⟩

/-- A chosen square root of `-1` in `ℝ̄`. -/
def sqrtNegOne : AlgebraicClosure ℝ :=
  Classical.choose exists_mul_self_eq_neg_one_algebraicClosure_real

/-- `sqrtNegOne² = -1`. -/
theorem sqrtNegOne_mul_self : sqrtNegOne * sqrtNegOne = -1 :=
  Classical.choose_spec exists_mul_self_eq_neg_one_algebraicClosure_real

/-- Over an `ℝ`-algebra with `j² = -1`, the points `(x, y)` of the circle
`x² + y² = 1` are the units, by `(x, y) ↦ x + j y`. -/
def circleMulEquiv (R : Type) [CommRing R] [Algebra ℝ R] (j : R) (hj : j * j = -1) :
    TorusExample.NormOne (-1 : ℝ) R ≃* Rˣ where
  toFun a := ⟨a.x + j * a.y, a.x - j * a.y,
    by have e := a.eq; rw [map_neg, map_one] at e; linear_combination e - a.y * a.y * hj,
    by have e := a.eq; rw [map_neg, map_one] at e; linear_combination e - a.y * a.y * hj⟩
  invFun u := ⟨algebraMap ℝ R (1 / 2) * ((u : R) + ↑u⁻¹),
    -(algebraMap ℝ R (1 / 2) * j) * ((u : R) - ↑u⁻¹), by
      rw [map_neg, map_one]
      linear_combination (4 * algebraMap ℝ R (1 / 2) ^ 2) * u.mul_inv +
        (algebraMap ℝ R (1 / 2) ^ 2 * ((u : R) - ↑u⁻¹) ^ 2) * hj +
        (2 * algebraMap ℝ R (1 / 2) + 1) * algebraMap_half_mul_two R⟩
  left_inv a := TorusExample.NormOne.ext
    (by
      change algebraMap ℝ R (1 / 2) * ((a.x + j * a.y) + (a.x - j * a.y)) = a.x
      linear_combination a.x * algebraMap_half_mul_two R)
    (by
      change -(algebraMap ℝ R (1 / 2) * j) * ((a.x + j * a.y) - (a.x - j * a.y)) = a.y
      linear_combination (-2 * algebraMap ℝ R (1 / 2) * a.y) * hj +
        a.y * algebraMap_half_mul_two R)
  right_inv u := Units.ext (by
    change algebraMap ℝ R (1 / 2) * ((u : R) + ↑u⁻¹) +
      j * (-(algebraMap ℝ R (1 / 2) * j) * ((u : R) - ↑u⁻¹)) = u
    linear_combination (u : R) * algebraMap_half_mul_two R -
      (algebraMap ℝ R (1 / 2) * ((u : R) - ↑u⁻¹)) * hj)
  map_mul' a b := Units.ext (by
    change (a * b).x + j * (a * b).y = (a.x + j * a.y) * (b.x + j * b.y)
    simp only [TorusExample.NormOne.mul_x, TorusExample.NormOne.mul_y, map_neg, map_one]
    linear_combination (-(a.y * b.y)) * hj)

/-- The polynomial `X₀² + X₁² - 1` cutting out the circle. -/
def circlePoly : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 * MvPolynomial.X 0 -
    algebraMap ℝ _ (-1) * (MvPolynomial.X 1 * MvPolynomial.X 1) - 1

/-- The coordinate ring `ℝ[X₀, X₁]/(X₀² + X₁² - 1)` of the circle. -/
abbrev circleRing : Type := MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {circlePoly}

/-- A point `(x, y)` of the circle kills `X₀² + X₁² - 1`. -/
theorem aeval_circlePoly {R : Type} [CommRing R] [Algebra ℝ R]
    (a : TorusExample.NormOne (-1 : ℝ) R) :
    MvPolynomial.aeval ![a.x, a.y] circlePoly = 0 := by
  simp only [circlePoly, map_sub, map_mul, AlgHom.commutes, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact sub_eq_zero.2 a.eq

/-- The circle is affine, `Hom_ℝ(ℝ[X₀, X₁]/(X₀² + X₁² - 1), R) ≃ {x² + y² = 1}`,
`f ↦ (f(X₀), f(X₁))`. -/
def circleCorepresentableBy :
    (TorusExample.normOneGroup (-1 : ℝ) ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of ℝ circleRing) where
  homEquiv {R} :=
    { toFun := fun f => (⟨(f.hom.comp (Ideal.Quotient.mkₐ ℝ _)) (MvPolynomial.X 0),
          (f.hom.comp (Ideal.Quotient.mkₐ ℝ _)) (MvPolynomial.X 1), by
            have h : (f.hom.comp (Ideal.Quotient.mkₐ ℝ (Ideal.span {circlePoly}))) circlePoly =
                0 := by
              rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
                Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
            simp only [circlePoly, map_sub, map_mul, AlgHom.commutes, map_one] at h
            exact sub_eq_zero.1 h⟩ : TorusExample.NormOne (-1 : ℝ) R)
      invFun := fun a => CommAlgCat.ofHom (Ideal.Quotient.liftₐ _
        (MvPolynomial.aeval ![(a : TorusExample.NormOne (-1 : ℝ) R).x, a.y]) fun p hp => by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hp
          rw [map_mul]
          exact mul_eq_zero_of_right _ (aeval_circlePoly (R := R) a))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        apply Ideal.Quotient.algHom_ext
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> exact MvPolynomial.aeval_X _ _
      right_inv := fun a => TorusExample.NormOne.ext (MvPolynomial.aeval_X _ _)
        (MvPolynomial.aeval_X _ _) }
  homEquiv_comp _ _ := rfl

/-- The circle over `ℝ` is affine: an instance form of `circleCorepresentableBy`. -/
local instance circleIsCorepresentable :
    (TorusExample.normOneGroup (-1 : ℝ) ⋙ forget GrpCat).IsCorepresentable :=
  circleCorepresentableBy.isCorepresentable

/-- The image of `sqrtNegOne` in an `ℝ̄^sep`-algebra squares to `-1`. -/
theorem sqrtNegOne_image_mul_self (R : CommAlgCat.{0} (SeparableClosure (AlgebraicClosure ℝ))) :
    algebraMap (SeparableClosure (AlgebraicClosure ℝ)) R
        (algebraMap (AlgebraicClosure ℝ) _ sqrtNegOne) *
      algebraMap (SeparableClosure (AlgebraicClosure ℝ)) R
        (algebraMap (AlgebraicClosure ℝ) _ sqrtNegOne) = -1 := by
  rw [← map_mul, ← map_mul, sqrtNegOne_mul_self, map_neg, map_one, map_neg, map_one]

/-- An `ℝ̄^sep`-algebra seen as an `ℝ`-algebra, through `ℝ → ℝ̄ → ℝ̄^sep`. -/
abbrev sepClosureRealAlg (R : CommAlgCat.{0} (SeparableClosure (AlgebraicClosure ℝ))) :
    CommAlgCat.{0} ℝ :=
  (CommAlgCat.restrictScalarsAlgebraMap ℝ (AlgebraicClosure ℝ)).obj
    ((CommAlgCat.restrictScalarsAlgebraMap (AlgebraicClosure ℝ)
      (SeparableClosure (AlgebraicClosure ℝ))).obj R)

/-- The image of `sqrtNegOne` in an `ℝ̄^sep`-algebra, as an element of the
`ℝ`-algebra. -/
def sepClosureSqrtNegOne (R : CommAlgCat.{0} (SeparableClosure (AlgebraicClosure ℝ))) :
    sepClosureRealAlg R :=
  algebraMap (SeparableClosure (AlgebraicClosure ℝ)) R
    (algebraMap (AlgebraicClosure ℝ) _ sqrtNegOne)

/-- Over the `ℝ̄^sep`-algebras the circle is `𝔾_m`, by `(x, y) ↦ x + i y`. -/
def circleResIso :
    CommAlgCat.restrictScalarsAlgebraMap (AlgebraicClosure ℝ)
        (SeparableClosure (AlgebraicClosure ℝ)) ⋙
      (CommAlgCat.restrictScalarsAlgebraMap ℝ (AlgebraicClosure ℝ) ⋙
        TorusExample.normOneGroup (-1 : ℝ)) ≅
      splitTorus (SeparableClosure (AlgebraicClosure ℝ)) 1 :=
  NatIso.ofComponents (fun (R : CommAlgCat.{0} (SeparableClosure (AlgebraicClosure ℝ))) =>
    MulEquiv.toGrpIso ((@circleMulEquiv (sepClosureRealAlg R) (sepClosureRealAlg R).commRing
      (sepClosureRealAlg R).algebra (sepClosureSqrtNegOne R) (sqrtNegOne_image_mul_self R)).trans
      (MulEquiv.piUnique fun _ : Fin 1 => (R : Type)ˣ).symm))
    fun {R S} φ => GrpCat.hom_ext (MonoidHom.ext fun a => funext fun _ => Units.ext (by
      change φ.hom (show (R : Type) from a.x) + algebraMap _ S
          (algebraMap (AlgebraicClosure ℝ) _ sqrtNegOne) * φ.hom (show (R : Type) from a.y) =
        φ.hom ((show (R : Type) from a.x) + algebraMap _ R
          (algebraMap (AlgebraicClosure ℝ) _ sqrtNegOne) * (show (R : Type) from a.y))
      rw [map_add, map_mul, AlgHom.commutes]))

/-- The circle over `ℝ̄` is a torus (of rank one). -/
theorem isTorus_res_circle :
    IsTorus (CommAlgCat.restrictScalarsAlgebraMap ℝ (AlgebraicClosure ℝ) ⋙
      TorusExample.normOneGroup (-1 : ℝ)) :=
  ⟨1, ⟨circleResIso⟩⟩

/-- The hyperbola `x² - y² = 1` over `ℝ` is split: it is its own maximal torus, and it is
isomorphic over `ℝ` itself to `𝔾_m` by `(x, y) ↦ x + y`. A non-degenerate positive beside the
examples `𝔾_m^n` and `GL_1`: the group is cut out by an equation, not given as `(Rˣ)^n`, and its
split structure has to be found.
Catalogue: nt-def-split-algebraic-group. -/
theorem normOneGroup_one_isSplit : IsSplit (TorusExample.normOneGroup (1 : ℝ)) :=
  ⟨closedSubgroupSelf _,
    ⟨⟨1, ⟨Functor.isoWhiskerLeft (CommAlgCat.restrictScalarsAlgebraMap ℝ (SeparableClosure ℝ))
        hyperbolaIsoSplitTorusOne ≪≫ NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
          GrpCat.hom_ext (MonoidHom.ext fun _ => funext fun _ => Units.ext rfl)⟩⟩,
     fun _ _ _ _ => by intro x _; exact MonoidHom.mem_range.2 ⟨x, rfl⟩⟩,
    ⟨1, ⟨hyperbolaIsoSplitTorusOne⟩⟩⟩

/-- The circle `x² + y² = 1` over `ℝ` is not split, though it is a torus (split over `ℝ̄`). If
`T` were a split maximal torus, `T ≅ 𝔾_m^n`, maximality against the whole circle over `ℝ̄` would
put the point `p = (0, 1)` in the image of `T(ℝ̄) = (ℝ̄ˣ)^n`, say `p = T.ι(t)`. As `p` has order
`4`, some coordinate `z` of `t` has `z² = -1`; an `ℝ`-automorphism `σ` of `ℝ̄` with `σ z = -z`
fixes `p`, hence (naturality and injectivity of `T.ι`) fixes `t`, so `z = -z`: absurd. Fails for
`IsSplit := True`, for `IsSplit` without the maximality clause (the trivial subgroup is a split
torus of every affine group), and for `IsSplit` asking only for a torus in place of a split torus.
Catalogue: nt-def-split-algebraic-group. -/
theorem not_isSplit_normOneGroup_neg_one : ¬ IsSplit (TorusExample.normOneGroup (-1 : ℝ)) := by
  rintro ⟨T, ⟨-, hmax⟩, n, ⟨e⟩⟩
  let Y := (CommAlgCat.restrictScalarsAlgebraMap ℝ (AlgebraicClosure ℝ)).obj
    (CommAlgCat.of (AlgebraicClosure ℝ) (AlgebraicClosure ℝ))
  have h2 : (2 : AlgebraicClosure ℝ) ≠ 0 := by
    have := (algebraMap ℝ (AlgebraicClosure ℝ)).injective.ne (two_ne_zero (α := ℝ))
    rwa [map_ofNat, map_zero] at this
  let p0 : TorusExample.NormOne (-1 : ℝ) Y := ⟨0, 1, by rw [map_neg, map_one]; ring⟩
  let p : (TorusExample.normOneGroup (-1 : ℝ)).obj Y := p0
  obtain ⟨s, hs⟩ := hmax (closedSubgroupSelf _) isTorus_res_circle (fun _ x _ => ⟨x, rfl⟩)
    (CommAlgCat.of (AlgebraicClosure ℝ) (AlgebraicClosure ℝ)) ⟨p, rfl⟩
  have hs' : (T.ι.app Y).hom s = p := hs
  have inj := TorusExample.closedSubgroup_injective_app T Y
  have hpp0 : p0 * p0 ≠ 1 := by
    intro h
    have := congrArg TorusExample.NormOne.x h
    simp only [p0, TorusExample.NormOne.mul_x, TorusExample.NormOne.one_x, map_neg,
      map_one] at this
    have this' : (0 : AlgebraicClosure ℝ) * 0 + -1 * (1 * 1) = 1 := this
    apply h2
    linear_combination -this'
  have hpp : p * p ≠ 1 := hpp0
  have hp40 : (p0 * p0) * (p0 * p0) = 1 := by
    apply TorusExample.NormOne.ext <;>
      simp only [p0, TorusExample.NormOne.mul_x, TorusExample.NormOne.mul_y,
        TorusExample.NormOne.one_x, TorusExample.NormOne.one_y, map_neg, map_one] <;> ring
  have hp4 : (p * p) * (p * p) = 1 := hp40
  have hss : s * s ≠ 1 := fun h => hpp (by rw [← hs', ← map_mul, h, map_one])
  have hs4 : (s * s) * (s * s) = 1 := inj (by rw [map_mul, map_mul, hs', hp4, map_one])
  let m := (e.app Y).groupIsoToMulEquiv
  let t := m s
  have ht : t * t ≠ 1 := fun h => hss (m.injective (by rw [map_mul, map_one]; exact h))
  have ht4 : (t * t) * (t * t) = 1 := by
    have := congrArg m hs4
    rwa [map_mul, map_mul, map_one] at this
  obtain ⟨k, hk⟩ : ∃ k, t k * t k ≠ 1 := by
    by_contra hc
    exact ht (funext fun k => not_not.1 fun h => hc ⟨k, h⟩)
  let z : AlgebraicClosure ℝ := ((t k : Yˣ) : Y)
  have hz4 : z * z * (z * z) = 1 := by
    have := congrArg (fun w : Fin n → Yˣ => ((w k : Yˣ) : Y)) ht4
    change ((t k * t k * (t k * t k) : Yˣ) : Y) = ((1 : Yˣ) : Y) at this
    simp only [Units.val_mul, Units.val_one] at this
    exact this
  have hz2 : z * z ≠ 1 := fun h =>
    hk (Units.ext (by
      change ((t k : Yˣ) : Y) * ((t k : Yˣ) : Y) = 1
      exact h))
  have hzz : z * z = -1 := by
    have : (z * z - 1) * (z * z + 1) = 0 := by linear_combination hz4
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hz2
    · exact eq_neg_of_add_eq_zero_left h
  obtain ⟨σ, hσ⟩ := exists_algEquiv_algebraicClosure_real_neg z hzz
  let σY : Y ⟶ Y := @CommAlgCat.ofHom ℝ _ (AlgebraicClosure ℝ) (AlgebraicClosure ℝ) _
    (Algebra.compHom (AlgebraicClosure ℝ) (algebraMap ℝ (AlgebraicClosure ℝ))) _
    (Algebra.compHom (AlgebraicClosure ℝ) (algebraMap ℝ (AlgebraicClosure ℝ)))
    (@AlgHom.mk ℝ (AlgebraicClosure ℝ) (AlgebraicClosure ℝ) _ _ _
      (Algebra.compHom (AlgebraicClosure ℝ) (algebraMap ℝ (AlgebraicClosure ℝ)))
      (Algebra.compHom (AlgebraicClosure ℝ) (algebraMap ℝ (AlgebraicClosure ℝ)))
      σ.toRingHom (fun r => σ.commutes r))
  have hfix : (T.group.map σY).hom s = s := inj (by
    have nat := congrArg (fun f => f.hom s) (T.ι.naturality σY)
    simp only [GrpCat.hom_comp, MonoidHom.comp_apply] at nat
    rw [nat, hs']
    apply TorusExample.NormOne.ext
    · exact map_zero σ
    · exact map_one σ)
  have nat2 := congrArg (fun f => f.hom s) (e.hom.naturality σY)
  simp only [GrpCat.hom_comp, MonoidHom.comp_apply, hfix] at nat2
  have hkk := congrArg (fun w : Fin n → Yˣ => ((w k : Yˣ) : Y)) nat2
  change z = σ z at hkk
  rw [hσ] at hkk
  have h2z : (2 : AlgebraicClosure ℝ) * z = 0 := by linear_combination hkk
  have hz0 : z = 0 := (mul_eq_zero.1 h2z).resolve_left h2
  rw [hz0, zero_mul] at hzz
  exact one_ne_zero (neg_eq_zero.1 hzz.symm)

end NormOneConics

end AlgebraicGeometry.AffineGroupScheme

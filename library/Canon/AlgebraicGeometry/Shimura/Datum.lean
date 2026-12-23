import Canon.NumberTheory.ComplexMultiplication.CMType
import Canon.AlgebraicGeometry.Group.Torus.Induced
import Canon.AlgebraicGeometry.HodgeStructure.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.Tactic.Group

noncomputable section

open CategoryTheory TensorProduct

local notation "𝔸f" => CommAlgCat.of ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)

namespace ShimuraDatum

variable (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0})

/-- Restriction of scalars from `ℝ`-algebras to `ℚ`-algebras: `G_ℝ` is `restrictScalarsReal ⋙ G`.
Auxiliary: the base change `G_ℝ` of the `h_x` of a Shimura datum.
See more: Milne, *Introduction to Shimura Varieties*, Definition 12.5, p. 113.
Catalogue: nt-def-special-point-cm-point-of-a-shimura-datum. -/
def restrictScalarsReal : CommAlgCat.{0} ℝ ⥤ CommAlgCat.{0} ℚ where
  obj A :=
    letI : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ ℝ)
    CommAlgCat.of ℚ A
  map {A B} f :=
    letI : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ ℝ)
    letI : Algebra ℚ B := Algebra.compHom B (algebraMap ℚ ℝ)
    CommAlgCat.ofHom f.hom.toRingHom.toRatAlgHom

/-- Every element of `ℂ ⊗_ℝ A` is `1 ⊗ a + i ⊗ b`.
See more: Milne, *Introduction to Shimura Varieties*, Definition 12.5, p. 113.
Catalogue: nt-def-special-point-cm-point-of-a-shimura-datum. -/
theorem exists_eq_one_tmul_add_I_tmul {A : Type*} [CommRing A] [Algebra ℝ A] (x : ℂ ⊗[ℝ] A) :
    ∃ a b : A, x = (1 : ℂ) ⊗ₜ a + Complex.I ⊗ₜ b := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp only [tmul_zero, add_zero]⟩
  | tmul z w =>
    refine ⟨z.re • w, z.im • w, ?_⟩
    rw [← smul_tmul, ← smul_tmul, ← add_tmul]
    congr 1
    apply Complex.ext <;> simp only [Complex.real_smul, mul_one, Complex.re_add_im]
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    exact ⟨a + a', b + b', by rw [tmul_add, tmul_add]; abel⟩

/-- `𝕊(ℂ) = (ℂ ⊗_ℝ ℂ)ˣ ≅ ℂˣ × ℂˣ` through `ℂ ⊗_ℝ ℂ ≅ ℂ × ℂ`, `a ⊗ b ↦ (ab, āb)`; a real point
`z ⊗ 1` goes to `(z, z̄)`.
See more: Milne, *Introduction to Shimura Varieties*, Definition 12.5, p. 113.
Catalogue: nt-def-special-point-cm-point-of-a-shimura-datum. -/
def complexSplitting : ℂ ⊗[ℝ] ℂ ≃ₐ[ℝ] ℂ × ℂ :=
  AlgEquiv.ofBijective ((Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)).prod
      (Algebra.TensorProduct.productMap Complex.conjAe.toAlgHom (AlgHom.id ℝ ℂ)))
    ⟨fun x y h => by
      obtain ⟨a, b, rfl⟩ := exists_eq_one_tmul_add_I_tmul x
      obtain ⟨a', b', rfl⟩ := exists_eq_one_tmul_add_I_tmul y
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      simp only [AlgHom.prod_apply, map_add, Algebra.TensorProduct.productMap_apply_tmul,
        AlgHom.id_apply, AlgEquiv.coe_toAlgHom, Complex.conjAe_coe, Prod.fst_add, Prod.snd_add,
        map_one, Complex.conj_I, one_mul] at h₁ h₂
      have hb : Complex.I * (2 * (b - b')) = 0 := by linear_combination h₁ - h₂
      have hb' : b = b' := by
        rcases mul_eq_zero.1 hb with h | h
        · exact absurd h Complex.I_ne_zero
        · linear_combination h / 2
      have ha : a = a' := by linear_combination h₁ - Complex.I * hb'
      rw [ha, hb'], fun v =>
      ⟨(1 : ℂ) ⊗ₜ ((v.1 + v.2) / 2) + Complex.I ⊗ₜ (-Complex.I * (v.1 - v.2) / 2), by
        ext <;> simp only [AlgHom.prod_apply, map_add,
          Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgEquiv.coe_toAlgHom,
          Complex.conjAe_coe, Prod.fst_add, Prod.snd_add, map_one, Complex.conj_I, one_mul]
        · linear_combination -(v.1 - v.2) / 2 * Complex.I_sq
        · linear_combination (v.1 - v.2) / 2 * Complex.I_sq⟩⟩

/-- `ℂ ⊗_ℝ ℂ ≅ ℂ × ℂ` sends `a ⊗ b` to `(ab, āb)`.
See more: Milne, *Introduction to Shimura Varieties*, Definition 12.5, p. 113.
Catalogue: nt-def-special-point-cm-point-of-a-shimura-datum. -/
theorem complexSplitting_tmul (a b : ℂ) :
    complexSplitting (a ⊗ₜ b) = (a * b, (starRingEnd ℂ) a * b) :=
  rfl

/-- A homomorphism `h : 𝕊 → G_ℝ`: a morphism of group functors on `ℝ`-algebras from the Deligne
torus `𝕊 = Res_{ℂ/ℝ} 𝔾_m` to `G_ℝ`. Its `ℝ`-points `h : ℂˣ → G(ℝ)` and `ℂ`-points
`h_ℂ : ℂˣ × ℂˣ → G(ℂ)` are `DeligneHom.toFun` and `DeligneHom.complex`. Auxiliary: the `h_x` of a
Shimura datum.
See more: Milne, *Introduction to Shimura Varieties*, Definition 12.5, p. 113.
See more: Clay Math. Proc. 4 (Milne), Definition 12.5, p. 345.
See more: Clay Math. Proc. 4 (Milne), Definition 12.5, p. 344.
Catalogue: nt-def-special-point-cm-point-of-a-shimura-datum. -/
structure DeligneHom where
  /-- `h : 𝕊 → G_ℝ` as a morphism of group functors on `ℝ`-algebras. -/
  hom : AlgebraicTorus.deligneTorus ⋙ forget₂ CommGrpCat GrpCat ⟶ restrictScalarsReal ⋙ G

variable {G}

/-- `h` on real points, `h : 𝕊(ℝ) = ℂˣ → G(ℝ)`.
See more: Milne, *Introduction to Shimura Varieties*, Definition 12.5, p. 113.
Catalogue: nt-def-special-point-cm-point-of-a-shimura-datum. -/
def DeligneHom.toFun (h : DeligneHom G) : ℂˣ →* G.obj (.of ℚ ℝ) :=
  (h.hom.app (.of ℝ ℝ)).hom.comp (Units.map (Algebra.TensorProduct.rid ℝ ℝ ℂ).symm.toMonoidHom)

/-- `h_ℂ` on complex points, `h_ℂ : 𝕊(ℂ) = ℂˣ × ℂˣ → G(ℂ)`.
See more: Milne, *Introduction to Shimura Varieties*, Definition 12.5, p. 113.
Catalogue: nt-def-special-point-cm-point-of-a-shimura-datum. -/
def DeligneHom.complex (h : DeligneHom G) : ℂˣ × ℂˣ →* G.obj (.of ℚ ℂ) :=
  (h.hom.app (.of ℝ ℂ)).hom.comp
    ((Units.map complexSplitting.symm.toMonoidHom).comp MulEquiv.prodUnits.symm.toMonoidHom)

/-- `(T, h)` is a special pair: `T` is a torus, `ι : T → G` is a monomorphism (injective on all
points), and `h(ℂˣ) ⊆ T(ℝ)`.
See more: Milne, *Introduction to Shimura Varieties*, Definition 12.5, p. 113.
See more: Clay Math. Proc. 4 (Milne), Definition 12.5, p. 345.
See more: Clay Math. Proc. 4 (Milne), Definition 12.5, p. 344.
Catalogue: nt-def-special-point-cm-point-of-a-shimura-datum. -/
def IsSpecialPair {T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}} (ι : T ⋙ forget₂ CommGrpCat GrpCat ⟶ G)
    (h : DeligneHom G) : Prop :=
  AlgebraicTorus.IsTorus T ∧ (∀ A, Function.Injective (ι.app A).hom) ∧
    h.toFun.range ≤ (ι.app (.of ℚ ℝ)).hom.range

/-- `x` (with `h = h_x`) is a special point: `h(ℂˣ) ⊆ T(ℝ)` for some torus `T ⊆ G`. Under SV4 and
SV6 special points are called CM points.
See more: Milne, *Introduction to Shimura Varieties*, Definition 12.5, p. 113.
See more: Clay Math. Proc. 4 (Milne), Definition 12.5, p. 345.
See more: Clay Math. Proc. 4 (Milne), Definition 12.5, p. 344.
Catalogue: nt-def-special-point-cm-point-of-a-shimura-datum. -/
def IsSpecialPoint (h : DeligneHom G) : Prop :=
  ∃ (T : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}) (ι : T ⋙ forget₂ CommGrpCat GrpCat ⟶ G),
    IsSpecialPair ι h

variable (G) (X : Type*) [MulAction (G.obj (.of ℚ ℚ)) X]

/-- `Sh_K(G,X)(ℂ) = G(ℚ)\X × G(𝔸_f)/K`: `(x, a) ~ (qx, qak)` for `q ∈ G(ℚ)`, `k ∈ K`.
See more: Milne, *Introduction to Shimura Varieties*, p. 118, prose.
See more: Clay Math. Proc. 4 (Milne), §13, unnumbered, p. 349.
Catalogue: nt-con-hecke-operator-t-g-between-shimura-varieties-of-different-le. -/
def ComplexPoints (K : Subgroup (G.obj 𝔸f)) : Type _ :=
  Quot fun p p' : X × G.obj 𝔸f => ∃ q : G.obj (.of ℚ ℚ), ∃ k ∈ K, p'.1 = q • p.1 ∧
    p'.2 = (G.map (CommAlgCat.ofHom (Algebra.ofId ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)))).hom
      q * p.2 * k

variable {G X} in
/-- The Hecke operator `T(g) : Sh_K(G,X)(ℂ) → Sh_{K'}(G,X)(ℂ)`, `[x, a]_K ↦ [x, ag]_{K'}`, for
`g⁻¹Kg ⊆ K'`.
See more: Milne, *Introduction to Shimura Varieties*, p. 118, prose.
See more: Clay Math. Proc. 4 (Milne), §13, unnumbered, p. 349.
Catalogue: nt-con-hecke-operator-t-g-between-shimura-varieties-of-different-le. -/
def heckeMap (g : G.obj 𝔸f) {K K' : Subgroup (G.obj 𝔸f)} (hg : ∀ k ∈ K, g⁻¹ * k * g ∈ K') :
    ComplexPoints G X K → ComplexPoints G X K' :=
  Quot.lift (fun p => Quot.mk _ (p.1, p.2 * g)) fun p p' ⟨q, k, hk, h1, h2⟩ =>
    Quot.sound ⟨q, g⁻¹ * k * g, hg k hk, h1, by rw [h2]; group⟩

variable {G} in
/-- The cocharacter `μ_{h̄}` of `h̄ = ν ∘ h : 𝕊 → T_ℝ`, for `ν : G → T = G/G^der`, on `ℂ`-points:
`μ_{h̄}(z) = ν(h_ℂ(z, 1))`.
See more: Milne, *Introduction to Shimura Varieties*, p. 119, prose.
See more: Clay Math. Proc. 4 (Milne), §13, p. 349.
See more: Deligne, *Travaux de Shimura*, §3.9.
Catalogue: nt-con-reciprocity-homomorphism-r-t-h-for-the-toric-quotient-g-g-de. -/
def quotientCocharacter {D : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}}
    (ν : G ⟶ D ⋙ forget₂ CommGrpCat GrpCat) (h : DeligneHom G) : ℂˣ →* D.obj (.of ℚ ℂ) :=
  (ν.app (.of ℚ ℂ)).hom.comp (h.complex.comp (MonoidHom.inl ℂˣ ℂˣ))

/-- `r(T, μ) : Res_{E/ℚ} 𝔾_m → T` for a cocharacter `μ` of `T` defined over `E ⊆ ℂ`, fixed by its
`ℂ`-points: `r(y) = ∏_σ τ_σ(μ(τ_σ⁻¹ y_σ))`, `y_σ` the image of `y` under `e ⊗ z ↦ σ(e)z`, for every
choice of automorphisms `τ_σ` of `ℂ` extending the embeddings `σ : E → ℂ`.
See more: Milne, *Introduction to Shimura Varieties*, p. 119, prose.
See more: Clay Math. Proc. 4 (Milne), §13, p. 349.
See more: Deligne, *Travaux de Shimura*, §3.9.
Catalogue: nt-con-reciprocity-homomorphism-r-t-h-for-the-toric-quotient-g-g-de. -/
structure ReciprocityHom (E : Subfield ℂ) [FiniteDimensional ℚ E]
    {D : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}} (μ : ℂˣ →* D.obj (.of ℚ ℂ)) where
  /-- The morphism `Res_{E/ℚ} 𝔾_m → T` of group functors. -/
  toHom : AlgebraicTorus.weilRestrictionGm E ⟶ D
  /-- The value on `ℂ`-points. -/
  app_complex : ∀ τ : (E →ₐ[ℚ] ℂ) → ℂ ≃ₐ[ℚ] ℂ, (∀ σ (x : E), τ σ x = σ x) → ∀ y : (E ⊗[ℚ] ℂ)ˣ,
    (toHom.app (.of ℚ ℂ)).hom y = ∏ᶠ σ, (D.map (CommAlgCat.ofHom (τ σ : ℂ →ₐ[ℚ] ℂ))).hom
      (μ (Units.map ((τ σ).symm : ℂ →* ℂ)
        (Units.map (Algebra.TensorProduct.productMap σ (AlgHom.id ℚ ℂ) : E ⊗[ℚ] ℂ →* ℂ) y)))

/-- The reciprocity homomorphism `r = r(T, h̄) : 𝔸_E^× = (E ⊗ 𝔸_ℚ)ˣ → T(𝔸_ℚ)`.
See more: Milne, *Introduction to Shimura Varieties*, p. 119, prose.
See more: Clay Math. Proc. 4 (Milne), §13, p. 349.
See more: Deligne, *Travaux de Shimura*, §3.9.
Catalogue: nt-con-reciprocity-homomorphism-r-t-h-for-the-toric-quotient-g-g-de. -/
def ReciprocityHom.adelic {E : Subfield ℂ} [FiniteDimensional ℚ E]
    {D : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0}} {μ : ℂˣ →* D.obj (.of ℚ ℂ)} (r : ReciprocityHom E μ) :
    (E ⊗[ℚ] NumberField.AdeleRing ℤ ℚ)ˣ →* D.obj (.of ℚ (NumberField.AdeleRing ℤ ℚ)) :=
  (r.toHom.app (.of ℚ (NumberField.AdeleRing ℤ ℚ))).hom

variable {G}

/-- `(G, X)` is of Hodge type: an injective symplectic-similitude representation `ρ : G → GL(V)`
carries each `h ∈ X` to a Hodge structure of type `{(-1,0),(0,-1)}` polarized by `±ψ`.
See more: Milne, *Introduction to Shimura Varieties*, p. 127, unnumbered.
Catalogue: nt-def-shimura-datum-of-abelian-type-2. -/
def IsHodgeType (X : Set (DeligneHom G)) : Prop :=
  ∃ (n : ℕ) (ψ : LinearMap.BilinForm ℚ (Fin n → ℚ))
    (ρ : ∀ A : CommAlgCat.{0} ℚ, G.obj A →* LinearMap.GeneralLinearGroup A (A ⊗[ℚ] (Fin n → ℚ))),
    ψ.Nondegenerate ∧ ψ.IsAlt ∧ (∀ A, Function.Injective (ρ A)) ∧
    (∀ (A B : CommAlgCat.{0} ℚ) (f : A ⟶ B) g x, (ρ B ((G.map f).hom g)).val
      (f.hom.toLinearMap.rTensor _ x) = f.hom.toLinearMap.rTensor _ ((ρ A g).val x)) ∧
    (∀ (A : CommAlgCat.{0} ℚ) g, ∃ c : Aˣ, ∀ x y,
      ψ.baseChange A ((ρ A g).val x) ((ρ A g).val y) = c * ψ.baseChange A x y) ∧
    ∀ h ∈ X, ∃ s : HodgeStructure ℚ (Fin n → ℚ), s.type ⊆ {(-1, 0), (0, -1)} ∧
      (s.IsPolarization (-1) ψ ∨ s.IsPolarization (-1) (-ψ)) ∧
      (ρ (.of ℚ ℂ)).comp h.complex = s.hodgeActionC

/-- A connected pair `(H, X⁺)`: a group `H`, its adjoint quotient `H → H^ad`, and a set `X⁺` of
`u : U₁ → H^ad_ℝ` on real points. Auxiliary: connected Shimura data (SU1–SU3) are external.
See more: Milne, *Introduction to Shimura Varieties*, Definition 9.2(b), p. 91.
Catalogue: nt-def-connected-shimura-datum-of-abelian-type. -/
structure ConnectedPair where
  /-- The group `H`. -/
  H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}
  /-- The adjoint group `H^ad`. -/
  Had : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}
  /-- The quotient `H → H^ad`. -/
  ad : H ⟶ Had
  /-- `ad` is the quotient by the centre. -/
  isAdjointQuotient : AlgebraicGroup.IsAdjointQuotient ad
  /-- The set `X⁺`. -/
  X : Set (Circle →* Had.obj (.of ℚ ℝ))

/-- `(H, X⁺)` is of primitive abelian type: `H ≅ G^der ⊆ G`, `G^ad = H^ad`, for `(G, X)` of Hodge
type, and `X⁺` is nonempty and consists of `u_h`, `u_h(z²) = ad h(z)`, for `h ∈ X`.
This is the `(G^der, X⁺)` form only: no condition asks `H` to be simple, so it is not a
definition of primitive abelian type that requires a simple `H`. `IsAbelianType` allows products of such pairs.
See more: Milne, *Introduction to Shimura Varieties*, p. 127, unnumbered.
Catalogue: nt-def-shimura-datum-of-abelian-type-2. -/
def ConnectedPair.IsPrimitiveAbelianType (S : ConnectedPair) : Prop :=
  ∃ (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (D : CommAlgCat.{0} ℚ ⥤ CommGrpCat.{0})
    (ν : G ⟶ D ⋙ forget₂ CommGrpCat GrpCat) (ι : S.H ⟶ G) (adG : G ⟶ S.Had)
    (X : Set (DeligneHom G)),
    AlgebraicGroup.IsQuotientByDerivedGroup ν ∧ IsHodgeType X ∧
    (∀ A, Function.Injective (ι.app A).hom ∧ (ι.app A).hom.range = (ν.app A).hom.ker) ∧
    AlgebraicGroup.IsAdjointQuotient adG ∧ ι ≫ adG = S.ad ∧ S.X.Nonempty ∧
    ∀ u ∈ S.X, ∃ h ∈ X, ∀ z : Circle,
      u (z * z) = (adG.app (.of ℚ ℝ)).hom (h.toFun (Circle.toUnits z))

/-- `(H, X⁺)` is of abelian type: an isogeny `∏ᵢ Hᵢ → H` from pairs of primitive abelian type, with
`∏ᵢ Xᵢ⁺` carried into `X⁺` by the induced `∏ᵢ Hᵢ^ad → H^ad`.
See more: Milne, *Introduction to Shimura Varieties*, Definition 9.2(b), p. 91.
Catalogue: nt-def-connected-shimura-datum-of-abelian-type. -/
def ConnectedPair.IsAbelianType (S : ConnectedPair) : Prop :=
  ∃ (r : ℕ) (T : Fin r → ConnectedPair) (φ : ∀ A, (∀ i, (T i).H.obj A) →* S.H.obj A)
    (φad : (∀ i, (T i).Had.obj (.of ℚ ℝ)) →* S.Had.obj (.of ℚ ℝ)),
    (∀ i, (T i).IsPrimitiveAbelianType) ∧
    (∀ (A B : CommAlgCat.{0} ℚ) (f : A ⟶ B) x,
      φ B (fun i => ((T i).H.map f).hom (x i)) = (S.H.map f).hom (φ A x)) ∧
    Function.Surjective (φ (.of ℚ ℂ)) ∧ Finite (φ (.of ℚ ℂ)).ker ∧
    (∀ x, φad (fun i => ((T i).ad.app _).hom (x i)) = (S.ad.app _).hom (φ _ x)) ∧
    ∀ u : ∀ i, (T i).X, φad.comp (MonoidHom.pi fun i => (u i).1) ∈ S.X

end ShimuraDatum

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- A pair of complementary lagrangians in `V(ℂ)`: totally isotropic `L, L'` with `V(ℂ) = L ⊕ L'`.
See more: Milne, *Introduction to Shimura Varieties*, p. 122, equation (65).
Catalogue: nt-def-complementary-lagrangian-pair. -/
structure ComplementaryLagrangianPair (ψ : LinearMap.BilinForm ℚ V) where
  /-- The lagrangian `L`. -/
  left : Submodule ℂ (ℂ ⊗[ℚ] V)
  /-- The lagrangian `L'`. -/
  right : Submodule ℂ (ℂ ⊗[ℚ] V)
  /-- `L` is totally isotropic. -/
  left_isotropic : ∀ x ∈ left, ∀ y ∈ left, ψ.baseChange ℂ x y = 0
  /-- `L'` is totally isotropic. -/
  right_isotropic : ∀ x ∈ right, ∀ y ∈ right, ψ.baseChange ℂ x y = 0
  /-- `V(ℂ) = L ⊕ L'`. -/
  isCompl : IsCompl left right

/-- The cocharacter `μ_{L,L'}` on `ℂ`-points: `μ(z)` is `z` on `L` and `1` on `L'`.
See more: Milne, *Introduction to Shimura Varieties*, p. 122, unnumbered.
Catalogue: nt-con-cocharacter-l-l-attached-to-a-pair-of-complementary-lagrangi. -/
def ComplementaryLagrangianPair.cocharacter {ψ : LinearMap.BilinForm ℚ V}
    (P : ψ.ComplementaryLagrangianPair) : ℂˣ →* LinearMap.GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V) :=
  (LinearMap.GeneralLinearGroup.congrLinearEquiv
      (Submodule.prodEquivOfIsCompl _ _ P.isCompl)).toMonoidHom.comp
    (MonoidHom.mk' (fun z => LinearMap.GeneralLinearGroup.ofLinearEquiv
        ((LinearEquiv.smulOfUnit z).prodCongr (LinearEquiv.refl ℂ P.right))) fun z w =>
      Units.ext <| LinearMap.ext fun p => Prod.ext (mul_smul z w p.1) rfl)

end LinearMap.BilinForm

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

/-- The `*`-action of `Γ` (acting on the root datum by `ρ`) on the base `Δ`: `σ * α = w_σ(σα)` for
some `w_σ` in the Weyl group (unique, as `W` acts simply transitively on bases).
See more: Milne, *Introduction to Shimura Varieties*, §A.8, p. 156.
Catalogue: nt-con-action-on-the-dynkin-diagram. -/
structure StarAction (b : P.Base) (Γ : Type*) [Group Γ] (ρ : Γ →* RootPairing.Aut P) where
  /-- `α ↦ σ * α` on the simple roots. -/
  toFun : Γ → b.support → b.support
  /-- `σ * α = w_σ(σα)` for some `w_σ` in the Weyl group. -/
  exists_weylGroup : ∀ σ, ∃ w ∈ P.weylGroup, ∀ i : b.support,
    (toFun σ i : ι) = RootPairing.Equiv.indexHom P w (RootPairing.Equiv.indexHom P (ρ σ) i)

end RootPairing.Base

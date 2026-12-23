import Canon.AlgebraicGeometry.Shimura.Datum
import Mathlib.Algebra.Category.CommAlgCat.Monoidal
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

noncomputable section

open CategoryTheory TensorProduct

universe u

namespace AlgebraicGroup

variable (k : Type u) [CommRing k]

/-- Restriction of scalars of algebras along `k → K`; the base change of `G` is
`G_K = restrictScalars k K ⋙ G`.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
def restrictScalars (K : Type u) [CommRing K] [Algebra k K] :
    CommAlgCat.{u} K ⥤ CommAlgCat.{u} k where
  obj A :=
    letI : Algebra k A := Algebra.compHom A (algebraMap k K)
    CommAlgCat.of k A
  map {A B} f :=
    letI : Algebra k A := Algebra.compHom A (algebraMap k K)
    letI : Algebra k B := Algebra.compHom B (algebraMap k K)
    CommAlgCat.ofHom
      { f.hom.toRingHom with commutes' := fun r => f.hom.commutes (algebraMap k K r) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `τ ∈ Aut(K/k)` as an endomorphism of the `k`-algebra `K`; it acts on `G_K(K)` by functoriality.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
def galoisHom (K : Type u) [CommRing K] [Algebra k K] (τ : K ≃ₐ[k] K) :
    (restrictScalars k K).obj (.of K K) ⟶ (restrictScalars k K).obj (.of K K) :=
  ConcreteCategory.ofHom (C := CommAlgCat.{u} k) (X := (restrictScalars k K).obj (.of K K))
    (Y := (restrictScalars k K).obj (.of K K)) { (τ : K →+* K) with commutes' := τ.commutes }

/-- The multiplicative group `𝔾_m`, `A ↦ Aˣ`: Mathlib's `MonCat.units` after the forgetful
functors `CommAlgCat k ⥤ CommRingCat ⥤ CommMonCat ⥤ MonCat`.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
def multiplicativeGroup : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  forget₂ (CommAlgCat.{u} k) CommRingCat.{u} ⋙ forget₂ CommRingCat CommMonCat ⋙
    forget₂ CommMonCat MonCat ⋙ MonCat.units

/-- `A ↦ L ⊗_k A`; `tensorLeft k L ⋙ G` is `A ↦ G(L ⊗_k A)`. This is Mathlib's
`MonoidalCategory.tensorLeft (CommAlgCat.of k L)` for the monoidal structure on `CommAlgCat k`
(`S ⊗ T = S ⊗[k] T`, `S ◁ f = map (id) f`).
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
abbrev tensorLeft (L : Type u) [CommRing L] [Algebra k L] : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k :=
  MonoidalCategory.tensorLeft (CommAlgCat.of k L)

variable {k}

/-- The image `γ_A ∈ G(A)` of a `k`-point `γ ∈ G(k)`.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
def point (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (A : CommAlgCat.{u} k) (γ : G.obj (.of k k)) :
    G.obj A :=
  (G.map (CommAlgCat.ofHom (Algebra.ofId k A))).hom γ

/-- The subgroup functor `A ↦ S(A) ⊆ H(A)` of a family of subgroups stable under `H`.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
def subgroupFunctor (H : CommAlgCat.{u} k ⥤ GrpCat.{u}) (S : ∀ A, Subgroup (H.obj A))
    (hS : ∀ {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : H.obj A), x ∈ S A → (H.map f).hom x ∈ S B) :
    CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj A := GrpCat.of (S A)
  map f := GrpCat.ofHom (((H.map f).hom.comp (S _).subtype).codRestrict (S _) fun x => hS f x x.2)
  map_id A := by
    ext x
    simp only [CategoryTheory.Functor.map_id, GrpCat.hom_id, MonoidHom.CompTriple.comp_eq,
      ConcreteCategory.hom_ofHom, MonoidHom.codRestrict_apply, Subgroup.subtype_apply,
      Subtype.coe_eta, MonoidHom.id_apply]
  map_comp f g := by
    ext x
    simp only [Functor.map_comp, GrpCat.hom_comp, ConcreteCategory.hom_ofHom,
      MonoidHom.codRestrict_apply, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply]
    rfl

/-- The centralizer `G_γ(A) = {g ∈ G(A) : g γ_A = γ_A g}` of `γ ∈ G(k)`, at `A`.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
def centralizerSubgroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (γ : G.obj (.of k k))
    (A : CommAlgCat.{u} k) : Subgroup (G.obj A) :=
  Subgroup.centralizer {point G A γ}

/-- The centralizer group scheme `G_γ` of `γ ∈ G(k)`: `I_0 = G_{γ₀}`, `I_ℓ = (G_{ℚ_ℓ})_{γ(ℓ)}`.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
def centralizer (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (γ : G.obj (.of k k)) :
    CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  subgroupFunctor G (centralizerSubgroup G γ) fun {A B} f x hx => by
    have h : (G.map f).hom (point G A γ) = point G B γ := by
      rw [point, point, ← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← G.map_comp]
      exact congrArg (fun φ => (G.map φ).hom γ) (CommAlgCat.hom_ext (Subsingleton.elim _ _))
    rw [centralizerSubgroup, Subgroup.mem_centralizer_singleton_iff] at hx ⊢
    rw [← h, ← map_mul, ← map_mul, hx]

/-- `{x ∈ H : x⁻¹ δ σ(x) = δ}` for an endomorphism `σ` of a group `H`.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
def twistedStabilizer {H : Type*} [Group H] (σ : H →* H) (δ : H) : Subgroup H where
  carrier := {x | x⁻¹ * δ * σ x = δ}
  one_mem' := by simp only [Set.mem_ofPred_eq, inv_one, one_mul, map_one, mul_one]
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, map_mul, mul_inv_rev] at hx hy ⊢
    rw [show y⁻¹ * x⁻¹ * δ * (σ x * σ y) = y⁻¹ * (x⁻¹ * δ * σ x) * σ y by group, hx, hy]
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, map_inv, inv_inv] at hx ⊢
    nth_rewrite 1 [← hx]; group

variable (L : Type u) [CommRing L] [Algebra k L]

/-- The twisted centralizer `G_{δσ}(A) = {x ∈ G(L ⊗_k A) : x⁻¹ δ σ(x) = δ}`, `σ` acting on `L`.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
def twistedCentralizerSubgroup (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (σ : L ≃ₐ[k] L)
    (δ : G.obj (.of k L)) (A : CommAlgCat.{u} k) : Subgroup ((tensorLeft k L ⋙ G).obj A) :=
  twistedStabilizer
    (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A)))).hom
    ((G.map (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] A))).hom δ)

/-- The twisted centralizer group scheme `G_{δσ}` over `k`; `I_p = (G_{ℚ_p})_{δσ}` for `L = L_n`.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
def twistedCentralizer (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (σ : L ≃ₐ[k] L) (δ : G.obj (.of k L)) :
    CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  subgroupFunctor (tensorLeft k L ⋙ G) (twistedCentralizerSubgroup L G σ δ) fun {A B} f x hx => by
    obtain ⟨y, rfl⟩ : ∃ y : G.obj (.of k (L ⊗[k] A)), y = x := ⟨x, rfl⟩
    have e₁ : CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] A) ≫
        CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k L) f.hom) =
          CommAlgCat.ofHom Algebra.TensorProduct.includeLeft :=
      CommAlgCat.hom_ext (AlgHom.ext fun l => by
        simp only [CommAlgCat.hom_comp, ConcreteCategory.hom_ofHom,
          Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id,
          Algebra.TensorProduct.includeLeft_apply])
    have e₂ : CommAlgCat.ofHom (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A)) ≫
        CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k L) f.hom) =
          CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k L) f.hom) ≫
            CommAlgCat.ofHom (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k B)) :=
      CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ => rfl)
    have h₁ : (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k L) f.hom))).hom
        ((G.map (CommAlgCat.ofHom
          (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] A))).hom δ) =
        (G.map (CommAlgCat.ofHom
          (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] B))).hom δ := by
      rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← G.map_comp, e₁]
    have h₂ : (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k L) f.hom))).hom
        ((G.map (CommAlgCat.ofHom
          (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A)))).hom y) =
        (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k B)))).hom
          ((G.map (CommAlgCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id k L) f.hom))).hom y) := by
      rw [← MonoidHom.comp_apply, ← GrpCat.hom_comp, ← G.map_comp, e₂, G.map_comp,
        GrpCat.hom_comp, MonoidHom.comp_apply]
    change y⁻¹ * (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft :
        L →ₐ[k] L ⊗[k] A))).hom δ * (G.map (CommAlgCat.ofHom
          (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k A)))).hom y = _ at hx
    show ((G.map (CommAlgCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id k L) f.hom))).hom y)⁻¹ *
        (G.map (CommAlgCat.ofHom
          (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] B))).hom δ *
        (G.map (CommAlgCat.ofHom (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id k B)))).hom
          ((G.map (CommAlgCat.ofHom
            (Algebra.TensorProduct.map (AlgHom.id k L) f.hom))).hom y) =
        (G.map (CommAlgCat.ofHom
          (Algebra.TensorProduct.includeLeft : L →ₐ[k] L ⊗[k] B))).hom δ
    rw [← h₁, ← h₂, ← map_inv, ← map_mul, ← map_mul, hx]

/-- `H` is anisotropic modulo its centre: every cocharacter `𝔾_m → H` is central.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-def-groups-i-0-i-i-i-p-attached-to-a-kottwitz-triple. -/
def IsAnisotropicModCentre (H : CommAlgCat.{u} k ⥤ GrpCat.{u}) : Prop :=
  ∀ (μ : multiplicativeGroup k ⟶ H) (A : CommAlgCat.{u} k) (t : Aˣ) (y : H.obj A),
    Commute ((μ.app A).hom t) y

variable (k) (Ω : Type u) [CommRing Ω] [Algebra k Ω]

/-- An inner twisting `H₀ → H` over `Ω`: an isomorphism `a : H₀_Ω ≅ H_Ω` such that for every
`τ ∈ Aut(Ω/k)` the cocycle `a⁻¹ ∘ τa` is conjugation by some `g ∈ H₀(Ω)` on `Ω`-points.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
structure InnerTwist (H₀ H : CommAlgCat.{u} k ⥤ GrpCat.{u}) where
  /-- The isomorphism `a : H₀_Ω ≅ H_Ω`. -/
  iso : restrictScalars k Ω ⋙ H₀ ≅ restrictScalars k Ω ⋙ H
  /-- `a⁻¹(τ(a(τ⁻¹ x))) = g x g⁻¹` on `Ω`-points. -/
  isInner : ∀ τ : Ω ≃ₐ[k] Ω, ∃ g : H₀.obj ((restrictScalars k Ω).obj (.of Ω Ω)), ∀ x,
    (iso.inv.app (.of Ω Ω)).hom ((H.map (galoisHom k Ω τ)).hom ((iso.hom.app (.of Ω Ω)).hom
      ((H₀.map (galoisHom k Ω τ.symm)).hom x))) = g * x * g⁻¹

end AlgebraicGroup

namespace ComplementaryLemmas

open AlgebraicGroup IsDedekindDomain

/-- The norm `N δ = δ σ(δ) ⋯ σⁿ⁻¹(δ)` of `δ ∈ G(L)`, `n` the order of `σ ∈ Aut(L/k)`. -/
def twistedNorm {k L : Type u} [CommRing k] [CommRing L] [Algebra k L]
    (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (σ : L ≃ₐ[k] L) (δ : G.obj (.of k L)) : G.obj (.of k L) :=
  (List.ofFn fun i : Fin (orderOf σ) =>
    (G.map (CommAlgCat.ofHom (σ ^ (i : ℕ)).toAlgHom)).hom δ).prod

/-- A ring homomorphism between `ℚ`-algebras, as a map of `ℚ`-algebras. -/
def ratAlgebraMap {A B : CommAlgCat.{0} ℚ} (f : A →+* B) : A ⟶ B :=
  CommAlgCat.ofHom f.toRatAlgHom

/-- The projection `𝔸_f → ℚ_ℓ` of the finite adeles of `ℚ`. -/
def adelesToPadic (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    CommAlgCat.of ℚ (FiniteAdeleRing ℤ ℚ) ⟶ (restrictScalars ℚ ℚ_[ℓ]).obj (.of ℚ_[ℓ] ℚ_[ℓ]) :=
  ratAlgebraMap (RingHom.comp (Padic.adicCompletionEquiv ℤ ⟨ℓ, hℓ.out⟩).symm.toAlgEquiv.toRingHom
    (RestrictedProduct.evalRingHom _ _))

/-- The family `(x_ℓ)` of points `x_ℓ ∈ H(ℚ_ℓ)`, `ℓ ≠ p`, comes from a point of `H` over the finite
adeles `𝔸_f` of `ℚ` (whose component at `p` is left free). -/
def IsAdelicFamily (H : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (p : ℕ)
    (x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ H).obj (.of ℚ_[ℓ] ℚ_[ℓ])) :
    Prop :=
  ∃ y : H.obj (.of ℚ (FiniteAdeleRing ℤ ℚ)), ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p),
    (H.map (adelesToPadic ℓ)).hom y = x ℓ hℓ

/-- The identity of `K̄`, from its structure of `ℚ`-algebra given by `ι : ℚ̄ → K̄` to the one given
by `K`. -/
def closureIdentity {K : Type} [Field K] [Algebra ℚ K]
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure K) :
    letI := ι.toAlgebra
    (restrictScalars ℚ (AlgebraicClosure ℚ)).obj (.of _ (AlgebraicClosure K)) ⟶
      (restrictScalars ℚ K).obj (.of K (AlgebraicClosure K)) :=
  letI := ι.toAlgebra
  ratAlgebraMap (RingHom.id (AlgebraicClosure K))

/-- On `K̄`-points of `I_0 = G_{γ₀}`, the map `u ∘ j ∘ a` is conjugation by some `g ∈ G(K̄)` with
`g γ₀ g⁻¹ = c`, after an embedding `ι` of `ℚ̄` in `K̄`. These `g` form one coset of `I_0(K̄)`, so
their conjugations are one map `I_0 → G_c` up to inner automorphisms of `I_0`. -/
def IsInnerComparison {G I : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {γ₀ : G.obj (.of ℚ ℚ)}
    (a : InnerTwist ℚ (AlgebraicClosure ℚ) (centralizer G γ₀) I) {K : Type} [Field K] [Algebra ℚ K]
    {J : CommAlgCat.{0} K ⥤ GrpCat.{0}} (j : restrictScalars ℚ K ⋙ I ≅ J)
    (u : J.obj (.of K (AlgebraicClosure K)) →*
      G.obj ((restrictScalars ℚ K).obj (.of K (AlgebraicClosure K))))
    (c : G.obj ((restrictScalars ℚ K).obj (.of K (AlgebraicClosure K)))) : Prop :=
  ∃ ι : AlgebraicClosure ℚ →+* AlgebraicClosure K,
    letI := ι.toAlgebra
    ∃ g, g * (G.map (closureIdentity ι)).hom (point G _ γ₀) * g⁻¹ = c ∧
      ∀ x : centralizerSubgroup G γ₀ _,
        u ((j.hom.app (.of K (AlgebraicClosure K))).hom ((I.map (closureIdentity ι)).hom
            ((a.iso.hom.app (.of _ (AlgebraicClosure K))).hom x))) =
          g * (G.map (closureIdentity ι)).hom x * g⁻¹

end ComplementaryLemmas

namespace KottwitzTriple

open AlgebraicGroup

variable (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (p : ℕ) [Fact p.Prime]
  (L : Type) [CommRing L] [Algebra ℚ_[p] L] (σ : L ≃ₐ[ℚ_[p]] L)

/-- Condition (*) on `(γ₀; γ, δ)`: some inner form `I` of `I_0 = G_{γ₀}` has `I_{ℚ_ℓ} ≅ I_ℓ` for
all `ℓ ≠ p`, `I_{ℚ_p} ≅ I_p` and `I_ℝ ≅ I_∞`, i.e. `I_ℝ` anisotropic modulo the centre.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, condition (*).
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, p. 372, condition (*).
Catalogue: nt-def-condition-on-a-kottwitz-triple. -/
def ConditionStar (γ₀ : G.obj (.of ℚ ℚ))
    (γ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ G).obj (.of ℚ_[ℓ] ℚ_[ℓ]))
    (δ : (restrictScalars ℚ ℚ_[p] ⋙ G).obj (.of ℚ_[p] L)) : Prop :=
  ∃ I : CommAlgCat.{0} ℚ ⥤ GrpCat.{0},
    Nonempty (InnerTwist ℚ (AlgebraicClosure ℚ) (centralizer G γ₀) I) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p),
      Nonempty (restrictScalars ℚ ℚ_[ℓ] ⋙ I ≅ centralizer (restrictScalars ℚ ℚ_[ℓ] ⋙ G) (γ ℓ hℓ))) ∧
    Nonempty (restrictScalars ℚ ℚ_[p] ⋙ I ≅
      twistedCentralizer L (restrictScalars ℚ ℚ_[p] ⋙ G) σ δ) ∧
    IsAnisotropicModCentre (restrictScalars ℚ ℝ ⋙ I)

/-- `(γ₀; γ, δ) ∼ (γ₀'; γ', δ')`: `γ₀' = g γ₀ g⁻¹` in `G(ℚ̄)`, `γ'(ℓ) = h γ(ℓ) h⁻¹` in `G(ℚ_ℓ)` for
every `ℓ ≠ p`, and `δ' = c⁻¹ δ σ(c)` in `G(L)`. So `γ₀` and `γ₀'` are stably conjugate, as Kottwitz
asks; Milne's page prints conjugacy in `G(ℚ)`, which is finer.
See more: Kottwitz, Points on some Shimura varieties (JAMS 1992), Lemma 17.2 (p. 435).
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
Catalogue: nt-def-equivalence-of-kottwitz-triples. -/
def Equivalent (γ₀ γ₀' : G.obj (.of ℚ ℚ))
    (γ γ' : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ G).obj (.of ℚ_[ℓ] ℚ_[ℓ]))
    (δ δ' : (restrictScalars ℚ ℚ_[p] ⋙ G).obj (.of ℚ_[p] L)) : Prop :=
  (∃ g, point G (.of ℚ (AlgebraicClosure ℚ)) γ₀' =
      g * point G (.of ℚ (AlgebraicClosure ℚ)) γ₀ * g⁻¹) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p), ∃ h, γ' ℓ hℓ = h * γ ℓ hℓ * h⁻¹) ∧
    ∃ c, δ' = c⁻¹ * δ * ((restrictScalars ℚ ℚ_[p] ⋙ G).map (CommAlgCat.ofHom σ.toAlgHom)).hom c

/-- A system `(I, a, (j_ℓ))` of a triple `(γ₀; γ, δ)`, where `δ ∈ G(L)` for `L = L_n` with Frobenius
`σ`. Here `I` is the inner form of `I_0 = G_{γ₀}` given by `a : I_0 ≅ I` over `ℚ̄`, and `j_ℓ`
identifies it over `ℚ_ℓ` with the group `I_ℓ` read off from `γ(ℓ)`, or from `δ` at `ℓ = p`. Over
`ℚ̄_ℓ` the composite `j_ℓ ∘ a` is conjugation by some `g` that takes `γ₀` to `γ(ℓ)` (to the norm of
`δ` at `p`), and the `j_ℓ` together respect points over the finite adeles. At `∞` the triple
determines `I_∞` only up to isomorphism, as the form of `I_0` that is anisotropic modulo the centre;
the system takes `I_∞ = I_ℝ`.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, pp. 372–373.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
structure InnerTwistingSystem (γ₀ : G.obj (.of ℚ ℚ))
    (γ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ G).obj (.of ℚ_[ℓ] ℚ_[ℓ]))
    (δ : (restrictScalars ℚ ℚ_[p] ⋙ G).obj (.of ℚ_[p] L)) where
  /-- The `ℚ`-group `I`. -/
  I : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}
  /-- `I` is an affine group scheme. -/
  isCorepresentable : (I ⋙ forget GrpCat).IsCorepresentable
  /-- The inner twisting `a : I_0 → I` over `ℚ̄`. -/
  a : InnerTwist ℚ (AlgebraicClosure ℚ) (centralizer G γ₀) I
  /-- `j_ℓ : I_{ℚ_ℓ} ≅ I_ℓ` for `ℓ ≠ p`. -/
  j : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p),
    restrictScalars ℚ ℚ_[ℓ] ⋙ I ≅ centralizer (restrictScalars ℚ ℚ_[ℓ] ⋙ G) (γ ℓ hℓ)
  /-- `j_p : I_{ℚ_p} ≅ I_p`. -/
  jp : restrictScalars ℚ ℚ_[p] ⋙ I ≅ twistedCentralizer L (restrictScalars ℚ ℚ_[p] ⋙ G) σ δ
  /-- `I_∞ = I_ℝ` is anisotropic modulo the centre. -/
  anisotropic : IsAnisotropicModCentre (restrictScalars ℚ ℝ ⋙ I)
  /-- `j_ℓ ∘ a` is conjugation by some `g` with `g γ₀ g⁻¹ = γ(ℓ)`. -/
  compatible : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p),
    ComplementaryLemmas.IsInnerComparison a (j ℓ hℓ) (Subgroup.subtype _)
      (point (restrictScalars ℚ ℚ_[ℓ] ⋙ G) _ (γ ℓ hℓ))
  /-- `j_p ∘ a` is conjugation by some `g` with `g γ₀ g⁻¹ = τ(N δ)`, where `τ` embeds `L` in `ℚ̄_p`
  and `l ⊗ x ↦ τ(l) x` identifies `I_p ⊆ G(L ⊗ ℚ̄_p)` with the centralizer of `τ(N δ)`. -/
  compatible_p : ∃ τ : L →ₐ[ℚ_[p]] AlgebraicClosure ℚ_[p],
    ComplementaryLemmas.IsInnerComparison a jp
      (((restrictScalars ℚ ℚ_[p] ⋙ G).map (CommAlgCat.ofHom
        (Algebra.TensorProduct.productMap τ (AlgHom.id _ _)))).hom.comp (Subgroup.subtype _))
      (((restrictScalars ℚ ℚ_[p] ⋙ G).map (CommAlgCat.ofHom τ)).hom
        (ComplementaryLemmas.twistedNorm (restrictScalars ℚ ℚ_[p] ⋙ G) σ δ))
  /-- The `j_ℓ` match the points of `I` with those of `G` over the finite adeles: almost all of them
  are unramified. -/
  unramified : ∀ x : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p →
      (restrictScalars ℚ ℚ_[ℓ] ⋙ I).obj (.of ℚ_[ℓ] ℚ_[ℓ]),
    ComplementaryLemmas.IsAdelicFamily I p x ↔ ComplementaryLemmas.IsAdelicFamily G p fun ℓ _ hℓ =>
      Subtype.val (((j ℓ hℓ).hom.app (.of ℚ_[ℓ] ℚ_[ℓ])).hom (x ℓ hℓ))

variable {G p L σ} in
/-- An isomorphism `(I, a, (j_ℓ)) ≅ (I', a', (j'_ℓ))` of systems for the same triple: a
`φ : I ≅ I'` of `ℚ`-groups with `a' = φ ∘ a ∘ ad g` on `ℚ̄`-points for some `g ∈ I_0(ℚ̄)` (so `a'`
and `φ ∘ a` differ by an inner automorphism of `I_0`) and `j'_ℓ ∘ φ = j_ℓ` for all primes `ℓ`.
See more: Milne, *Introduction to Shimura Varieties*, p. 148, prose.
See more: Clay Math. Proc. 4 (Milne), §17, unnumbered, pp. 372–373.
Catalogue: nt-con-inner-twisting-system-i-a-j-attached-to-a-kottwitz-triple. -/
structure InnerTwistingSystem.Iso {γ₀ : G.obj (.of ℚ ℚ)}
    {γ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → (restrictScalars ℚ ℚ_[ℓ] ⋙ G).obj (.of ℚ_[ℓ] ℚ_[ℓ])}
    {δ : (restrictScalars ℚ ℚ_[p] ⋙ G).obj (.of ℚ_[p] L)}
    (S S' : InnerTwistingSystem G p L σ γ₀ γ δ) where
  /-- The isomorphism `φ : I ≅ I'` of `ℚ`-groups. -/
  iso : S.I ≅ S'.I
  /-- `a'(x) = φ(a(g x g⁻¹))` on `ℚ̄`-points, for some `g ∈ I_0(ℚ̄)`. -/
  a_inner : ∃ g : (centralizer G γ₀).obj
      ((restrictScalars ℚ (AlgebraicClosure ℚ)).obj (.of _ (AlgebraicClosure ℚ))),
    ∀ x : (centralizer G γ₀).obj
      ((restrictScalars ℚ (AlgebraicClosure ℚ)).obj (.of _ (AlgebraicClosure ℚ))),
    (S'.a.iso.hom.app (.of _ (AlgebraicClosure ℚ))).hom x =
      (iso.hom.app _).hom ((S.a.iso.hom.app (.of _ (AlgebraicClosure ℚ))).hom (g * x * g⁻¹))
  /-- `j'_ℓ ∘ φ = j_ℓ` for `ℓ ≠ p`. -/
  j_comp : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p),
    Functor.whiskerLeft (restrictScalars ℚ ℚ_[ℓ]) iso.hom ≫ (S'.j ℓ hℓ).hom = (S.j ℓ hℓ).hom
  /-- `j'_p ∘ φ = j_p`. -/
  jp_comp : Functor.whiskerLeft (restrictScalars ℚ ℚ_[p]) iso.hom ≫ S'.jp.hom = S.jp.hom

end KottwitzTriple

import Canon.AlgebraicGeometry.Group.Reductive.Kottwitz
import Canon.Lemmas.ComplementaryLemmas.Kottwitz.UniversalCocharacter

/-!
# Kottwitz's homomorphism and characters

The value of a character on the image of an induced torus is a power of the norm. So for a group
whose cocharacters are determined by one character, up to the coroots and the Galois group, the
valuation of this character is Kottwitz's homomorphism.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace ComplementaryLemmas.Kottwitz

variable {F : Type} [Field F] {G : CommAlgCat.{0} F ⥤ GrpCat.{0}} {Ω : Type} [Field Ω] [Algebra F Ω]
  {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (D : GeometricSplitting G Ω ι X Y) {L : Type} [Field L] [Algebra F L]
  [Algebra L Ω] [IsScalarTower F L Ω] (χ : ∀ R : CommAlgCat.{0} F, G.obj R →* Rˣ)
  (hχ : ∀ {R S : CommAlgCat.{0} F} (φ : R ⟶ S) (g : G.obj R),
    χ S ((G.map φ).hom g) = Units.map (φ.hom : R →* S) (χ R g))

include hχ in
/-- A character of `G` takes on `R_{E/L} 𝔾_m → G` the value `N(x) ^ m`, for `m` the exponent of the
character on the cocharacter of `G` given by `R_{E/L} 𝔾_m → G`. -/
theorem character_induced {E : Type} [Field E] [Algebra L E] [FiniteDimensional L E] [IsGalois L E]
    [Algebra E Ω] [IsScalarTower L E Ω] (f : InducedTorusHom G L E)
    {μ : ∀ (R : Type) [CommRing R] [Algebra L R] [Algebra E R] [IsScalarTower L E R],
      Rˣ →* (E ⊗[L] R)ˣ} (hμ : AlgebraicTorus.IsUniversalCocharacter μ) {y : Y}
    (hy : D.IsConjCocharacter (fun z => f.app Ω (μ Ω z)) y) {m : ℤ}
    (hm : ∀ z : Ωˣ, χ (.of F Ω) (D.cocharacterValue y z) = z ^ m) (x : Eˣ) :
    Units.val (α := L) (χ (.of F L) (f.app L (Units.map
      ((Algebra.TensorProduct.includeLeft : E →ₐ[L] E ⊗[L] L) : E →* E ⊗[L] L) x))) =
      Algebra.norm L (x : E) ^ m := by
  let _ : Algebra F E := ((algebraMap L E).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F E Ω := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply F L Ω, IsScalarTower.algebraMap_apply L E Ω]
    rfl
  have hval : χ (.of F E) (f.app E (μ E x)) = x ^ m := by
    refine Units.map_injective (f := (algebraMap E Ω : E →* Ω)) (algebraMap E Ω).injective ?_
    have h1 := hχ (CommAlgCat.ofHom ((IsScalarTower.toAlgHom L E Ω).restrictScalars F))
      (f.app E (μ E x))
    have h2 := f.natural E Ω (IsScalarTower.toAlgHom L E Ω) (μ E x)
    have h3 := map_universal hμ (Algebra.ofId E Ω) x
    obtain ⟨g, hg⟩ := hy
    have h4 := hg (Units.map (Algebra.ofId E Ω : E →* Ω) x)
    have h5 : f.app Ω (Units.map (Algebra.TensorProduct.map (AlgHom.id L E)
        (IsScalarTower.toAlgHom L E Ω) : E ⊗[L] E →* E ⊗[L] Ω) (μ E x)) =
        g * D.cocharacterValue y (Units.map (Algebra.ofId E Ω : E →* Ω) x) * g⁻¹ :=
      (congrArg (f.app Ω) h3).trans h4
    rw [h2, h5, map_mul, map_mul, hm, map_inv, mul_inv_cancel_comm, ← map_zpow] at h1
    exact h1.symm
  have hL : (G.map (CommAlgCat.ofHom ((Algebra.ofId L E).restrictScalars F))).hom
        (f.app L (Units.map
          ((Algebra.TensorProduct.includeLeft : E →ₐ[L] E ⊗[L] L) : E →* E ⊗[L] L) x)) =
      f.app E (Units.map
        ((Algebra.TensorProduct.includeLeft : E →ₐ[L] E ⊗[L] E) : E →* E ⊗[L] E) x) := by
    rw [f.natural L E (Algebra.ofId L E)]
    refine congrArg (f.app E) (Units.ext ?_)
    exact (Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg _ (map_one _))
  have hσ (σ : E ≃ₐ[L] E) : χ (.of F E) (f.app E (Units.map (Algebra.TensorProduct.map
      (AlgHom.id L E) σ.toAlgHom : E ⊗[L] E →* E ⊗[L] E) (μ E x))) =
        Units.map (σ : E →* E) x ^ m := by
    rw [← f.natural E E σ.toAlgHom, hχ, hval, map_zpow]
    rfl
  refine (algebraMap L E).injective ?_
  rw [map_zpow₀, Algebra.norm_eq_prod_automorphisms, ← Finset.prod_zpow]
  refine (congrArg Units.val (hχ (CommAlgCat.ofHom ((Algebra.ofId L E).restrictScalars F)) _).symm
    ).trans ?_
  rw [hL, includeLeft_eq_prod hμ]
  refine (congrArg Units.val (map_prod ((χ (.of F E)).comp (f.app E)) _ _)).trans ?_
  refine (Units.coe_prod (M := E) _ _).trans (Finset.prod_congr rfl fun σ _ => ?_)
  exact (congrArg Units.val (hσ σ)).trans (Units.val_zpow_eq_zpow_val _ _)

variable (s : Y →ₗ[ℤ] ℤ) (hs : ∀ y (z : Ωˣ), χ (.of F Ω) (D.cocharacterValue y z) = z ^ s y)

include hχ hs

/-- If the class of every cocharacter is determined by its exponent, the valuation of the character
is Kottwitz's homomorphism. -/
theorem isKottwitzHom_character (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra A L] [IsFractionRing A L] (v : Lˣ →* Multiplicative ℤ)
    (hv : ∀ (z : Lˣ) (ϖ : A) (n : ℤ) (u : Aˣ), Irreducible ϖ →
      (z : L) = u • algebraMap A L ϖ ^ n → v z = Multiplicative.ofAdd n)
    (t : ℤ →ₗ[ℤ] D.FundamentalCoinvariants)
    (ht : ∀ y, t (s y) = D.split.rootDatum.cocharacterImage D.cocharacterGaloisRep y) :
    D.IsKottwitzHom A fun g : G.obj (.of F L) => t (v (χ _ g)).toAdd where
  map_mul g h := by rw [map_mul, map_mul, toAdd_mul, map_add]
  map_induced E _ _ _ _ _ _ f μ hμ y hy x ϖ n u hϖ hx := by
    have h := character_induced D χ hχ f hμ hy (hs y) x
    have hN : v (Units.map (Algebra.norm L : E →* L) x) = Multiplicative.ofAdd n :=
      hv _ ϖ n u hϖ hx
    have h' : χ (.of F L) (f.app L (Units.map
        ((Algebra.TensorProduct.includeLeft : E →ₐ[L] E ⊗[L] L) : E →* E ⊗[L] L) x)) =
        Units.map (Algebra.norm L : E →* L) x ^ s y :=
      Units.ext (h.trans
        (Units.val_zpow_eq_zpow_val (Units.map (Algebra.norm L : E →* L) x) (s y)).symm)
    rw [h', map_zpow, hN, ← ht, ← map_smul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, smul_eq_mul,
      mul_comm]

end ComplementaryLemmas.Kottwitz

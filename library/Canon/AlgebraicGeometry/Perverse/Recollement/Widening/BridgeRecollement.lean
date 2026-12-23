import Canon.AlgebraicGeometry.Perverse.Recollement
import Canon.AlgebraicGeometry.Perverse.Semismall.Classical
import Mathlib.CategoryTheory.Category.Cat.Colimit

universe w v u

open CategoryTheory Limits

namespace RecollementBridge

/-- For any stratification for `f` (de Cataldo–Migliorini §4.2), a small `f` satisfies the strict
inequality `dim S + 2d < dim X` on every nonempty
stratum `S` over which every fibre has dimension `d ≥ 1`: `S` lies in the locus of fibres of
dimension `≥ d`.
Catalogue: rt-def-small-map. -/
theorem isSmall_stratum_lt {X Y : AlgebraicGeometry.Scheme.{0}}
    {sX : X ⟶ AlgebraicGeometry.Spec (.of ℂ)} {sY : Y ⟶ AlgebraicGeometry.Spec (.of ℂ)}
    {f : X ⟶ Y} {hf : f ≫ sY = sX} (𝒮 : AlgebraicGeometry.Scheme.Hom.StratificationFor f hf)
    (hs : f.IsSmall) (k : 𝒮.ι)
    (d : ℕ) (hd : 1 ≤ d) (hne : (𝒮.stratum k).Nonempty)
    (hdim : ∀ y ∈ 𝒮.stratum k, topologicalKrullDim (f ⁻¹' {y}) = d) :
    topologicalKrullDim (𝒮.stratum k) + ((2 * d : ℕ) : WithBot ℕ∞) < topologicalKrullDim X := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hsub : 𝒮.stratum k ⊆ {y : Y | (d : WithBot ℕ∞) ≤ topologicalKrullDim (f ⁻¹' {y})} :=
    fun y hy => (hdim y hy).ge
  have hle := (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
  exact lt_of_le_of_lt (add_le_add_left hle _) (hs.2 d hd y₀ (hdim y₀ hy₀).ge)

/-- At `R = ℤ/ℓ` the auxiliary `R`-linear test implies the printed one (BBD 2.2.13): the graded
piece is itself the `ℤ/ℓ`-sheaf that the printed notion asks for.
Catalogue: rt-con-constructibility-perversity-t-structure-z-ell-n-modules. -/
theorem isEllAdicConstructibleModEll_of_isEllAdicConstructible {X : TopCat.{0}} {ℓ : ℕ}
    [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{0} (ZMod ℓ)))]
    {D : TopCat.ConstructibilityDatum (ZMod ℓ) X}
    {K : DerivedCategory (X.Sheaf (ModuleCat.{0} (ZMod ℓ)))}
    (h : D.IsEllAdicConstructible ℓ K) : D.IsEllAdicConstructibleModEll K :=
  ⟨h.2.1, fun j i => ⟨_, h.2.2 j i, ⟨Iso.refl _⟩⟩⟩

/-- With coefficients `ℚ_ℓ` and a finite extension `E ⊆ ℚ̄_ℓ`,
some object carries a faithful `E`-action (`E` acting on itself, in the `ℚ_ℓ`-linear category
of `ℚ_ℓ`-vector spaces, a stand-in for `D^b(X, ℚ_ℓ)`, which is not built).
Catalogue: rt-con-e-lambda-sheaves-forgetful-equivalence-q-ell-sheaves-carryin. -/
theorem exists_injective_action (ℓ : ℕ) [Fact ℓ.Prime] (E : Padic.FiniteExtension ℓ) :
    ∃ A : WithAlgebraAction (Padic ℓ) E.1 (ModuleCat.{0} (Padic ℓ)),
      Function.Injective A.action := by
  let φ : E.1 →ₐ[Padic ℓ] End (ModuleCat.of (Padic ℓ) E.1) :=
    { toFun := fun z => ModuleCat.ofHom (LinearMap.mulLeft (Padic ℓ) z)
      map_one' := ModuleCat.hom_ext (LinearMap.ext fun x => by
        simp only [LinearMap.mulLeft_one, ModuleCat.ofHom_id, ModuleCat.hom_id,
          LinearMap.id_coe, id_eq, End.one_def])
      map_mul' := fun z w => ModuleCat.hom_ext (LinearMap.ext fun x => by
        simp only [LinearMap.mulLeft_mul, ModuleCat.ofHom_comp, ModuleCat.hom_comp,
          ConcreteCategory.hom_ofHom, LinearMap.coe_comp, Function.comp_apply,
          LinearMap.mulLeft_apply, End.mul_def])
      map_zero' := ModuleCat.hom_ext (LinearMap.ext fun x => by
        simp only [LinearMap.mulLeft_zero_eq_zero, ModuleCat.ofHom_zero, ModuleCat.hom_zero,
          LinearMap.zero_apply])
      map_add' := fun z w => ModuleCat.hom_ext (LinearMap.ext fun x => by
        erw [ModuleCat.hom_add]
        simp only [ConcreteCategory.hom_ofHom, LinearMap.mulLeft_apply, add_mul,
          LinearMap.add_apply])
      commutes' := fun r => ModuleCat.hom_ext (LinearMap.ext fun x => by
        rw [Algebra.algebraMap_eq_smul_one]
        erw [ModuleCat.hom_smul]
        simp only [Algebra.smul_def, mul_one, ConcreteCategory.hom_ofHom,
          LinearMap.mulLeft_apply, End.one_def, ModuleCat.hom_id, Module.End.mul_apply,
          LinearMap.id_coe, id_eq, Module.algebraMap_end_apply]) }
  refine ⟨⟨ModuleCat.of (Padic ℓ) E.1, φ⟩, fun z w h => ?_⟩
  have h1 := congrArg (fun g : End (ModuleCat.of (Padic ℓ) E.1) => g.hom (1 : E.1)) h
  simpa only [φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    ConcreteCategory.hom_ofHom, LinearMap.mulLeft_apply, mul_one] using h1

end RecollementBridge

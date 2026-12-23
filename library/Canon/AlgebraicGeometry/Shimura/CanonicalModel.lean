import Canon.NumberTheory.ClassFieldTheory.Reciprocity
import Canon.AlgebraicGeometry.Shimura.Datum
import Canon.AlgebraicGeometry.Shimura.Variety

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct LinearMap.GeneralLinearGroup NumberField
open LinearMap (GeneralLinearGroup)
open CategoryTheory.Limits

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

/-- The `ℂ`-points of an `E`-scheme `f : X → Spec E`: `E`-morphisms `Spec ℂ → X`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), Définition 3.1.
Catalogue: nt-def-model-of-a-shimura-variety. -/
def AlgebraicGeometry.Scheme.PointsOver (E : Subfield ℂ) {X : Scheme.{0}} (f : X ⟶ Spec (.of E)) :
    Type :=
  {x : Spec (.of ℂ) ⟶ X // x ≫ f = Spec.map (CommRingCat.ofHom (algebraMap E ℂ))}

/-- `σ ∈ Aut(ℂ/E)` acting on `E`-points: `x ↦ Spec(σ) ≫ x`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), §3.4.
Catalogue: nt-con-galois-action-on-the-components-of-a-model-and-the-character. -/
def AlgebraicGeometry.Scheme.PointsOver.galois {E : Subfield ℂ} {X : Scheme.{0}}
    {f : X ⟶ Spec (.of E)} (σ : ℂ ≃ₐ[E] ℂ) (x : Scheme.PointsOver E f) : Scheme.PointsOver E f :=
  ⟨Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ x.1, by
    rw [Category.assoc, x.2, ← Spec.map_comp]; congr 1; ext a; exact σ.commutes a⟩

namespace ShimuraDatum

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V}

/-- The point `[ghg⁻¹, a]` of `Sh_K(ℂ)`, `g ∈ G(ℝ)`, `a ∈ G(𝔸_f)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 3.15.
Catalogue: nt-def-special-point-of-a-shimura-variety. -/
def ShimuraPoints.mkConj {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))} (g : realPoints G)
    (a : G.points 𝔸f) : ShimuraPoints G h K :=
  Quot.mk _ (⟨conjHodge h g, g, rfl⟩, a)

variable {E : Subfield ℂ} (G' : AlgebraicSubgroup ℚ V)
  (hG' : G'.points ℂ = ⁅G.points ℂ, G.points ℂ⁆)

variable (h) in
/-- The image of `K_∞ × K` in `π(G)`, `K_∞` the centralizer of `h` in `G(ℝ)`: `π₀` at level `K` is
a torsor under `π(G)` modulo it (2.7).
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), §3.4.
Catalogue: nt-con-galois-action-on-the-components-of-a-model-and-the-character. -/
def levelComponentSubgroup (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) :
    Subgroup (ComponentGroup G G' hG') :=
  (((centralizerReal G h).prod K).subgroupOf (adelicPoints G)).map (ComponentGroup.mk G' hG')

/-- The class `[(g, a)] ∈ π(G)` of the component of `[ghg⁻¹, a]`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), §3.4.
Catalogue: nt-con-galois-action-on-the-components-of-a-model-and-the-character. -/
def componentClass (g : realPoints G) (a : G.points 𝔸f) : ComponentGroup G G' hG' :=
  ComponentGroup.mk G' hG' ⟨(g.1, a.1), Subgroup.mem_prod.2 ⟨g.2, a.2⟩⟩

variable (G) in
/-- `σ(μ)` is `G(ℂ)`-conjugate to `μ`, `σ(μ)(z) = σ(μ(σ⁻¹z))`: `σ(μ(z)) = g μ(σz) g⁻¹`,
`g ∈ G(ℂ)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), §5, text and diagram (5.1.1).
Catalogue: nt-con-scheme-of-conjugacy-classes-of-cocharacters-reflex-subscheme. -/
def IsReflexConjugate (μ : ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) (σ : ℂ ≃ₐ[ℚ] ℂ) : Prop :=
  ∃ g ∈ G.points ℂ, ∀ z : ℂˣ,
    glMap (σ : ℂ →ₐ[ℚ] ℂ) (μ z) = g * μ (Units.map (σ : ℂ →* ℂ) z) * g⁻¹

variable (G) in
/-- The reflex field `E(G,μ) ⊆ ℂ`, field of definition of the `G(ℂ)`-class of `μ`;
`Y₀ = Spec E(G,h)` for `E(G,h) = E(G,μ_h)`, `μ_h(z) = h_ℂ(z, 1)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), §5, text and diagram (5.1.1).
Catalogue: nt-con-scheme-of-conjugacy-classes-of-cocharacters-reflex-subscheme. -/
def reflexField (μ : ℂˣ →* GeneralLinearGroup ℂ (ℂ ⊗[ℚ] V)) : Subfield ℂ :=
  (IntermediateField.fixedField (Subgroup.closure {σ | IsReflexConjugate G μ σ})).toSubfield

variable (G h) in
/-- `H ⊆ G` is a commutative algebraic subgroup through which `ghg⁻¹` factors.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 3.15.
Catalogue: nt-def-special-point-of-a-shimura-variety. -/
def IsSpecialSubgroup (H : AlgebraicSubgroup ℚ V) (g : realPoints G) : Prop :=
  (∀ (A : Type) [CommRing A] [Algebra ℚ A], H.points A ≤ G.points A) ∧
    (∀ (A : Type) [CommRing A] [Algebra ℚ A], ∀ x ∈ H.points A, ∀ y ∈ H.points A, x * y = y * x) ∧
    ∀ z, conjHodge h g z ∈ H.points ℂ

/-- A special point of `Sh_K(G,h)(ℂ)`: `[ghg⁻¹, a]` with `ghg⁻¹` special.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 3.15.
Catalogue: nt-def-special-point-of-a-shimura-variety. -/
def ShimuraPoints.IsSpecial {K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))}
    (x : ShimuraPoints G h K) : Prop :=
  ∃ (H : AlgebraicSubgroup ℚ V) (g : realPoints G) (a : G.points 𝔸f),
    IsSpecialSubgroup G h H g ∧ x = ShimuraPoints.mkConj g a

end ShimuraDatum

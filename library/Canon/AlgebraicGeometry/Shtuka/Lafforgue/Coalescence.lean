import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Basic
import Canon.AlgebraicGeometry.Shtuka.Lafforgue.Cohomology

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

/-- The morphism `(Ĝ)^J → (Ĝ)^I`, `(g_j)_{j ∈ J} ↦ (g_{ζ(i)})_{i ∈ I}`, of the coalescence along
`ζ : I → J` (the diagonal `Ĝ → Ĝ^I` when `J` is a point).
See more: lafforgue-v-chtoucas, equation (0.16), p. 9.
Catalogue: nt-con-coalescence-setup-pullback-representation-and-diagonal-morph. -/
def Pi.precompMonoidHom (M : Type*) [Monoid M] {I J : Type*} (ζ : I → J) : (J → M) →* (I → M) where
  toFun g := fun i => g (ζ i)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The representation `W^ζ` of `(Ĝ)^J`: a representation `W` of `(Ĝ)^I` composed with the
diagonal morphism `(Ĝ)^J → (Ĝ)^I`, `(g_j) ↦ (g_{ζ(i)})`; functorial in `W`.
See more: lafforgue-v-chtoucas, equation (0.16), p. 9.
Catalogue: nt-con-coalescence-setup-pullback-representation-and-diagonal-morph. -/
def FDRep.coalescenceRes (E LG : Type u) [Field E] [Group LG] {I J : Type u} (ζ : I → J) :
    FDRep E (I → LG) ⥤ FDRep E (J → LG) :=
  Action.res (FGModuleCat E) (Pi.precompMonoidHom LG ζ)

namespace AlgebraicGeometry

/-- The diagonal morphism `Δ_ζ : X^J → X^I`, `(x_j)_{j ∈ J} ↦ (x_{ζ(i)})_{i ∈ I}`, on points.
See more: lafforgue-v-chtoucas, equation (0.16), p. 9.
Catalogue: nt-con-coalescence-setup-pullback-representation-and-diagonal-morph. -/
def Chtouca.coalescenceDiagonal {X I J : Type*} (ζ : I → J) : (J → X) → (I → X) :=
  fun x => x ∘ ζ

variable {X S₀ : Scheme.{u}} {p : X ⟶ S₀} {𝒢 : Over X} [GrpObj 𝒢] {N : X.IdealSheafData}
  {I J : Type u} {k : ℕ} {part : J → Fin k} {S : Over S₀} {frob : S ⟶ S}

/-- The closed immersion `Cht_{N,J}^{(J₁,…,J_k)} → Cht_{N,I}^{(ζ⁻¹J₁,…,ζ⁻¹J_k)}` over
`Δ_ζ : (X ∖ N)^J → (X ∖ N)^I`, on `S`-points: the legs `(x_{ζ(i)})_{i ∈ I}`, and the same torsors
`G_j`, level structures `ψ_j`, modifications `φ_j` (off the legs of `ζ⁻¹J_j`, which are all the
legs of `J_j` as `ζ` is onto) and `σ`.
See more: lafforgue-v-chtoucas, Définition 0.12.
See more: lafforgue-v-chtoucas, Définition 0.6, p. 6.
Catalogue: nt-def-coalescence-isomorphism. -/
def Chtouca.coalesce (c : Chtouca p 𝒢 N part S frob) (ζ : I → J) (hζ : Function.Surjective ζ) :
    Chtouca p 𝒢 N (part ∘ ζ) S frob where
  leg i := c.leg (ζ i)
  leg_fst i := c.leg_fst (ζ i)
  leg_mem i := c.leg_mem (ζ i)
  G := c.G
  triv := c.triv
  triv_proj := c.triv_proj
  φ j := (c.φ j).ofSubset (Set.iUnion₂_subset fun j' hj' => by
    obtain ⟨i, rfl⟩ := hζ j'
    exact fun x hx => Set.mem_iUnion₂.mpr ⟨i, hj', hx⟩)
  φ_triv j _ := c.φ_triv j _
  σ := c.σ
  σ_base := c.σ_base
  σ_triv := c.σ_triv

namespace Chtouca

variable (F : ShriekSheafFormalism.{w} (Type u)) {E LG X : Type u} [Field E] [Group LG]
  {ZI ZJ GrI GrJ : Type u}

/-- The coalescence isomorphism on intersection complexes,
`F_{N,J,W^ζ}^{(J₁,…,J_k)} ≅ δ^* F_{N,I,W}^{(ζ⁻¹J₁,…,ζ⁻¹J_k)}`, natural in `W`, for the closed
immersion `δ : Cht_J → Cht_I` over `δ_Gr : Gr_J → Gr_I` (`hε : ε_I ∘ δ = δ_Gr ∘ ε_J`): `ε_J^*` of
the isomorphism (0.19) `θ : S_{J,W^ζ} ≅ δ_Gr^* S_{I,W}`, then `ε_J^* δ_Gr^* ≅ δ^* ε_I^*`.
See more: lafforgue-v-chtoucas, Définition 0.12.
Catalogue: nt-def-coalescence-isomorphism. -/
def intersectionComplexCoalescence {I J : Type u} (ζ : I → J) (SI : FDRep E (I → LG) ⥤ F.D GrI)
    (SJ : FDRep E (J → LG) ⥤ F.D GrJ) (εI : ZI → GrI) (εJ : ZJ → GrJ) (δ : ZJ → ZI)
    (δGr : GrJ → GrI) (hε : ∀ z, εI (δ z) = δGr (εJ z))
    (θ : FDRep.coalescenceRes E LG ζ ⋙ SJ ≅ SI ⋙ F.pull (TypeCat.ofHom δGr)) :
    FDRep.coalescenceRes E LG ζ ⋙ intersectionComplexOfRep F SJ εJ ≅
      intersectionComplexOfRep F SI εI ⋙ F.pull (TypeCat.ofHom δ) :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft SI ((F.pullComp (TypeCat.ofHom εJ) (TypeCat.ofHom δGr)).symm ≪≫
      eqToIso (congrArg F.pull (show TypeCat.ofHom (δGr ∘ εJ) = TypeCat.ofHom (εI ∘ δ) from
        congrArg _ (funext fun z => (hε z).symm))) ≪≫
      F.pullComp (TypeCat.ofHom δ) (TypeCat.ofHom εI)) ≪≫
    (Functor.associator _ _ _).symm

/-- The coalescence isomorphism `χ_ζ : H_{N,J,W^ζ}^{(J₁,…,J_k),≤µ} ≅ Δ_ζ^* H_{N,I,W}^{(ζ⁻¹J₁,…),≤µ}`
on the cohomology sheaves, natural in `W`: `R(p_J)_!` of `intersectionComplexCoalescence`, then
the proper base change isomorphism `bc` of the cartesian square `Cht_J → Cht_I` over
`Δ_ζ : X^J → X^I` (`_hp`, with `Cht_J^{≤µ} = δ⁻¹ Cht_I^{≤µ}`, `_htr`). The value does not read
`_hp`, `_htr`: they are the hypotheses under which `bc` is a base change.
See more: lafforgue-v-chtoucas, Définition 0.12.
Catalogue: nt-def-coalescence-isomorphism. -/
def coalescenceIso {I J : Type u} (ζ : I → J) (SI : FDRep E (I → LG) ⥤ F.D GrI)
    (SJ : FDRep E (J → LG) ⥤ F.D GrJ) (εI : ZI → GrI) (εJ : ZJ → GrJ) (δ : ZJ → ZI)
    (δGr : GrJ → GrI) (hε : ∀ z, εI (δ z) = δGr (εJ z))
    (θ : FDRep.coalescenceRes E LG ζ ⋙ SJ ≅ SI ⋙ F.pull (TypeCat.ofHom δGr))
    (pI : ZI → I → X) (pJ : ZJ → J → X) (truncI : Set ZI) (truncJ : Set ZJ)
    (_hp : ∀ z, pI (δ z) = coalescenceDiagonal ζ (pJ z)) (_htr : δ ⁻¹' truncI = truncJ)
    (bc : F.pull (TypeCat.ofHom δ) ⋙ cohomologySheaf F pJ truncJ ≅
      cohomologySheaf F pI truncI ⋙ F.pull (TypeCat.ofHom (coalescenceDiagonal ζ))) :
    FDRep.coalescenceRes E LG ζ ⋙ cohomologySheafOfRep F SJ εJ pJ truncJ ≅
      cohomologySheafOfRep F SI εI pI truncI ⋙ F.pull (TypeCat.ofHom (coalescenceDiagonal ζ)) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (intersectionComplexCoalescence F ζ SI SJ εI εJ δ δGr hε θ) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ bc ≪≫ (Functor.associator _ _ _).symm

end Chtouca

end AlgebraicGeometry

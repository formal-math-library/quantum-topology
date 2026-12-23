import Canon.CategoryTheory.Bicategory.HomotopyFixedPoint
import Canon.CategoryTheory.Bicategory.Monoidal.Defs

universe w v u u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory

variable (C : Type u) [Bicategory.{w, v} C]

/-- The monoidal bicategory `Aut(C)` of Remark 3.7: a monoidal bicategory structure on the
bicategory `AutEquiv C` of auto-equivalences whose tensor is composition of auto-equivalences
(`F ⊗ F' = F ∘ F'`), horizontal composition of pseudo-natural equivalences and of invertible
modifications, with unit the identity homomorphism and identity associator and unitors; the
interchanger, the naturality cells, the pentagonator and the 2-unitors are the canonical cells of
the strict composition (`mapId`, `mapComp`, unitors and associators of `C`, in components).
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Remark 3.7.
Catalogue: qt-con-aut-c-the-bicategory-of-auto-equivalences-of-a-bicategory. -/
structure AutEquiv.CompositionMonoidal extends MonoidalBicategory (AutEquiv C) where
  /-- On objects, `F ⊗ F' = F ∘ F'`: first `F'`, then `F`. -/
  tensorObj_eq (F F' : AutEquiv C) :
    (tensor.obj (F, F')).toPseudofunctor = F'.toPseudofunctor.comp F.toPseudofunctor
  /-- On 1-cells, `σ ⊗ τ` is the horizontal composite `hcomp τ σ : F' ∘ F ⟶ G' ∘ G`. -/
  tensorHom_eq {F G F' G' : AutEquiv C} (σ : F ⟶ G) (τ : F' ⟶ G') :
    HEq (AutEquiv.trans (tensor.map (σ ×ₘ τ)))
      (Pseudofunctor.StrongTrans.hcomp (AutEquiv.trans τ) (AutEquiv.trans σ))
  /-- On 2-cells, `Γ ⊗ Δ` has components `F(Δ_c) ▷ σ_{G'c} ≫ F(τ'_c) ◁ Γ_{G'c}`. -/
  tensor_map₂_app {F G F' G' : AutEquiv C} {σ σ' : F ⟶ G} {τ τ' : F' ⟶ G'} (Γ : σ ⟶ σ')
      (Δ : τ ⟶ τ') (c : C) :
    HEq (AutEquiv.app (tensor.map₂ (f := σ ×ₘ τ) (g := σ' ×ₘ τ') (Γ ×ₘ Δ)) c)
      (F.toPseudofunctor.map₂ (AutEquiv.app Δ c) ▷
          (AutEquiv.trans σ).app (G'.toPseudofunctor.obj c) ≫
        F.toPseudofunctor.map ((AutEquiv.trans τ').app c) ◁
          AutEquiv.app Γ (G'.toPseudofunctor.obj c))
  /-- The unit is the identity homomorphism. -/
  unit_eq : tensorUnit.unit.toPseudofunctor = Pseudofunctor.id C
  /-- The associator `(F ⊗ F') ⊗ F'' ⟶ F ⊗ (F' ⊗ F'')` is the identity transformation. -/
  assocApp_eq (F F' F'' : AutEquiv C) :
    HEq (AutEquiv.trans (associator.hom.app ((F, F'), F'')))
      (𝟙 (F''.toPseudofunctor.comp (F'.toPseudofunctor.comp F.toPseudofunctor)))
  /-- The left unitor `I ⊗ F ⟶ F` is the identity transformation. -/
  lApp_eq (F : AutEquiv C) : HEq (AutEquiv.trans (tensorUnit.lApp F)) (𝟙 F.toPseudofunctor)
  /-- The right unitor `F ⊗ I ⟶ F` is the identity transformation. -/
  rApp_eq (F : AutEquiv C) : HEq (AutEquiv.trans (tensorUnit.rApp F)) (𝟙 F.toPseudofunctor)
  /-- The interchanger `(σ ≫ σ') ⊗ (τ ≫ τ') ≅ (σ ⊗ τ) ≫ (σ' ⊗ τ')` is canonical: at `c` it is
  `F.mapComp τ_c τ'_c`, then the naturality cell of `σ` at `τ'_c`, up to associators. -/
  tensor_mapComp_app {F G H F' G' H' : AutEquiv C} (σ : F ⟶ G) (σ' : G ⟶ H) (τ : F' ⟶ G')
      (τ' : G' ⟶ H') (c : C) :
    let Fτ := F.toPseudofunctor.map ((AutEquiv.trans τ).app c)
    let Fτ' := F.toPseudofunctor.map ((AutEquiv.trans τ').app c)
    let Gτ' := G.toPseudofunctor.map ((AutEquiv.trans τ').app c)
    let σG := (AutEquiv.trans σ).app (G'.toPseudofunctor.obj c)
    let σH := (AutEquiv.trans σ).app (H'.toPseudofunctor.obj c)
    let σ'H := (AutEquiv.trans σ').app (H'.toPseudofunctor.obj c)
    HEq (AutEquiv.app (tensor.mapComp (σ ×ₘ τ) (σ' ×ₘ τ')).hom c)
      ((F.toPseudofunctor.mapComp ((AutEquiv.trans τ).app c) ((AutEquiv.trans τ').app c)).hom ▷
          (σH ≫ σ'H) ≫ (α_ Fτ Fτ' (σH ≫ σ'H)).hom ≫ Fτ ◁ (α_ Fτ' σH σ'H).inv ≫
        Fτ ◁ (((AutEquiv.trans σ).naturality ((AutEquiv.trans τ').app c)).hom ▷ σ'H) ≫
        Fτ ◁ (α_ σG Gτ' σ'H).hom ≫ (α_ Fτ σG (Gτ' ≫ σ'H)).inv)
  /-- The unit comparison `𝟙_F ⊗ 𝟙_{F'} ≅ 𝟙_{F ⊗ F'}` is `F.mapId` followed by a unitor. -/
  tensor_mapId_app (F F' : AutEquiv C) (c : C) :
    HEq (AutEquiv.app (tensor.mapId (F, F')).hom c)
      ((F.toPseudofunctor.mapId (F'.toPseudofunctor.obj c)).hom ▷
          𝟙 (F.toPseudofunctor.obj (F'.toPseudofunctor.obj c)) ≫ (λ_ _).hom)
  /-- The naturality cell of the associator at `(σ, σ', σ'')` is the canonical one: unitors and
  `F.mapComp⁻¹` (the source's `Bicat` is strictly associative). -/
  assocNat_app {F G F' G' F'' G'' : AutEquiv C} (σ : F ⟶ G) (σ' : F' ⟶ G') (σ'' : F'' ⟶ G'')
      (c : C) :
    HEq (AutEquiv.app (associator.hom.naturality ((σ ×ₘ σ') ×ₘ σ'')).hom c)
      ((ρ_ _).hom ≫ (α_ _ _ _).inv ≫
        (F.toPseudofunctor.mapComp (F'.toPseudofunctor.map ((AutEquiv.trans σ'').app c))
          ((AutEquiv.trans σ').app (G''.toPseudofunctor.obj c))).inv ▷
          (AutEquiv.trans σ).app (G'.toPseudofunctor.obj (G''.toPseudofunctor.obj c)) ≫
        (λ_ _).inv)
  /-- The naturality cell of the left unitor at `σ` is the canonical one (unitors only). -/
  lNat_app {F G : AutEquiv C} (σ : F ⟶ G) (c : C) :
    HEq (AutEquiv.app (tensorUnit.lNat σ).hom c)
      ((ρ_ _).hom ≫ (ρ_ _).hom ≫ (λ_ ((AutEquiv.trans σ).app c)).inv)
  /-- The naturality cell of the right unitor at `σ` is the canonical one: a unitor and
  `F.mapId`. -/
  rNat_app {F G : AutEquiv C} (σ : F ⟶ G) (c : C) :
    HEq (AutEquiv.app (tensorUnit.rNat σ).hom c)
      ((ρ_ _).hom ≫ (F.toPseudofunctor.mapId c).hom ▷ (AutEquiv.trans σ).app c)
  /-- The pentagonator is canonical: at `c` it removes the images of identities by `mapId` of
  `F ∘ G ∘ H` and of `F`, and the identity components by unitors. -/
  pentagonator_app (F G H K : AutEquiv C) (c : C) :
    let b := G.toPseudofunctor.obj (H.toPseudofunctor.obj (K.toPseudofunctor.obj c))
    let a := F.toPseudofunctor.obj b
    HEq (AutEquiv.app (pentagonator.app F G H K).hom c)
      (((H.toPseudofunctor.comp (G.toPseudofunctor.comp F.toPseudofunctor)).mapId
          (K.toPseudofunctor.obj c)).hom ▷ 𝟙 a ▷ (𝟙 a ≫ F.toPseudofunctor.map (𝟙 b) ≫ 𝟙 a) ≫
        (λ_ (𝟙 a)).hom ▷ (𝟙 a ≫ F.toPseudofunctor.map (𝟙 b) ≫ 𝟙 a) ≫
        𝟙 a ◁ (λ_ (F.toPseudofunctor.map (𝟙 b) ≫ 𝟙 a)).hom ≫
        𝟙 a ◁ ((F.toPseudofunctor.mapId b).hom ▷ 𝟙 a) ≫ 𝟙 a ◁ (λ_ (𝟙 a)).hom)
  /-- The 2-unitor `λ` is canonical: at `c` it is `F.mapId⁻¹` whiskered by an identity. -/
  leftApp_app (F G : AutEquiv C) (c : C) :
    HEq (AutEquiv.app (twoUnitors.leftApp F G).hom c)
      ((F.toPseudofunctor.mapId (G.toPseudofunctor.obj c)).inv ▷
        𝟙 (F.toPseudofunctor.obj (G.toPseudofunctor.obj c)))
  /-- The 2-unitor `μ` is canonical: at `c` it is a left unitor. -/
  middleApp_app (F G : AutEquiv C) (c : C) :
    HEq (AutEquiv.app (twoUnitors.middleApp F G).hom c)
      (λ_ (F.toPseudofunctor.map (𝟙 (G.toPseudofunctor.obj c)) ≫
        𝟙 (F.toPseudofunctor.obj (G.toPseudofunctor.obj c)))).hom
  /-- The 2-unitor `ρ` is canonical: at `c` it is `F.mapId` between unitors. -/
  rightApp_app (F G : AutEquiv C) (c : C) :
    HEq (AutEquiv.app (twoUnitors.rightApp F G).hom c)
      ((λ_ _).hom ≫ (F.toPseudofunctor.mapId (G.toPseudofunctor.obj c)).hom ▷
        𝟙 (F.toPseudofunctor.obj (G.toPseudofunctor.obj c)) ≫ (λ_ _).hom)

end CategoryTheory.Bicategory

namespace FundamentalTwoGroupoid

variable (G : Type u₁) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Coherent G]

/-- The monoidal bicategory `Π₂(G)` of Definition 3.5: a monoidal bicategory structure on the
fundamental 2-groupoid of a topological group `G` whose tensor is the group product on points,
the pointwise product `Path.mul` on paths and the pointwise product of 2-tracks on 2-cells, with
tensorator the identity 2-tracks `mulTransTrack`, `mulReflTrack`, unit `1`, and associator and
unitors the constant paths (strict associativity and unitality of `G`); as the source says, all
other monoidal structure is trivial: identity pentagonator and 2-unitors, and reparametrisation
tracks as naturality 2-tracks of the associator and unitors.
See more: Hesse–Schweigert–Valentino, Frobenius algebras and homotopy fixed points, Definition 3.5.
Catalogue: qt-def-fundamental-2-groupoid. -/
structure PointwiseMonoidal extends MonoidalBicategory (FundamentalTwoGroupoid G) where
  /-- On objects, `x ⊗ y = x · y`. -/
  tensorObj_as (x y : FundamentalTwoGroupoid G) : (tensor.obj (x, y)).as = x.as * y.as
  /-- On 1-cells, `γ ⊗ δ` is the pointwise product path `t ↦ γ t · δ t`. -/
  tensorHom_as {x x' y y' : FundamentalTwoGroupoid G} (γ : x ⟶ x') (δ : y ⟶ y') :
    HEq (tensor.map (γ ×ₘ δ)).as (γ.as.mul δ.as)
  /-- On 2-tracks, `m ⊗ n = (m · δ) ≫ (γ' · n)`, the pointwise product of 2-tracks. -/
  tensor_map₂ {x x' y y' : FundamentalTwoGroupoid G} {γ γ' : x ⟶ x'} {δ δ' : y ⟶ y'}
      (m : γ ⟶ γ') (n : δ ⟶ δ') :
    HEq (tensor.map₂ (f := γ ×ₘ δ) (g := γ' ×ₘ δ') (m ×ₘ n))
      (mulTrackRight m δ.as ≫ mulTrackLeft γ'.as n)
  /-- The tensorator `(γ₁ ∘ γ₂)·(δ₁ ∘ δ₂) ⇒ (γ₁·δ₁) ∘ (γ₂·δ₂)` is the identity 2-track. -/
  mapComp_eq {x x' x'' y y' y'' : FundamentalTwoGroupoid G} (γ₁ : x ⟶ x') (γ₂ : x' ⟶ x'')
      (δ₁ : y ⟶ y') (δ₂ : y' ⟶ y'') :
    HEq (tensor.mapComp (γ₁ ×ₘ δ₁) (γ₂ ×ₘ δ₂)).hom (mulTransTrack γ₁.as γ₂.as δ₁.as δ₂.as)
  /-- The unit comparison `1_x · 1_y ⇒ 1_{xy}` is the identity 2-track. -/
  mapId_eq (x y : FundamentalTwoGroupoid G) :
    HEq (tensor.mapId (x, y)).hom (mulReflTrack x.as y.as)
  /-- The unit object is the neutral element `1`. -/
  unit_as : tensorUnit.unit.as = 1
  /-- The associator `(xy)z ⟶ x(yz)` is the constant path. -/
  assocApp_as (x y z : FundamentalTwoGroupoid G) :
    HEq (associator.hom.app ((x, y), z)).as (Path.refl ((x.as * y.as) * z.as))
  /-- The left unitor `1·x ⟶ x` is the constant path. -/
  lApp_as (x : FundamentalTwoGroupoid G) : HEq (tensorUnit.lApp x).as (Path.refl x.as)
  /-- The right unitor `x·1 ⟶ x` is the constant path. -/
  rApp_as (x : FundamentalTwoGroupoid G) : HEq (tensorUnit.rApp x).as (Path.refl x.as)
  /-- The naturality 2-track of the associator at `(γ, δ, ε)` is the reparametrisation track:
  the class of the homotopy `(t, s) ↦ ζ(clamp(2s - t))`, `ζ = γ·(δ·ε)`, sliding the constant
  segment from the end of the path to its start. -/
  assocNat_eq {x y z x' y' z' : FundamentalTwoGroupoid G} (γ : x ⟶ x') (δ : y ⟶ y')
      (ε : z ⟶ z') :
    ∃ H : Path.Homotopy
        (tensor.map (tensor.map (γ ×ₘ δ) ×ₘ ε) ≫ associator.hom.app ((x', y'), z')).as
        (associator.hom.app ((x, y), z) ≫ tensor.map (γ ×ₘ tensor.map (δ ×ₘ ε))).as,
      (∀ t s u : unitInterval, (u : ℝ) = max 0 (min 1 (2 * (s : ℝ) - t)) →
        H (t, s) = γ.as u * (δ.as u * ε.as u)) ∧
      (associator.hom.naturality ((γ ×ₘ δ) ×ₘ ε)).hom = H.toTrack
  /-- The naturality 2-track of the left unitor at `γ` is the reparametrisation track
  `(t, s) ↦ γ(clamp(2s - t))`. -/
  lNat_eq {x x' : FundamentalTwoGroupoid G} (γ : x ⟶ x') :
    ∃ H : Path.Homotopy (tensor.map (𝟙 tensorUnit.unit ×ₘ γ) ≫ tensorUnit.lApp x').as
        (tensorUnit.lApp x ≫ γ).as,
      (∀ t s u : unitInterval, (u : ℝ) = max 0 (min 1 (2 * (s : ℝ) - t)) → H (t, s) = γ.as u) ∧
      (tensorUnit.lNat γ).hom = H.toTrack
  /-- The naturality 2-track of the right unitor at `γ` is the reparametrisation track
  `(t, s) ↦ γ(clamp(2s - t))`. -/
  rNat_eq {x x' : FundamentalTwoGroupoid G} (γ : x ⟶ x') :
    ∃ H : Path.Homotopy (tensor.map (γ ×ₘ 𝟙 tensorUnit.unit) ≫ tensorUnit.rApp x').as
        (tensorUnit.rApp x ≫ γ).as,
      (∀ t s u : unitInterval, (u : ℝ) = max 0 (min 1 (2 * (s : ℝ) - t)) → H (t, s) = γ.as u) ∧
      (tensorUnit.rNat γ).hom = H.toTrack
  /-- The pentagonator is an identity 2-track: both sides are the same constant path. -/
  pentagonator_eq (w x y z : FundamentalTwoGroupoid G) :
    ∃ h, (pentagonator.app w x y z).hom = eqToHom h
  /-- The 2-unitor `λ` is an identity 2-track. -/
  leftApp_eq (x y : FundamentalTwoGroupoid G) : ∃ h, (twoUnitors.leftApp x y).hom = eqToHom h
  /-- The 2-unitor `μ` is an identity 2-track. -/
  middleApp_eq (x y : FundamentalTwoGroupoid G) :
    ∃ h, (twoUnitors.middleApp x y).hom = eqToHom h
  /-- The 2-unitor `ρ` is an identity 2-track. -/
  rightApp_eq (x y : FundamentalTwoGroupoid G) : ∃ h, (twoUnitors.rightApp x y).hom = eqToHom h

end FundamentalTwoGroupoid

end

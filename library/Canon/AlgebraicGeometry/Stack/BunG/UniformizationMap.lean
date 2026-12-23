import Canon.AlgebraicGeometry.AffineGrassmannian.PointOfCurve

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢]

namespace Bun

/-- For a morphism `φ : (T', E') → (T, E)` of `Bun_𝒢` over `f : T' → T`, the restriction
`X_{T'} ∖ x_{T'} → X_T ∖ x_T` of `X ×_S f : X_{T'} → X_T` (the preimage of `X ∖ {x}` is
preserved, as `X ×_S f` lies over `X`).
See more: zhu-intro-affine-grassmannians, (4.1.2).
Catalogue: rt-con-uniformization-map. -/
def awayMap {a b : Bun p 𝒢} (φ : a ⟶ b) (x : X) (hx : IsClosed ({x} : Set X)) :
    (pullback.snd a.base.hom p ⁻¹ᵁ ⟨{x}ᶜ, hx.isOpen_compl⟩).toScheme ⟶
      (pullback.snd b.base.hom p ⁻¹ᵁ ⟨{x}ᶜ, hx.isOpen_compl⟩).toScheme :=
  ((Over.pullback p).map (Hom.base φ)).left.resLE _ _
    (show _ ≤ ((Over.pullback p).map (Hom.base φ)).left ⁻¹ᵁ
        pullback.snd b.base.hom p ⁻¹ᵁ ⟨{x}ᶜ, hx.isOpen_compl⟩ from
      (congrArg (· ⁻¹ᵁ _) (Over.w ((Over.pullback p).map (Hom.base φ)))).ge)

namespace TrivializationAway

variable {x : X} {hx : IsClosed ({x} : Set X)}

/-- A morphism `(T', E', β') → (T, E, β)` of `Gr_{G,x}`: a morphism `φ : (T', E') → (T, E)` of
`Bun_𝒢` over `f : T' → T` carrying the trivialisation `β'` to `β`, i.e.
`φ ∘ β' = β ∘ (X ×_S f)|_{X_{T'} ∖ x_{T'}}` as maps `X_{T'} ∖ x_{T'} → E`.
See more: zhu-intro-affine-grassmannians, (4.1.2).
Catalogue: rt-con-uniformization-map. -/
@[ext]
structure Hom (a b : TrivializationAway p 𝒢 x hx) where
  /-- The morphism `(T', E') → (T, E)` of `Bun_𝒢`. -/
  toHom : a.toBun ⟶ b.toBun
  triv_comp : a.triv ≫ (Bun.Hom.tot toHom).left = awayMap toHom x hx ≫ b.triv

/-- `Gr_{G,x}` as a category over `Sch/S`, with composition that of `Bun_𝒢`.
See more: zhu-intro-affine-grassmannians, (4.1.2).
Catalogue: rt-con-uniformization-map. -/
instance : Category (TrivializationAway p 𝒢 x hx) where
  Hom := Hom
  id a := ⟨𝟙 a.toBun, by
    have hb : ((Over.pullback p).map (Bun.Hom.base (𝟙 a.toBun))).left = 𝟙 _ := by
      rw [show Bun.Hom.base (𝟙 a.toBun) = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
        Over.id_left]
    have h : awayMap (𝟙 a.toBun) x hx = 𝟙 _ := by
      rw [← cancel_mono (Scheme.Opens.ι _), awayMap, Scheme.Hom.resLE_comp_ι, hb,
        Category.comp_id, Category.id_comp]
    rw [h, Category.id_comp]
    exact Category.comp_id _⟩
  comp {a b c} f g := ⟨f.toHom ≫ g.toHom, by
    have hb : ((Over.pullback p).map (Bun.Hom.base (f.toHom ≫ g.toHom))).left =
        ((Over.pullback p).map (Bun.Hom.base f.toHom)).left ≫
          ((Over.pullback p).map (Bun.Hom.base g.toHom)).left := by
      rw [show Bun.Hom.base (f.toHom ≫ g.toHom) = Bun.Hom.base f.toHom ≫ Bun.Hom.base g.toHom
        from rfl, CategoryTheory.Functor.map_comp, Over.comp_left]
    have h : awayMap (f.toHom ≫ g.toHom) x hx = awayMap f.toHom x hx ≫ awayMap g.toHom x hx := by
      rw [← cancel_mono (Scheme.Opens.ι _)]
      simp only [awayMap, Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc,
        hb]
    show a.triv ≫ (Bun.Hom.tot f.toHom).left ≫ (Bun.Hom.tot g.toHom).left = _
    rw [h, Category.assoc, ← g.triv_comp, ← Category.assoc, f.triv_comp, Category.assoc]⟩
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

end TrivializationAway

variable (p 𝒢) in
/-- The uniformization map `u_x : Gr_{G,x} → Bun_G`: a `𝒢`-torsor `E` on `X_T` with a
trivialisation `β` on `X_T ∖ x_T` goes to `E`, forgetting `β`; on morphisms it keeps the
underlying morphism of `Bun_𝒢`. It extends the forgetful map of `Gr_{G,x}` (Zhu (1.4.1)) and lies
over `Sch/S` on the nose (`u_x ⋙ Bun.toBase` sends `(T, E, β)` to `T`). Zhu: `X` a smooth
projective curve over `k = k̄`, `𝒢` a fibrewise connected smooth affine group scheme over `X`.
See more: zhu-intro-affine-grassmannians, (4.1.2).
Catalogue: rt-con-uniformization-map. -/
def uniformizationMap (x : X) (hx : IsClosed ({x} : Set X)) :
    TrivializationAway p 𝒢 x hx ⥤ Bun p 𝒢 where
  obj a := a.toBun
  map f := TrivializationAway.Hom.toHom f

end Bun

end AlgebraicGeometry

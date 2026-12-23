import Canon.AlgebraicGeometry.Stack.BunG.UniformizationMap

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Bun.UniformizationMapSanity

variable {X S : Scheme.{u}} (p : X ⟶ S) (𝒢 : Over X) [GrpObj 𝒢]

/-- The restriction `X_T ∖ x_T → X_T ∖ x_T` of the identity of `(T, E)` is the identity.
Catalogue: rt-con-uniformization-map. -/
theorem awayMap_id (a : Bun p 𝒢) (x : X) (hx : IsClosed ({x} : Set X)) :
    awayMap (𝟙 a) x hx = 𝟙 _ := by
  rw [← cancel_mono (Scheme.Opens.ι _), awayMap, Scheme.Hom.resLE_comp_ι, Category.id_comp,
    show Bun.Hom.base (𝟙 a) = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Over.id_left,
    Category.comp_id]

/-- If `X = {x}`, then `X_T ∖ x_T` is empty.
Catalogue: rt-con-uniformization-map. -/
theorem isEmpty_awayOpen_of_forall_eq (x : X) (hx : IsClosed ({x} : Set X))
    (hX : ∀ y : X, y = x) (T : Over S) :
    IsEmpty (pullback.snd T.hom p ⁻¹ᵁ ⟨{x}ᶜ, hx.isOpen_compl⟩).toScheme := by
  refine ⟨fun z => ?_⟩
  have hz := (pullback.snd T.hom p ⁻¹ᵁ ⟨{x}ᶜ, hx.isOpen_compl⟩).range_ι.subset ⟨z, rfl⟩
  rw [SetLike.mem_coe, Scheme.Hom.mem_preimage] at hz
  exact hz (hX _)

/-- `Gr_{G,x}` remembers the trivialisation: if a morphism `(T, E, β) → (T, E, β')` of
`Gr_{G,x}` is sent by `u_x` to the identity of `(T, E)`, then `β' = β`.
Catalogue: rt-con-uniformization-map. -/
theorem triv_eq_of_uniformizationMap_map_eq_id (x : X) (hx : IsClosed ({x} : Set X))
    (a : TrivializationAway p 𝒢 x hx)
    (β' : (pullback.snd a.toBun.base.hom p ⁻¹ᵁ ⟨{x}ᶜ, hx.isOpen_compl⟩).toScheme ⟶
      a.toBun.torsor.tot.left)
    (hβ' : β' ≫ a.toBun.torsor.proj.left =
      (pullback.snd a.toBun.base.hom p ⁻¹ᵁ ⟨{x}ᶜ, hx.isOpen_compl⟩).ι)
    (φ : a ⟶ ⟨a.toBun, β', hβ'⟩) (hφ : (uniformizationMap p 𝒢 x hx).map φ = 𝟙 a.toBun) :
    β' = a.triv := by
  have h := TrivializationAway.Hom.triv_comp φ
  change TrivializationAway.Hom.toHom φ = 𝟙 _ at hφ
  have h2 : awayMap (𝟙 a.toBun : a.toBun ⟶ (⟨a.toBun, β', hβ'⟩ :
      TrivializationAway p 𝒢 x hx).toBun) x hx = 𝟙 _ := awayMap_id p 𝒢 a.toBun x hx
  rw [hφ, h2, Category.id_comp] at h
  exact h.symm.trans (Category.comp_id a.triv)

/-- Degenerate: if `X = {x}`, the uniformization map `u_x` is full: every morphism of `Bun_𝒢`,
over any map of test schemes, carries the (empty) trivialisations to each other.
Catalogue: rt-con-uniformization-map. -/
theorem uniformizationMap_full_of_forall_eq (x : X) (hx : IsClosed ({x} : Set X))
    (hX : ∀ y : X, y = x) : (uniformizationMap p 𝒢 x hx).Full := by
  refine ⟨fun {a b} φ => ?_⟩
  have := isEmpty_awayOpen_of_forall_eq p x hx hX a.toBun.base
  exact ⟨TrivializationAway.Hom.mk φ (isInitialOfIsEmpty.hom_ext _ _), rfl⟩

/-- The uniformization map `u_x` is faithful: a morphism of `Gr_{G,x}` is determined by the
underlying morphism of `Bun_𝒢`.
Catalogue: rt-con-uniformization-map. -/
theorem uniformizationMap_faithful (x : X) (hx : IsClosed ({x} : Set X)) :
    (uniformizationMap p 𝒢 x hx).Faithful :=
  ⟨fun {_ _} {_ _} h => TrivializationAway.Hom.ext h⟩

end AlgebraicGeometry.Bun.UniformizationMapSanity

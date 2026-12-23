/-
The maps along which fields are restricted are smooth and injective, and maps on a glued bordism
are glued from maps on its two pieces.
-/
import Canon.Bordism.FieldRestriction
import Canon.Lemmas.Bordism.GlueSmooth

/-!
# Restriction maps and maps on a glued bordism

Let `X` be a bordism from `Y₀` to `Y₁` and `X'` a bordism from `Y₁` to `Y₂`.

* `Unoriented.BordismB.Domain.restrictionMaps_induction`: a property of maps between closed
  manifolds and bordisms which holds for the inclusions of ends, the inclusions of the pieces
  of a glued bordism, the diffeomorphisms and the identities, and for a composite of two maps
  with the property, holds for every map along which fields are restricted.
* `Unoriented.BordismB.Domain.isSmooth_of_restrictionMaps`,
  `Unoriented.BordismB.Domain.injective_of_restrictionMaps`: these maps are smooth and injective.
* `Unoriented.BordismB.Restriction.toContinuousMap`: such a map, as a continuous map;
  `Unoriented.BordismB.isoOfDiffeomorph`: a diffeomorphism of bordisms, as an isomorphism.
* `Unoriented.BordismB.glueLeft X X'`, `Unoriented.BordismB.glueRight X X'`: the inclusions of
  the two pieces into the glued bordism, as continuous maps.
* `Unoriented.BordismB.existsUnique_continuousMap_glue`: two continuous maps on `X` and on `X'`
  which agree on `Y₁` come from exactly one continuous map on the glued bordism.
* `Unoriented.BordismB.exists_bilocal_extension`: when `Y₁` is empty, a function of two points
  of `X` and a function of two points of `X'` extend to a function of two points of the glued
  bordism, with any prescribed value on the pairs of a point of `X` and a point of `X'`.
-/

open Set Function CategoryTheory

open scoped Manifold ContDiff

noncomputable section

namespace Unoriented

namespace BordismB

variable {m : ℕ} {Y₀ Y₁ Y₂ : ClosedManifold m}

namespace Domain

/-- The topology of a closed manifold or of a bordism. -/
instance (A : Domain m) : TopologicalSpace A.carrier :=
  match A with
  | .inl Y => Y.topologicalSpace
  | .inr X => X.2.2.topologicalSpace

/-- A map between two of the manifolds is smooth: of class `C^∞` for the smooth structures of
the closed manifolds, which have no boundary, and of the bordisms, which have one. -/
def IsSmooth : (A B : Domain m) → (A.carrier → B.carrier) → Prop
  | .inl _, .inl _, f => ContMDiff (𝓡 m) (𝓡 m) ∞ f
  | .inl _, .inr _, f => ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ f
  | .inr _, .inl _, f => ContMDiff (𝓡∂ (m + 1)) (𝓡 m) ∞ f
  | .inr _, .inr _, f => ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ f

/-- The identity map is smooth. -/
theorem isSmooth_id (A : Domain m) : IsSmooth A A id := by
  rcases A with _ | _ <;> exact contMDiff_id

/-- A composite of smooth maps is smooth. -/
theorem IsSmooth.comp {A B C : Domain m} {g : B.carrier → C.carrier} {f : A.carrier → B.carrier}
    (hg : IsSmooth B C g) (hf : IsSmooth A B f) : IsSmooth A C (g ∘ f) := by
  rcases A with _ | _ <;> rcases B with _ | _ <;> rcases C with _ | _ <;>
    exact ContMDiff.comp hg hf

/-- A smooth map is continuous. -/
theorem IsSmooth.continuous {A B : Domain m} {f : A.carrier → B.carrier} (h : IsSmooth A B f) :
    Continuous f := by
  rcases A with _ | _ <;> rcases B with _ | _ <;> exact ContMDiff.continuous h

/-- A property of maps between closed manifolds and bordisms holds for every map along which
fields are restricted as soon as it holds for the inclusions of the two ends into a bordism,
for the inclusions of two composable bordisms into their glue, for the diffeomorphisms and for
the identities, and holds for a composite of two maps that have it. -/
theorem restrictionMaps_induction (p : ∀ A B : Domain m, (A.carrier → B.carrier) → Prop)
    (hin : ∀ {Y₀ Y₁ : ClosedManifold m} (X : BordismB Y₀ Y₁), p Y₀.toDomain X.toDomain X.inEnd)
    (hout : ∀ {Y₀ Y₁ : ClosedManifold m} (X : BordismB Y₀ Y₁), p Y₁.toDomain X.toDomain X.outEnd)
    (hl : ∀ {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂),
      p X.toDomain (glue X X').toDomain (glueInl X X'))
    (hr : ∀ {Y₀ Y₁ Y₂ : ClosedManifold m} (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂),
      p X'.toDomain (glue X X').toDomain (glueInr X X'))
    (hc : ∀ {Y Y' : ClosedManifold m} (e : Y.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ Y'.carrier),
      p Y.toDomain Y'.toDomain e)
    (hb : ∀ {Y₀ Y₁ Y₀' Y₁' : ClosedManifold m} {X : BordismB Y₀ Y₁} {X' : BordismB Y₀' Y₁'}
      (e : X.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.carrier), p X.toDomain X'.toDomain e)
    (hid : ∀ A : Domain m, p A A id)
    (hcomp : ∀ {A B C : Domain m} {f : A.carrier → B.carrier} {g : B.carrier → C.carrier},
      p A B f → p B C g → p A C (g ∘ f))
    {A B : Domain m} {f : A ⟶ B} (h : restrictionMaps m f) : p A B f := by
  have hgen : ∀ {A B : Domain m} {f : A ⟶ B}, basicRestrictionMaps m f → p A B f := by
    intro A B f hf
    rcases hf with ((((hf | hf) | hf) | hf) | hf) | hf
    · cases hf with | mk X => exact hin X.2.2
    · cases hf with | mk X => exact hout X.2.2
    · cases hf with | mk P => exact hl P.2.2.2.1 P.2.2.2.2
    · cases hf with | mk P => exact hr P.2.2.2.1 P.2.2.2.2
    · cases hf with | mk e => exact hc e.2.2
    · cases hf with | mk e => exact hb e.2.2
  induction h with
  | of f hf => exact hgen hf
  | id A => exact hid A
  | comp_of f g _ hg ih => exact hcomp ih (hgen hg)

/-- Every map along which fields are restricted is smooth. -/
theorem isSmooth_of_restrictionMaps {A B : Domain m} {f : A ⟶ B} (h : restrictionMaps m f) :
    IsSmooth A B f :=
  restrictionMaps_induction IsSmooth
    (fun X => X.isLocalDiffeomorph_inCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    (fun X => X.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    contMDiff_glueInl contMDiff_glueInr (fun e => e.contMDiff) (fun e => e.contMDiff)
    isSmooth_id (fun hf hg => hg.comp hf) h

/-- Every map along which fields are restricted is injective. -/
theorem injective_of_restrictionMaps {A B : Domain m} {f : A ⟶ B} (h : restrictionMaps m f) :
    Injective f :=
  restrictionMaps_induction (fun _ _ f => Injective f)
    (fun X _ _ h => (Prod.ext_iff.1 (X.injective_inCollar h)).2)
    (fun X _ _ h => (Prod.ext_iff.1 (X.injective_outCollar h)).2)
    injective_glueInl injective_glueInr (fun e => e.injective) (fun e => e.injective)
    (fun _ => injective_id) (fun hf hg => hg.comp hf) h

end Domain

/-- A map along which fields are restricted, as a continuous map. -/
def Restriction.toContinuousMap {A B : Restriction m} (f : A ⟶ B) :
    C(A.obj.carrier, B.obj.carrier) :=
  ⟨f.hom, (Domain.isSmooth_of_restrictionMaps f.property).continuous⟩

/-- A diffeomorphism of bordisms is an isomorphism in the category of closed manifolds and
bordisms with the maps along which fields are restricted. -/
def isoOfDiffeomorph {Y₀' Y₁' : ClosedManifold m} {Z : BordismB Y₀ Y₁} {Z' : BordismB Y₀' Y₁'}
    (e : Z.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ Z'.carrier) :
    Z.toRestriction ≅ Z'.toRestriction where
  hom := ⟨(e : Z.toDomain ⟶ Z'.toDomain),
    Domain.restrictionMaps_of_basic (Or.inr (MorphismProperty.ofHoms.mk
      (⟨⟨Y₀, Y₁, Z⟩, ⟨Y₀', Y₁', Z'⟩, e⟩ : Σ X X' : Σ Y₀ Y₁ : ClosedManifold m, BordismB Y₀ Y₁,
        X.2.2.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.2.2.carrier)))⟩
  inv := ⟨(e.symm : Z'.toDomain ⟶ Z.toDomain),
    Domain.restrictionMaps_of_basic (Or.inr (MorphismProperty.ofHoms.mk
      (⟨⟨Y₀', Y₁', Z'⟩, ⟨Y₀, Y₁, Z⟩, e.symm⟩ :
        Σ X X' : Σ Y₀ Y₁ : ClosedManifold m, BordismB Y₀ Y₁,
          X.2.2.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ X'.2.2.carrier)))⟩
  hom_inv_id := WideSubcategory.hom_ext _ (funext e.symm_apply_apply)
  inv_hom_id := WideSubcategory.hom_ext _ (funext e.apply_symm_apply)

variable (X : BordismB Y₀ Y₁) (X' : BordismB Y₁ Y₂)

/-- The inclusion of the first of two composable bordisms into their glue, as a continuous
map. -/
def glueLeft : C(X.carrier, (glue X X').carrier) :=
  ⟨glueInl X X', continuous_glueInl X X'⟩

/-- The inclusion of the second of two composable bordisms into their glue, as a continuous
map. -/
def glueRight : C(X'.carrier, (glue X X').carrier) :=
  ⟨glueInr X X', continuous_glueInr X X'⟩

/-- In the glued bordism, the outgoing end of the first piece is the incoming end of the
second. -/
theorem glueLeft_comp_outEnd : (glueLeft X X').comp X.outEnd = (glueRight X X').comp X'.inEnd :=
  ContinuousMap.ext fun y => GluedSpace.inl_seam y

/-- Every point of the glued bordism lies in one of the two pieces. -/
theorem exists_glueLeft_or_glueRight (p : (glue X X').carrier) :
    (∃ x, glueLeft X X' x = p) ∨ ∃ x', glueRight X X' x' = p := by
  rcases GluedSpace.exists_inl_or_inr p with ⟨x, rfl⟩ | ⟨x', rfl⟩
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨x', rfl⟩

/-- Two continuous maps on the two pieces of a glued bordism which agree on the common boundary
come from exactly one continuous map on the glued bordism. -/
theorem existsUnique_continuousMap_glue {T : Type*} [TopologicalSpace T] (a : C(X.carrier, T))
    (b : C(X'.carrier, T)) (h : a.comp X.outEnd = b.comp X'.inEnd) :
    ∃! w : C((glue X X').carrier, T),
      w.comp (glueLeft X X') = a ∧ w.comp (glueRight X X') = b := by
  have h' : ∀ y : Y₁.carrier, a (X.outCollar (Manifold.halfLineMk 0, y)) =
      b (X'.inCollar (Manifold.halfLineMk 0, y)) := fun y => DFunLike.congr_fun h y
  refine ⟨⟨GluedSpace.desc a b h', GluedSpace.continuous_desc h' a.continuous b.continuous⟩,
    ⟨ContinuousMap.ext fun x => rfl, ContinuousMap.ext fun x => rfl⟩, ?_⟩
  rintro w ⟨rfl, rfl⟩
  refine ContinuousMap.ext fun p => ?_
  rcases exists_glueLeft_or_glueRight X X' p with ⟨x, rfl⟩ | ⟨x', rfl⟩ <;> rfl

variable {X X'}

/-- When the common boundary is empty, a function of two points of `X` and a function of two
points of `X'` extend to a function of two points of the glued bordism which takes a prescribed
value on the pairs of a point of `X` and a point of `X'`. -/
theorem exists_bilocal_extension [IsEmpty Y₁.carrier] {β : Type*}
    (a : X.carrier × X.carrier → β) (b : X'.carrier × X'.carrier → β) (c : β) :
    ∃ w : (glue X X').carrier × (glue X X').carrier → β,
      (∀ p, w (glueLeft X X' p.1, glueLeft X X' p.2) = a p) ∧
      (∀ q, w (glueRight X X' q.1, glueRight X X' q.2) = b q) ∧
      ∀ x x', w (glueLeft X X' x, glueRight X X' x') = c := by
  let u : (glue X X').carrier → (glue X X').carrier → β :=
    GluedSpace.desc
      (fun x₁ => GluedSpace.desc (fun x₂ => a (x₁, x₂)) (fun _ => c) fun y => isEmptyElim y)
      (fun x₁' => GluedSpace.desc (fun _ => c) (fun x₂' => b (x₁', x₂')) fun y => isEmptyElim y)
      fun y => isEmptyElim y
  exact ⟨fun p => u p.1 p.2, fun p => rfl, fun q => rfl, fun x x' => rfl⟩

end BordismB

end Unoriented

import Canon.Geometry.Manifold.Bordism.SmoothCob.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

open Set Topology CategoryTheory Module Manifold ClosedOrientedManifold MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

namespace SmoothCob

namespace SumObject

variable {n : ℕ}

local notation "ℰ" => SmoothCob.smoothEmbeddingCompDiffeo _

/-- Commutativity of `⊔` on classes, up to re-parametrisation by the swaps. -/
theorem reparClass_tensorClass_comm {X₀ X₁ Y₀ Y₁ : SmoothCob.{u} n}
    (a : X₀ ⟶ X₁) (b : Y₀ ⟶ Y₁) :
    reparClass ℰ (commDiffeo Y₀ X₀) (commDiffeo Y₁ X₁) (tensorClass a b) = tensorClass b a := by
  obtain ⟨W, rfl⟩ := Quot.exists_rep a
  obtain ⟨W', rfl⟩ := Quot.exists_rep b
  refine Quot.sound ⟨Diffeomorph.sumComm (𝓑 n) W.W ∞ W'.W,
    SumOrientation.isPreservedBy_swap _ _, ?_, ?_⟩ <;>
    funext x <;> rcases x with x | x <;> rfl

/-- Naturality of the swap cylinders. -/
theorem comm_naturality {X₀ X₁ Y₀ Y₁ : SmoothCob.{u} n} (a : X₀ ⟶ X₁) (b : Y₀ ⟶ Y₁) :
    tensorClass a b ≫ cylClass ℰ (commDiffeo Y₁ X₁) =
      cylClass ℰ (commDiffeo Y₀ X₀) ≫ tensorClass b a := by
  rw [← reparClass_tensorClass_comm a b, cylClass_comp_reparClass]

/-- The first hexagon identity for the swap cylinders. -/
theorem hexagon_forward_cyl (X Y Z : SmoothCob.{u} n) :
    cylClass ℰ (assocDiffeo X Y Z).symm ≫
        cylClass ℰ (commDiffeo (sumObj Y Z) X) ≫ cylClass ℰ (assocDiffeo Y Z X).symm =
      tensorClass (cylClass ℰ (commDiffeo Y X)) (𝟙 Z) ≫
        cylClass ℰ (assocDiffeo Y X Z).symm ≫
          tensorClass (𝟙 Y) (cylClass ℰ (commDiffeo Z X)) := by
  rw [tensorClass_cylClass_id, id_tensorClass_cylClass]
  simp only [cylClass_comp_cylClass]
  exact reparClass_congr (fun _ => rfl) (fun x => by rcases x with x | x | x <;> rfl) _

/-- The second hexagon identity for the swap cylinders. -/
theorem hexagon_reverse_cyl (X Y Z : SmoothCob.{u} n) :
    cylClass ℰ (assocDiffeo X Y Z).symm.symm ≫
        cylClass ℰ (commDiffeo Z (sumObj X Y)) ≫ cylClass ℰ (assocDiffeo Z X Y).symm.symm =
      tensorClass (𝟙 X) (cylClass ℰ (commDiffeo Z Y)) ≫
        cylClass ℰ (assocDiffeo X Z Y).symm.symm ≫
          tensorClass (cylClass ℰ (commDiffeo Z X)) (𝟙 Y) := by
  rw [tensorClass_cylClass_id, id_tensorClass_cylClass]
  simp only [cylClass_comp_cylClass]
  exact reparClass_congr (fun _ => rfl) (fun x => by rcases x with (x | x) | x <;> rfl) _

/-- The swap cylinders square to the identity. -/
theorem symmetry_cyl (X Y : SmoothCob.{u} n) :
    cylClass ℰ (commDiffeo Y X) ≫ cylClass ℰ (commDiffeo X Y) = 𝟙 (sumObj X Y) := by
  rw [cylClass_comp_cylClass, ← cylClass_refl (hE := ℰ)]
  exact reparClass_congr (fun _ => rfl) (fun x => by rcases x with x | x <;> rfl) _

end SumObject

open SumObject

variable {n : ℕ}

local notation "ℰ" => SmoothCob.smoothEmbeddingCompDiffeo _

/-- The braiding of `SmoothCob n`: `β_ X Y : X ⊗ Y ≅ Y ⊗ X` is the cylinder class of the swap
`X ⊔ Y ≅ Y ⊔ X` of the disjoint union (the twist cobordism: the cylinder on `X ⊔ Y` with its
outgoing end re-parametrised by the swap), over the disjoint-union monoidal structure (tensor
product the disjoint union with the sum orientation, unit the empty manifold, associator and
unitors the cylinder classes of the canonical diffeomorphisms).
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.2.8.
Catalogue: qt-def-symmetry-twist-cobordism. -/
instance : BraidedCategory (SmoothCob.{u} n) where
  braiding X Y := cylIso (commDiffeo Y X)
  braiding_naturality_right X _ _ f := comm_naturality (𝟙 X) f
  braiding_naturality_left f Z := comm_naturality f (𝟙 Z)
  hexagon_forward X Y Z := hexagon_forward_cyl X Y Z
  hexagon_reverse X Y Z := hexagon_reverse_cyl X Y Z

/-- The symmetric structure of `SmoothCob n`: the braiding `β_ X Y` is the cylinder class of the
swap `X ⊔ Y ≅ Y ⊔ X` (the twist cobordism), and `β_ Y X ∘ β_ X Y = 𝟙`; the monoidal structure is
the disjoint union with the sum orientation, the empty manifold as unit, and the cylinder classes
of the canonical diffeomorphisms as associator and unitors.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.2.8.
Catalogue: qt-def-symmetry-twist-cobordism. -/
instance : SymmetricCategory (SmoothCob.{u} n) where
  symmetry X Y := symmetry_cyl X Y

/-- The braiding is the cylinder isomorphism of the swap `X ⊔ Y ≅ Y ⊔ X`. -/
theorem braiding_eq_cylIso (X Y : SmoothCob.{u} n) : β_ X Y = cylIso (commDiffeo Y X) := rfl

/-- The braiding's morphism is the cylinder class of the swap `X ⊔ Y ≅ Y ⊔ X`. -/
theorem braiding_hom_eq_cylClass (X Y : SmoothCob.{u} n) :
    (β_ X Y).hom = cylClass ℰ (commDiffeo Y X) := rfl

/-- The braiding's morphism is the class of a mapping cylinder of the swap `X ⊔ Y → Y ⊔ X`. -/
theorem braiding_hom_eq_toClass (X Y : SmoothCob.{u} n) :
    ∃ V : Cobordism (X ⊗ Y).toManifold (Y ⊗ X).toManifold,
      V.IsMappingCylinderFun (commDiffeo Y X).toDiffeo.symm ∧
        (β_ X Y).hom = (V.toClass : X ⊗ Y ⟶ Y ⊗ X) :=
  exists_isMappingCylinderFun_cylClass _

/-- Every twist cobordism `T_{X,Y}` (a mapping cylinder of the swap `X ⊔ Y → Y ⊔ X`) has the
class of the braiding: any cobordism `W` from `X ⊔ Y` to `Y ⊔ X` that is a mapping cylinder of a
map `φ` agreeing pointwise with the swap represents `(β_ X Y).hom`.
See more: Kock, Frobenius algebras and 2D topological quantum field theories, §1.2.8.
Catalogue: qt-def-symmetry-twist-cobordism. -/
theorem braiding_hom_eq_toClass_of_isMappingCylinderFun (X Y : SmoothCob.{u} n)
    (W : Cobordism (X ⊗ Y).toManifold (Y ⊗ X).toManifold)
    (φ : (X ⊗ Y).toManifold → (Y ⊗ X).toManifold) (hW : W.IsMappingCylinderFun φ)
    (hφ : ∀ x, φ x = Sum.swap x) :
    (β_ X Y).hom = (W.toClass : X ⊗ Y ⟶ Y ⊗ X) := by
  obtain ⟨V, hV, hVc⟩ := braiding_hom_eq_toClass X Y
  have h' : φ = ⇑(commDiffeo Y X).toDiffeo.symm := by
    funext x
    rw [hφ]
    rcases x with x | x <;> rfl
  subst h'
  rw [hVc]
  exact Quot.sound
    (cylinderUnique _ _ _ (commDiffeo Y X).toDiffeo.symm.toEquiv.surjective hV hW)

end SmoothCob

import Canon.AlgebraicTopology.Quasicategory.Basic
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan
import Canon.CategoryTheory.Limits.Shapes.End
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Category.Cat.Colimit
import Mathlib.CategoryTheory.Profunctor.Basic
/-!
# Distributors, correspondences and flat inner fibrations

Distributors between categories and their composites, correspondences of categories, the collage
that turns the first into the second, the gluing of correspondences, and flat inner fibrations of
simplicial sets.
-/

universe w v v₁ v₂ v₃ u u₁ u₂ u₃
open CategoryTheory Limits Opposite MonoidalCategory

namespace CategoryTheory
/-- A *distributor* from `C` to `D`: a functor `Cᵒᵖ × D → Set`, here Mathlib's
`Profunctor.{w} D C = D ⥤ Cᵒᵖ ⥤ Type w` (`M(c, d)` is `(M.obj d).obj (op c)`).
See more: Lurie, Higher Algebra, §B.3, unnumbered (p. 1493, prose).
Catalogue: ht-def-profunctor. -/
abbrev Distributor (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :=
  Profunctor.{w} D C

/-- The *composite* `N ∘ M` of distributors `M` from `C` to `D` and `N` from `D` to `E`: the coend
`(N ∘ M)(c, e) = ∫^{d ∈ D} M(c, d) × N(d, e)`, the coend of `(d', d) ↦ M(−, d) × N(d', −)`.
See more: Lurie, Higher Algebra, §B.3, unnumbered (p. 1493, prose).
Catalogue: ht-con-composition-of-profunctors. -/
noncomputable def Distributor.comp {C : Type u₁} [Category.{v₁} C] {D : Type w} [Category.{w} D]
    {E : Type u₃} [Category.{v₃} E] (M : Distributor.{w} C D) (N : Distributor.{w} D E) :
    Distributor.{w} C E :=
  coend (N.flip ⋙ (Functor.whiskeringRight E _ _).obj (Functor.const Cᵒᵖ) ⋙
    (curriedTensor (E ⥤ Cᵒᵖ ⥤ Type w)).flip ⋙
      (Functor.whiskeringLeft D _ _).obj (M ⋙ Functor.const E))

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- A *correspondence* from `C` to `D`: a category `M` with a functor `p : M ⥤ [1]` and fully
faithful inclusions of `C` and `D`, injective on objects, onto the fibres `p⁻¹{0}` and `p⁻¹{1}`.
Containment is rendered by the functors `inl` and `inr`, carried as data, and `[1]` is `Fin 2`;
`C`, `D` and the total category `M` share the universes `u` (objects) and `v` (morphisms).
See more: Lurie, Higher Algebra, §B.3, unnumbered (p. 1493, prose).
Catalogue: ht-def-correspondence-collage-of-a-profunctor. -/
structure Correspondence (C : Type u) [Category.{v} C] (D : Type u) [Category.{v} D] where
  /-- The total category `M`. -/ carrier : Type u
  /-- The category structure of `M`. -/ [category : Category.{v} carrier]
  /-- The projection `p : M ⥤ [1]`. -/ p : carrier ⥤ Fin 2
  /-- The inclusion of `C`. -/ inl : C ⥤ carrier
  /-- The inclusion of `D`. -/ inr : D ⥤ carrier
  /-- `C` lies over `0`. -/ inl_p (c : C) : p.obj (inl.obj c) = 0
  /-- `D` lies over `1`. -/ inr_p (d : D) : p.obj (inr.obj d) = 1
  /-- `C` is a full subcategory. -/ full_inl : inl.Full
  /-- `C` is a subcategory. -/ faithful_inl : inl.Faithful
  /-- `D` is a full subcategory. -/ full_inr : inr.Full
  /-- `D` is a subcategory. -/ faithful_inr : inr.Faithful
  /-- `C` is injective on objects. -/ inl_obj_injective : Function.Injective inl.obj
  /-- `D` is injective on objects. -/ inr_obj_injective : Function.Injective inr.obj
  /-- `C` is all of fibre 0. -/ exists_inl (x : carrier) : p.obj x = 0 → ∃ c, inl.obj c = x
  /-- `D` is all of fibre 1. -/ exists_inr (x : carrier) : p.obj x = 1 → ∃ d, inr.obj d = x

attribute [instance] Correspondence.category
/-- The *distributor* `M̄(c, d) = Hom_M(c, d)` of a correspondence `M` from `C` to `D`.
See more: Lurie, Higher Algebra, §B.3, unnumbered (p. 1493, prose).
Catalogue: ht-con-distributor-associated-to-a-correspondence. -/
def Correspondence.distributor (M : Correspondence C D) : Distributor.{v} C D :=
  (Profunctor.id (C := M.carrier)).whiskerLeft₂ M.inr M.inl

/-- The objects of the *collage* of a distributor `P` from `C` to `D`: those of `C` and of `D`.
See more: Lurie, Higher Algebra, §B.3, unnumbered (p. 1493-1494, prose).
Catalogue: ht-con-collage-of-a-profunctor. -/
inductive Distributor.Collage (P : Distributor.{v} C D) : Type u
  /-- An object of `C`. -/ | inl (c : C) : P.Collage
  /-- An object of `D`. -/ | inr (d : D) : P.Collage

namespace Distributor.Collage
variable {P : Distributor.{v} C D}

/-- Morphisms of the collage: `Hom_C`, `Hom_D`, `P(c, d)` from `c ∈ C` to `d ∈ D`, none back.
See more: Lurie, Higher Algebra, §B.3, unnumbered (p. 1493-1494, prose).
Catalogue: ht-con-collage-of-a-profunctor. -/
def Hom : P.Collage → P.Collage → Type v
  | inl a, inl b => a ⟶ b
  | inr a, inr b => a ⟶ b
  | inl a, inr b => (P.obj b).obj (op a)
  | inr _, inl _ => PEmpty

/-- Composition in the collage: in `C`, in `D`, or by the actions of `C` and `D` on `P`.
See more: Lurie, Higher Algebra, §B.3, unnumbered (p. 1493-1494, prose).
Catalogue: ht-con-collage-of-a-profunctor. -/
def comp : ∀ {X Y Z : P.Collage}, Hom X Y → Hom Y Z → Hom X Z
  | inl _, inl _, inl _, f, g => f ≫ g
  | inl _, inl _, inr _, f, m => (P.obj _).map f.op m
  | inl a, inr _, inr _, m, g => (P.flip.obj (op a)).map g m
  | inr _, inr _, inr _, f, g => f ≫ g
  | inr _, inl _, _, f, _ => PEmpty.elim f
  | _, inr _, inl _, _, g => PEmpty.elim g

/-- The collage category of a distributor.
See more: Lurie, Higher Algebra, §B.3, unnumbered (p. 1493-1494, prose).
Catalogue: ht-con-collage-of-a-profunctor. -/
instance category : Category.{v} P.Collage where
  Hom := Hom
  id | inl c => (𝟙 c : c ⟶ c) | inr d => (𝟙 d : d ⟶ d)
  comp := comp
  id_comp := by
    rintro (a | a) (b | b) f <;> first | exact PEmpty.elim f | exact Category.id_comp f |
      exact (P.obj b).map_id_apply _ f
  comp_id := by
    rintro (a | a) (b | b) f <;> first | exact PEmpty.elim f | exact Category.comp_id f |
      exact (P.flip.obj (op a)).map_id_apply _ f
  assoc := by
    rintro (a | a) (b | b) (c | c) (d | d) f g h <;>
      first | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h |
        exact Category.assoc f g h | exact (P.obj d).map_comp_apply g.op f.op h |
        exact ((P.flip.obj (op a)).map_comp_apply g h f).symm |
        exact NatTrans.naturality_apply (P.map h) f.op g

end Distributor.Collage
open Distributor.Collage in
/-- The *collage* `M̄` of a distributor `P` from `C` to `D`, as a correspondence from `C` to `D`:
the collage category over `[1]`, `C` over `0` and `D` over `1`.
See more: Lurie, Higher Algebra, §B.3, unnumbered (p. 1493-1494, prose).
Catalogue: ht-con-collage-of-a-profunctor. -/
def Distributor.collage (P : Distributor.{v} C D) : Correspondence C D where
  carrier := P.Collage
  p := { obj := fun | inl _ => 0 | inr _ => 1
         map := fun {X Y} f => homOfLE <| by
          cases X <;> cases Y <;> first | exact PEmpty.elim f | exact Fin.zero_le _ | exact le_rfl }
  inl := { obj := inl, map := fun f => f, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  inr := { obj := inr, map := fun f => f, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  inl_p _ := rfl
  inr_p _ := rfl
  full_inl := ⟨fun f => ⟨f, rfl⟩⟩
  faithful_inl := ⟨fun h => h⟩
  full_inr := ⟨fun f => ⟨f, rfl⟩⟩
  faithful_inr := ⟨fun h => h⟩
  inl_obj_injective _ _ h := inl.inj h
  inr_obj_injective _ _ h := inr.inj h
  exists_inl := by rintro (c | d) h; exacts [⟨c, rfl⟩, absurd h.symm Fin.zero_ne_one']
  exists_inr := by rintro (c | d) h; exacts [absurd h Fin.zero_ne_one', ⟨d, rfl⟩]

section Glue
variable {C D E : Type v} [SmallCategory C] [SmallCategory D] [SmallCategory E]
/-- The *composite* (gluing) `M ⊔_D N` of a correspondence `M` from `C` to `D` and a correspondence
`N` from `D` to `E`: the pushout of categories of `D ⥤ M` and `D ⥤ N`.
See more: Lurie, Higher Algebra, §B.3, unnumbered, prose (p. 1494).
See more: Lurie, Higher Algebra, §B.3, unnumbered.
Catalogue: ht-def-composition-of-correspondences-gluing-of-spans. -/
noncomputable def Correspondence.glue (M : Correspondence C D) (N : Correspondence D E) : Cat :=
  pushout M.inr.toCatHom N.inl.toCatHom

/-- The functor `M ⊔_D N ⥤ [2]`: `M` over `{0 < 1}` and `N` over `{1 < 2}`.
See more: Lurie, Higher Algebra, §B.3, unnumbered, prose (p. 1494).
See more: Lurie, Higher Algebra, §B.3, unnumbered.
Catalogue: ht-def-composition-of-correspondences-gluing-of-spans. -/
noncomputable def Correspondence.glueProj (M : Correspondence C D) (N : Correspondence D E) :
    M.glue N ⟶ Cat.of (ULift.{v} (Fin 3)) :=
  pushout.desc
    (M.p ⋙ (show Monotone fun i : Fin 2 => ULift.up.{v} i.castSucc from
      fun _ _ h => Fin.castSucc_le_castSucc_iff.2 h).functor).toCatHom
    (N.p ⋙ (show Monotone fun i : Fin 2 => ULift.up.{v} i.succ from
      fun _ _ h => Fin.succ_le_succ_iff.2 h).functor).toCatHom
    (Cat.Hom.ext (Functor.ext (fun d => congrArg ULift.up ((congrArg Fin.castSucc (M.inr_p d)).trans
      (congrArg Fin.succ (N.inl_p d)).symm)) (fun _ _ _ => rfl)))
end Glue

end CategoryTheory

open Simplicial

namespace SSet
/-- A *flat* functor `p : X ⟶ Δ²`: an inner fibration such that `X ×_{Δ²} Λ²₁ ↪ X` is a
categorical equivalence (`SSet.IsWeakCategoricalEquivalence`).
See more: Lurie, Higher Algebra, Definition B.3.1.
Catalogue: ht-def-flat-inner-fibration. -/
def IsFlatOverTwoSimplex {X : SSet.{u}} (p : X ⟶ Δ[2]) : Prop :=
  innerFibrations p ∧ IsWeakCategoricalEquivalence (pullback.fst p Λ[2, 1].ι)

/-- *Flat inner fibrations* `p : X ⟶ S`: inner fibrations with `X ×_S Δ² → Δ²` flat for all `σ`.
See more: Lurie, Higher Algebra, Definition B.3.1.
See more: Lurie, Higher Algebra, Definition B.3.8.
Catalogue: ht-def-flat-inner-fibration.
Catalogue: ht-def-flat-inner-fibration-2. -/
def flatInnerFibrations : MorphismProperty SSet.{u} := fun _ S p =>
  innerFibrations p ∧ ∀ σ : Δ[2] ⟶ S, IsFlatOverTwoSimplex (pullback.snd p σ)

end SSet

import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan

universe w v w' v' u u₁

namespace DwyerKanFurtherChecks

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {W : Type v'} [Category.{w'} W] [MonoidalCategory W]

/-- Mathlib's `TransportEnrichment F C` is change of base along a lax monoidal `F : V ⥤ W`: its
objects are those of `C` (the type synonym), its mapping objects are `F (C(x,y))`, its identities
are `ε F ≫ F (eId x)` and its composition is `μ F ≫ F (eComp x y z)`. Width: `F` need only be lax
monoidal, and `V`, `W` need not be symmetric; the source's monoidal `G` is a case.
See more: Groth, A short course on ∞-categories, Remark 1.31.
Catalogue: ht-con-change-of-base-for-enriched-categories. -/
theorem transportEnrichment_agreement (F : V ⥤ W) [F.LaxMonoidal] {C : Type u₁}
    [EnrichedCategory V C] (x y z : C) :
    EnrichedCategory.Hom (V := W) (C := TransportEnrichment F C) x y = F.obj (x ⟶[V] y) ∧
      eId W (C := TransportEnrichment F C) x = ε F ≫ F.map (eId V x) ∧
      eComp W (C := TransportEnrichment F C) x y z = μ F _ _ ≫ F.map (eComp V x y z) :=
  ⟨rfl, TransportEnrichment.eId_eq F x, TransportEnrichment.eComp_eq F x y z⟩

/-- The object `G_* C` of `EnrichedCat.changeOfBase G` is Mathlib's `TransportEnrichment G C`: the
same objects as `C`, mapping objects `G (C(x,y))`, identities `ε G ≫ G (eId x)` and composition
`μ G ≫ G (eComp x y z)`.
See more: Groth, A short course on ∞-categories, Remark 1.31.
Catalogue: ht-con-change-of-base-for-enriched-categories. -/
theorem changeOfBase_obj_agreement (G : V ⥤ W) [G.LaxMonoidal] (C : EnrichedCat.{w, v, u} V)
    (x y z : C) :
    ((EnrichedCat.changeOfBase.{w, v, u} G).obj C : Type u) = TransportEnrichment G C ∧
      EnrichedCategory.Hom (V := W) (C := (EnrichedCat.changeOfBase.{w, v, u} G).obj C) x y =
        G.obj (x ⟶[V] y) ∧
      eId W (C := (EnrichedCat.changeOfBase.{w, v, u} G).obj C) x = ε G ≫ G.map (eId V x) ∧
      eComp W (C := (EnrichedCat.changeOfBase.{w, v, u} G).obj C) x y z =
        μ G _ _ ≫ G.map (eComp V x y z) :=
  ⟨rfl, rfl, TransportEnrichment.eId_eq G x, TransportEnrichment.eComp_eq G x y z⟩

/-- The source's case: for a monoidal (strong monoidal) `G`, `TransportEnrichment G C` has mapping
objects `G (C(x,y))`, identities `ε G ≫ G (eId x)` and composition `μ G ≫ G (eComp x y z)`.
See more: Groth, A short course on ∞-categories, Remark 1.31.
Catalogue: ht-con-change-of-base-for-enriched-categories. -/
theorem transportEnrichment_monoidal_agreement (G : V ⥤ W) [G.Monoidal] {C : Type u₁}
    [EnrichedCategory V C] (x y z : C) :
    EnrichedCategory.Hom (V := W) (C := TransportEnrichment G C) x y = G.obj (x ⟶[V] y) ∧
      eId W (C := TransportEnrichment G C) x = ε G ≫ G.map (eId V x) ∧
      eComp W (C := TransportEnrichment G C) x y z = μ G _ _ ≫ G.map (eComp V x y z) :=
  transportEnrichment_agreement G x y z

/-- Along the identity `𝟭 V` (monoidal, with trivial structure maps), the composition of
`TransportEnrichment (𝟭 V) C` is that of `C`.
See more: Groth, A short course on ∞-categories, Remark 1.31.
Catalogue: ht-con-change-of-base-for-enriched-categories. -/
theorem transportEnrichment_id_eComp {C : Type u₁} [EnrichedCategory V C] (x y z : C) :
    eComp V (C := TransportEnrichment (𝟭 V) C) x y z = eComp V x y z :=
  (TransportEnrichment.eComp_eq (𝟭 V) x y z).trans (Category.id_comp _)

/-- Along the lax monoidal `π₀ : sSet ⥤ Set` (the module's `SSet.π₀Functor.laxMonoidal`), the
mapping sets of `TransportEnrichment π₀ C` are the path components `π₀ (C(x,y))`.
See more: Groth, A short course on ∞-categories, Remark 1.31.
Catalogue: ht-con-change-of-base-for-enriched-categories. -/
theorem homotopyCategory_hom_agreement {C : Type u₁} [EnrichedCategory SSet.{v} C] (x y : C) :
    EnrichedCategory.Hom (V := Type v) (C := TransportEnrichment SSet.π₀Functor.{v} C) x y =
      SSet.π₀ (x ⟶[SSet.{v}] y) :=
  rfl

end DwyerKanFurtherChecks
